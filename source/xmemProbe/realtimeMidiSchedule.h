#pragma once

#include <algorithm>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

// Absolute probe callbacks (one per four primary audio notifications), not wall time.
// Realtime messages are one-byte MIDI messages and have no channel or data bytes.
struct RealtimeMidiEvent
{
    uint32_t callback;
    uint8_t status;
};

inline uint32_t realtimeNumber(const std::string& text)
{
    if(text.empty() || text.find_first_not_of("0123456789") != std::string::npos)
        throw std::invalid_argument("expected unsigned decimal callback/count");
    const auto value = std::stoull(text);
    if(!value || value > std::numeric_limits<uint32_t>::max())
        throw std::invalid_argument("callback/count must be in 1..UINT32_MAX");
    return static_cast<uint32_t>(value);
}

inline void addRealtimeMidi(std::vector<RealtimeMidiEvent>& events, const std::string& spec)
{
    const auto at = spec.find('@');
    if(at == std::string::npos)
        throw std::invalid_argument("expected start|continue|stop|clock@CALLBACK");
    const auto name = spec.substr(0, at);
    const uint8_t status = name == "clock" ? 0xf8 : name == "start" ? 0xfa :
        name == "continue" ? 0xfb : name == "stop" ? 0xfc : 0;
    if(!status)
        throw std::invalid_argument("unknown realtime MIDI status");
    events.push_back({realtimeNumber(spec.substr(at + 1)), status});
}

inline void addMidiClock(std::vector<RealtimeMidiEvent>& events, const std::string& spec)
{
    const auto firstColon = spec.find(':');
    const auto secondColon = spec.find(':', firstColon == std::string::npos ? 0 : firstColon + 1);
    if(firstColon == std::string::npos || secondColon == std::string::npos)
        throw std::invalid_argument("expected FIRST:INTERVAL:COUNT callbacks");
    const auto first = realtimeNumber(spec.substr(0, firstColon));
    const auto interval = realtimeNumber(spec.substr(firstColon + 1, secondColon - firstColon - 1));
    const auto count = realtimeNumber(spec.substr(secondColon + 1));
    if(count > 1000000 || uint64_t(first) + uint64_t(interval) * (count - 1) > std::numeric_limits<uint32_t>::max())
        throw std::invalid_argument("clock train too large or callback overflow");
    for(uint32_t i = 0; i < count; ++i)
        events.push_back({first + i * interval, 0xf8});
}

inline void sortRealtimeMidi(std::vector<RealtimeMidiEvent>& events)
{
    // Preserve command-line order when Start and Clock share a callback.
    std::stable_sort(events.begin(), events.end(), [](const auto& a, const auto& b) {
        return a.callback < b.callback;
    });
}

inline void validateRealtimeWindow(const std::vector<RealtimeMidiEvent>& events, uint64_t end)
{
    for(const auto& event : events)
        if(event.callback < 2 || event.callback >= end)
            throw std::invalid_argument("realtime callback must follow initialization and precede preset schedule completion");
}
