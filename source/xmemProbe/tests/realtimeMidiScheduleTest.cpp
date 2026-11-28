#include "../realtimeMidiSchedule.h"

#include <cstdlib>
#include <iostream>

void require(bool value)
{
    if(!value) std::abort();
}

template<typename F> void rejects(F function)
{
    try { function(); } catch(const std::exception&) { return; }
    std::abort();
}

int main()
{
    std::vector<RealtimeMidiEvent> events;
    addRealtimeMidi(events, "stop@100");
    addRealtimeMidi(events, "start@20");
    addMidiClock(events, "20:5:3");
    addRealtimeMidi(events, "continue@40");
    sortRealtimeMidi(events);
    require(events.size() == 6);
    require(events[0].callback == 20 && events[0].status == 0xfa);
    require(events[1].callback == 20 && events[1].status == 0xf8);
    require(events[2].callback == 25 && events[3].callback == 30);
    require(events[4].status == 0xfb && events[5].status == 0xfc);
    validateRealtimeWindow(events, 101);
    rejects([&] { validateRealtimeWindow(events, 100); });
    rejects([&] { validateRealtimeWindow({{2000, 0xfc}}, 1056); });
    rejects([&] { validateRealtimeWindow({{1, 0xfa}}, 1056); });
    validateRealtimeWindow({{1055, 0xfc}}, 1056);
    for(const auto& spec : {"start@0", "start@-1", "start@2x", "start@4294967296", "foo@1", "start", "clock@1@2"})
        rejects([&] { addRealtimeMidi(events, spec); });
    for(const auto& spec : {"1:0:2", "1:1:0", "1:1", "1:1:2:3", "4294967295:1:2", "1:1:1000001"})
        rejects([&] { addMidiClock(events, spec); });
    std::cout << "Realtime schedule: ordering, Start/Continue/Stop/F8, invalid inputs and overflow passed\n";
}
