#pragma once

#include <condition_variable>
#include <cstdint>
#include <mutex>

// Offline dual-DSP probes service host state on the primary audio callback. Keep
// the secondary at the same frame until that service completes, so OS thread
// scheduling cannot change which secondary replies the primary observes.
class OfflineFrameFence
{
public:
    void secondary()
    {
        std::unique_lock<std::mutex> lock(m_mutex);
        const auto frame = ++m_arrived;
        m_changed.notify_all();
        m_changed.wait(lock, [&] { return m_stopped || m_released >= frame; });
    }

    void primary(uint64_t frame)
    {
        std::unique_lock<std::mutex> lock(m_mutex);
        m_changed.wait(lock, [&] { return m_stopped || m_arrived >= frame; });
    }

    void release(uint64_t frame)
    {
        std::lock_guard<std::mutex> lock(m_mutex);
        m_released = frame;
        m_changed.notify_all();
    }

    void stop()
    {
        std::lock_guard<std::mutex> lock(m_mutex);
        m_stopped = true;
        m_changed.notify_all();
    }

private:
    std::mutex m_mutex;
    std::condition_variable m_changed;
    uint64_t m_arrived = 0, m_released = 0;
    bool m_stopped = false;
};
