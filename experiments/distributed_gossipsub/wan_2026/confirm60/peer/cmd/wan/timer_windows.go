package main

import (
	"time"
	"unsafe"

	"golang.org/x/sys/windows"
)

// A process-local high-resolution wait. Avoid changing the machine's global
// timer resolution. Negative due times are relative units of 100 ns.
func newWait() (func(time.Time), func()) {
	kernel := windows.NewLazySystemDLL("kernel32.dll")
	create := kernel.NewProc("CreateWaitableTimerExW")
	set := kernel.NewProc("SetWaitableTimer")
	raw, _, err := create.Call(0, 0, 0x2, windows.SYNCHRONIZE|0x2)
	if raw == 0 {
		must(err)
	}
	handle := windows.Handle(raw)
	return func(target time.Time) {
		if slack := time.Until(target) - 500*time.Microsecond; slack > 100*time.Microsecond {
			due := -int64(slack / 100)
			ok, _, err := set.Call(raw, uintptr(unsafe.Pointer(&due)), 0, 0, 0, 0)
			if ok == 0 {
				must(err)
			}
			status, err := windows.WaitForSingleObject(handle, windows.INFINITE)
			must(err)
			check(status == windows.WAIT_OBJECT_0, "high-resolution timer failed")
		}
		for time.Now().Before(target) {
		}
	}, func() { must(windows.CloseHandle(handle)) }
}
