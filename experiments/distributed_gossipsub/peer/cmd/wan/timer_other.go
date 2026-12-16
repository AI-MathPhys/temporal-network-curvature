//go:build !windows

package main

import "time"

func newWait() (func(time.Time), func()) {
	return func(target time.Time) {
		time.Sleep(time.Until(target) - 1500*time.Microsecond)
		for time.Now().Before(target) {
		}
	}, func() {}
}
