# RIOT OS 2022.07 application Makefile for FIT IoT-LAB M3 (AT86RF231 IEEE 802.15.4)
#
# Build on the Grenoble frontend (after `source /opt/riot.source`):
#   BOARD=iotlab-m3 RIOTBASE=~/RIOT make -j4 all
#
# Retains RIOT's unmodified IEEE 802.15.4 MAC (CSMA-CA, auto-ACK, retries, L2 stats)
# and changes only the application-level transmission and recipient scheduling policy.

APPLICATION = curvature_wireless
BOARD ?= iotlab-m3
RIOTBASE ?= $(HOME)/RIOT

DEFAULT_CHANNEL ?= 26
CFLAGS += -DCONFIG_IEEE802154_DEFAULT_CHANNEL=$(DEFAULT_CHANNEL)
CFLAGS += -DCURVATURE_PAYLOAD_BYTES=32

# Unmodified RIOT GNRC IEEE 802.15.4 stack + L2 statistics + hardware microsecond timers
USEMODULE += gnrc_netdev_default
USEMODULE += auto_init_gnrc_netif
USEMODULE += gnrc_pktbuf_static
USEMODULE += netstats_l2
USEMODULE += ztimer_usec
USEMODULE += ztimer_msec
USEMODULE += shell
USEMODULE += shell_commands
USEMODULE += ps

# Extra packet buffer & shell line buffer for explicit schedule commands
CFLAGS += -DCONFIG_GNRC_PKTBUF_SIZE=4096
CFLAGS += -DSHELL_BUFSIZE=256

SRC := main.c scheduler.c telemetry.c

include $(RIOTBASE)/Makefile.include
