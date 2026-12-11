# RIOT OS application Makefile for FIT IoT-LAB M3 (AT86RF231 IEEE 802.15.4)
#
# Build on the Grenoble frontend (after `source /opt/riot.source`):
#   BOARD=iotlab-m3 RIOTBASE=~/iot-lab/parts/RIOT make all
#
# Retain RIOT's established IEEE 802.15.4 MAC (CSMA-CA, auto-ACK, retries) and
# GNRC networking stack; modify only the application-level transmission policy.

APPLICATION = curvature_wireless
BOARD ?= iotlab-m3
RIOTBASE ?= $(CURDIR)/../../../../iot-lab/parts/RIOT

# Default approved radio channel (26 avoids most Wi-Fi interference; verify on site)
DEFAULT_CHANNEL ?= 26
CFLAGS += -DCONFIG_IEEE802154_DEFAULT_CHANNEL=$(DEFAULT_CHANNEL)
CFLAGS += -DCURVATURE_PAYLOAD_BYTES=32

# Established RIOT GNRC + IEEE 802.15.4 stack (no custom MAC modifications)
USEMODULE += gnrc_netdev_default
USEMODULE += auto_init_gnrc_netif
USEMODULE += gnrc_ipv6_default
USEMODULE += gnrc_udp
USEMODULE += gnrc_sock_udp
USEMODULE += gnrc_pktdump
USEMODULE += ztimer_usec
USEMODULE += ztimer_msec
USEMODULE += shell
USEMODULE += shell_cmds_default
USEMODULE += prng_xorshift

SRC := main.c scheduler.c telemetry.c

include $(RIOTBASE)/Makefile.include
