terraform {
  required_version = ">= 1.9"
  required_providers {
    digitalocean = {
      source  = "digitalocean/digitalocean"
      version = "2.109.0"
    }
  }
}

variable "layout" {
  type = string
  validation {
    condition     = contains(["primary", "transfer", "robust"], var.layout)
    error_message = "Choose primary, transfer, or robust."
  }
}

variable "operator_cidr" {
  type = string
  validation {
    condition     = can(cidrnetmask(var.operator_cidr)) && endswith(var.operator_cidr, "/32")
    error_message = "SSH requires one operator IPv4 address with /32."
  }
}

variable "ssh_key_id" {
  type = string
  validation {
    condition     = can(regex("^[1-9][0-9]*$", var.ssh_key_id))
    error_message = "Use the numeric ID of the public SSH key registered with DigitalOcean."
  }
}

locals {
  layouts = {
    primary  = ["sfo3", "nyc3"]
    transfer = ["tor1", "lon1"]
    robust   = ["sfo3", "nyc3", "tor1", "lon1", "sfo3", "nyc3", "tor1", "lon1"]
  }
  hosts   = local.layouts[var.layout]
  regions = distinct(local.hosts)
  pairs   = { for pair in setproduct(local.regions, local.regions) : join("-", pair) => pair if index(local.regions, pair[0]) < index(local.regions, pair[1]) }
  prefix  = "tnc-r8-${var.layout}"
}

resource "digitalocean_vpc" "site" {
  for_each = toset(local.regions)
  name     = "${local.prefix}-${each.key}"
  region   = each.key
  # Let DO assign non-overlapping ranges across the account.
}

resource "digitalocean_vpc_peering" "links" {
  for_each = local.pairs
  name     = "${local.prefix}-${each.key}"
  vpc_ids  = [for region in each.value : digitalocean_vpc.site[region].id]
}

resource "digitalocean_tag" "workers" {
  name = "${local.prefix}-workers"
}

resource "digitalocean_firewall" "private" {
  name = "${local.prefix}-private"
  tags = [digitalocean_tag.workers.name]
  inbound_rule {
    protocol         = "tcp"
    port_range       = "22"
    source_addresses = [var.operator_cidr]
  }
  inbound_rule {
    protocol         = "tcp"
    port_range       = "31000-31127"
    source_addresses = [for v in digitalocean_vpc.site : v.ip_range]
  }
  dynamic "outbound_rule" {
    for_each = toset(["tcp", "udp"])
    content {
      protocol              = outbound_rule.value
      port_range            = "1-65535"
      destination_addresses = ["0.0.0.0/0", "::/0"]
    }
  }
  outbound_rule {
    protocol              = "icmp"
    destination_addresses = ["0.0.0.0/0", "::/0"]
  }
}

resource "digitalocean_droplet" "worker" {
  count      = length(local.hosts)
  depends_on = [digitalocean_firewall.private, digitalocean_vpc_peering.links]
  name       = "${local.prefix}-${count.index}"
  region     = local.hosts[count.index]
  vpc_uuid   = digitalocean_vpc.site[local.hosts[count.index]].id
  size       = "c-4"
  image      = "ubuntu-24-04-x64"
  ssh_keys   = [var.ssh_key_id]
  tags       = [digitalocean_tag.workers.name]
  backups    = false
  user_data  = <<-CLOUD
    #cloud-config
    ssh_pwauth: false
    package_update: true
    packages: [chrony]
    runcmd:
      - |
        set -eu
        printf '%s\n' 'server time.apple.com iburst minpoll 4 maxpoll 6' 'server time.cloudflare.com iburst minpoll 4 maxpoll 6' 'server time.google.com iburst minpoll 4 maxpoll 6' > /etc/chrony/sources.d/tnc.sources
        systemctl restart chrony
        gateway=$(curl -fsS http://169.254.169.254/metadata/v1/interfaces/private/0/ipv4/gateway)
        for subnet in ${join(" ", [for region, site in digitalocean_vpc.site : site.ip_range if region != local.hosts[count.index]])}; do
          ip route replace "$subnet" via "$gateway" dev eth1
        done
  CLOUD
}

output "inventory" {
  value = [for vm in digitalocean_droplet.worker : {
    region  = vm.region
    public  = vm.ipv4_address
    private = vm.ipv4_address_private
  }]
}
