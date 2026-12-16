mock_provider "digitalocean" {}

variables {
  operator_cidr = "192.0.2.1/32"
  ssh_key_id    = "123456"
}

run "primary" {
  command = plan
  variables {
    layout = "primary"
  }
  assert {
    condition     = length(digitalocean_droplet.worker) == 2 && length(digitalocean_vpc_peering.links) == 1 && length(digitalocean_vpc.site) == 2
    error_message = "Unexpected VM count or incomplete regional peering."
  }
}

run "robust" {
  command = plan
  variables {
    layout = "robust"
  }
  assert {
    condition     = length(digitalocean_droplet.worker) == 8 && length(digitalocean_vpc_peering.links) == 6 && length(digitalocean_vpc.site) == 4
    error_message = "Unexpected VM count or incomplete regional peering."
  }
}

run "transfer" {
  command = plan
  variables {
    layout = "transfer"
  }
  assert {
    condition     = length(digitalocean_droplet.worker) == 2 && length(digitalocean_vpc_peering.links) == 1 && length(digitalocean_vpc.site) == 2
    error_message = "Unexpected VM count or incomplete regional peering."
  }
}

run "reject_open_ssh" {
  command = plan
  variables {
    layout        = "primary"
    operator_cidr = "0.0.0.0/0"
  }
  expect_failures = [var.operator_cidr]
}
