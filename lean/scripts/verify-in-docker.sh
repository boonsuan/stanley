#!/usr/bin/env bash
# Run the trusted checks of `scripts/verify.sh` in a Linux container, for machines without
# `bubblewrap`, such as macOS. Needs Docker. The checks run on a fresh copy of the folder `lean`,
# without its build folder `.lake`. The Lean toolchain and the compiled Mathlib are kept in two
# Docker volumes, so that later runs do not download them again.
#
# The Linux kernel that runs the containers must allow unprivileged user namespaces, which
# Ubuntu forbids by default. With colima, for instance, allow them with
#   colima ssh -- sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0
# Without this, the sandbox fails to start with "bwrap: setting up uid map: Permission denied".
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
docker build --quiet --tag stanley-switch-verify "$here/scripts" > /dev/null
# The sandbox inside the container needs unprivileged user namespaces, which Docker's default
# security profiles forbid.
docker run --rm \
  --security-opt seccomp=unconfined --security-opt apparmor=unconfined --security-opt systempaths=unconfined \
  --volume "$here:/src:ro" \
  --volume stanley-switch-elan:/home/verifier/.elan \
  --volume stanley-switch-mathlib-cache:/home/verifier/.cache \
  stanley-switch-verify \
  bash -c 'rsync -a --exclude .lake /src/ project/ && project/scripts/verify.sh'
