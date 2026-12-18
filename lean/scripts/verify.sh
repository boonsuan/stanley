#!/usr/bin/env bash
# The trusted checks of the formalization. Run this from the folder `lean` on Linux, with
# `bubblewrap` installed, as an unprivileged user. On macOS, run `scripts/verify-in-docker.sh`.
#
# 1. `lake comparator --paranoid` checks that `Solution.lean` proves exactly the statements of
#    `Challenge.lean`, with no axioms beyond those in `comparator.json`, and has every proof
#    checked by six independent kernels.
# 2. `lake check --paranoid` replays the whole library, with Mathlib, through the same kernels,
#    and fails on any axiom other than `propext`, `Classical.choice`, and `Quot.sound`.
set -euo pipefail
cd "$(dirname "$0")/.."
command -v bwrap > /dev/null || { echo "error: bubblewrap (bwrap) is required" >&2; exit 2; }
lake exe cache get
lake comparator --paranoid
lake check --paranoid
echo "All trusted checks passed."
