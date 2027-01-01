#!/usr/bin/env bash
# The measured caller is data. Only the independently pinned interpreter
# compiled from the trusted local checkout is ever run.
source "$(dirname "$0")/receipt_probe.sh"

measured_probe seed "$@"
