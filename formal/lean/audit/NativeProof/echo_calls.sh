#!/usr/bin/env bash
exec bash "$(dirname "$0")/echo_trace/run.sh" calls "$@"
