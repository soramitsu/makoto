#!/usr/bin/env bash
exec bash "$(dirname "$0")/signed_sources.sh" recursive-core "$@"
