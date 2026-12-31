#!/bin/sh
# Learn a function as a constant, a weighted sum, a small network or a tree.
# Run it without arguments for its options.
if [ "${2:-}" = --evaluate ]; then
    package=$1
    shift 2
    exec sh "$(dirname "$0")/../evaluate/evaluate.sh" "$package" "$@"
fi
exec sh "$(dirname "$0")/../plane/learn.sh" general "$@"
