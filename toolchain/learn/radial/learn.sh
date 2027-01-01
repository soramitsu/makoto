#!/bin/sh
# Learn a function of two small readings with the radial models. Run it without
# arguments for its options.
exec sh "$(dirname "$0")/../plane/learn.sh" radial "$@"
