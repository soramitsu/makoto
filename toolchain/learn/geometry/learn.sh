#!/bin/sh
# Learn a function of a few small inputs as a tree over their sums and
# differences. Run it without arguments for its options.
exec sh "$(dirname "$0")/../plane/learn.sh" geometry "$@"
