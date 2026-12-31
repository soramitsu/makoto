#!/bin/sh
# Run the production compiler on packages.
#   sh reference.sh MAKOTOC PACKAGE...
# The Core of a package goes to PACKAGE.json, which stays empty if a proof
# is open, and its messages with the digest to PACKAGE.err.
makotoc=$1
shift
for package do
    status=0
    "$makotoc" emit-core "$package" > "$package.json" 2> "$package.err" || status=$?
    echo "$status" > "$package.status"
done
