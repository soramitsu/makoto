#!/bin/sh
# Shared by the temporary Windows comparison fixtures.
refuse() {
    rc=0
    "$@" >partial 2>error || rc=$?
    if [ "$rc" != 1 ] || [ -s partial ] || [ ! -s error ]; then
        echo "expected refusal for $*" >&2
        cat error >&2
        exit 1
    fi
}
sha() { shasum -a 256 "$1" | cut -d' ' -f1; }
hex() { od -An -v -tx1 | tr -d ' \n'; }
