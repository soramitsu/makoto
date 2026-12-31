#!/bin/sh
# Make a package of one test, and the input of the writer for it.
#   sh package.sh SOURCE NEW_DIRECTORY
# SOURCE is the main file, or a directory with main.mkt and its modules.
# The input goes to NEW_DIRECTORY.in.
set -eu
from=$1 to=$2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
mkdir -p "$to/src"
if [ -d "$from" ]; then cp "$from"/*.mkt "$to/src/"; else cp "$from" "$to/src/main.mkt"; fi
cat > "$to/Kamotsu.toml" <<'T'
[package]
name = "sample"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.1.0"
[capabilities]
io = true
T
{
    echo '#package sample'
    sh "$here/../../../input.sh" "$to/src" $(sed -n 's/^mod \([a-z_0-9]*\);.*/\1/p' "$to/src/main.mkt")
} > "$to.in"
