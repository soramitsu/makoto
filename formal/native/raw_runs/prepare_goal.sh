#!/bin/sh
# A private copy of the Ukehi workspace for the obligation generators.
set -eu
source=$1 tree=$2
mkdir "$tree"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tar -cf "$tmp/input.tar" --exclude .git --exclude target -C "$source" Cargo.toml Cargo.lock crates std
tar -xf "$tmp/input.tar" -C "$tree"
examples=$tree/crates/ukehi/examples
mkdir -p "$examples" "$tree/formal/lean/Makoto"
for name in Prelude V2; do cp "$source/formal/lean/Makoto/$name.lean" "$tree/formal/lean/Makoto/"; done
cp "$source/formal/lean/audit/S1/data_goal.rs" "$examples/"
