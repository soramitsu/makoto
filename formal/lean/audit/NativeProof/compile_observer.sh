#!/bin/sh
# Link a private observer in a single Cargo invocation. The manifest and the
# copied executable belong to the caller's temporary directory.
set -eu
[ "$#" -eq 3 ] || exit 2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
repo=$(CDPATH='' cd "$here/../../../.." && pwd -P)
stage=$(CDPATH='' cd "$1" && pwd -P)
file=$(CDPATH='' cd "$(dirname "$2")" && pwd -P)/$(basename "$2")
name=$3
case "$name" in ''|*[!a-z0-9-]*) exit 2 ;; esac
crate=$stage/$name-crate
mkdir "$crate"
quote() {
    jq -n --arg value "$1" '$value'
}
cat > "$crate/Cargo.toml" <<TOML
[package]
name = "makoto-audit-$name"
version = "0.0.0"
edition = "2021"
[workspace]
resolver = "2"
[dependencies]
kamotsu = { path = $(quote "$repo/crates/kamotsu") }
ukehi = { path = $(quote "$repo/crates/ukehi") }
num-bigint = "0.4"
serde_json = "1"
[[bin]]
name = "makoto-audit-$name"
path = $(quote "$file")
[lints.rust]
warnings = "deny"
TOML
cp "$repo/Cargo.lock" "$crate/"
(cd "$repo" && cargo metadata --format-version=1 --offline) > "$crate/workspace"
cd "$crate"
cargo metadata --format-version=1 --offline > local
jq -se '([.[0].packages[].id]) as $ids |
    all(.[1].packages[]; .source==null or (.id as $id | $ids | index($id)!=null))' \
    workspace local >/dev/null || {
        echo 'observer resolved a dependency outside the workspace lock' >&2
        exit 1
    }
target=$(jq -er .target_directory workspace)
cargo build --offline --locked --message-format=json-render-diagnostics \
    --target-dir "$target" > messages
executable=$(jq -esr 'map(.executable | select(.!=null)) |
    if length==1 then .[0] else error("expected one observer executable") end' messages)
cp "$executable" "$stage/$name"
