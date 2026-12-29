#!/bin/sh
# Link the unmodified production observer to this checkout's locked Rust
# dependencies. Resolve the disposable package offline, then compare every
# dependency ID with Cargo's workspace resolution before compiling it.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
tmp=$1
crate=$tmp/worker
mkdir "$crate"
quoted() { jq -n --arg path "$1" '$path'; }
cat > "$crate/Cargo.toml" <<TOML
[package]
name = "s1-worker-observer"
version = "0.0.0"
edition = "2021"
[workspace]
resolver = "2"
[dependencies]
makoto-front = { path = $(quoted "$root/crates/makoto-front") }
makoto-core = { path = $(quoted "$root/crates/makoto-core") }
makoto-validate = { path = $(quoted "$root/crates/makoto-validate") }
ukehi = { path = $(quoted "$root/crates/ukehi") }
serde_json = "1"
[[bin]]
name = "s1-worker-observer"
path = $(quoted "$here/production.rs")
[lints.rust]
warnings = "deny"
TOML
cp "$root/Cargo.lock" "$crate/"
(cd "$root" && cargo metadata --offline --locked --format-version=1) > "$crate/workspace"
cd "$crate"
cargo metadata --offline --format-version=1 > local
jq -se '([.[0].packages[].id]) as $ids |
    all(.[1].packages[]; .name=="s1-worker-observer" or (.id as $id | $ids | index($id)!=null))' \
    workspace local >/dev/null || { echo 'worker dependencies differ from workspace lock' >&2; exit 1; }
cargo build --release --offline --locked --message-format=json-render-diagnostics > messages
exe=$(jq -ers '[.[] | select(.target.name=="s1-worker-observer").executable | select(.!=null)] |
    if length==1 then .[0] else error("expected one worker observer") end' messages)
cp "$exe" "$tmp/observe"
