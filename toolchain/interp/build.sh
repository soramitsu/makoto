#!/bin/sh
# Build core-run, the reference interpreter for Core.
#   build.sh COMPILER NEW_PROGRAM
set -eu
[ "$#" = 2 ] || { echo "usage: build.sh COMPILER NEW_PROGRAM" >&2; exit 2; }
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
absolute() { case $1 in /*) echo "$1" ;; [A-Za-z]:[/\\]*) cygpath -u -- "$1" ;; *) echo "$PWD/$1" ;; esac; }
compiler=$(absolute "$1")
out=$(absolute "$2")
cd "$root"

# The frozen seed's println writes a newline without flushing stdout. Build
# the interpreter with a private Makoto emitter so a pipe reader can answer
# a prompt before the program exits. Leave the qualified sources untouched.
if [ -n "${MAKOTO_TOOL_SOURCES:-}" ]; then
    echo toolchain/interp/compiler.patch >> "$MAKOTO_TOOL_SOURCES"
else
    tmp=$(mktemp -d "${TMPDIR:-/tmp}/core-compiler.XXXXXXXX")
    trap 'rm -rf "$tmp"' EXIT
    trap 'exit 1' HUP INT TERM
    cp -R toolchain/src "$tmp/src"
    patch -s -f -F 0 -p1 -d "$tmp/src" < toolchain/interp/compiler.patch
    # Preserve the supplied compiler's mode even if its executable was
    # renamed. Only the checked compiler wraps a companion postcondition.
    "$compiler" > "$tmp/mode.c" <<'MK'
mod probe;
fn main() -> u8 { probe::value() }
#file probe
pub fn value() -> u8 { 0 }
#spec probe
pub fn value() -> u8 ensures result == 0;
MK
    if ! grep -q '^m_u8 f_[0-9]*_value(void) {' "$tmp/mode.c"; then
        echo 'core-run: cannot identify the bootstrap compiler mode' >&2
        exit 1
    fi
    if grep -q '^static m_u8 body_[0-9]*_value(' "$tmp/mode.c"; then
        sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
            toolchain/src/main.mkt > "$tmp/src/main.mkt"
    fi
    sh toolchain/input.sh "$tmp/src" compiler statements expr storage scan modules symbols tokens number emit lex > "$tmp/input"
    "$compiler" < "$tmp/input" > "$tmp/compiler.c"
    # CC can target Windows when the compiler itself must run on the host.
    case $(uname -s) in
        MINGW*|MSYS*|CYGWIN*) host_cc=${CC:-$root/toolchain/host/windows/cc} ;;
        *) host_cc=cc ;;
    esac
    "${HOST_CC:-$host_cc}" -std=c11 -O1 -Werror=return-type "$tmp/compiler.c" -o "$tmp/compiler"
    compiler=$tmp/compiler
fi

modules="toolchain/core/wire toolchain/core/declarations toolchain/core/execution toolchain/core/specs
    toolchain/image/image toolchain/image/core_ids toolchain/image/core_types"
for m in print diag types spec flow profile body records graph items; do modules="$modules toolchain/validate/val_$m"; done
for m in big heap types code eval sched body world state builtin exec run record report cover options show cases candidate normal model contract admit; do
    modules="$modules toolchain/interp/int_$m"
done
# The module paths have no spaces.
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$compiler" toolchain/interp/main.mkt "$out" --std "bytes decimal json sha256
    byte_writer little_endian hex json_value json_string utf8 json_object json_text byte_index file_args
    file_buffer file_snapshot path fs" -- $modules
