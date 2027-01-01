#!/bin/sh
# Build learn-minimize, which searches the inputs of a package function.
#   build.sh COMPILER NEW_PROGRAM [NEW_TESTS]
# The search is the one of toolchain/learn/big. Its modules are linked with
# the objective in lmin_score.mkt, which asks the interpreter of the package.
# With MAKOTO_TOOL_SOURCES=FILE nothing is built. The paths of the sources are
# added to FILE, as toolchain/build-tool.sh does.
set -eu
[ "$#" -eq 2 ] || [ "$#" -eq 3 ] || { echo "usage: build.sh COMPILER NEW_PROGRAM [NEW_TESTS]" >&2; exit 2; }
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
here=toolchain/learn/minimize_command
case $1 in /*) compiler=$1 ;; *) compiler=$PWD/$1 ;; esac
case $2 in /*) out=$2 ;; *) out=$PWD/$2 ;; esac
tests=${3:-}
case $tests in ''|/*) ;; *) tests=$PWD/$tests ;; esac
cd "$root"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-minimize.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

standard='bytes byte_index decimal hex little_endian utf8 json json_string json_text json_value json_object
    byte_writer json_order sha256 file_buffer path fs file_snapshot file_args makoto_digest binary64 directory float_shortest unicode'
modules='toolchain/base/diag toolchain/core/wire toolchain/core/declarations toolchain/core/execution
    toolchain/core/specs toolchain/image/image toolchain/image/core_ids toolchain/image/core_types'
for m in print diag types spec flow profile body records graph items; do modules="$modules toolchain/validate/val_$m"; done
for m in big heap types code eval sched body world state builtin exec run report show admit; do modules="$modules toolchain/interp/int_$m"; done
for m in text number value json; do modules="$modules toolchain/certify/cert_$m"; done

if [ -n "${MAKOTO_TOOL_SOURCES:-}" ]; then
    learned="$here/build.sh toolchain/learn/big/bind.sh toolchain/learn/big/posix.h"
    for m in ids layout literals values blocks graph; do learned="$learned toolchain/learn/identity/src/$m.mkt"; done
    for m in domain quotient curve line index pool candidates fixed exact run observations saved recorder model checkpoint posix journal session solve newton planes motion wander joint; do
        learned="$learned toolchain/learn/big/$m.mkt"
    done
    for m in real point history line pool blocks regions schedule early later projection minimize; do learned="$learned toolchain/learn/$m.mkt"; done
    # shellcheck disable=SC2086
    printf '%s\n' $learned "$here/lmin_score.mkt" >> "$MAKOTO_TOOL_SOURCES"
fi

# Copy one module under another name. The rest are sed expressions.
take() {
    from=$1 name=$2
    shift 2
    sed "$@" "$from.mkt" > "$tmp/$name.mkt"
    linked="$linked $tmp/$name"
}
# Copy a module of the search with another body for one function.
replace() {
    take "toolchain/learn/big/$1" "$1" -e ''
    [ "$(grep -cF "$2" "$tmp/$1.mkt")" = 1 ] || { echo "build.sh: toolchain/learn/big/$1.mkt has changed" >&2; exit 1; }
    awk -v head="$2" -v body="$3" '$0 == head { print; print "    " body; print "}"; skip = 1 } !skip { print } skip && $0 == "}" { skip = 0 }' \
        "$tmp/$1.mkt" > "$tmp/$1.new"
    mv "$tmp/$1.new" "$tmp/$1.mkt"
}
linked=
# The identity of a function. Its module names are too common.
set --
for m in ids layout literals values blocks graph; do set -- "$@" -e "s/\\([^A-Za-z_]\\)$m::/\\1id_$m::/g"; done
for m in ids layout literals values blocks graph; do take "toolchain/learn/identity/src/$m" "id_$m" "$@"; done
# The fixed-width solver keeps the names that the exact one gives it.
for m in point history line pool blocks regions schedule early later projection minimize; do
    case $m in history|line|pool) name=fixed_$m ;; *) name=$m ;; esac
    take "toolchain/learn/$m" "$name" -e 's/history::/fixed_history::/g' -e 's/line::/fixed_line::/g'
done
take toolchain/learn/real real -e ''
# An objective in another process needs the stream, and the parts of the
# search that call it may save what it returned.
search='s/uses alloc, time, io \{/uses alloc, time, io, fs, rand, net {/'
advice='/^pub fn (predict|estimate_row|consult)\(/s/uses alloc \{/uses alloc, net {/'
for m in quotient curve line index pool candidates exact observations model posix journal solve; do
    take "toolchain/learn/big/$m" "$m" -e ''
done
# These three leave a copy of a long integer for every word of it, and a
# program keeps all of them until it ends. lmin_wide does the same work.
replace domain 'pub fn bits(x: BigInt) -> usize {' 'lmin_wide::bits(x)'
replace recorder 'fn wide(out: &mut Writer, value: BigInt) -> Option<()> uses alloc {' 'lmin_wide::decimal(&mut out,value)'
replace saved 'pub fn decimal(digits: &[u8]) -> Option<BigInt> uses alloc {' 'lmin_wide::parse(&digits)'
# A new file has the permissions that the process gives new files, as every
# other output of the package command. An existing file keeps its own.
take toolchain/learn/big/checkpoint checkpoint -e 's/return Some(384u64);/return Some(438u64);/'
[ "$(grep -c 'return Some(438u64);' "$tmp/checkpoint.mkt")" = 1 ] || { echo "build.sh: toolchain/learn/big/checkpoint.mkt has changed" >&2; exit 1; }
take toolchain/learn/big/fixed fixed -E -e 's/uses alloc, time, io \{/uses alloc, time, io, net {/'
for m in newton planes motion wander joint run; do take "toolchain/learn/big/$m" "$m" -E -e "$search" -e "$advice"; done
take "$here/lmin_score" score -e ''
# The session says only that a search has no result. The command has to tell
# a file that could not be made from one that could not be completed, and has
# to report the result before the second.
# Each change is skipped when the module has it already.
set --
grep -q '^pub const UNSAVED' toolchain/learn/big/session.mkt || set -- -e 's/^pub struct Summary \{$/pub const UNSAVED: usize = 3;\
pub const UNWRITABLE: usize = 4;\
&/'
take toolchain/learn/big/session session -E \
    -e 's/(uses alloc, time, io)(, fs, rand)? \{/\1\2, net {/' \
    -e '/table: &score::Inputs, start:/s/uses alloc \{/uses alloc, net {/' \
    -e 's/^    recording\((.*)\)\?;$/    if recording(\1) == None { issue.reason = UNWRITABLE; return None; }/' \
    -e 's/^        begin\((.*)\)\?;$/        if begin(\1) == None { issue.reason = UNWRITABLE; return None; }/' \
    -e 's/^    let written = journal::finish\((.*)\);$/    if !journal::finish(\1) { issue.reason = UNSAVED; }/' \
    -e 's/^    if !written \|\| r\.calls == 0/    if r.calls == 0/' \
    -e 's/^    if !journal::finish\((.*)\) \|\| c\.calls == 0/    if !journal::finish(\1) { issue.reason = UNSAVED; }\
    if c.calls == 0/' "$@"
if [ "$(grep -c 'issue.reason = UNWRITABLE' "$tmp/session.mkt")" != 2 ] || [ "$(grep -c 'issue.reason = UNSAVED' "$tmp/session.mkt")" != 2 ] \
    || grep -q 'written ||' "$tmp/session.mkt"; then
    echo "build.sh: toolchain/learn/big/session.mkt has changed" >&2
    exit 1
fi
own=
for m in wide channel options shape json rows encoded files trace worker report; do own="$own $here/lmin_$m"; done

[ -z "$tests" ] || own="$own $here/lmin_options_tests $here/lmin_wide_tests"

# Bind the operations of the checkpoint and of the child process before the
# ones of the host.
cat > "$tmp/compiler" <<END
#!/bin/sh
set -eu
"$compiler" > "$tmp/unbound"
sh "$root/toolchain/learn/big/bind.sh" "$tmp/unbound" "$tmp/bound" --guide
cat "$tmp/bound"
END
chmod +x "$tmp/compiler"
C_INCLUDE_PATH=$root/toolchain/learn/big${C_INCLUDE_PATH:+:$C_INCLUDE_PATH}
export C_INCLUDE_PATH
if [ -n "${MAKOTO_TOOL_SOURCES:-}" ]; then linked=; fi
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$tmp/compiler" "$here/main.mkt" "$out" ${tests:+--tests "$tests"} --host --std "$standard" -- \
    $modules $linked $own
