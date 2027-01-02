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
    learned="$learned $here/windows/lmin_channel.mkt"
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
for m in quotient curve line index pool candidates exact observations checkpoint posix solve; do
    take "toolchain/learn/big/$m" "$m" -e ''
done
# These three leave a copy of a long integer for every word of it, and a
# program keeps all of them until it ends. lmin_wide does the same work.
replace domain 'pub fn bits(x: BigInt) -> usize {' 'lmin_wide::bits(x)'
replace recorder 'fn wide(out: &mut Writer, value: BigInt) -> Option<()> uses alloc {' 'lmin_wide::decimal(&mut out,value)'
replace saved 'pub fn decimal(digits: &[u8]) -> Option<BigInt> uses alloc {' 'lmin_wide::parse(&digits)'
# The process that measures writes the new measurements of a box for the save
# and the report. A run therefore passes its stream to the journal.
expect() { [ "$(grep -c "$2" "$tmp/$1.mkt")" = "$3" ] || { echo "build.sh: toolchain/learn/big/$1.mkt has changed" >&2; exit 1; }; }
take toolchain/learn/big/model model -e 's/^    for i in 0usize\.\.r\.calls {$/    for i in 0usize..score::listed(\&r.source,r.reused) {/'
expect model score::listed 1
take toolchain/learn/big/journal journal -e 's/^    pub active: bool,$/    pub active: bool, pub stream: i64,/' \
    -e 's/^pub fn empty() -> Journal uses alloc {$/pub fn empty() -> Journal uses alloc { linked(0) }\
\
pub fn linked(stream: i64) -> Journal uses alloc {/' -e 's/active: false }$/active: false, stream: stream }/' \
    -e 's/^pub fn measured(\(.*\)rand {$/fn keep(r: \&mut Recorder, stream: i64) -> bool uses alloc, net { lmin_worker::save(stream,\&mut r.rows) }\
\
pub fn measured(\1rand, net {/' -e 's/^    append(&mut j,None,&x,y)$/    if !j.active { return true; }\
    if !keep(\&mut j.record,j.stream) { return false; }\
    checkpoint::checkpoint(\&mut j.file,\&j.record);\
    true/'
expect journal stream 5
expect journal 'if !keep' 1
take toolchain/learn/big/fixed fixed -E -e 's/uses alloc, time, io \{/uses alloc, time, io, net {/'
for m in newton planes motion wander joint; do take "toolchain/learn/big/$m" "$m" -E -e "$search" -e "$advice"; done
take toolchain/learn/big/run run -E -e "$search" -e "$advice" -e 's/journal: journal::empty\(\)/journal: journal::linked(score::stream(\&s))/'
expect run score::stream 1
take "$here/lmin_score" score -e ''
take toolchain/learn/big/session session -E \
    -e 's/(uses alloc, time, io)(, fs, rand)? \{/\1\2, net {/' \
    -e '/table: &score::Inputs, start:/s/uses alloc \{/uses alloc, net {/'

# Pick the transport by compiler target, including for cross builds. The
# inventory above includes the Windows module alongside the POSIX sources.
channel=$here/lmin_channel
program=$compiler
if [ -n "${MAKOTO_TOOL_SOURCES:-}" ]; then
    linked=
else
    : > "$tmp/target.c"
    "${CC:-cc}" -dM -E "$tmp/target.c" > "$tmp/macros"
    if grep -q '^#define _WIN32 ' "$tmp/macros"; then
        # No fork or POSIX checkpoint ABI. Unbound checkpoints refuse.
        channel=$here/windows/lmin_channel
    else
        # Bind the checkpoint and child operations before the host calls.
        program=$tmp/compiler
        cat > "$program" <<END
#!/bin/sh
set -eu
"$compiler" > "$tmp/unbound"
sh "$root/toolchain/learn/big/bind.sh" "$tmp/unbound" "$tmp/bound" --guide
cat "$tmp/bound"
END
        chmod +x "$program"
        C_INCLUDE_PATH=$root/toolchain/learn/big${C_INCLUDE_PATH:+:$C_INCLUDE_PATH}
        export C_INCLUDE_PATH
    fi
fi

own="$here/lmin_wide $channel"
for m in options shape json rows encoded files trace worker report; do own="$own $here/lmin_$m"; done
[ -z "$tests" ] || own="$own $here/lmin_options_tests $here/lmin_wide_tests"

# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$program" "$here/main.mkt" "$out" ${tests:+--tests "$tests"} --host --std "$standard" -- \
    $modules $linked $own
