#!/bin/sh
# Prove one part of the grouped batch with Z3, from linked instructions.
# The image and the solver output are data. Nothing under test runs here.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
usage() {
    echo 'usage: run.sh step|entry|commit --image FILE --kind chain|slices [--mutations]' >&2
    echo '       run.sh step|entry --controls' >&2
    echo '       run.sh commit --swap SLOT SLOT' >&2
    exit 2
}
stop() { echo "$1" >&2; exit 1; }
suite=${1-}
case $suite in step|entry|commit) shift ;; *) usage ;; esac
image='' kind='' mutations='' controls='' swap=''
while test "$#" -gt 0; do
    case $1 in
        --image) test "$#" -gt 1 || usage; image=$2; shift 2 ;;
        --kind) test "$#" -gt 1 || usage; kind=$2; shift 2 ;;
        --mutations) mutations=1; shift ;;
        --controls) controls=1; shift ;;
        --swap) test "$#" -gt 2 && test "$suite" = commit || usage; swap="$2 $3"; shift 3 ;;
        *) usage ;;
    esac
done
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
header=${VECTOR_SOURCE:-$here/../../../../crates/makoto-cgen/benchmarks/reconciliation/blocked.h}
z3=${Z3:-z3}
dir=$(mktemp -d)
# An early end must not look like success, even where sh reports status 0.
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
ask_dir=$dir
. "$here/../ask_checker.sh"

# An environment variable names a finished build of each package.
tool() {
    src=$here/../$1
    if test "$1" = image; then src=$here/../../image; fi
    mkdir "$dir/$1"
    cp -R "$src/src" "$src/Kamotsu.toml" "$dir/$1/"
    "${KAMOTSU:-kamotsu}" --package "$dir/$1" build >&2 || return 1
    echo "$dir/$1/target/debug/$1"
}
proof=${VECTOR_PROOF:-$(tool vector_proof)}
export VECTOR_PROOF="$proof"
if test -n "$mutations$controls"; then paths=${VECTOR_PATHS:-$(tool vector_paths)}; fi
digest() { openssl dgst -sha256 -r "$1" | cut -c1-64; }

# Answer a list of checks for one piece of code. The program replays the
# checks before it reads an answer, so the script file carries no claims.
answer() {
    ask_checker "$proof" questions "$suite" "$1" "$2" "$base" "$target" >"$1.smt2"
    "$z3" -in <"$1.smt2" >"$1.out" || test "$?" = 1
    ask_checker "$proof" results "$suite" "$1" "$2" "$base" "$target" "$1.out" >"$1.json"
}
# The two JSON tables of vector_paths become one check per line.
lines() { sed -e 's/^\[\[//' -e 's/\]\]$//' -e 's/\],\[/\
/g' "$1" | tr -d '"' | tr ',' ' '; }
edits() {
    if test "$suite" = commit; then
        ask_checker "$proof" plan commit "$1" >"$dir/edits"
    else
        ask_checker "$paths" edits "$suite" "$1" >"$dir/plan"
        lines "$dir/plan" | sed -e 's/^/edit /' >"$dir/edits"
    fi
    answer "$dir/edits" "$1"
    if test "$suite" = commit; then
        ask_checker "$proof" rejections commit "$dir/edits.json" >"$dir/rejected"
    else
        ask_checker "$paths" rejections "$suite" "$dir/edits.json" >"$dir/rejected"
    fi
}

if test -n "$swap"; then
    test -z "$image$kind$mutations$controls" || usage
    echo "swap $swap" >"$dir/checks"
    : >"$dir/code"
    base=0 target=0
    answer "$dir/checks" "$dir/code"
    cat "$dir/checks.json"
    echo
    finished=yes
    exit 0
fi

if test -n "$controls"; then
    test -z "$image$kind$mutations" && test "$suite" != commit || usage
    target=0 base=4295248336
    ask_checker "$paths" fixture "$suite" "$here/../vector_paths/fixtures/$suite.hex" "$header" >"$dir/code"
    edits "$dir/code"
    ask_checker "$paths" requests "$suite" >"$dir/requests"
    { lines "$dir/requests"; echo; } >"$dir/wanted"
    # Run this program itself on the unusable files.
    refused() {
        if sh "$0" "$suite" --image "$1" --kind "$2" >"$dir/said" 2>&1; then stop 'accepted an unusable input'; fi
        echo "said $(cat "$dir/said")"
    }
    while read -r name first second rest; do
        case $name in
            mutations) ask_checker "$proof" tally "$suite" "$dir/rejected" >"$dir/tally"; echo "json $(cat "$dir/tally")" ;;
            driver) refused "$dir/code" "$first" ;;
            source) (export VECTOR_SOURCE="$dir/code"; refused "$dir/code" "$first") ;;
            large) head -c "$second" /dev/zero >"$dir/large"; refused "$dir/large" "$first" ;;
            symlink) ln -s code "$dir/alias"; refused "$dir/alias" "$first" ;;
            *) echo "$name $first $second $rest" | sed -e 's/ *$//' ;;
        esac
    done <"$dir/wanted" >"$dir/checks"
    answer "$dir/checks" "$dir/code"
    ask_checker "$paths" check "$suite" "$dir/checks.json"
    echo
    finished=yes
    exit 0
fi

test -n "$image" && test -n "$kind" || usage
case $suite:$kind in
    *:chain|*:slices) ;;
    step:*) stop 'unknown vector driver' ;;
    *) stop 'unknown driver' ;;
esac
if test "$suite" = step; then
    invalid='invalid vector image'
    test -f "$header" && test ! -L "$header" && test "$(wc -c <"$header")" -le 65536 || stop 'invalid vector source'
    test "$(digest "$header")" = 4e714664b367140fc5dfa92df2ad18bfb73405fcb6c6ddda42a8c436dc8aefad || stop 'different vector source'
else
    invalid='grouped image'
fi
# One regular file of at most 1 MiB, read once.
test -f "$image" && test ! -L "$image" || stop "$invalid"
head -c 1048577 <"$image" >"$dir/image" || stop "$invalid"
test "$(wc -c <"$dir/image")" -le 1048576 || stop "$invalid"
images=${IMAGE_TOOL:-$(tool image)}
# The reader has one message for every function that it cannot select. Keep
# that message for an unsupported link and give the reason for any other.
only() {
    echo "[\"$1\"]" >"$dir/key"
    status=0
    ask_checker "$images" code "$dir/image" "$dir/key" >"$dir/only" 2>/dev/null || status=$?
    test "$status" != 0 || return 0
    ask_checker "$images" index "$dir/image" >"$dir/index" || exit 1
    test "$status" = 1 || stop 'the image reader failed'
    stop "$2"
}
name=_makoto_23niue_fee_reconciliation_14reconciliation_record_batch
# For the entry, no other symbol may end with the name of the batch.
if test "$suite" = entry; then only "*$name" "ambiguous or absent timing symbol $name"
else only "$name" "missing or ambiguous symbol $name"; fi
if test "$suite" = step; then echo "[\"$name\"]" >"$dir/names"
else
    if test "$suite" = commit; then only _mk_fn7 'missing or ambiguous symbol _mk_fn7'; fi
    echo "[\"$name\",\"_mk_fn7\"]" >"$dir/names"
fi
ask_checker "$images" code "$dir/image" "$dir/names" >"$dir/selected"
ask_checker "$proof" bodies "$suite" "$kind" "$dir/selected" >"$dir/bodies"
read -r base target <"$dir/bodies"
tail -c "+$(($(head -n 1 "$dir/bodies" | wc -c)+1))" "$dir/bodies" >"$dir/linked"
head -c 1688 "$dir/linked" >"$dir/batch"
tail -c +1689 "$dir/linked" >"$dir/scalar"
echo '[]' >"$dir/rejected"
if test "$suite" != step; then
    frames=${TIMED_CLOSURE:-$(tool timed_closure)}
    depth=$(ask_checker "$frames" grouped-frame "$dir/batch" "$dir/scalar" "$base" "$target")
    test "$depth" = 1088 || stop 'wrong grouped batch'
fi
if test "$suite" = entry; then
    fields=${IMAGE_FIELDS:-$(tool image_fields)}
    ask_checker "$images" index "$dir/image" >"$dir/index"
    size=$(ask_checker "$proof" text-size "$dir/index")
    ask_checker "$fields" grouped "$size" "$dir/image" >"$dir/layout"
fi
if test "$suite" = commit; then printf 'merge\nsuffix\nhead\n' >"$dir/checks"
else echo prove >"$dir/checks"; fi
answer "$dir/checks" "$dir/batch"
if test -n "$mutations"; then
    # The step edits name words of the pinned fragment.
    if test "$suite" = step; then tail -c +289 "$dir/batch" | head -c 832 >"$dir/code"
    else cp "$dir/batch" "$dir/code"; fi
    edits "$dir/code"
fi
version=$("$z3" --version | sed -e 's/^Z3 version //' -e 's/ .*//')
test -n "$version" || stop 'no version of Z3'
ask_checker "$proof" report "$suite" "$dir/image" "$kind" "$dir/bodies" "$dir/checks.json" "$dir/rejected" "$version"
finished=yes
