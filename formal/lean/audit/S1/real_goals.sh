#!/bin/sh
# Run both independent observers, then ask the Makoto checkers to bind
# their transcripts and produce the differential report.
set -eu
set -f
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd)
pkg=$root/formal/native/s1_comparison
usage() {
    cat <<'USAGE'
Usage: sh real_goals.sh --work NEW (--cores DIR | --makotoc FILE)
       [--suite acceptance|windows|windows-reader|windows-services|windows-release|libraries|archive]
       [--libraries DIR] [--windows-inputs DIR [--reader-inputs DIR]]
       [--reviewed DIR --provider DIR] [--lean-cache DIR]... [--jobs N]
       [--host-questions] [--declarations] [--print-controls] [--require-all]
USAGE
}
fail() { echo "$*" >&2; exit 2; }
absolute() { (CDPATH='' cd -- "$1" && pwd -P); }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(absolute "$tmp")
: >"$tmp/cache"
work='' suite=windows cores='' compiler='' libraries='' jobs=2
windows='' reader='' reviewed='' provider='' controls='' profile=base
compare=--compare summary=summary
while [ "$#" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0;;
        --declarations) compare=--declarations; shift; continue;;
        --host-questions) profile=host; shift; continue;;
        --print-controls) controls='no-io not-literal wrong-slot'; shift; continue;;
        --require-all) summary=complete; shift; continue;;
    esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || fail "Missing value for $1"
    case "$1" in
        --work) work=$2;;
        --suite) suite=$2;;
        --cores) cores=$2;;
        --makotoc) compiler=$2;;
        --libraries) libraries=$2;;
        --windows-inputs) windows=$2;;
        --reader-inputs) reader=$2;;
        --reviewed) reviewed=$2;;
        --provider) provider=$2;;
        --jobs) jobs=$2;;
        --lean-cache) absolute "$2" >>"$tmp/cache";;
        *) fail "Unknown option $1";;
    esac
    shift 2
done
[ -n "$work" ] || fail '--work is required'
[ ! -e "$work" ] || fail 'Expected a new work directory'
if [ -z "$cores" ] && [ -z "$compiler" ]; then fail 'Supply --cores or --makotoc'; fi
if [ -n "$cores" ] && [ -n "$compiler" ]; then fail 'Supply only one of --cores and --makotoc'; fi
case "$jobs" in ''|*[!0-9]*) fail '--jobs must be positive';; esac
[ "$jobs" -gt 0 ] || fail '--jobs must be positive'
case "$suite" in
    acceptance|windows|windows-reader) ;;
    windows-release|windows-services|libraries|archive)
        [ -z "$windows" ] || fail '--windows-inputs requires a console suite';;
    *) fail "Unknown suite $suite";;
esac
if [ -n "$windows" ] && [ "$suite" = windows-reader ]; then
    [ -n "$reader" ] || fail 'Missing --reader-inputs for windows-reader'
elif [ -n "$reader" ]; then fail 'Unexpected --reader-inputs'; fi
if [ -n "$compiler" ] && { [ "$suite" = libraries ] || [ "$suite" = archive ]; }; then
    [ -n "$libraries" ] || fail 'Missing --libraries for fresh library emission'
    libraries=$(absolute "$libraries")
elif [ -n "$libraries" ]; then fail 'Unexpected --libraries'; fi
if [ -n "$provider" ] || [ -n "$reviewed" ]; then
    [ -n "$provider" ] && [ -n "$reviewed" ] || fail 'Supply both --reviewed and --provider'
    case "$suite" in windows-services|windows-release) ;; *) fail 'Expected a service suite';; esac
fi
if [ -n "$controls" ]; then
    case "$suite" in windows-services|libraries) fail '--print-controls requires transfer';; esac
fi
if [ -n "$compiler" ]; then
    [ -x "$compiler" ] || fail 'Missing executable --makotoc'
    dir=$(absolute "$(dirname "$compiler")")
    compiler=$dir/$(basename "$compiler")
fi

build() { sh "$here/service_build.sh" "$1" "$tmp"; }
if [ -z "${S1_COMPARISON:-}" ]; then S1_COMPARISON=$(build s1_comparison); fi
if [ -z "${S1_PACKAGE:-}" ]; then S1_PACKAGE=$(build s1_package); fi
if [ -z "${S1_GOALS:-}" ]; then S1_GOALS=$(build s1_goals); fi
if [ -z "${S1_CALLS:-}" ]; then S1_CALLS=$(build s1_calls); fi
if [ -n "$reviewed" ] && [ -z "${S1_CONTRACTS:-}" ]; then S1_CONTRACTS=$(build s1_contracts); fi
export S1_COMPARISON S1_PACKAGE S1_GOALS S1_CALLS
driver=$S1_COMPARISON
names=$("$driver" packages "$suite")
if [ -n "$libraries" ]; then
    "$driver" libraries "$root/libraries" "$libraries" >"$tmp/libraries"
else printf null >"$tmp/libraries"; fi
mkdir "$work"
work=$(absolute "$work")
files=$work/inputs
mkdir "$files"
if [ -n "$compiler" ]; then
    case "$suite" in windows-services|windows-release) sh "$pkg/services.sh" "$work/services";; esac
fi
tree=$work/source
sh "$root/formal/native/raw_runs/prepare_goal.sh" "$root" "$tree"
examples=$tree/crates/ukehi/examples
cp "$here/real_goals.rs" "$examples/"
"$driver" rust-printer "$examples/data_goal.rs" >"$examples/real_goals_printer.inc"
set --
options=$profile
if [ "$compare" = --declarations ]; then set -- --declarations; options="$options declarations"; fi
if [ -s "$tmp/cache" ]; then options="$options cache"; fi
for name in $names; do
    case "$name" in
        mask|divrem|search|transfer|codec|fill|ledger) base=$root/examples;;
        sha2|norito) base=$libraries;;
        gate|files|echo|crypto|tls) base=$work/services;;
        *) base=$root/formal/native/windows/fixtures;;
    esac
    if [ -n "$cores" ]; then
        cp "$cores/$name.json" "$files/$name.json"
    else
        (cd "$base/$name" && KAMOTSU_EVIDENCE_CACHE=off PATH='' "$compiler" emit-core "$PWD" </dev/null) >"$tmp/core"
        "$driver" core "$tmp/core" >"$files/$name.json"
    fi
    if [ "$name" = gate ]; then set -- "$@" --rules-2; fi
    set -- "$@" "$files/$name.json"
done
if [ -n "$libraries" ]; then
    "$driver" libraries "$root/libraries" "$libraries" >"$tmp/after-pins"
    cmp "$tmp/libraries" "$tmp/after-pins"
fi
(
    cd "$tree"
    CARGO_TARGET_DIR=$tree/target cargo run -q --locked --offline -j "$jobs" -p ukehi --example real_goals -- "$@"
)
"$driver" rust "$tree" >"$tmp/rust"
set --
if [ "$compare" = --declarations ]; then set -- --declarations; fi
for name in $names; do set -- "$@" "$files/$name.json"; done
if [ -n "$controls" ]; then
    options="$options controls"
    "$driver" transfer "$files/transfer.json" >"$tmp/transfer"
    for edit in $controls; do
        "$S1_GOALS" --print-control "$edit" "$tmp/transfer" >"$work/$edit.json"
        set -- "$@" "$work/$edit.json"
    done
fi
sh "$pkg/replay.sh" "$work" "$tmp" "$profile" "$jobs" "$@"
if [ -n "$reviewed" ] || [ -n "$windows" ]; then options="$options release"; fi
for name in $names; do
    "$S1_GOALS" "$compare" "$name" "$files/$name.json" "$files/$name.ukehi" \
        "$files/$name.json.lean-observation" >"$tmp/$name.row"
    if [ -n "$reviewed" ] || [ -n "$windows" ]; then
        packet=$tmp/$name.ofuda
        if [ -n "$reviewed" ]; then
            case "$name" in crypto|tls) dir=$provider;; *) dir=$reviewed;; esac
            "$S1_CONTRACTS" member "$dir/$name.zip" "$name.ofuda" >"$packet"
        else
            dir=$windows
            if [ "$name" = escape ]; then dir=$reader; fi
            cp "$dir/$name.ofuda" "$packet"
        fi
        "$S1_GOALS" --release "$name" "$files/$name.ukehi" "$packet" >"$tmp/release"
        [ "$(cat "$tmp/release")" = ok ]
    fi
    "$driver" status "$name" "$tmp/$name.row"
done
for edit in $controls; do
    "$S1_GOALS" --check-control "$tmp/transfer.row" "$work/$edit.json.lean-observation" >"$tmp/control"
    [ "$(cat "$tmp/control")" = ok ]
done
"$driver" report "$tmp" "$suite" "$options" >"$tmp/report"
cp "$tmp/report" "$work/report.json"
"$driver" summary "$tmp/report"
if [ "$summary" = complete ]; then
    "$driver" complete "$tmp/report" >/dev/null || fail 'At least one function was refused'
fi
