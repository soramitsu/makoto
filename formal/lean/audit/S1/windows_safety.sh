#!/bin/sh
# Rebuild the common Lean closure, then bind all ten stages to one release set.
set -eu
set -f
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
package=$here/../../../native/s1_package
usage() {
    echo "Usage: sh windows_safety.sh --work NEW --compiler MAKOTOC --reviewed DIR --provider DIR [--jobs N]"
}
fail() { echo "$*" >&2; exit 2; }
work='' compiler='' reviewed='' provider='' jobs=2
while [ "$#" -gt 0 ]; do
    case "$1" in -h|--help) usage; exit 0;; esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || fail "missing value for $1"
    case "$1" in
        --work) work=$2;;
        --compiler) compiler=$2;;
        --reviewed) reviewed=$2;;
        --provider) provider=$2;;
        --jobs) jobs=$2;;
        *) fail "unknown argument $1";;
    esac
    shift 2
done
case "$jobs" in ''|*[!0-9]*) fail '--jobs must be positive';; esac
[ "$jobs" -gt 0 ] || fail '--jobs must be positive'
[ -n "$work" ] && [ -x "$compiler" ] && [ -f "$compiler" ] &&
    [ -d "$reviewed" ] && [ -d "$provider" ] || { usage >&2; exit 2; }
for tool in lean leanchecker; do
    command -v "$tool" >/dev/null || fail "missing from PATH: $tool"
done
version=$(sed 's/^leanprover\/lean4:v//' "$here/../../lean-toolchain")
case "$(lean --version)" in
    "Lean (version $version,"*) ;;
    *) fail "expected Lean $version";;
esac
absolute() { (CDPATH='' cd -- "$1" && pwd -P); }
compiler=$(absolute "$(dirname "$compiler")")/$(basename "$compiler")
reviewed=$(absolute "$reviewed")
provider=$(absolute "$provider")
mkdir "$work"
work=$(absolute "$work")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(absolute "$tmp")
build() { sh "$here/service_build.sh" "$1" "$tmp"; }
if [ -z "${S1_CALLS:-}" ]; then S1_CALLS=$(build s1_calls); fi
if [ -z "${S1_PACKAGE:-}" ]; then S1_PACKAGE=$(build s1_package); fi
if [ -z "${S1_HOST:-}" ]; then S1_HOST=$(build s1_host); fi
if [ -z "${S1_COMPARISON:-}" ]; then S1_COMPARISON=$(build s1_comparison); fi
if [ -z "${S1_CONTRACTS:-}" ]; then S1_CONTRACTS=$(build s1_contracts); fi
if [ -z "${S1_GOALS:-}" ]; then S1_GOALS=$(build s1_goals); fi
export S1_CALLS S1_PACKAGE S1_HOST S1_COMPARISON S1_CONTRACTS S1_GOALS
names=$("$S1_COMPARISON" packages windows-release)
snapshot() {
    mkdir "$1"
    cp "$compiler" "$1/makotoc"
    # The self-hosted compiler also runs the programs in libexec/makoto.
    stages=$(dirname -- "$compiler")/../libexec/makoto
    if [ -d "$stages" ]; then cp -R "$stages" "$1/stages"; fi
    for name in $names; do
        case "$name" in crypto|tls) dir=$provider;; *) dir=$reviewed;; esac
        "$S1_CONTRACTS" member "$dir/$name.zip" "$name.ofuda" >"$1/$name.ofuda"
    done
    sh "$package/sources.sh" --roots DataExampleTranscript DataLemmaQuestions DataSpecQuestions \
        HostFlowAssign HostFlowBranch HostFlowDrive HostFlowSelection HostHeapContracts \
        HostStackConsole HostStackFixed HostStackReturn >"$1/sources"
}
snapshot "$tmp/before"
mkdir "$work/cache"
"$S1_PACKAGE" stage "$tmp/before/sources" "$work/cache" >"$tmp/layers"
sh "$package/replay.sh" "$work/cache" "$tmp" "$jobs" --modules-only
sh "$here/real_goals.sh" --suite windows-release --work "$work/questions" --makotoc "$compiler" \
    --lean-cache "$work/cache" --host-questions --declarations --print-controls --require-all \
    --reviewed "$reviewed" --provider "$provider" --jobs "$jobs"
check_entries() {
    task=$1 destination=$2
    shift 2
    sh "$here/host_call_audit.sh" "$task" --work "$work/$destination" --jobs "$jobs" \
        --inputs "$work/questions/inputs" --reviewed "$reviewed" --provider "$provider" "$@"
}
check_entries subset subset --checked "$work/cache"
check_entries call-obligations calls --checked "$work/subset"
previous=cache
for stage in stack bounds shared alias handoff delegated; do
    sh "$here/host_call_audit.sh" "heap-$stage" --work "$work/$stage" --jobs "$jobs" \
        --compiler "$compiler" --proof "$work/$previous"
    previous=$stage
done
check_entries entry-safety entries --calls "$work/calls" --stack "$work/stack"
snapshot "$tmp/after"
diff -qr "$tmp/before" "$tmp/after" || fail 'compiler, release inputs or prerequisite sources changed during replay'
