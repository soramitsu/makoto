#!/bin/sh
# Check reviews, certificate assembly, publication and verification.
# usage: check.sh [COMPILER [PART ...]]   (default target/toolchain/makoto-seed)
# Each part builds and runs one program, so parts can run side by side. A call
# without PART runs all of them, JOBS at a time (default 2).
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
compiler=${1:-target/toolchain/makoto-seed}
[ "$#" -eq 0 ] || shift
here=toolchain/release
parts="review core release publish windows pointer history sidecar replay driver"
windows=
case $(uname -s) in MINGW*|MSYS*|CYGWIN*) windows=1 ;; esac
if [ "$#" -eq 0 ]; then
    if [ -n "$windows" ]; then
        echo "release publish: NOT RUN on Windows, because its tests make links and change modes. pointer has few of its cases"
        parts=$(echo "$parts" | sed 's/ publish / /')
    fi
    # shellcheck disable=SC2086
    printf '%s\n' $parts | xargs -n 1 -P "${JOBS:-2}" sh "$here/check.sh" "$compiler"
    exit
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/release-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
finish() {
    if [ -z "$windows" ]; then chmod -R u+rwx "$tmp"; fi
    rm -rf "$tmp" || { echo "release: cannot remove $tmp" >&2; exit 1; }
}
trap finish EXIT
trap 'exit 1' HUP INT TERM
std="bytes byte_index decimal hex unicode json json_string utf8 fs path directory file_buffer little_endian byte_writer
    float_shortest binary64 sha256 file_snapshot file_args"
modules="toolchain/base/diag toolchain/source-pinned/ed25519_dalek/src/ed25519_dalek toolchain/source-pinned/curve25519_dalek/src/edwards
    toolchain/source-pinned/ed25519/src/ed25519 toolchain/norito-pinned/sha2/src/sha512"
for m in toolchain/certify/cert_*.mkt "$here"/rel_*.mkt; do
    [ "$m" = "$here/rel_replay.mkt" ] || modules="$modules ${m%.mkt}"
done
fail() { echo "check.sh: $*" >&2; exit 1; }

tests() {
    # shellcheck disable=SC2086
    sh toolchain/build-tool.sh "$compiler" "$here/tests/$1.mkt" "$tmp/$1" --tests "$tmp/$1.tests" --std "$std" --host \
        -- $modules toolchain/certify/tests/cert_expect toolchain/certify/tests/cert_sample
    mkdir -p "$tmp/$1.work"
    cp "$here"/tests/core/*.json "$tmp/$1.work"
    # The Windows host cannot create links. Supply the same fixture as review.sh.
    if [ "$1" = release ]; then (cd "$tmp/$1.work" && : > built && ln -s built link); fi
    (cd "$tmp/$1.work" && "$tmp/$1.tests") > "$tmp/$1.out" 2>&1 || { cat "$tmp/$1.out" >&2; fail "$1"; }
    [ ! -s "$tmp/$1.out" ] || { cat "$tmp/$1.out" >&2; fail "$1 is not silent"; }
    echo "release $1: $(grep -c '^#\[test\]' "$here/tests/$1.mkt") tests"
}

# The rest belongs to toolchain/commands and toolchain/sources. Their module
# paths have no spaces.
add() { # DIRECTORY PREFIX NAME ...
    prefix=toolchain/$1/$2
    shift 2
    for name do modules="$modules $prefix$name"; done
}
history() {
    modules=toolchain/base/diag
    add core '' wire declarations execution specs
    add image '' image core_ids core_types
    add syntax syn_ unicode codes ast lex
    add certify cert_ text names value toml digest semver codes schema report manifest files sources policy lock number json
    add sources src_ toml object git strict lock graph control
    add cgen cg_ text files
    add recipe rc_ target archive base screen units host provider macos elf linux pe win_services win_provider win_tools windows native kept
    add lean ln_ process measure toolchain
    add commands cmd_ lessons report record replace graph needs inputs history tools
    std="$std git_tree"
    mkdir "$tmp/history.work"
    if [ -n "$windows" ]; then
        echo "release history: the tests were NOT RUN on Windows, because they make links and a pipe. The races follow"
        # shellcheck disable=SC2086
        sh toolchain/build-tool.sh "$compiler" "$here/tests/history.mkt" "$tmp/history" --std "$std" --host \
            -- $modules toolchain/certify/tests/cert_expect toolchain/certify/tests/cert_sample
    else
        mkfifo "$tmp/history.work/pipe"
        tests history
    fi
    # Two builds of one root that finish together lose neither baseline.
    for round in 1 2 3 4 5 6 7 8 9 10 11 12; do
        project=$tmp/history.work/race$round
        mkdir "$project"
        "$tmp/history" "$project" build &
        "$tmp/history" "$project" release || fail "history: a release of round $round"
        wait "$!" || fail "history: a build of round $round"
        kept=$project/target/kamotsu/build-history-v1.json
        grep -q '"baselines":{"build":{.*},"release":{.*}},"latest":' "$kept" || { cat "$kept" >&2; fail "history: round $round"; }
    done
    echo "release history: 12 races"
}
sidecar() {
    add sources src_ toml object git strict lock index catalog graph solve fetch control
    add commands cmd_ lessons report bundle
    std="$std git_tree"
    tests sidecar
}

# The file that Windows has in place of the public link. Elsewhere the tests
# run against a stand-in for the Windows calls, which exists for macOS.
pointer() {
    case $(uname -s) in
        MINGW*|MSYS*|CYGWIN*) tests pointer ;;
        Darwin) (CC=$root/toolchain/host/windows/stand_in/cc; export CC; tests pointer) ;;
        *) echo "release pointer: not run, because the stand-in for Windows needs macOS" ;;
    esac
}

# The program itself has no proof checker yet and accepts nothing. The test
# program reads what the checker of the reference answered instead, to compare
# all that follows the replay.
program() {
    # shellcheck disable=SC2086
    sh toolchain/build-tool.sh "$compiler" "$here/main.mkt" "$1" --std "$std" --host -- $modules "$2/rel_replay"
}
replay() {
    program "$tmp/release" "$here"
    sh "$here/tests/replay.sh" "$tmp/release" "$tmp/unproved"
}
driver() {
    program "$tmp/recorded" "$here/tests/recorded"
    sh "$here/tests/review.sh" "$tmp/recorded" "$tmp/reviews"
    sh "$here/tests/assemble.sh" "$tmp/recorded" "$tmp/assembled"
    sh "$here/tests/release.sh" "$tmp/recorded" "$tmp/released"
    # Check that the verifier receives the complete path to the rebuilt program.
    sh "$here/tests/verify.sh" "$tmp/recorded" "$tmp/verified cases"
}

for part do
    case " $parts " in *" $part "*) ;; *) fail "no part $part" ;; esac
    case $part in
        history) history ;;
        sidecar) sidecar ;;
        pointer) pointer ;;
        replay) replay ;;
        driver) driver ;;
        *) tests "$part" ;;
    esac
done
