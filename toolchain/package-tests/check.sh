#!/bin/sh
# Check the package tool on whole packages, against recorded transcripts.
#   check.sh [COMPILER [PART ...]]    (default target/toolchain/makoto-seed)
#   check.sh --program FILE [PART ...]
#   check.sh --record FILE [PART ...]
# A part is a script beside this one. It writes packages, or copies them from
# fixtures/, and runs FILE, the makotoc beside it and programs that they
# built. Its transcript must equal the .txt file beside it. The form is that
# of toolchain/commands/check.sh, whose lib.sh and transcript.awk are used
# here. lib.sh in this directory has what only these parts need.
# Parts are independent. JOBS of them run side by side (default 4).
#
# A part that this host cannot run says `SKIPPED` and why. It does not count as
# passed: `check.sh` ends with status 3 when all others passed. No host runs
# all of them. review-windows-release needs Windows, service-seeds-linux needs
# Linux, and service-gate-reader needs a kamotsu of language 0.1.
#
# The original transcripts came from kamotsu at 48cecfbf. The archived S0
# build below supplied example-norito, gate-release, lean-state-{helpers,large,native,nested},
# proof-models, service-seeds, service-sorted, service-std-text, soundness-open and
# superoptimize-lean. It also reproduced service-sanitizers.
# Its build fingerprint is
# c3fd7ea60f02935df12115952193edc7fa47be0f4df50f890c3e128f4facc7f2.
#   check.sh --record KAMOTSU PART |
#       awk -f ../commands/tests/corrections.awk | awk -f corrections.awk > PART.txt
# The two files list the lines that differ from it on purpose, with the
# reason of each.
#
# The parts in `asserted` have no transcript, because the reference has never
# run them. Their scripts check every answer themselves, and check.sh says so.
# Any other part without a transcript fails.
#
# COMPILER, or MAKOTO_SEED with the other forms, also compiles the programs in
# Makoto that some parts compare with. All parts of a run share them. Set KEEP
# to a directory to keep them between runs.
# Set FAILED to a directory to keep the packages and logs of each part that
# fails.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../.." && pwd -P)
fail() { echo "check.sh: $*" >&2; exit 1; }
asserted="pasta-generator review-windows-release service-gate-reader"
absolute() { echo "$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")"; }

# The reference release used macOS arm64. Expand its expected component
# list and first-component digest for the host. Compare the actual list,
# order, diagnostic, and human and JSON status messages in full.
service_transcript() { # REFERENCE
    arm=865132a40eb280b7459c731e70fcd91f169d2a3803c757439e458451036c7a06
    case $(uname -s) in
        Linux)
            case $(uname -m) in
                aarch64|arm64) switch=$arm ;;
                x86_64) switch=2e42d6a03cf086385b89261f2db8e84ed36241ef3f4802f3123b8840c9b10372 ;;
                *) fail "unknown Linux switch for $(uname -m)" ;;
            esac
            sed -e "s/$arm/$switch/" \
                -e 's|host-runtime/2, scheduler/1|host-runtime/2, mimalloc/3.0.1, scheduler/1|' \
                -e 's|^  \.runtime\.components\[2\]\.id "scheduler/1"$|  .runtime.components[2].id "mimalloc/3.0.1"\
  .runtime.components[3].id "scheduler/1"|' \
                -e 's/^\$ --message-format json test --native --sanitize$/$ --message-format json test --native/' "$1" ;;
        MINGW*|MSYS*|CYGWIN*)
            windows=4f9bec940d0d22a6bc1ce244726e4bffe0df62c1b3b9619d1bc7b5d520f34508
            sed -e "s/$arm/$windows/" \
                -e 's|context-switch-HOST/1, host-runtime/2, scheduler/1|windows-host-runtime/1|' \
                -e 's|context-switch-HOST/1|windows-host-runtime/1|' \
                -e '/^  \.runtime\.components\[1\]\.id "host-runtime\/2"$/d' \
                -e '/^  \.runtime\.components\[2\]\.id "scheduler\/1"$/d' \
                -e 's/^\$ --message-format json test --native --sanitize$/$ --message-format json test --native/' "$1" ;;
        *) cat "$1" ;;
    esac
}

# The verifier must name both targets in the refusal. The foreign target
# in proof-gates-program.sh is Linux x86-64 unless that is the host.
target_transcript() { # REFERENCE
    case $(uname -s)-$(uname -m) in
        Darwin-arm64) native=arm64-apple-macos ;;
        Linux-aarch64|Linux-arm64) native=aarch64-unknown-linux-musl ;;
        Linux-x86_64) native=x86_64-unknown-linux-musl ;;
        MINGW*-aarch64|MSYS*-aarch64|CYGWIN*-aarch64|MINGW*-arm64|MSYS*-arm64|CYGWIN*-arm64) native=aarch64-pc-windows-msvc ;;
        MINGW*-x86_64|MSYS*-x86_64|CYGWIN*-x86_64) native=x86_64-pc-windows-msvc ;;
        *) fail "unknown target for $(uname -sm)" ;;
    esac
    foreign=x86_64-unknown-linux-musl
    [ "$native" != "$foreign" ] || foreign=aarch64-unknown-linux-musl
    sed -e "s/x86_64-unknown-linux-musl/$foreign/" -e "s/arm64-apple-macos/$native/" "$1"
}

# One part. The variables are for lib.sh. RESULTS gets a line per part that
# did not run.
part() { # MODE PROGRAM NAME
    [ -f "$here/$3.sh" ] || fail "no part $3"
    tmp=$(mktemp -d "${TMPDIR:-/tmp}/package-tests.XXXXXXXX")
    tmp=$(CDPATH='' cd "$tmp" && pwd -P)
    part_name=$3
    trap 'ended=$?
        chmod -R u+rwx "$tmp"
        [ "$ended" = 0 ] || [ -z "${FAILED:-}" ] || mv "$tmp" "$FAILED/$part_name-${tmp##*.}"
        rm -rf "$tmp"' EXIT
    trap 'exit 1' HUP INT TERM
    mkdir "$tmp/w" "$tmp/log" "$tmp/home" "$tmp/tmp"
    seed=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
    reader=${KAMOTSU_01:-}
    keep=${KEEP:-$tmp/keep}
    mkdir -p "$keep"
    for name in $(env | sed -n 's/^\(GIT_[A-Z_]*\)=.*/\1/p; s/^\(KAMOTSU_[A-Z_]*\)=.*/\1/p; s/^\(MAKOTO_[A-Z_]*\)=.*/\1/p'); do unset "$name"; done
    elan=${ELAN_HOME:-$HOME/.elan}
    # No program here may reach the witness store of the user.
    export XDG_CACHE_HOME="$tmp/home/cache"
    # Lean is hidden. A part that needs it sets ELAN_HOME to $elan.
    export ELAN_HOME="$tmp/home/no-elan"
    export HOME="$tmp/home" TMPDIR="$tmp/tmp" KAMOTSU_JOBS=2 KAMOTSU_EVIDENCE_CACHE=off LC_ALL=C TZ=UTC
    export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_TERMINAL_PROMPT=0
    umask 022
    status=0
    (cd "$tmp/w" && tool=$2 work=$tmp/w log=$tmp/log tests=$root/toolchain/commands/tests &&
        export root here seed reader elan keep tool work log tests && sh "$here/$3.sh") || status=$?
    if [ "$status" = 77 ]; then
        echo "package-tests $3: SKIPPED, $(cat "$tmp/log/skipped")" | tee -a "${RESULTS:-/dev/null}"
        return
    fi
    [ "$status" = 0 ] || fail "$3: a step of the script failed"
    build=$("$2" --version | sed -n 's/^.*, build \(sha256:[0-9a-f]*\))$/\1/p')
    [ "${#build}" -eq 71 ] || fail "$2 gives no build with --version"
    # The recipe of a program with the host runtime is a digest of the tools of
    # this host and of the runtime. Its compiler also decides where a changed
    # byte of a program is. Lean's time limit is a setting, see lib.sh.
    # The base of a native proof has the identity of the program in it. The
    # message is there only if the two differ.
    # Goals with the same text share a file of the witness store. It names the
    # goal whose worker was first, so the size of the store is not fixed.
    awk -v logs="$tmp/log/" -v work="$tmp/w" -v home="$tmp/home" -v build="$build" \
        -f "$root/toolchain/commands/tests/transcript.awk" "$tmp/log/index" |
        sed 's,context-switch-[a-z0-9_]*/,context-switch-HOST/,g
            s/ after [0-9]* s of host time/ after N s of host time/g
            /Ofuda field `base` differs from/{
                n
                s/sha256:[0-9a-f]\{64\}/sha256:BASE/g
            }
            s/"bytes_read":[1-9][0-9]*/"bytes_read":N/
            s/"bytes_written":[1-9][0-9]*/"bytes_written":N/
            s/\(first differing byte at offset \)[1-9][0-9]*/\1N/
            s,\(recipe cc-HOST/2 (sha256:\)[0-9a-f]*,\1RECIPE,g' > "$tmp/got"
    if [ -e "$tmp/log/grown" ]; then
        sed -E -f "$here/library.sed" "$tmp/got" > "$tmp/small"
        mv "$tmp/small" "$tmp/got"
    fi
    if [ "$1" = record ]; then cat "$tmp/got"; return; fi
    count=$(grep -c '^\$ ' "$tmp/got") || :
    case " $asserted " in *" $3 "*)
        [ ! -e "$here/$3.txt" ] || fail "$3 has a transcript, so take it off the list of parts without one"
        echo "package-tests $3: $count commands, assertions only, no transcript"
        return ;;
    esac
    # The musl scheduler must run exactly the cases of every other host.
    expected=$here/$3.txt
    if [ "$3" = service-seeds-linux ]; then expected=$here/service-seeds.txt; fi
    [ -f "$expected" ] || fail "$3 has no transcript"
    case $3 in
        big-release)
            # Linux runs both the interpreter and native case before the
            # static recipe refuses sanitizers. macOS runs both sanitizers.
            if [ "$(uname -s)" = Linux ]; then
                sed -e 's/^  test asan main::workers_agree_with_one_thread passed$/  error C0712: the static Linux recipe cannot run a sanitizer build or reuse a release runtime/' \
                    -e 's/^  test tsan main::workers_agree_with_one_thread passed$/[1]/' "$expected" > "$tmp/expected"
                expected=$tmp/expected
            fi ;;
        proof-gates-program)
            target_transcript "$expected" > "$tmp/expected"
            expected=$tmp/expected ;;
        service-gate|service-wording|service-env)
            service_transcript "$expected" > "$tmp/expected"
            expected=$tmp/expected ;;
    esac
    diff "$expected" "$tmp/got" >&2 || fail "$3 differs"
    echo "package-tests $3: $count commands"
}

case "${1:-}" in
    --part) shift; part "$@"; exit ;;
esac
made=$(mktemp -d "${TMPDIR:-/tmp}/package-tests-run.XXXXXXXX")
trap 'rm -rf "$made"' EXIT
trap 'exit 1' HUP INT TERM
KEEP=${KEEP:-$made/keep}
mkdir -p "$KEEP"
KEEP=$(absolute "$KEEP")
export KEEP
case "${1:-}" in
    --program|--record)
        [ "$#" -ge 2 ] || fail "$1 needs a program"
        mode=${1#--}
        program=$(absolute "$2")
        shift 2 ;;
    *)
        mode=check
        MAKOTO_SEED=$(absolute "${1:-$root/target/toolchain/makoto-seed}")
        export MAKOTO_SEED
        [ "$#" -eq 0 ] || shift
        sh "$root/toolchain/driver/build.sh" "$MAKOTO_SEED" "$made/tools"
        # The sources of the verifier of the Lean profile, which
        # toolchain/package.sh installs. Without them every such part fails.
        mkdir -p "$made/tools/share/makoto/formal/saniwa"
        (cd "$root/formal/saniwa" && find . -name .lake -prune -o -type f ! -name ScreenTest.lean -print |
            cpio -pdm --quiet "$made/tools/share/makoto/formal/saniwa")
        program=$made/tools/bin/kamotsu ;;
esac
if [ "$#" -eq 0 ]; then
    for path in "$here"/*.sh; do
        name=$(basename "$path" .sh)
        case "$name" in check|lib|lib-*) ;; *) set -- "$@" "$name" ;; esac
    done
fi
if [ "$#" -eq 1 ]; then RESULTS=$made/skipped sh "$here/check.sh" --part "$mode" "$program" "$1"
else printf '%s\n' "$@" | RESULTS=$made/skipped xargs -n 1 -P "${JOBS:-4}" sh "$here/check.sh" --part "$mode" "$program"; fi
[ ! -s "$made/skipped" ] || { [ "$mode" = record ] || exit 3; }
