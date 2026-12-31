#!/bin/sh
# A wrong listing counts as refused only if the reader refused it. A missing
# reader, a crash, a failed copy and a file that cannot be written have to
# stop the run. Small scripts take the place of the readers.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM

mkdir "$tmp/bin" "$tmp/small"
for name in armv9 sail.c sail_failure.c; do echo "$name" >"$tmp/small/$name.ll"; done
echo '{"bodies": {"malformed": [["first", "a", "b"], ["second", "a", "b"]]}}' >"$tmp/plan.json"
stub() { { echo '#!/bin/sh'; cat; } >"$tmp/bin/$1"; chmod 755 "$tmp/bin/$1"; }

# The loop over the malformed listings of the drivers.
cat >"$tmp/run" <<'EOF2'
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$1 tmp=$2
. "$here/proof_host.sh"
. "$here/semantics_host.sh"
[ -d "${work:-}" ] || proof_start
guard
plan=$tmp/plan.json
semantics_listing=$tmp/bin/change
semantics_images=$tmp/bin/lower
[ -z "$3" ] || eval "$3"
malformed bodies "$tmp/small"
finished=yes
EOF2
# A changed proof. The reader of the transcript accepts every one here.
sed '/^malformed/,$d' "$tmp/run" >"$tmp/prove"
cat >>"$tmp/prove" <<'EOF2'
lean=$tmp/bin
proof=$work/proof
mkdir "$proof"
semantics_controls=$tmp/bin/controls
lean_build Changed "$tmp/small/armv9.ll"
refused bodies Changed goal "$proof/Changed.lean"
echo 'Reader rejected the proof'
finished=yes
EOF2
# run SETUP [SCRIPT]
run() {
    code=0
    "$shell" "$tmp/${2:-run}" "$here" "$tmp" "$1" >"$tmp/out" 2>"$tmp/err" || code=$?
}
# stops LABEL COUNT: the run stops after COUNT refusals.
stops() {
    if [ "$code" = 0 ] || [ "$(grep -c '^Reader rejected' "$tmp/out")" != "$2" ]; then
        echo "$shell: $1 counted as a refusal" >&2
        exit 1
    fi
}
change='for last; do :; done
echo changed >"$last"
echo sail.c'

for shell in sh bash; do
    echo "$change" | stub change
    printf 'echo "unknown line" >&2\nexit 1\n' | stub lower
    run ''
    test "$code" = 0
    printf 'Reader rejected %s - unknown line\n' first second | cmp - "$tmp/out"

    printf 'echo table\n' | stub lower
    run ''
    stops 'an accepted listing' 0
    grep -Fxq 'reader accepted b' "$tmp/err"

    printf 'exit 1\n' | stub lower
    run ''
    stops 'silence' 0
    printf 'exit 0\n' | stub lower
    run ''
    stops 'missing output' 0
    printf 'echo "out of memory" >&2\nexit 101\n' | stub lower
    run ''
    stops 'a crash' 0
    printf 'echo "out of time" >&2\nkill -9 $$\n' | stub lower
    run ''
    stops 'a signal' 0
    rm "$tmp/bin/lower"
    run ''
    stops 'a missing reader' 0

    # The reason of the first refusal must not stand for the second one.
    printf 'echo "unknown line" >&2\nrm "$0"\nexit 1\n' | stub lower
    run ''
    stops 'a reader that disappeared' 1
    printf 'echo "unknown line" >&2\nrm -f "%s/link"\nexit 1\n' "$tmp" | stub lower
    mkdir "$tmp/folder"
    ln -s "$tmp/folder" "$tmp/link"
    run 'ln -s "$tmp/link/packet" "$work/packet"'
    stops 'an unwritable packet' 1
    rm -rf "$tmp/folder" "$tmp/link"

    printf 'echo "unknown line" >&2\nexit 1\n' | stub lower
    printf 'echo "missing control" >&2\nexit 1\n' | stub change
    run ''
    stops 'a failed change' 0
    # The changed file is not there to be moved.
    echo 'echo sail.c' | stub change
    run ''
    stops 'a failed move' 0
    echo "$change" | stub change
    mv "$tmp/small/armv9.ll" "$tmp/kept"
    run ''
    stops 'a failed copy' 0
    mv "$tmp/kept" "$tmp/small/armv9.ll"

    printf 'test "$5" = 1 && grep -q ": error" "$7"\n' | stub controls
    printf 'echo "Changed.lean:1:0: error: no"\nexit 1\n' | stub lean
    run '' prove
    test "$code" = 0
    printf 'echo "Changed.lean:1:0: error: no"\nkill -9 $$\n' | stub lean
    run '' prove
    stops 'a compiler that a signal ended' 0
    grep -Fxq 'unexpected Lean exit -9 for goal' "$tmp/err"
    # An endless compiler under a limit of one second.
    printf 'echo "Changed.lean:1:0: error: no"\nwhile :; do :; done\n' | stub lean
    run 'ulimit -t 1' prove
    stops 'a compiler that ran out of time' 0
    rm "$tmp/bin/lean"
    run '' prove
    stops 'a missing compiler' 0
done
echo 'Told refused listings from failed runs.'
finished=yes
