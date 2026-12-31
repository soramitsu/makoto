#!/bin/sh
# usage: inputs.sh SIGNED_INPUTS, the folder that utf8_result.sh reads
#
# The public proof keeps a copy of its inputs. Neither the given files nor
# this copy may change while Lean runs, and a change of both counts too.
# Lean and leanchecker are replaced by recorders, because only the driver
# is under test. The pinned Lean still has to be on the path. It names the
# dependencies of each object, and its libraries have to be built.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
[ "$#" = 1 ] && [ -d "$1" ] || { echo 'usage: inputs.sh SIGNED_INPUTS' >&2; exit 2; }
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
LEAN=$(command -v lean)
export LEAN
work=$(mktemp -d "${TMPDIR:-/tmp}/utf8-inputs.XXXXXXXX")
finished=
trap 'rm -rf "$work"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd -P)
native=$(CDPATH='' cd -- "$here/../.." && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
READER=${MAKOTO_MODULE_IDENTITY:-$(literal_build release/module_identity)}
export READER
mkdir "$work/bin" "$work/given"
for name in core artifact ofuda definitions image source-replay.jsonl; do cp "$1/$name" "$work/given/"; done
cat >"$work/bin/lean" <<'TOOL'
#!/bin/sh
case " $* " in *' --deps '*|*' --print-prefix '*) exec "$LEAN" "$@" ;; esac
out='' source='' solver=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        -o) out=$2; shift ;;
        -R) shift ;;
        -Dsat.solver=*) solver=yes ;;
        -*) ;;
        *) source=$1 ;;
    esac
    shift
done
echo "$source depends on axioms: [propext]"
if [ -n "$solver" ]; then
    printf 'p cnf 1 2\n1 0\n-1 0\n' >"$MAKOTO_CORE_LRAT_DIR/problem.cnf"
    printf '3 0 1 2 0\n' >"$MAKOTO_CORE_LRAT_DIR/refutation.lrat"
fi
[ -n "$out" ] || exit 0
mkdir -p "$(dirname "$out")"
# The library's own objects stay those that were built.
built=$PWD/.lake/build/lib/lean/${source#"$PWD"/}
if [ -f "${built%.lean}.olean" ]; then cp "${built%.lean}.olean" "$out"; else cp "$source" "$out"; fi
TOOL
# The last module of the public proof is Utf8Complete.
cat >"$work/bin/leanchecker" <<'TOOL'
#!/bin/sh
[ "$1" = Utf8Complete ] || exit 0
for file in $FIXTURE_CHANGE; do printf '\n' >>"$file"; echo "$file" >>"$FIXTURE_LOG"; done
TOOL
cat >"$work/bin/lake" <<'TOOL'
#!/bin/sh
if [ "$1" = env ]; then shift; exec "$@"; fi
TOOL
chmod +x "$work"/bin/*
PATH=$work/bin:$PATH
FIXTURE_LOG=$work/log
export PATH FIXTURE_LOG

# run CHANGED COUNT: the status of the public proof, while this pattern of
# files changes at the end
run() {
    status=0
    rm -rf "$work/out"
    : >"$work/log"
    FIXTURE_CHANGE=$1 sh "$here/../utf8_result.sh" "$work/given" "$work/out" >"$work/stdout" 2>"$work/stderr" || status=$?
    [ "$(wc -l <"$work/log" | tr -d ' ')" = "$2" ] || { cat "$work/stderr" >&2; echo "the fixture did not change $1" >&2; exit 1; }
}
# A program that prints nothing has failed, although its status is 0.
printf '#!/bin/sh\n' >"$work/bin/silent"
cat >"$work/bin/unanswered" <<'TOOL'
#!/bin/sh
case $1 in stale) exit 0 ;; esac
exec "$READER" "$@"
TOOL
chmod +x "$work/bin/silent" "$work/bin/unanswered"
status=0
MAKOTO_CHECKED_REPLAY=$work/bin/silent sh "$here/../utf8_result.sh" --block "$work/given" "$work/block" \
    >"$work/stdout" 2>"$work/stderr" || status=$?
[ "$status" = 1 ] && [ "$(tail -n 1 "$work/stderr")" = 'empty checker result' ] &&
    [ ! -e "$work/block/utf8-block-source.json" ] ||
    { cat "$work/stderr" >&2; echo 'published an empty report' >&2; exit 1; }
(
    export MAKOTO_MODULE_IDENTITY="$work/bin/unanswered"
    run '' 0
    [ "$status" = 1 ] && [ "$(tail -n 1 "$work/stderr")" = 'empty checker result' ] &&
        [ -z "$(find "$work/out" -name utf8-result.json)" ] ||
        { cat "$work/stderr" >&2; echo 'accepted an unanswered module control' >&2; exit 1; }
)
run '' 0
[ "$status" = 0 ] && [ -s "$work/out/utf8-result.json" ] ||
    { cat "$work/stderr" >&2; echo 'refused unchanged inputs' >&2; exit 1; }
run "$work/given/source-replay.jsonl $work/out/proofs-*/inputs/source-replay.jsonl" 2
[ "$status" = 1 ] && [ "$(tail -n 1 "$work/stderr")" = 'proof inputs changed' ] &&
    [ -z "$(find "$work/out" -name utf8-result.json)" ] ||
    { cat "$work/stderr" >&2; echo 'accepted inputs that changed during the proof' >&2; exit 1; }

echo 'Matched one public proof. Refused inputs that changed during it.'
finished=yes
