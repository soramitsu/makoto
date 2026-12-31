#!/bin/sh
# Give the shell driver replies that a reader must never send: too few or
# too many rows, or a unit entry that only starts correctly. The original
# driver refused each one. Usage: PROOF_READERS=DIR sh replies.sh
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
finished=
here=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
readers=$(CDPATH='' cd -- "${PROOF_READERS:?name the directory of the built readers}" && pwd -P)
# shellcheck source=../proof_host.sh
. "$here/proof_host.sh"
proof_start
tmp=$work/tmp
data=$work/data
stages=$here/operand_audit/stages.json
mkdir "$work/stubs"
for name in json_rows proof_archive; do ln -s "$readers/$name" "$work/stubs/$name"; done
PROOF_READERS=$work/stubs
for name in tables decoders calls; do
    # shellcheck source=/dev/null
    . "$here/operand_$name.sh"
done
# operand_proofs.sh runs when it is sourced, so take two functions out of it.
sed -n '/^combine() {$/,/^}$/p;/^table() {$/,/^}$/p' "$here/operand_proofs.sh" >"$tmp/functions"
# shellcheck source=/dev/null
. "$tmp/functions"

# answer READER TEXT replaces a reader by one that always sends TEXT.
answer() {
    printf '%s\n' "$2" >"$work/stubs/$1.reply"
    printf '#!/bin/sh\ncat "$0.reply"\n' >"$work/stubs/$1"
    chmod +x "$work/stubs/$1"
}
cases=0
accept() { ("$@") || proof_die "refused: $*"; cases=$((cases + 1)); }
refuse() {
    wanted=$1
    shift
    status=0
    # The subshell must not be the condition of an if: that would clear -e.
    set +e
    (set -e; "$@") >"$tmp/output" 2>"$tmp/error"
    status=$?
    set -e
    [ "$status" = 1 ] || proof_die "status $status: $*"
    printf '%s\n' "$wanted" | cmp -s - "$tmp/error" || proof_die "wrong reason: $(cat "$tmp/error")"
    cases=$((cases + 1))
}

answer operand_sources '[[1]]'
accept traced '["one"]'
for reply in '[]' '[[1],[2]]'; do
    answer operand_sources "$reply"
    refuse 'missing operand observations' traced '["one"]'
done

echo '[["a"],["b"]]' >"$tmp/request.json"
answer inner_events '[[1],[2]]'
accept events source "$tmp/request.json" "$tmp/gathered"
for reply in '[[1]]' '[[1],[2],[3]]'; do
    answer inner_events "$reply"
    refuse 'missing decoder events' events source "$tmp/request.json" "$tmp/gathered"
done

for units in '[]' '["unit zgsz31","unit zgsz3204"]'; do
    echo "$units" >"$tmp/units.json"
    accept unit_entries "$tmp/units.json"
done
for unit in 'unit zgsz3' 'unit zgsz31x' 'unit zgsz31, uint64_t zx' 'uint64_t zgsz31' ''; do
    printf '["unit zgsz31","%s"]\n' "$unit" >"$tmp/units.json"
    refuse 'unit entry' unit_entries "$tmp/units.json"
done

# Two decoders with two and one arms. The comparison pairs them by position.
mkdir "$tmp/arms"
echo '["a","b"]' >"$tmp/arms/keys"
echo '[[["x",[],"1"],["y",[],"2"]],[["z",[],"3"]]]' >"$tmp/arms/observed"
echo '[[[0,"p","q"],[1,"p","q"]],[[0,"p","q"]]]' >"$tmp/arms/generated"
echo '[["",["s","t"]],["",["u"]]]' >"$tmp/arms/scans"
echo '[[false,false],[false]]' >"$tmp/arms/erased"
accept aligned_events "$tmp/arms"
for erased in '[[false],[false]]' '[[false,false],[]]' '[[false,false],[false,false]]'; do
    echo "$erased" >"$tmp/arms/erased"
    refuse 'missing erased arms' aligned_events "$tmp/arms"
done

echo '[1]' >"$tmp/value.json"
accept table rows "$tmp/value.json"
refuse 'duplicate filename' table rows "$tmp/value.json"

stage=realized
mkdir "$tmp/left" "$tmp/right"
echo 'theorem a : True := trivial' >"$tmp/left/A.lean"
echo 'theorem b : True := trivial' >"$tmp/right/B.lean"
for mask in 1 111 ''; do
    printf '%s' "$mask" >"$work/stubs/operand_audit.reply"
    printf '#!/bin/sh\ncat "$0.reply"\n' >"$work/stubs/operand_audit"
    chmod +x "$work/stubs/operand_audit"
    if [ -n "$mask" ]; then reason='module selection'; else reason='invalid Core inputs'; fi
    refuse "$reason" combine "$tmp/left" "$tmp/right"
done
printf 11 >"$work/stubs/operand_audit.reply"
accept combine "$tmp/left" "$tmp/right"
echo "Checked $cases replies."
finished=yes
