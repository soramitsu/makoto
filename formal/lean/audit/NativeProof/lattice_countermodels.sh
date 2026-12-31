#!/bin/sh
# Optional maintainer control. Regenerate the ordinary assertions from
# the kit before letting Lean check their negations. Never load a test
# observation or use the negative proofs to issue a release.
set -eu
export LC_ALL=C
[ "$#" = 2 ] || { echo "usage: $0 DERIVE EXTRACTED_KIT" >&2; exit 2; }
derive=$1
kit=$2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-countermodels.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
root=$kit/libraries/module_lattice
pin=toolchain/source-pinned/observed_lattice.pin
"$derive" export-model-v1 "$root" "$pin" --ordinary > "$work/ordinary"
digest=c9635c256cf32c23255caa01954ddcc05ea8d6c969e1e51ed2e90b459713bc6d
if command -v sha256sum >/dev/null 2>&1; then hash=$(sha256sum < "$work/ordinary")
else hash=$(shasum -a 256 < "$work/ordinary")
fi
test "${hash%% *}" = "$digest"
test "$(cut -d' ' -f4 "$pin")" = "sha256:$digest"
# The fixed archive contains no U+0001. Address complete rows by ID.
tr '\000' '\001' < "$work/ordinary" > "$work/rows"
proof=$work/Countermodels.lean
cat formal/lean/Makoto/Prelude.lean > "$proof"
awk -v RS="$(printf '\001')" '
    NR == FNR {
        if (FNR == 1) next
        if (FNR % 2 == 0) { id=$0; next }
        if (id in goals) exit 1
        goals[id]=$0
        count++
        next
    }
    $1 == "--" && $2 == "statement" {
        if (NF != 3 || !($3 in goals) || seen[$3]++) exit 1
        print goals[$3]
        checked++
        next
    }
    {print}
    END {if (count != 111 || checked != 5) exit 1}
' "$work/rows" RS='\n' "$here/LatticeCountermodels.lean.inc" >> "$proof"
(cd formal/lean && lean "$proof") > "$work/log" || { cat "$work/log"; exit 1; }
cat "$work/log"
test "$(grep -Fc 'depends on axioms: [propext, Quot.sound]' "$work/log")" -eq 5
