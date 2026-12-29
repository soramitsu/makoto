#!/bin/sh
# Maintainer-only negation of one ordinary Torii assertion. This emits no
# certificate or build output. Check the complete ordered archive and
# include the exact emitted definitions as well as the target proposition.
set -eu
export LC_ALL=C
[ "$#" = 3 ] || { echo "usage: $0 DERIVE EXTRACTED_KIT TORII_PIN" >&2; exit 2; }
derive=$1
kit=$2
pin=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-torii.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
"$derive" export-model-v1 "$kit/libraries/iroha_torii_shared" "$pin" --ordinary > "$work/ordinary"
digest=a7ff69f8afd2bb877b11d0f5a6fb394cc50151ec9a668fe50bd960ba59fa5655
if command -v sha256sum >/dev/null 2>&1; then hash=$(sha256sum < "$work/ordinary")
else hash=$(shasum -a 256 < "$work/ordinary")
fi
test "${hash%% *}" = "$digest"
test "$(cut -d' ' -f4 "$pin")" = "sha256:$digest"
# The pinned archive contains no U+0001. Copy the definitions and the
# complete targeted assertion, keeping premise and binder order intact.
tr '\000' '\001' < "$work/ordinary" > "$work/rows"
awk -v RS="$(printf '\001')" '
    NR == FNR {
        if (FNR == 1) { print; next }
        if (FNR % 2 == 0) { id=$0; next }
        if (id in seen) exit 1
        seen[id]=1
        if (id == "resource_names::challenged_envelope_binds_height_network_and_nonce#s60.assert.1") {
            goal=$0
            name=id
        }
        count++
        next
    }
    $1 == "--" && $2 == "statement" {
        if (NF != 3 || $3 != name || !length(goal)) exit 1
        print goal
        checked++
        next
    }
    {print}
    END {if (count != 3693 || checked != 1) exit 1}
' "$work/rows" RS='\n' "$here/ToriiSeal.lean.inc" > "$work/ToriiSeal.lean"

# Use the checkout's Lean toolchain and build both imported modules in the
# temporary directory. No prebuilt local theorem is assumed.
mkdir -p "$work/Makoto/Proof"
cp formal/lean/Makoto/Prelude.lean "$work/Makoto/"
cp formal/lean/Makoto/Proof/Termination.lean "$work/Makoto/Proof/"
(
    cd formal/lean
    export LEAN_PATH="$work"
    for m in Makoto/Prelude Makoto/Proof/Termination; do
        lean -j1 --root="$work" -o "$work/$m.olean" "$work/$m.lean"
    done
    lean -j1 -s32768 --root="$work" "$work/ToriiSeal.lean"
) > "$work/log" || { cat "$work/log"; exit 1; }
grep -Fx "'SealControl.negative_seal' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/log"
