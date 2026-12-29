#!/bin/sh
# Exercise each proof source boundary against the current checkout, then
# replay a disposable copy with changed, extra and missing inputs.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../../.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/proof-sources.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    tool=$tmp/target/debug/proof_sources
elif [ "$#" = 1 ]; then
    tool=$1
else
    echo 'usage: test.sh [CHECKER]' >&2
    exit 2
fi
case "$tool" in /*) ;; *) tool=$PWD/$tool ;; esac
cd "$tmp"
reject() {
    if "$tool" "$@" > partial 2> errors || [ -s partial ]; then
        echo "accepted or emitted partial results for $1" >&2
        exit 1
    fi
}
for stage in checked release composition; do
    "$tool" "$stage" "$root" > "$stage.json"
done
jq -e -s '.[0] as $a | .[1] as $b | .[2] as $c |
  all($a | keys[]; . as $key | $a[$key] == $b[$key]) and
  all($b | keys[]; . as $key | $b[$key] == $c[$key]) and
  ($a["formal/native/linked_library/src/main.mkt"] != null) and
  ($a["formal/native/compression/src/machine.mkt"] != null) and
  ($a["formal/native/compression/Prelude.lean.inc"] != null) and
  ($a["formal/native/compression/check.sh"] != null) and
  ($a["formal/native/padding_effects/src/source.mkt"] != null) and
  ($a["formal/native/initial_effects/src/source.mkt"] != null) and
  ($a["formal/native/padding_effects/src/machine.mkt"] != null) and
  ($a["formal/native/initial_effects/src/machine.mkt"] != null) and
  ($a["formal/native/padding_effects/check.sh"] != null) and
  ($a["formal/native/initial_effects/check.sh"] != null) and
  ($a["formal/native/update_effects/check.sh"] != null) and
  ($a["formal/native/update_effects/src/machine.mkt"] != null) and
  ($a["formal/native/ShaUpdate.lean"] != null) and
  ($a["formal/native/faults/verify.sh"] != null) and
  ($a["formal/native/fault_blocks/rotations.json"] != null) and
  ($a["formal/native/fault_guards/templates/chunk.lean.in"] != null) and
  ($a["formal/native/fault_blocks/src/catalog.mkt"] != null) and
  ($a["formal/native/release/return_sites.sh"] == null) and
  ($b["formal/native/release/return_sites.sh"] != null) and
  ($b["formal/native/release/prepared_seal.sh"] != null) and
  ($b["formal/native/release/prepared_kernel_words.sh"] != null) and
  ($b["formal/native/release/kernel_words/src/audit.mkt"] != null) and
  ($b["formal/native/release/kernel_words/FrameWordRangeControl.lean.inc"] != null) and
  ($b["formal/native/release/utf8_fullword_kernel.lean.inc"] != null) and
  ($b["formal/native/release/encoder/src/receipt.mkt"] != null) and
  ($b["formal/native/release/physical_returns.lean.inc"] == null) and
  ($b["formal/native/release/fixture_progress/src/walk.mkt"] == null) and
  ($c["formal/native/release/fixture_progress/src/walk.mkt"] != null) and
  ($c["formal/native/release/fixture_progress/Text.lean.inc"] != null) and
  ($c["formal/native/release/literal_fixture_progress.sh"] != null) and
  ($c["formal/native/release/text_fixture_progress.sh"] != null) and
  ($c["formal/native/release/text_loans/src/trace.mkt"] != null) and
  ($c["formal/native/release/physical_returns.lean.inc"] != null)' \
  checked.json release.json composition.json >/dev/null
jq -r 'keys[]' composition.json > files
mkdir snapshot
COPYFILE_DISABLE=1 tar -C "$root" -cf source.tar -T files
tar -C snapshot -xf source.tar
"$tool" composition snapshot > replay
cmp composition.json replay
dir=snapshot/formal/native
mkdir -p "$dir/linked_library/target" "$dir/linked_library/src/nested"
echo generated > "$dir/linked_library/target/unused.mkt"
echo generated > "$dir/linked_library/Kamotsu.lock"
"$tool" checked snapshot > replay
cmp checked.json replay
echo 'fn changed() {}' > "$dir/linked_library/src/nested/changed.mkt"
echo 'new input' >> "$dir/linked_library/flags.txt"
echo changed > "$dir/release/streaming_fixture.lean.inc"
"$tool" release snapshot > additions
hash=$(shasum -a 256 "$dir/linked_library/flags.txt" | cut -d' ' -f1)
jq -e --arg h "$hash" '.["formal/native/linked_library/flags.txt"]==$h and
  has("formal/native/linked_library/src/nested/changed.mkt") and
  has("formal/native/release/streaming_fixture.lean.inc")' additions >/dev/null
mv "$dir/linked_library/flags.txt" saved
reject checked snapshot
reject release snapshot
reject composition snapshot
reject unknown "$root"
echo 'Checked nested protocol sources, retained templates, missing inputs and lock exclusion.'
