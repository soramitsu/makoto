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
  ($a["formal/native/norito.sh"] != null) and
  ($a["formal/native/checked_replay/src/main.mkt"] != null) and
  ($a["formal/native/checked_workers/src/groups.mkt"] != null) and
  ($a["formal/native/checked_workers/replay.sh"] != null) and
  ($a["formal/native/checked_workers/run.sh"] != null) and
  ($a["formal/native/release/return_replay/src/main.mkt"] != null) and
  ($a["formal/native/saniwa/goals.sh"] != null) and
  ($a["formal/native/saniwa/native_entries/src/main.mkt"] != null) and
  ($a["formal/native/saniwa/counterexamples/check.sh"] != null) and
  ($a["formal/native/saniwa/scalar_checks/check.sh"] != null) and
  ($a["formal/native/saniwa/span_checks/replay.sh"] != null) and
  ($a["formal/native/saniwa/linked_proofs/main.mkt"] != null) and
  ($a["formal/native/saniwa/linked_proofs/claims.mkt"] != null) and
  ($a["formal/native/saniwa/linked_proofs/build.sh"] != null) and
  ($a["formal/native/release/guard_observer/src/reference.mkt"] != null) and
  ($a["formal/native/release/guard_observer/compile.sh"] != null) and
  ($a["formal/native/utf8.sh"] != null) and
  ($a["formal/native/core_lrat.sh"] != null) and
  ($a["formal/native/proof_store.sh"] != null) and
  ($a["formal/native/encoder_frame.sh"] != null) and
  ($a["formal/native/encoder_frames/src/main.mkt"] != null) and
  ($a["formal/native/encoder_preflight/src/main.mkt"] != null) and
  ($a["formal/native/core_model/src/core_source.mkt"] != null) and
  ($a["formal/native/core_equivalence/src/main.mkt"] != null) and
  ($a["formal/native/core_observer/src/main.mkt"] != null) and
  ($a["formal/native/core_verify.sh"] != null) and
  ($a["formal/native/closed_fixtures/src/main.mkt"] != null) and
  ($a["formal/native/closed_fixtures/tools.sh"] != null) and
  ($a["formal/native/closed_fixtures/cases.json"] != null) and
  ($a["formal/native/core_closed.sh"] != null) and
  ($a["formal/native/core_signed_abi.sh"] != null) and
  ($a["formal/native/fixture_trace.sh"] != null) and
  ($a["formal/native/core_observe.sh"] != null) and
  ($a["formal/native/core_mutations.sh"] != null) and
  ($a["formal/native/core_entries.json"] != null) and
  ($a["formal/native/utf8_machine/src/scalar.mkt"] != null) and
  ($a["formal/native/utf8_machine/src/lanes.mkt"] != null) and
  ($a["formal/native/utf8_machine/selection.json"] != null) and
  ($a["formal/native/utf8_machine/test/checked.json"] == null) and
  ($a["formal/native/ccitt_machine/src/main.mkt"] != null) and
  ($a["formal/native/ccitt_machine/selection.json"] != null) and
  ($a["formal/native/ccitt_machine/constants.json"] != null) and
  ($a["formal/native/crc16.sh"] != null) and
  ($a["formal/native/crc64_edges.sh"] != null) and
  ($a["formal/native/crc64_machine/src/edges.mkt"] != null) and
  ($a["formal/native/crc64_machine/linked.sh"] != null) and
  ($a["formal/native/crc64_machine/wrapper.json"] != null) and
  ($a["formal/native/crc64_machine/test/table.hex"] == null) and
  ($a["formal/native/release/crc64_memory.sh"] == null) and
  ($b["formal/native/release/crc64_memory.sh"] != null) and
  ($b["formal/native/release/crc16_progress.sh"] != null) and
  ($b["formal/native/release/crc64_progress.sh"] != null) and
  ($b["formal/native/release/checksum_domains.sh"] != null) and
  ($b["formal/native/release/term_projection/linked.sh"] != null) and
  ($b["formal/native/release/crc_schedule/linked.sh"] != null) and
  ($b["formal/native/release/crc_schedule/replay.sh"] != null) and
  ($b["formal/native/release/entry_archive/imports.sh"] != null) and
  ($b["formal/native/release/prepared_crc_machine.lean.inc"] != null) and
  ($b["formal/native/release/crc_bindings/LaneImage.lean.inc"] != null) and
  ($b["formal/native/release/crc64_memory_result.lean.inc"] != null) and
  ($a["formal/native/compression/src/machine.mkt"] != null) and
  ($a["formal/native/compression/Prelude.lean.inc"] != null) and
  ($a["formal/native/compression/check.sh"] != null) and
  ($a["formal/native/padding_effects/src/source.mkt"] != null) and
  ($a["formal/native/initial_effects/src/source.mkt"] != null) and
  ($a["formal/native/padding_effects/src/machine.mkt"] != null) and
  ($a["formal/native/initial_effects/src/machine.mkt"] != null) and
  ($a["formal/native/padding_effects/check.sh"] != null) and
  ($a["formal/native/initial_effects/check.sh"] != null) and
  ($a["formal/native/sha_wrappers/src/digest.mkt"] != null) and
  ($a["formal/native/sha_wrappers/src/fixtures.mkt"] != null) and
  ($a["formal/native/sha_wrappers/check.sh"] != null) and
  ($a["formal/native/sha_wrappers/src/machine.mkt"] != null) and
  ($a["formal/native/sha_wrappers/src/main.mkt"] != null) and
  ($a["formal/native/update_effects/check.sh"] != null) and
  ($a["formal/native/update_effects/src/machine.mkt"] != null) and
  ($a["formal/native/ShaUpdate.lean"] != null) and
  ($a["formal/native/faults/verify.sh"] != null) and
  ($a["formal/native/fault_blocks/rotations.json"] != null) and
  ($a["formal/native/fault_guards/templates/chunk.lean.in"] != null) and
  ($a["formal/native/fault_blocks/src/catalog.mkt"] != null) and
  ($a["formal/native/release/return_sites.sh"] == null) and
  ($b["formal/native/release/return_sites.sh"] != null) and
  ($b["formal/native/release/entry_archive/src/main.mkt"] != null) and
  ($b["formal/native/release/entry_archive/compose.sh"] != null) and
  ($b["formal/native/release/entry_archive/src/publication.mkt"] != null) and
  ($b["formal/native/release/entry_archive/rebuild.sh"] != null) and
  ($b["formal/native/release/frame_success_imports.sh"] != null) and
  ($b["formal/native/release/frame_checks/binding.sh"] != null) and
  ($b["formal/native/release/open_reader/observe.sh"] != null) and
  ($b["formal/native/release/open_reader/replay.sh"] != null) and
  ($b["formal/native/release/prepared_assign_controls.lean.inc"] != null) and
  ($a["formal/native/text_object/replay.sh"] != null) and
  ($b["formal/native/release/copy_progress.sh"] != null) and
  ($b["formal/native/release/normal_effects.lean.inc"] != null) and
  ($b["formal/native/release/normal_effects.sh"] != null) and
  ($b["formal/native/release/acyclic_progress.sh"] != null) and
  ($b["formal/native/release/reader_ranks/src/linked.mkt"] != null) and
  ($b["formal/native/release/writer_ranks/src/linked.mkt"] != null) and
  ($b["formal/native/release/effect_groups/src/reports.mkt"] != null) and
  ($b["formal/native/release/effect_groups/archive.sh"] != null) and
  ($b["formal/native/release/effect_groups/witnesses.sh"] != null) and
  ($b["formal/native/release/effect_groups/collect.sh"] != null) and
  ($b["formal/native/release/guard_inventory/src/transfers.mkt"] != null) and
  ($b["formal/native/release/progress.lean.inc"] != null) and
  ($b["formal/native/release/copy_entries/src/main.mkt"] != null) and
  ($b["formal/native/release/copy_paths/src/main.mkt"] != null) and
  ($b["formal/native/release/copy_paths/assignment_audit.lean.inc"] != null) and
  ($b["formal/native/release/text_assign_progress.lean.inc"] != null) and
  ($b["formal/native/release/prefix_slots.sh"] != null) and
  ($b["formal/native/release/prefix_entries/src/main.mkt"] != null) and
  ($b["formal/native/release/prefix_entries/prepare.sh"] != null) and
  ($b["formal/native/release/memory_entries/src/main.mkt"] != null) and
  ($b["formal/native/release/container_entries/src/main.mkt"] != null) and
  ($b["formal/native/release/container_entries/readers.json"] != null) and
  ($b["formal/native/release/containers.sh"] != null) and
  ($b["formal/native/release/reader_entries/src/main.mkt"] != null) and
  ($b["formal/native/release/reader_observations.sh"] != null) and
  ($c["formal/native/release/memory_domains.sh"] != null) and
  ($b["formal/native/release/link_slot_memory.sh"] != null) and
  ($b["formal/native/release/slot_stack/prepare.sh"] != null) and
  ($b["formal/native/release/slot_stack/src/tags.mkt"] != null) and
  ($b["formal/native/release/slot_stack/src/scalar.mkt"] != null) and
  ($a["formal/native/utf8_core.sh"] != null) and
  ($b["formal/native/release/utf8_result.sh"] != null) and
  ($c["formal/native/release/utf8_progress.sh"] != null) and
  ($c["formal/native/release/utf8_bounds/selection.json"] != null) and
  ($b["formal/native/release/utf8_callers.sh"] != null) and
  ($b["formal/native/release/utf8_callers.lean.inc"] != null) and
  ($b["formal/native/release/tagged_paths/src/callers.mkt"] != null) and
  ($b["formal/native/release/tagged_paths/string_edits.json"] != null) and
  ($b["formal/native/release/reader_paths/src/main.mkt"] != null) and
  ($b["formal/native/release/reader_paths/src/linked.mkt"] != null) and
  ($b["formal/native/release/string_evidence/src/archive.mkt"] != null) and
  ($b["formal/native/release/string_evidence/objects.sh"] != null) and
  ($b["formal/native/release/string_results.sh"] != null) and
  ($b["formal/native/release/span_writer_result.sh"] != null) and
  ($b["formal/native/release/slot_claims/replay.sh"] != null) and
  ($b["formal/native/release/slot_claims/observe.sh"] != null) and
  ($b["formal/native/release/scalar_progress.sh"] != null) and
  ($b["formal/native/release/scalar_equivalence.sh"] != null) and
  ($b["formal/native/release/frame_contracts.sh"] != null) and
  ($b["formal/native/release/frame_checks/replay.sh"] != null) and
  ($b["formal/native/release/header_writer.sh"] != null) and
  ($b["formal/native/release/encoder/observe.sh"] != null) and
  ($b["formal/native/release/encoder/project.sh"] != null) and
  ($b["formal/native/release/encoder/replay.sh"] != null) and
  ($b["formal/native/release/frame_checks/writer.json"] != null) and
  ($b["formal/native/release/header_writer_control.lean.inc"] != null) and
  ($b["formal/native/release/frame_word_source.lean.inc"] != null) and
  ($b["formal/native/release/frame_success_clauses.lean.inc"] != null) and
  ($b["formal/native/release/frame_open_source.lean.inc"] != null) and
  ($b["formal/native/release/encoder_span_result.sh"] != null) and
  ($b["formal/native/release/span_paths/edits.json"] != null) and
  ($b["formal/native/release/span_paths/rows.lean.inc"] != null) and
  ($b["formal/native/release/writer_source/text_control.lean.inc"] != null) and
  ($b["formal/native/release/encoder_string_result.lean.inc"] != null) and
  ($b["formal/native/release/text_writer_result.lean.inc"] != null) and
  ($b["formal/native/release/reader_paths/edits.json"] != null) and
  ($b["formal/native/release/tagged_paths/strings.json"] == null) and
  ($b["formal/native/release/slot_paths/src/tags.mkt"] != null) and
  ($b["formal/native/release/slot_paths/tag_model.lean.inc"] != null) and
  ($b["formal/native/release/slot_call_joint.lean.inc"] != null) and
  ($b["formal/native/release/array_read_progress.sh"] != null) and
  ($b["formal/native/release/array_entries/src/static_stores.mkt"] != null) and
  ($b["formal/native/release/array_paths/src/selection.mkt"] != null) and
  ($b["formal/native/release/array_paths/encoder.lean.inc"] != null) and
  ($b["formal/native/release/array_write_progress_machine.lean.inc"] != null) and
  ($b["formal/native/release/prepared_seal.sh"] != null) and
  ($b["formal/native/release/prepared_kernel_words.sh"] != null) and
  ($b["formal/native/release/kernel_words/project.sh"] != null) and
  ($b["formal/native/release/kernel_words/replay.sh"] != null) and
  ($b["formal/native/saniwa/concrete_receipts/src/main.mkt"] != null) and
  ($b["formal/native/release/kernel_words/src/audit.mkt"] != null) and
  ($b["formal/native/release/kernel_words/FrameWordRangeControl.lean.inc"] != null) and
  ($b["formal/native/release/utf8_fullword_kernel.lean.inc"] != null) and
  ($b["formal/native/release/encoder/src/receipt.mkt"] != null) and
  ($b["formal/native/release/physical_returns.lean.inc"] == null) and
  ($b["formal/native/release/fixture_progress/src/walk.mkt"] == null) and
  ($b["formal/native/release/frame_progress/src/main.mkt"] == null) and
  ($c["formal/native/release/failure_flow.sh"] != null) and
  ($c["formal/native/release/revision/observe.sh"] != null) and
  ($c["formal/native/release/composition.sh"] != null) and
  ($c["formal/native/release/composition_controls/sources.json"] != null) and
  ($c["formal/native/release/guard_inventory/replay.sh"] != null) and
  ($c["formal/native/release/fixture_progress/check.sh"] != null) and
  ($c["formal/native/release/forward_domains.sh"] != null) and
  ($c["formal/native/release/composition_index.sh"] != null) and
  ($c["formal/native/release/guard_inventory/src/archive.mkt"] != null) and
  ($c["formal/native/release/guard_package.sh"] != null) and
  ($b["formal/native/release/link_slot_memory_package.sh"] == null) and
  ($c["formal/native/release/link_slot_memory_package.sh"] != null) and
  ($c["formal/native/release/slot_package/src/main.mkt"] != null) and
  ($c["formal/native/release/slot_package/src/stores.mkt"] != null) and
  ($c["formal/native/release/slot_package/groups.json"] != null) and
  ($c["formal/native/release/slot_package/models.json"] != null) and
  ($c["formal/native/release/slot_package/reports.json"] != null) and
  ($c["formal/native/release/link_marks/ShaStore.json.in"] != null) and
  ($c["formal/native/release/link_slot_memory_sha_segments.lean.inc"] != null) and
  ($c["formal/native/release/linked_guards.lean.inc"] != null) and
  ($c["formal/native/release/guard_indirect_reload.lean.inc"] != null) and
  ($c["formal/native/release/guard_units/Closed.lean.inc"] != null) and
  ($c["formal/native/release/guard_bodies/groups.json"] != null) and
  ($c["formal/native/release/guard_bodies/src/main.mkt"] != null) and
  ($c["formal/native/release/guard_entries/src/main.mkt"] != null) and
  ($c["formal/native/release/guard_entries/observe.sh"] != null) and
  ($c["formal/native/release/sha_ranks.sh"] != null) and
  ($c["formal/native/release/sha_ranks/src/linked.mkt"] != null) and
  ($c["formal/native/release/sha_ranks/src/linked_wide.mkt"] != null) and
  ($c["formal/native/release/sha_ranks/src/linked_closed.mkt"] != null) and
  ($c["formal/native/release/FixedRounds.lean.inc"] != null) and
  ($c["formal/native/release/StreamBounds.lean.inc"] != null) and
  ($c["formal/native/release/FinalizeProgress.lean.inc"] != null) and
  ($c["formal/native/release/sha_loans.sh"] != null) and
  ($c["formal/native/release/sha_loans/src/linked.mkt"] != null) and
  ($c["formal/native/release/frame_seal_progress.sh"] != null) and
  ($c["formal/native/release/frame_progress/src/main.mkt"] != null) and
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
