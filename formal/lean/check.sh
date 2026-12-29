#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

(
    tests="$PWD/tests"
    . "$tests/build.sh"
    work=$(mktemp -d "${TMPDIR:-/tmp}/lean-preflight.XXXXXXXX")
    trap 'rm -rf "$work"' EXIT
    build_driver producer
    lake env lean --version > "$work/version"
    "$work/producer/target/debug/lean_producer" 7 "$work/version" lake-manifest.json lean-toolchain
)

lake build --wfail Makoto.V2 Makoto Makoto.NativeLoops Makoto.Crc64 Makoto.Crc64Fold Makoto.Utf8Pairs Makoto.Utf8Swar Makoto.SourceAudit
lake env leanchecker Makoto.V2
lake env lean -DwarningAsError=true audit/HostObservations.lean
lake env lean -DwarningAsError=true audit/NativeAxioms.lean
mkdir -p .lake/build/lib/lean/audit
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/audit/Crc64Source.olean audit/Crc64Source.lean
lake env leanchecker audit.Crc64Source
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/audit/ParallelMap.olean audit/ParallelMap.lean
lake env leanchecker audit.ParallelMap
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/audit/ParallelChunkWords.olean audit/ParallelChunkWords.lean
lake env leanchecker audit.ParallelChunkWords
audit/parallel_dispatch.sh
audit/parallel_guards.sh
audit/parallel_shift_guards.sh
audit/parallel_lanes.sh
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/audit/Crc64Copy.olean audit/Crc64Copy.lean
lake env leanchecker audit.Crc64Copy
audit/check_norito_crc16.sh
lake env lean -DwarningAsError=true audit/Utf8Source.lean
lake env lean -DwarningAsError=true audit/Utf8LookupSource.lean
status=0
lake env bash tests/check_proofs.sh \
  -DautoImplicit=false -Dlinter.unusedVariables=false -DmaxRecDepth=4096 || status=1
# Ukehi's golden goals; skipped with a message when crates/ukehi/tests/golden is absent.
lake env bash tests/real/run.sh || status=1
bash tests/check_tokens.sh || status=1
exit "$status"
