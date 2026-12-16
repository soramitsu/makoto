#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

python3 - <<'PY'
import json
import subprocess
from pathlib import Path

version = subprocess.check_output(["lake", "env", "lean", "--version"], text=True)
if not version.startswith("Lean (version 4.30.0,"):
    raise SystemExit(f"unexpected kernel version: {version.strip()}")
if json.loads(Path("lake-manifest.json").read_text())["packages"] != []:
    raise SystemExit("expected an empty Lean package list")
if Path("lean-toolchain").read_text().strip() != "leanprover/lean4:v4.30.0":
    raise SystemExit("expected the pinned Lean 4.30.0 toolchain")
PY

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
python3 -B audit/parallel_dispatch.py
python3 -B audit/parallel_guards.py
python3 -B audit/parallel_shift_guards.py
python3 -B audit/parallel_lanes.py
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/audit/Crc64Copy.olean audit/Crc64Copy.lean
lake env leanchecker audit.Crc64Copy
python3 audit/check_norito_crc16.py
lake env lean -DwarningAsError=true audit/Utf8Source.lean
lake env lean -DwarningAsError=true audit/Utf8LookupSource.lean
status=0
lake env python3 tests/check_proofs.py \
  -DautoImplicit=false -Dlinter.unusedVariables=false -DmaxRecDepth=4096 || status=1
# Ukehi's golden goals; skipped with a message when crates/ukehi/tests/golden is absent.
lake env python3 tests/real/run.py || status=1
python3 tests/check_tokens.py || status=1
exit "$status"
