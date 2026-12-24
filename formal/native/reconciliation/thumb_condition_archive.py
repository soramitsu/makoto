#!/usr/bin/env python3
"""Regenerate the condition receipt inputs from the pinned Arm qualification."""
import argparse
import json
from pathlib import Path

import thumb_condition as audit
from thumb_condition import ARM_INPUTS, MODEL, OBSERVED, checked, digest, gate, require

HERE = Path(__file__).resolve().parent
REPORT = "17725f185e75c6b107f038fbf706765039c3c93b6001756fcef12098bd8f5e37"


def verify(packet, archive):
    report = json.loads(checked(archive/"report.json", REPORT))
    for name, pin in report["files"].items():
        require(Path(name).name == name, "invalid condition file")
        checked(archive/name, pin)
    for name in audit.SCRIPTS:
        checked(HERE/name, report["files"][name])
    arm = packet/"inputs/new/arm-v9.4-a/src"
    fetch, base, instr = (checked(arm/name, ARM_INPUTS[name]).decode()
                          for name in ("fetch.sail", "v8_base.sail", "instrs32.sail"))
    model = checked(packet/"toolchain/arm-v9.4-a/armv9.c", MODEL)
    c = {name: model[span].decode() for symbol, span in audit.c_index(model).items()
         if (name := symbol[1:]) in gate.C_NAMES}
    require((archive/"thumb_abi.h").read_bytes() == audit.abi(model).encode(), "model ABI")
    del model
    setup, links = gate.setup(fetch, c)
    tables = gate.values(fetch, base, instr, c)
    fields = gate.dispatch(instr, c["__DecodeT16"])
    require(report["mutations"] == audit.controls(fetch, base, instr, c, setup), "C edits")
    bindings = {"sources": {n: ARM_INPUTS[n] for n in ("fetch.sail", "v8_base.sail", "instrs32.sail")},
                "C": {k: digest(v.encode()) for k,v in c.items()}, "fetch_links": links,
                "dispatch": fields, "tables": tables}
    require(json.loads((archive/"bindings.json").read_bytes()) == json.loads(json.dumps(bindings)),
            "unmatched T16 inputs")
    rows = checked(archive/"observations.txt", OBSERVED)
    claims = audit.certificate(tables, rows)
    require((archive/"ConditionSetup.lean").read_bytes() == setup.encode()
            and (archive/"ConditionObserved.lean").read_bytes() == claims.encode(), "condition proofs")
    require(report["native"]["model"] == MODEL and report["native"]["trusted_cached_object"] is False
            and report["native"]["runtime"] == audit.NEW_RUNTIME, "condition model")
    require({k.split(".")[-1] for k in report["proof"]["axioms"]} == set(audit.THEOREMS),
            "condition theorem inventory")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", required=True, type=Path)
    parser.add_argument("--archive", required=True, type=Path)
    args = parser.parse_args()
    verify(args.packet, args.archive)
    print("Regenerated 224 reset claims and the two condition tables from the pinned inputs.")


if __name__ == "__main__":
    main()
