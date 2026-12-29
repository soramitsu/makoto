#!/usr/bin/env python3
"""Regenerate the condition receipt inputs from the pinned Arm qualification."""
import argparse
import json
from pathlib import Path

import thumb_condition as audit
from top_variant_archive import depth_readers
from thumb_condition import ARM_INPUTS, MODEL, OBSERVED, checked, digest, gate, require

HERE = Path(__file__).resolve().parent
REPORT = "17725f185e75c6b107f038fbf706765039c3c93b6001756fcef12098bd8f5e37"
# The signed packet keeps its original scripts. Replay accepts only
# those archived bytes and the reviewed replacement readers below.
ORIGINAL = {
    "dispatch_c.py": "39baccfe325976e63098719ce2f744be05844e398b4cf49a844246d81915156c",
    "dispatch_source.py": "dfe1f451099a77c68b42323310d23d370387feeb2ec1c1ed0ddc7ce38301dce2",
    "thumb_gate.py": "c981c3b4b5b67b4ae748a94d49010431307cf4bc755cab961a6991d6b44f323f",
    "thumb_condition.py": "328c83bc41a1cfc9e88adaafbd719e036a687a858d1fc75badfcbdb00b0aeb1f",
    "regenerated_binding.py": "b141051c3f2fa7b45b68cc0e23d669131759080565163e1ceb90bee35642195d",
    "regenerated_census.py": "33a9020978b42ff83cc46b19eb4a87d544e18de9d338214a062eb719db186e59",
}
CURRENT = {
    "dispatch_c.py": "010a2d6e58a2d2316463ae02381fe99994dd4a5e2298d2f7b275a6ea9aca050d",
    "thumb_gate.py": "f58ab99f4387b7263a758863ebcf75fa3867c83dc5e56337e2b01f34d39c3d9f",
    "thumb_condition.py": "2346c67c3aea28fb5364c8112e2bb14ea1ad51c2d6438141c2204c9c3d43e15d",
    "dispatch_clauses/Kamotsu.toml": "14cab8b1f7a772521a6087972cc7c8aad29ddc9d632d84408583cd6bfec13024",
    "dispatch_clauses/src/boundaries.mkt": "63406688174e3481f50814cccf371bd7fea703a881dbe2f450fd3aaba0d7a53e",
    "dispatch_clauses/src/boundaries.spec.mkt": "0c0467394ed7bece9e145625d98dd9a9456271138d49e28227a805646945427d",
    "dispatch_clauses/src/decoder.mkt": "4a29d9669c5ce875b2d90ced22eb6a646cf453ec60e74e11c563c9e4db5de424",
    "dispatch_clauses/src/decoder.spec.mkt": "746f60719e75c269e1a313b3d0aaf20eb628bf84c8ff0819a078c3bb587c486f",
    "dispatch_clauses/src/main.mkt": "88912b85a502302b86436a03093300f8ff1d347643d7fbc14e33410ec7b5e24a",
    "dispatch_clauses/src/patterns.mkt": "ed7ff5995f8f807d1ecbd9efbea150893ca406a1c541e057cb48cf26c6a1d92b",
    "dispatch_clauses/src/patterns.spec.mkt": "855370d7621287aa8ee33b2f36ed4fbc6d01bb8b98438216a22a5d1233fe3485",
    "dispatch_clauses/src/tables.mkt": "ff7040f549bf52859d6c796c5fa65f1364c32aee8c35edfd33e950635ac2d5ce",
    "dispatch_clauses/src/tables.spec.mkt": "c359708bd1f7325cd576d66686efd9c249d910ed514b3f794ec6a7283c3422ad",
    "regenerated_binding.py": "412f0a89a8b1b7630b41e51d940cac49505710c22ecd539c7efd7ee1e6e905f9",
    "regenerated_tokens.py": "01bf11ed87af09147e30bec2906293d5c54d7c6244af74acc11dc8194c233a89",
    "compiler_views/Kamotsu.toml": "be73e914b89f9a1b2b2f5e5fdbf8ed86b2de64f33fbce3338b3d4dd6d8469d85",
    "compiler_views/src/main.mkt": "09ba6a81aa65a37f806a6e07ab5fe5d3d377a9574968c822fe564ac0b25902f0",
    "compiler_views/src/inventory.mkt": "080b2537e4d35c88eebc7ddaa9cb1926f2b7a321e8d129cd8a30ff467c9a8d4a",
    "compiler_views/src/inventory.spec.mkt": "0c97ec1c2aeda68f51d0498243dd17982b50fdb162b51d7dc974e00b4f200fce",
}


RESET = {
    "thumb_reset.py": "0346784751e90b20d7798b8437fa468f7e13d2eda95831b23a3a1cc3d841002a",
    "thumb_patch.py": "64973679b82ccbdc98c1c233e83759abcc824a9acb34275a3c61ddaf2cfa33b2",
}
RESET_AUDIT = {
    "thumb_variant.py": "e31e6c5f1930e8535ff4c2b9005d11c717065eee37a1566533c7b6a6adf3f50f",
    "thumb_audit.py": "873c43a036e1e3dfc78f9c60cd9944ff40f76913f5220c48e86c112a77ab9788",
}
RESET_CURRENT = {
    "thumb_reset.py": "8ce705c3b41b3b2c26de977b0583b7ea8da8c4cbf6fbef84086815bcfe4c088f",
    "thumb_trials/Kamotsu.toml": "d9e27c3a9eaea63b5d16d048bf0561130b3561a7d85ae790ddfc3a0494458265",
    "thumb_trials/plan.json": "6351a12087a3f337139a274ce4818c7c55c09fb9890934d1adc431f02a39830b",
    "thumb_trials/src/main.mkt": "000ccac095abe0b84d1e85488685239f16f2477ebe2328af5875b83fa2da7d6a",
    "thumb_trials/src/observations.mkt": "9ef73e470cf859c0d2d430cdef7ae92d3e451c4a597aede2e79bb6efcf88ae36",
    "thumb_trials/src/observations.spec.mkt": "9ad7cc8e8de684484799a9e7305d1ad81b62fa90965dff6bc9ce4d3f5ac6a7be",
    "thumb_trials/src/width.mkt": "981bd298b976b24329c7f57fd3326d01a10a239465b27d30b4d213c6afd33052",
    "thumb_trials/src/width.spec.mkt": "76916cd5bd14da196ad3d6c668d5548bace47dda7990d0b6cc5fcd1a60d24786",
}


def reset_readers(archive, files, *, full=False):
    historical = RESET | RESET_AUDIT if full else RESET
    for name, pin in historical.items():
        require(files[name] == pin, "different historical reset reader")
        checked(archive/name, pin)
    if full:
        checked(HERE/"thumb_audit.py", "e9536368602de4c7331ebfc47be021320535bbaf75b0212fbd7b4654810edbc2")
    for name, pin in RESET_CURRENT.items():
        checked(HERE/name, pin)
    expected = {HERE/name for name in RESET_CURRENT if name.startswith("thumb_trials/src/")}
    require(set((HERE/"thumb_trials/src").iterdir()) == expected, "different reset sources")
    return historical


def dispatch_readers(archive, files):
    for name, h in ORIGINAL.items():
        require(files[name] == h, "different historical condition reader")
        checked(archive/name, h)
    for name, h in CURRENT.items():
        checked(HERE/name, h)
    for package in ("dispatch_clauses","compiler_views"):
        source = HERE/package/"src"
        expected = {HERE/name for name in CURRENT if name.startswith(package+"/src/")}
        require(set(source.iterdir()) == expected, "different decoder sources")


def verify(packet, archive):
    report = json.loads(checked(archive/"report.json", REPORT))
    for name, pin in report["files"].items():
        require(Path(name).name == name, "invalid condition file")
        checked(archive/name, pin)
    depth_readers(archive, HERE, "control-archive")
    dispatch_readers(archive, report["files"])
    reset_readers(archive, report["files"])
    for name in audit.SCRIPTS:
        if name != "top_control.py" and name not in ORIGINAL and name not in CURRENT and name not in RESET:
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
