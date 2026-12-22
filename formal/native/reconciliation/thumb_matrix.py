#!/usr/bin/env python3
"""Repeat the T16 predicate matrix on either complete alternative Sail build."""
import argparse
import json
from pathlib import Path
import re

import thumb_condition as audit
import thumb_condition_archive as earlier
import top_variant_reader
from thumb_condition import checked, digest, gate, require, write_json
from top_lower import ABI, NULL, UNSET, lit
from top_reader import parse

PINS = {
    "fixed": "55b916d796a6f229cf9636030a833c50aa13ccc7bbbc5f36c06c57540770cb14",
    "no-fold": "389fe556f0491e9036cf65ba72cbc38ed706315603e5d5881d24e8b8275cde92",
}


class Unfolded(top_variant_reader.PatchedLower):
    """The stock no-fold build retains dynamic zero/undefined bit constructors."""

    def bind(self, s, x, cont, thrown):
        if x[:2] in (("call", "UNDEFINED:lbits"), ("call", "zZeros")):
            dst, n = (self.pure(s, a) for a in x[2])
            key = dst[1]
            require(dst[0] == "ref" and s.types.get(key) == "lbits" and s.env[key] == UNSET
                    and n in (lit(4), lit(16), lit(32)), "zero bits constructor")
            s.store(key, ("bits", n[1], lit(0)))
            return cont(s, NULL)
        return super().bind(s, x, cont, thrown)


def lower(name, text):
    return Unfolded(parse(name, text, True, ABI[name])).run()


def read_getters(c, model, index):
    projected = dict(c)
    helpers = {}
    if "zAArch32_CurrentCond(UNIT)" in c["ConditionPassed"]:
        name = "zAArch32_CurrentCond"
        body = model[index[name]].decode()
        top_variant_reader.getter(body, name, "z__currentCond")
        require(c["ConditionPassed"].count(name) == 1, "ambiguous getter call")
        projected["ConditionPassed"] = c["ConditionPassed"].replace(name+"(UNIT)", "z__currentCond")
        helpers[name] = digest(body.encode())
    if any("zZeros(" in c[name] for name in gate.WRAPPERS):
        body = model[index["zZeros"]].decode()
        require(re.fullmatch(
            r"voidzZeros\(lbits\*(zcbz3\d+),sail_intzn\)\{__label__[a-z_0-9,]+;"
            r"zeros\(\(\*\(&\1\)\),zn\);end_function_\d+:;goto(end_function_\d+);"
            r"end_block_exception_\d+:;goto\2;\2:;\}", gate.compact(body)), "zero bit helper")
        helpers["zZeros"] = digest(body.encode())
    return projected, helpers


def compare(packet, prior, model):
    """Require the same statement trees, predicates, arguments and boot claims."""
    data = json.loads(checked(prior/"report.json", earlier.REPORT))
    require(data["observations"] == audit.OBSERVED and data["disagreements"] == 112,
            "historical observations")
    for file in ("thumb_condition.c", "thumb_gate.py", "thumb_condition.py"):
        checked(audit.HERE/file, data["files"][file])
    source = packet/"inputs/new/arm-v9.4-a/src"
    fetch, base, instr = (checked(source/n, audit.ARM_INPUTS[n]).decode()
                          for n in ("fetch.sail", "v8_base.sail", "instrs32.sail"))
    index = audit.c_index(model)
    c = {name: model[index["z"+name]].decode() for name in gate.C_NAMES}
    projected, helpers = read_getters(c, model, index)
    prior_bindings = json.loads(checked(prior/"bindings.json", data["files"]["bindings.json"]))
    require(b"enum zBranchType { zBranchType_DIRCALL, zBranchType_INDCALL, zBranchType_ERET, "
            b"zBranchType_DBGEXIT, zBranchType_RET, zBranchType_DIR, " in model and
            b"enum z__InstrEnc { z__A64, z__A32, z__T16, z__T32 };" in model, "enum values")
    for name in gate.WRAPPERS:
        s = gate.lower(name, gate.source(fetch, name), False)[0]
        require(lower(name, c[name]) == s, "changed setup " + name)
    tree = lower("__InstructionExecute", c["__InstructionExecute"])
    links = gate.links(tree)
    tables = gate.values(fetch, base, instr, projected)
    fields = gate.dispatch(instr, c["__DecodeT16"])
    require(prior_bindings["tables"] == tables
            and prior_bindings["dispatch"] == json.loads(json.dumps(fields))
            and prior_bindings["fetch_links"]["fromC"] == json.loads(json.dumps(links)),
            "different condition selection")
    rows = checked(prior/"observations.txt", audit.OBSERVED)
    require(digest(audit.certificate(tables, rows).encode()) == data["files"]["ConditionObserved.lean"],
            "different reset theorems")
    return {"C": {k: digest(v.encode()) for k,v in c.items()}, "helpers": helpers,
            "matched_proof_input": data["files"]["ConditionObserved.lean"],
            "matched_condition_table": True, "matched_dispatch": True, "matched_fetch_links": True}


def run(args):
    archived = args.archive is not None
    root = args.archive if archived else args.native
    out = root/"condition" if archived else args.output
    expected = json.loads((args.packet/"native/continuous/build.json").read_bytes())["inputs"]
    build_data = (root/"build.json").read_bytes()
    build = json.loads(build_data)
    sha = build["inputs"]["armv9.c"]
    require(build["inputs"] == {**expected, "armv9.c": sha}, "changed toolchain inputs")
    c_file = root/("arm-v9.4-a/c/armv9.c" if archived else "native/armv9.c")
    model = checked(c_file, sha)
    if not archived:
        out.mkdir(parents=True, exist_ok=False)
        job = root/"native"
        native = audit.record(model, job/"armv9.o", job/"lib", args.gmp.resolve(),
                              args.clang.resolve(), out)
        require(native["object"] == build["object_sha256"] and native["model"] == sha,
                "wrong native observation object")
    else:
        require(checked(out/"thumb_abi.h", digest(audit.abi(model).encode())), "ABI mismatch")
    rows = checked(out/"observations.txt", audit.OBSERVED)
    require(len(rows.splitlines()) == 224, "wrong event count")
    report = {"profile": args.profile, "source": sha, "object": build["object_sha256"],
              "build": digest(build_data), "condition_reference": earlier.REPORT,
              "observations": digest(rows), "abi": digest((out/"thumb_abi.h").read_bytes()),
              "resets": 224, "taken": 224, "encoded_false": 112,
              "bindings": compare(args.packet, args.condition, model)}
    if archived:
        require(report == json.loads(checked(out/"report.json", PINS[args.profile])),
                "changed matrix report")
    else:
        write_json(out/"report.json", report)
    print(args.profile, "matched all 224 condition rows and both predicate tables.",
          digest((out/"report.json").read_bytes()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", required=True, type=Path)
    parser.add_argument("--condition", required=True, type=Path, help="Pinned cold condition receipt")
    parser.add_argument("--profile", required=True, choices=PINS.keys())
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--archive", type=Path)
    group.add_argument("--native", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--gmp", type=Path)
    parser.add_argument("--clang", type=Path, default=Path("/usr/bin/clang"))
    args = parser.parse_args()
    require(args.archive or (args.output and args.gmp), "supply --output and --gmp")
    run(args)


if __name__ == "__main__":
    main()
