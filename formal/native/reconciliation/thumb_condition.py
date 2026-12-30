#!/usr/bin/env python3
"""T16 B T1 condition selection, from the pinned sources to reset observations."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from regenerated_tokens import run_checker
from decode_syntax import flatten, require
from top_reader import ControlReader
from thumb_reset import ARM_INPUTS, abi, copy_reader
from top_control import MODEL, PROCS, Trees, c_index, checked, digest, lower, source, write_json
from top_native import NEW_RUNTIME

HERE = Path(__file__).resolve().parent
OBSERVED = "24cd0657255979ad24498960d90bacba28953166557afd5c9c9179a2c06aa22b"
THEOREMS = ["encoded", "setup_eq", "default_t16", "setter", "stored", "always", "fetched_passes",
            "eq_field", "ne_field", "pair_disagrees", "disagreement_count", "beq_zero_clear",
            "bne_zero_set", "sail_conditions", "c_conditions", *("native" + str(i) for i in range(14))]
SCRIPTS = [
    "thumb_condition.c", "thumb_condition.py", "ThumbCondition.lean",
    "thumb_reset.py", "top_control.py", "top_lower.py", "top_reader.py",
    "top_native.py", "top_correction.py", "decode_syntax.py", "TopControl.lean",
    "regenerated_tokens.py", "regenerated_binding.py",
    "branch_project.py",
]


BRANCH = "decode_aarch32_instrs_B_T1enc_A_txt"
EXECUTE = "execute_aarch32_instrs_B_Op_A_txt"
WRAPPERS = ("__DefaultCond", "__SetThisInstrDetails")
C_NAMES = (*WRAPPERS, "__InstructionExecute", "__DecodeT16", "ConditionHolds",
           "ConditionPassed", "InITBlock", BRANCH, EXECUTE)


def predicates(mode, *records):
    data = [json.dumps(row, separators=(",",":")).encode() for row in records]
    return run_checker("reconciliation/thumb_predicates", [mode], data)


def sail_inputs(fetch, base, instr):
    return [source(fetch, "AArch32_CurrentCond"), source(base, "ConditionPassed"),
            source(base, "InITBlock"), source(instr, BRANCH), source(instr, EXECUTE),
            source(base, "ConditionHolds")]


def procedure(text):
    reader = ControlReader(text, True)
    header = reader.c_head()
    steps = flatten(reader.block())
    require(reader.peek() == "<end>", "forward procedure")
    return [*header, steps]


def values(fetch, base, instr, c):
    names = ("ConditionHolds", "ConditionPassed", "InITBlock", BRANCH, EXECUTE)
    return json.loads(predicates("values", sail_inputs(fetch,base,instr),
                                 [procedure(c[k]) for k in names]))


def it_trace(text):
    return json.loads(predicates("trace", procedure(text)))


def dispatch(instr, emitted):
    rows = json.loads(run_checker("reconciliation/dispatch_clauses",
                                  ["group","T16","src/instrs32.sail"], [instr.encode()]))
    c, _, _, _ = json.loads(run_checker("reconciliation/dispatch_decode",
                                        ["unit","T16"], [emitted.encode()]))
    return json.loads(predicates("dispatch", [rows,c]))


def links(tree):
    return json.loads(predicates("links", tree))


def setup(fetch, c):
    programs, records = [], {}
    for name, emitted in (("fromSail", False), ("fromC", True)):
        dag = Trees()
        roots = []
        for symbol in (*WRAPPERS, "__InstructionExecute"):
            text = c[symbol] if emitted else source(fetch, symbol)
            tree, _ = lower(symbol, text, emitted)
            if symbol == "__InstructionExecute":
                records[name] = links(tree)
            else:
                roots.append([PROCS[symbol],dag.intern(tree)])
        programs.append([[dag.render(node) for node in dag.nodes],roots])
    return predicates("setup", programs).decode(), records


def copy_readers(out):
    for name in SCRIPTS:
        shutil.copyfile(HERE/name,out/name)
    shutil.copyfile(HERE/"top_depth.json",out/"top_depth.json")
    root = HERE if (HERE/"core_binding.py").is_file() else HERE.parent
    copy_reader(out)
    for name in ("dispatch_clauses", "dispatch_decode", "thumb_predicates", "compiler_views", "arm_sources",
                 "sail_generation", "path_controls", "branch_programs", "sail_masks",
                 "sail_arguments", "hidden_graph"):
        package = Path("reconciliation")/name
        shutil.copytree(root/package/"src",out/package/"src")
        shutil.copyfile(root/package/"Kamotsu.toml",out/package/"Kamotsu.toml")


def record(model, obj, runtime, gmp, clang, out):
    """Use a fresh process for every reset. No wrapper instrumentation."""
    with TemporaryDirectory(prefix="thumb-condition-") as name:
        work = Path(name)
        for file, pin in NEW_RUNTIME.items():
            (work/file).write_bytes(checked(runtime/file, pin))
        header = abi(model)
        for prototype in (b"bool zConditionPassed(unit);", b"bool zConditionHolds(uint64_t);"):
            require(b"\n"+prototype+b"\n" in model, "condition prototype")
        (out/"thumb_abi.h").write_text(header)
        (work/"thumb_abi.h").write_text(header)
        shutil.copyfile(HERE/"thumb_condition.c", work/"thumb_condition.c")
        flags = [str(clang), "-O0", "-DHAVE_SETCONFIG", "-I", str(gmp/"include")]
        if obj:
            (work/"model.o").write_bytes(obj.read_bytes())
        else:
            (work/"armv9.c").write_bytes(model)
            subprocess.run([*flags, "-w", "-Dmain=armv9main", "-c", "armv9.c", "-o", "model.o"],
                           cwd=work, check=True)
        subprocess.run([*flags, "thumb_condition.c", "elf.c", "rts.c", "sail.c", "sail_failure.c",
                        "sail_config.c", "cJSON.c", "model.o", "-L", str(gmp/"lib"),
                        "-lgmp", "-lz", "-o", "observe"], cwd=work, check=True)
        with (out/"observations.txt").open("wb") as stream:
            for cond in range(14):
                for flags in range(16):
                    result = subprocess.run([str(work/"observe"), str(flags), str(0xd001+256*cond)],
                                            cwd=work, capture_output=True, timeout=60)
                    require(result.returncode == 0 and not result.stderr, "reset failed")
                    stream.write(result.stdout)
        return {"model": digest(model), "object": digest((work/"model.o").read_bytes()),
                "trusted_cached_object": obj is not None, "runtime": NEW_RUNTIME,
                "compiler": subprocess.check_output([str(clang), "--version"], text=True).splitlines()[0]}


def certificate(tables, raw):
    lines = ["import ThumbCondition", "namespace NiuePay.TopControl.ThumbGate",
             "set_option maxHeartbeats 4000000", "set_option maxRecDepth 4096", ""]
    for name, table in tables.items():
        lines += [f"theorem {name}_conditions : matrix = {table} := by rfl", ""]
    rows = [list(map(int, line.split())) for line in raw.splitlines()]
    require(len(rows) == 224 and all(len(row) == 14 for row in rows), "reset table dimensions")
    for code in range(14):
        chunk = rows[code*16:(code+1)*16]
        lines += [f"theorem native{code} : (List.range 16).map (predict {code}) =",
                  "  [" + ",\n   ".join(map(str,chunk)) + "] := by rfl", ""]
    return "\n".join([*lines, "end NiuePay.TopControl.ThumbGate", ""])


def controls(fetch, base, instr, c, reference):
    checks = {}
    for label, key, old, new in (
        ("Sail explicit field", "source", "if ConditionPassed() then {",
         "if ConditionHolds(cond) then {"),
        ("changed C flag", "ConditionHolds", "zPSTATE.zZ;", "zPSTATE.zC;"),
        ("changed C gate", "ConditionPassed", "zConditionHolds(z__currentCond)",
         "zConditionHolds(UINT64_C(14))"),
        ("decoder ignores predicate", BRANCH, "zConditionPassed(UNIT)", "true"),
        ("encoded condition offset", "__DecodeT16", ">> INT64_C(8)", ">> INT64_C(7)"),
        ("fetch forces EQ", "__DefaultCond", "UINT64_C(0xE)", "UINT64_C(0x0)"),
        ("setter uses opcode", "__SetThisInstrDetails", "z__currentCond = zcond;",
         "z__currentCond = zopcode;"),
    ):
        raw = instr if key == "source" else c[key]
        first = {"source": "function " + BRANCH + " ", "__DecodeT16": "INT64_C(2852)"}
        start = raw.index(first[key]) if key in first else 0
        changed = raw[:start] + raw[start:].replace(old, new, 1)
        require(changed != raw, "inactive edit " + label)
        altered = {**c, key: changed}
        try:
            if key == "source":
                predicates("sail", sail_inputs(fetch,base,changed))
            elif key == "__DecodeT16":
                dispatch(instr, changed)
            elif key in WRAPPERS:
                if setup(fetch, altered)[0] != reference:
                    checks[label] = "changed statement tree"
            else:
                values(fetch, base, instr, altered)
        except (ValueError, RuntimeError) as exc:
            checks[label] = str(exc)
        require(label in checks, "undetected edit " + label)
    return checks


def kernel(out, tools):
    cmds = []
    env = dict(os.environ, LEAN_PATH=str(out), LEAN_NUM_THREADS="1",
               PATH=str(tools)+os.pathsep+os.environ["PATH"])
    flags = ["lean", "-j1", "-s262144", "-M3000", "-DwarningAsError=true"]

    def invoke(args, bad=False):
        proc = subprocess.run([str(tools/args[0]), *args[1:]], cwd=out, env=env,
                              stderr=subprocess.STDOUT, stdout=subprocess.PIPE, text=True)
        cmds.append({"command": args, "output": proc.stdout, "status": proc.returncode})
        write_json(out/"lean.json", cmds)
        if bad:
            require(proc.returncode > 0 and "Tactic \x60rfl\x60 failed" in proc.stdout,
                    "invalid negative result\n" + proc.stdout[:600])
        else:
            require(proc.returncode == 0, "proof failed " + args[-1] + "\n" + proc.stdout[:1100])
        return proc.stdout

    version = invoke(["lean", "--version"]).strip()
    modules = ("TopControl", "ConditionSetup", "ThumbCondition", "ConditionObserved")
    for m in modules:
        invoke([*flags, "-o", m+".olean", m+".lean"])
        invoke(["leanchecker", m])
    names = ["NiuePay.TopControl.ThumbGate." + n for n in THEOREMS]
    (out/"ConditionAxioms.lean").write_text(
        "import ConditionObserved\n" + "".join("#print axioms " + k + "\n" for k in names))
    ledger = {}
    for line in invoke([*flags, "ConditionAxioms.lean"]).splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])",
                         line)
        require(m and m[1] not in ledger, "unexpected axiom report")
        ledger[m[1]] = m[2].split(", ") if m[2] else []
        require(set(ledger[m[1]]) <= {"propext", "Quot.sound", "Classical.choice"}, "extra axiom")
    require(list(ledger) == names, "proof ledger")
    wrong = ["holds 0 14 = holds 0 (field 0xd001)", "holds 4 14 = holds 4 (field 0xd101)",
             "differing = 0"]
    for i, claim in enumerate(wrong):
        name = f"BadGate{i}.lean"
        (out/name).write_text("import ConditionObserved\nopen NiuePay.TopControl.ThumbGate\n"
                              + "example : " + claim + " := by rfl\n")
        invoke([*flags, name], bad=True)
    for m in modules:
        (out/(m+".olean")).unlink()
    return {"version": version, "modules": modules, "axioms": ledger, "rejected": wrong}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("arm", "model", "runtime", "gmp", "lean-bin", "output"):
        parser.add_argument("--" + key, required=True, type=Path)
    parser.add_argument("--object", type=Path, help="Trusted object already built from this C source")
    parser.add_argument("--clang", type=Path, default=Path("/usr/bin/clang"))
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    copy_readers(out)
    src = {"fetch.sail", "instrs32.sail", "v8_base.sail"}
    fetch, base, instr = (checked(args.arm/"src"/k, ARM_INPUTS[k]).decode()
                          for k in ("fetch.sail", "v8_base.sail", "instrs32.sail"))
    model = checked(args.model, MODEL)
    index = c_index(model)
    c = {n: model[index["z"+n]].decode() for n in C_NAMES}
    require(b"enum zBranchType { zBranchType_DIRCALL, zBranchType_INDCALL, zBranchType_ERET, "
            b"zBranchType_DBGEXIT, zBranchType_RET, zBranchType_DIR, " in model and
            b"enum z__InstrEnc { z__A64, z__A32, z__T16, z__T32 };" in model, "enum values")
    setup_text, edges = setup(fetch, c)
    selection = dispatch(instr, c["__DecodeT16"])
    tables = values(fetch, base, instr, c)
    negatives = controls(fetch, base, instr, c, setup_text)
    (out/"ConditionSetup.lean").write_text(setup_text)
    write_json(out/"bindings.json", {"sources": {k: ARM_INPUTS[k] for k in src},
                                     "C": {k: digest(v.encode()) for k,v in c.items()},
                                     "fetch_links": edges, "dispatch": selection, "tables": tables})
    native = record(model, args.object, args.runtime, args.gmp.resolve(), args.clang.resolve(), out)
    del model
    raw = checked(out/"observations.txt", OBSERVED)
    (out/"ConditionObserved.lean").write_text(certificate(tables, raw))
    proof = kernel(out, args.lean_bin.resolve())
    result = {"native": native, "observations": OBSERVED, "proof": proof, "mutations": negatives,
              "reset_trials": 224, "instructions_per_reset": 13, "flag_combinations": 16,
              "conditions": 14, "words": 3584, "C_gate_paths": 7168, "disagreements": 112,
              "scope": "T16 B T1, condition 0 through 13, IT zero. Predicate and gate checks "
                       "exercise both truth outcomes. Reset observations use imm8=1 and PC=4096.",
              "files": {str(p.relative_to(out)): digest(p.read_bytes())
                        for p in sorted(out.rglob("*")) if p.is_file()}}
    write_json(out/"report.json", result)
    print("All 224 branch trials taken. 112 encoded predicates false, 29 theorems rechecked.")


if __name__ == "__main__":
    main()
