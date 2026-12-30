#!/usr/bin/env python3
"""Qualify the actual Sail compiler repair against the ARM wrapper sources."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import top_control as original
import top_variant_reader as live
from decode_syntax import flatten, require
from top_control import ABI, PREDICATES, PROCS, ControlReader, checked, digest, source, write_json

MODULES = original.depth_plan()["modules"]

HERE = Path(__file__).resolve().parent
FIXED = "296a03192944291f21b8619ef83c49e3a71a9bd6b17910c5a5c58c46a4d08b76"
PATCH = "6c9e91fb51b4d8d34e0276b745b00265fc7a5d2e7b26c239369287e7526d1e86"
ARITH = "c5c8cfc42b8c0fd139671a5b3a160f438c156ed84b4bb08b65b0708870f23a30"
DEPTH = "b8b7a417fd62196130b7885d390c21ef73906a381e605f5b764cd04cac78d4a9"
TRACE = "6d2134c6a027b078b74ab826be05755e624191f09041a58ee8feed86cc360f7d"
WIDTH_TRACE = "8286a839b43800b14281f0ac2bd4c090d6f60f0e329904ba46488287cdfcca10"


ROOT = HERE if (HERE/"core_binding.py").is_file() else HERE.parent
sys.path.insert(0, str(ROOT))
from core_binding import encoded, run_checker
sys.path.pop(0)
CLASSES = "reconciliation/exception_classes"


def class_program(body, name):
    """Project the classifier using the wrapper reader's statement syntax."""
    first, tail = body.split("  struct ztuple_z8z5izCz0z5bv1z9 ", 1)
    rd = ControlReader(first, True)
    head = rd.c_head()
    rd.take("{")
    require(rd.peek() == "__label__" and not rd.c_stmt(), "function labels")
    prefix = []
    while rd.peek() != "{":
        prefix.extend(rd.c_stmt())
    code = flatten(rd.block())
    try:
        ec = prefix[-2][1][2][0][1]
    except (IndexError, TypeError) as ex:
        raise ValueError("EC register") from ex
    blocks = []
    while rd.peek() == "{":
        env = {ec:("sail_int",("x",)), "zPSTATE.zEL":("uint64_t",("currentEL",))}
        if name == live.IL[1]:
            env.update({"ztarget_el":("uint64_t",("targetEL",)), "zfrom_32":("bool",("from32",))})
        else:
            env["zEL2"] = ("uint64_t", live.lit(2))
        expressions, _ = live.evaluate(flatten(rd.block()), env, ec)
        blocks.append(expressions)
    require(rd.peek() == "<end>", "unexpected adjustment")
    return [head, prefix, code, blocks, tail]


def failure_program(text):
    rd = ControlReader(text, True)
    head = rd.c_head()
    code = flatten(rd.block())
    require(rd.peek() == "<end>", "Unreachable always fails")
    return [head, code]


def class_tags(base, code, unreachable):
    return json.loads(run_checker(CLASSES, ["tags"],
                      [base.encode(), code, encoded(failure_program(unreachable))]))


def classify(name, tags, body, emitted):
    size = "64" if name == live.IL[1] else "32"
    text = encoded(class_program(body, name)) if emitted else body.encode()
    return json.loads(run_checker(CLASSES, ["c" if emitted else "sail", size], [encoded(tags), text]))


def classifiers(helpers, emitted, tags):
    return {name:{"sail":classify(name, tags[0], helpers[name[1:]], False),
                  "c":classify(name, tags[1], emitted[name], True)} for name in live.IL}


def class_controls(bodies, data, tags):
    edits = run_checker(CLASSES, ["edits"], [bodies[name].encode() for name in live.IL])
    results = {}
    for title, name, changed in json.loads(edits):
        try:
            result = classify(name, tags, changed, True)
        except ValueError as exc:
            results[title] = {"symbol": name, "reader_rejection": str(exc)}
        else:
            require(result != data[name]["c"], "undetected class mutation " + title)
            results[title] = {"symbol": name, "changed_control_or_data": True}
    return results


def copy_classes(out):
    shutil.copyfile(ROOT/"core_binding.py", out/"core_binding.py")
    shutil.copytree(ROOT/CLASSES/"src", out/CLASSES/"src")
    shutil.copyfile(ROOT/CLASSES/"Kamotsu.toml", out/CLASSES/"Kamotsu.toml")


def scalar(t):
    tag, *rest = t
    require(tag in ("lit", "x", "y", "valid", "from32", "width", "currentEL", "targetEL", "plus", "minus",
                    "trunc", "lt", "gt", "lteq", "eq", "choose"), "unexpected expression")
    if not rest:
        return "." + tag
    return "(." + tag + " " + " ".join(str(x) if type(x) == int else scalar(x)
                                        for x in rest) + ")"


class Trees(original.Trees):
    @staticmethod
    def render(node):
        if node[0] == "advance" and isinstance(node[1], tuple):
            require(node[1][0] == "runtime", "unknown increment")
            return f"Live.advance Live.emission {node[1][1]} n{node[2]}"
        return original.Trees.render(node)


def render(arithmetic, sail, emitted, classes):
    _, (_, _, (_, tag)), (_, yes), (_, no) = arithmetic["width"]
    _, (_, _, (_, _, (_, divisor))), (_, high), low = arithmetic["slice"]
    lines = ["import RuntimeClasses", "", "namespace NiuePay.TopControl",
             "set_option autoImplicit false", "", "def Live.emission : Live.Code where",
             f"  tag := {tag}", f"  yes := {yes}", f"  no := {no}",
             f"  division := {scalar(arithmetic['division'])}", f"  nextDivisor := {divisor}",
             f"  bounds := {scalar(arithmetic['bounds'])}", f"  high := {scalar(high)}",
             f"  low := {scalar(low)}", f"  il32 := {scalar(arithmetic['il32'])}",
             f"  il64 := {scalar(arithmetic['il64'])}", f"  legal := {scalar(arithmetic['legal'])}"]
    lines.append(run_checker(CLASSES, ["lean"], [encoded(classes)]).decode())
    # Give the independent extractions disjoint declaration names. The
    # comparison uses definitional equality in the kernel.
    for title, scope, program in (("freshSail", "SourceVersion", sail),
                                  ("patched", "GeneratedVersion", emitted)):
        dag = Trees()
        roots = {name: dag.intern(program[name]) for name in PROCS}
        lines += ["", "namespace " + scope]
        lines.extend(f"def n{i} : Tree := {dag.render(node)}" for i, node in enumerate(dag.nodes))
        lines += ["end " + scope, "", f"def {title} : Program"]
        lines.extend(f"  | .{PROCS[k]} => {scope}.n{idx}" for k, idx in roots.items())
    return "\n".join([*lines, "", "end NiuePay.TopControl", ""])


def compact(text):
    return re.sub(r"\s+", "", text)


def source_inputs(arm, runtime):
    src = {k: checked(arm/"src"/k, pin).decode() for k, pin in original.SOURCES.items()}
    src["arith.sail"] = checked(runtime/"arith.sail", ARITH).decode()
    wrappers = {k: source(src["elfmain.sail" if k == "step_model" else "fetch.sail"], k)
                for k in PROCS}
    more = {k: source(src["fetch.sail"], k) for k in ("NextInstrAddr", "ThisInstrLength")}
    for k in ("AArch32_ExceptionClass", "AArch64_ExceptionClass", "PC_read"):
        more[k] = source(src["v8_base.sail"], k)
    more["fdiv_int"] = source(src["arith.sail"], "fdiv_int")
    require(compact(more["PC_read"]) == "functionPC_read()={return(_PC)}", "getter")
    require(compact(more["ThisInstrLength"]) ==
            "functionThisInstrLength()={return(if__ThisInstrEnc==__T16then16else32)}",
            "source instruction width")
    require(compact(more["NextInstrAddr"]) ==
            "functionNextInstrAddrN={assert(constraint((0<='N-1&'N-1<64)));"
            "return((_PC+DIV(ThisInstrLength(),8))[N-1..0])}", "source next address")
    require("overload DIV = {ediv_nat, fdiv_int}" in src["prelude.sail"]
            and compact(more["fdiv_int"]) ==
            "functionfdiv_int(n:int,m:int)->int={ifn<0&m>0then{tdiv_int(n+1,m)-1}"
            "elseifn>0&m<0then{tdiv_int(n-1,m)-1}else{tdiv_int(n,m)}}", "signed DIV")
    for k in ("AArch32_ExceptionClass", "AArch64_ExceptionClass"):
        tail = ("il:bits(1)=undefined;ifil_is_validthen{"
                "il=ifThisInstrLength()==32then0b1else0b0}else{il=0b1};")
        if k.startswith("AArch64"):
            tail += "assert(from_32|il==0b1);"
        require(compact(more[k]).endswith(tail + "return((ec,il))}"), "source il suffix")
    return wrappers, more, src["prelude.sail"]


def c_inputs(code, index, prelude):
    wrappers, signatures = {}, {}
    for name, (result, types) in ABI.items():
        raw = code[index["z" + name]]
        head = raw.partition(b"\n")[0].decode()
        reader = ControlReader(head, True)
        got, callee, args = reader.c_head()
        require(got == result and callee == "z" + name and types == tuple(k for k, _ in args)
                and reader.peek() == "<end>", "C signature " + name)
        signatures[name] = head
        if name in PROCS:
            wrappers[name] = raw.decode()
    for name, tag in PREDICATES.items():
        original.predicate(name, tag, prelude, code[index["z" + name]].decode())
    require(b"enum z__InstrEnc { z__A64, z__A32, z__T16, z__T32 };" in code
            and b"enum zBranchType { zBranchType_DIRCALL, zBranchType_INDCALL, zBranchType_ERET, "
            b"zBranchType_DBGEXIT, zBranchType_RET, zBranchType_DIR, zBranchType_INDIR, "
            b"zBranchType_EXCEPTION, zBranchType_TMFAIL, zBranchType_RESET, zBranchType_UNKNOWN };" in code,
            "enum order")
    require(re.search(rb"\b(zcbz\d+) = z__A64;\s+end_function_\d+: ;\s+return \1;",
                      code[index["zundefined___InstrEnc"]]), "undefined encoding")
    eq = (b"static bool EQUAL(z__InstrEnc)(enum z__InstrEnc op1, enum z__InstrEnc op2) {\n"
          b"  return op1 == op2;\n}")
    require(code.count(eq) == 1, "enum equality implementation")
    more = {k: code[index[k]].decode() for k in (*live.SIGNATURES, *live.IL)}
    if "zPC_read(" in wrappers["__FetchInstr"]:
        more["zPC_read"] = code[index["zPC_read"]].decode()
        live.getter(more["zPC_read"], "zPC_read", "z_PC")
    return wrappers, more, signatures


def recover(s, c, more):
    arithmetic, stats = live.helpers(more)
    trees = {"sail": {}, "c": {}}
    for name in PROCS:
        trees["sail"][name], ss = original.lower(name, s[name], False)
        trees["c"][name], cs = live.lower(name, c[name])
        stats[name] = {"sail": ss, "c": cs}
    return arithmetic, trees, stats


def scratch(code, c, more):
    """Bind scratch ownership, storage and startup/teardown in the read bodies."""
    used = {}
    assigned = set()
    setup = code[code.index(b"\nvoid model_init(void)\n{"):]
    teardown = setup[setup.index(b"\nvoid model_fini(void)\n{"):]
    setup = setup[:setup.index(b"\n}\n")]
    teardown = teardown[:teardown.index(b"\n}\n")]
    for name, body in {**{"z" + k: v for k, v in c.items()}, **more}.items():
        resets = re.findall(r"RECREATE\((sail_int|lbits)\)\(&(zghz3\d+)\);", body)
        if not resets:
            continue
        owned = {reg: kind for kind, reg in resets}
        require(len(owned) == len(resets) and assigned.isdisjoint(owned), "aliased scratch " + name)
        assigned.update(owned)
        for prefix, op in (("startup_", "CREATE"), ("finish_", "KILL")):
            label = (prefix + name).encode()
            start = code.index(b"\nvoid " + label + b"(void)\n{")
            block = code[start:code.index(b"\n}\n", start)]
            items = re.findall(op + r"\((sail_int|lbits)\)\(&(zghz3\d+)\);", block.decode())
            require(all(items.count(pair) == 1 for pair in resets), "scratch lifecycle " + name)
            calls = setup if op == "CREATE" else teardown
            require(calls.count(b"\n  " + label + b"();") == 1, "lifecycle entry " + name)
        used[name] = owned
    declarations = {}
    for m in re.finditer(rb"\n(sail_int|lbits) (zghz3\d+);", code):
        key = m[2].decode()
        if key in assigned:
            require(key not in declarations, "repeated declaration " + key)
            declarations[key] = m[1].decode()
    require(declarations == {r: k for refs in used.values() for r, k in refs.items()},
            "scratch declarations")
    return used


def replace_one(text, pattern, replacement):
    result, count = re.subn(pattern, replacement, text, count=1)
    require(count == 1 and result != text, "inactive edit " + pattern)
    return result


def controls(c, more, arithmetic, trees, classes, tags):
    """Apply edits after hash binding. Retain mutated certificates for Lean."""
    instruction = "__InstructionExecute"
    cases = (
        ("wrong dynamic tag", "zThisInstrLength", r"z__T16", "z__T32"),
        ("folded width", "zThisInstrLength", r"INT64_C\(16\)", "INT64_C(32)"),
        ("division sign", "zfdiv_int", r"lt\(zn,", "gt(zn,"),
        ("division return", "zfdiv_int", r", zn, zm\);", ", zm, zn);"),
        ("next address guard", "zNextInstrAddr", r"INT64_C\(64\)", "INT64_C(63)"),
        ("next address width", "zNextInstrAddr", r"INT64_C\(8\)", "INT64_C(4)"),
        ("next slice", "zNextInstrAddr", r"sub_int\((\&zghz3\d+), zN,", r"add_int(\1, zN,"),
        ("invalid IL", live.IL[0], r"if \(zil_is_valid\)", "if (false)"),
        ("constant IL", live.IL[1], r"(eq_int\()(zghz3\d+), zghz3\d+(\);)", r"\1\2, \2\3"),
        ("IL return", live.IL[0], r"\.ztup1 = zil;", ".ztup1 = UINT64_C(0b1);"),
        ("IL assertion", live.IL[1], r"if \(zfrom_32\) \{\s+(\w+) = true;", r"if (zfrom_32) { \1 = false;"),
        ("PC divisor", instruction, r"INT64_C\(8\)", "INT64_C(4)"),
        ("PC stale read", instruction, r"(zThisInstrLength\(\&zghz3\d+, UNIT\);)",
         r"\1 z__ThisInstrEnc = z__A64;"),
        ("PC branch guard", instruction, r"not\(z__BranchTaken\)", "z__BranchTaken"),
        ("unmatched fallthrough", instruction, r"(have_exception = true;)\s+goto end_block_exception_\d+;", r"\1"),
        ("wrong callback", instruction, r"zSPEPostExecution\(", "zSPEPreExecution("),
        ("wrong dispatch", "ExecuteA64", r"(z__DecodeA64\(zghz3\d+, )zinstr\)", r"\1z_PC)"),
        ("changed ABI", "ExecuteT16", r"uint64_t zinstr", "int64_t zinstr"),
    )
    results, bad = {}, {}
    for label, name, pattern, replacement in cases:
        text = (more if name in more else c)[name]
        start = text.index("uint64_t zil;") if name in live.IL else 0
        changed = text[:start] + replace_one(text[start:], pattern, replacement)
        record = {"symbol": name, "before": digest(text.encode()), "after": digest(changed.encode())}
        try:
            if name in more:
                altered = live.helpers({**more, name: changed})[0]
                reference = arithmetic
            else:
                altered = live.lower(name, changed)[0]
                reference = trees["c"][name]
        except ValueError as exc:
            record["reader_rejection"] = str(exc)
        else:
            require(altered != reference, "undetected control " + label)
            record["changed_control_or_data"] = True
            if label == "division return":
                bad["BadDivision"] = (
                    "import RuntimeWidth\nopen NiuePay.TopControl.Live\n"
                    "def quotient : Expr := " + scalar(altered["division"]) + "\n"
                    "example : arithmetic {x := 32, y := 8} quotient = sailDivide 32 8 := by rfl\n")
            if label == "unmatched fallthrough":
                subset = render(arithmetic, trees["sail"], {**trees["c"], name: altered}, classes)
                bad["BadRethrow"] = (subset + "open NiuePay.TopControl\n"
                                     "example : patched .instruction = "
                                     "exposed freshSail .instruction := by rfl\n")
        results[label] = record
    require(len(bad) == 2, "missing semantic controls")
    results.update(class_controls(more, classes, tags[1]))
    return results, bad


def probes(code, index, signatures, runtime, gmp, clang, out):
    """Use the preserved wrapper callback ABI, then call the live helpers directly."""
    with tempfile.TemporaryDirectory(prefix="live-width-") as directory:
        work = Path(directory)
        model = work / "top_model.c"
        instrumentation = original.render_probe(code, index, signatures, model, repaired=True)
        for filename, pin in original.NEW_RUNTIME.items():
            (work / filename).write_bytes(checked(runtime / filename, pin))
        header = replace_one((HERE / "top_probe.h").read_text(), r"int main\(void\)",
                             "static int wrapper_probe(void)")
        header += '\n#include "top_variant_probe.h"\n'
        (work/"top_probe.h").write_text(header)
        shutil.copyfile(HERE/"top_variant_probe.h", work/"top_variant_probe.h")
        invoke = [str(clang), "-O0", "-w", "-DHAVE_SETCONFIG", "-I", str(gmp/"include"),
                  "-o", "probe", "top_model.c", "elf.c", "rts.c", "sail.c", "sail_failure.c",
                  "sail_config.c", "cJSON.c", "-L", str(gmp/"lib"), "-lgmp", "-lz"]
        instrumentation["header"] = header
        instrumentation["compile"] = invoke
        write_json(out/"instrumentation.json", instrumentation)
        subprocess.run(invoke, cwd=work, check=True)
        for filename, args in (("native.txt", []), ("live.txt", ["width"])):
            data = subprocess.run([str(work/"probe"), *args], cwd=work, capture_output=True)
            require(data.returncode == 0 and not data.stderr,
                    "probe " + filename + " status " + str(data.returncode)
                    + "\n" + repr(data.stderr[:300]) + "\n" + repr(data.stdout[-300:]))
            (out/filename).write_bytes(data.stdout)
        require(digest((out/"native.txt").read_bytes()) == TRACE, "wrapper observations changed")
        require(digest((out/"live.txt").read_bytes()) == WIDTH_TRACE, "helper observations changed")
        return {"callbacks": len(instrumentation["declarations"]), "runtime": original.NEW_RUNTIME,
                "instrumented": digest(model.read_bytes()), "wrapper_trace": TRACE,
                "width_trace": digest((out/"live.txt").read_bytes()),
                "compiler": subprocess.check_output([str(clang), "--version"], text=True).splitlines()[0]}


def witnesses(observed):
    """Convert every helper observation to an equality about the read-back C."""
    rows = iter(observed.splitlines())
    lines = ["import TopVariant", "namespace NiuePay.TopControl.Live",
             "set_option autoImplicit false", "set_option maxHeartbeats 4000000", ""]
    names = []

    def row(label, keys, count):
        op, *fields = next(rows).split()
        values = list(map(int, fields))
        require(op == label and values[:len(keys)] == list(keys)
                and len(values) == len(keys) + count, "unexpected native " + label + " row")
        return values[len(keys):]

    def theorem(name, statement):
        names.append("Live." + name)
        lines.append(f"theorem {name} : {statement} := by rfl")

    quotients = []
    for x in (-33, -32, -1, 0, 1, 16, 32, 33):
        for y in (-8, -3, -1, 1, 3, 8):
            q, = row("divide", (x, y), 1)
            quotients.append((x, y, q))
    for i, (x, y, value) in enumerate(quotients):
        theorem(f"native_division{i}", f"divide emission ({x}) ({y}) = ({value})")
    for enc in range(4):
        n, = row("width", (enc,), 1)
        theorem(f"native_width{enc}", f"length emission {enc} = {n}")
        for j, pc in enumerate((0, 2**63-1, 2**64-4, 2**64-1)):
            values = row("addresses", (enc, pc), 64)
            require(all(0 <= v < 2**n for n, v in enumerate(values, 1)), "address outside slice")
            expected = ", ".join("some " + str(v) for v in values)
            theorem(f"native_addresses{enc}_{j}",
                    f"(List.range 64).map (fun n => address emission {pc} {enc}"
                    f" (Int.ofNat (n+1))) =\n  [{expected}]")
        for valid in range(2):
            a, x = row("il32", (enc, valid), 2)
            b, y = row("il64", (enc, valid), 2)
            tag = 12 if valid else 0
            origin = str(bool(enc)).lower()
            args = f"⟨{enc}, {origin}, 0, 1⟩ {tag}"
            theorem(f"native_class32_{enc}_{valid}",
                    f"cClass32 emission cAArch32_ExceptionClass {args} = .ok {a} {x}")
            theorem(f"native_class64_{enc}_{valid}",
                    f"cClass64 emission cAArch64_ExceptionClass {args} = .ok {b} {y}")
    require(next(rows, None) is None, "trailing width observations")
    lines += ["", "end NiuePay.TopControl.Live", ""]
    return "\n".join(lines), names


CLAIMS = [
    "Live.offset_eval", "Live.advance_eval", "Live.width_eq", "Live.division_eq",
    "Live.step_eq", "Live.step_bytes", "Live.runtime_increment", "Live.bounds_eq",
    "Live.high_safe", "Live.address_eq", "Live.il32_eq", "Live.il64_eq",
    "Live.table32", "Live.table64", "Live.class32_eq", "Live.class64_eq", "same_sail",
    "patched_source", "patched_eq", "patched_corrected", "patched_ranked", "patched_unrestricted",
    "patched_dispatch", "patched_step", "Paths.patched_pending", "Paths.patched_thumb",
]


def kernel(lean, out, bad):
    """Rebuild all imports from text and check proof terms and negative controls."""
    probe, names = original.probe_witnesses((out/"native.txt").read_text(), repaired=True)
    require(probe.count("inspect corrected ") == len(names) == 11, "missing scripted probes")
    probe = probe.replace("import TopDepth", "import TopVariant").replace(
        "inspect corrected ", "inspect patched ")
    (out/"VariantProbe.lean").write_text(probe)
    bad["BadPayload"] = original.wrong_payload(probe)
    live_probe, live_names = witnesses((out/"live.txt").read_text())
    (out/"LiveProbe.lean").write_text(live_probe)
    modules = [*MODULES, "TopDepth", "RuntimeWidth", "RuntimeClasses", "RuntimeEmission",
               "TopVariant", "VariantProbe", "LiveProbe"]
    claims = ["NiuePay.TopControl." + x for x in CLAIMS + names + live_names]
    (out/"VariantAxioms.lean").write_text(
        "import VariantProbe\nimport LiveProbe\n"
        + "".join("#print axioms " + name + "\n" for name in claims))
    flags = ["lean", "-j1", "-s262144", "-M3000", "-DwarningAsError=true"]
    env = dict(os.environ, LEAN_PATH=str(out), LEAN_NUM_THREADS="1",
               PATH=str(lean)+os.pathsep+os.environ["PATH"])
    checks = []

    def execute(cmd, negative=False):
        result = subprocess.run([str(lean / cmd[0]), *cmd[1:]], cwd=out, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        checks.append({"command": cmd, "status": result.returncode, "output": result.stdout})
        write_json(out/"lean.json", checks)
        if negative:
            require(result.returncode > 0 and "Tactic \x60rfl\x60 failed" in result.stdout,
                    "expected a kernel rejection " + cmd[-1] + "\n" + result.stdout[:600])
        else:
            require(result.returncode == 0, "failed " + cmd[-1] + "\n" + result.stdout[:1200])
        return result.stdout

    version = execute(["lean", "--version"]).strip()
    for name in modules:
        execute([*flags, "-o", name + ".olean", name + ".lean"])
        execute(["leanchecker", name])
    ledger = {}
    for line in execute([*flags, "VariantAxioms.lean"]).splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])",
                         line)
        require(m and m[1] not in ledger, "unexpected proof output " + line)
        ledger[m[1]] = m[2].split(", ") if m[2] else []
        require(set(ledger[m[1]]) <= {"propext", "Quot.sound", "Classical.choice"},
                "unexpected axioms " + line)
    require(list(ledger) == claims, "incomplete proof ledger")
    for name, text in bad.items():
        (out/(name + ".lean")).write_text(text)
        execute([*flags, name + ".lean"], negative=True)
    for name in modules:
        (out/(name + ".olean")).unlink()
    return {"version": version, "modules": modules, "axioms": ledger, "negative": list(bad)}


def prepare(reference, out):
    for name, pin in MODULES.items():
        filename = name + ".lean"
        (out/filename).write_bytes(checked(reference/filename, pin))
    (out/"TopDepth.lean").write_bytes(checked(HERE/"TopDepth.lean", DEPTH))
    (out/"sail-runtime-reads.patch").write_bytes(checked(HERE/"sail-runtime-reads.patch", PATCH))
    original.copy_probes(out)
    for name in ("TopVariant.lean", "RuntimeWidth.lean", "RuntimeClasses.lean",
                 "decode_syntax.py", "top_reader.py",
                 "top_lower.py", "top_control.py", "top_depth.json", "top_probe.h",
                 "top_variant.py", "top_variant_reader.py", "top_variant_probe.h"):
        shutil.copyfile(HERE/name, out/name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("arm", "model", "runtime", "reference", "gmp", "lean-bin", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--clang", type=Path, default=Path("/usr/bin/clang"))
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    prepare(args.reference, out)
    copy_classes(out)
    s, source_helpers, prelude = source_inputs(args.arm, args.runtime)
    code = checked(args.model, FIXED)
    index = original.c_index(code)
    c, more, signatures = c_inputs(code, index, prelude)
    arithmetic, trees, stats = recover(s, c, more)
    base = checked(args.arm/"src"/"v8_base.sail", original.SOURCES["v8_base.sail"]).decode()
    tags = class_tags(base, code, code[index["zUnreachable"]].decode())
    classes = classifiers(source_helpers, more, tags)
    storage = scratch(code, c, more)
    inputs = {"sail": {**s, **source_helpers}, "c": {**{"z" + k: v for k, v in c.items()}, **more}}
    slices = {}
    for side, bodies in inputs.items():
        (out/side).mkdir()
        slices[side] = {}
        for name, text in bodies.items():
            raw = text.encode()
            (out/side/(name + "." + side)).write_bytes(raw)
            slices[side][name] = digest(raw)
    write_json(out/"bindings.json", {"slices": slices, "statistics": stats, "signatures": signatures,
                                     "scratch": storage, "predicates": PREDICATES})
    write_json(out/"trees.json", trees)
    write_json(out/"arithmetic.json", arithmetic)
    write_json(out/"classes.json", {"tags": tags, "classifiers": classes})
    (out/"RuntimeEmission.lean").write_text(render(arithmetic, trees["sail"], trees["c"], classes))
    edits, bad = controls(c, more, arithmetic, trees, classes, tags)
    write_json(out/"controls.json", edits)
    native = probes(code, index, signatures, args.runtime, args.gmp.resolve(), args.clang.resolve(), out)
    del code
    proof = kernel(args.lean_bin.resolve(), out, bad)
    report = {
        "model": FIXED, "compiler_patch": PATCH, "reference_modules": MODULES,
        "sources": {**original.SOURCES, "arith.sail": ARITH}, "wrappers": len(PROCS),
        "helpers": list(live.SIGNATURES), "classifiers": {k: len(v["c"][0]) for k, v in classes.items()},
        "definitions_indexed": len(index), "signatures": len(signatures),
        "scratch_bindings": sum(map(len, storage.values())), "control_edits": len(edits),
        "proof": proof, "native": native, "wrapper_trials": 11, "address_slices": 1024,
        "width_reads": 4, "signed_divisions": 48, "exception_results": 16,
        "scope": "Open execution of 14 wrappers, signed width helpers, exception classifiers and "
                 "pointwise dispatch composition. Runtime operations and the source readers "
                 "are trusted. Other callees remain parameters.",
        "files": {str(path.relative_to(out)): digest(path.read_bytes())
                  for path in sorted(out.rglob("*")) if path.is_file()},
    }
    write_json(out/"report.json", report)
    print(f"Rechecked {len(proof['axioms'])} theorems, {len(edits)} C edits and {len(bad)} "
          "negative Lean proofs. All 11 wrapper traces and 1,092 helper results matched.")


if __name__ == "__main__":
    main()
