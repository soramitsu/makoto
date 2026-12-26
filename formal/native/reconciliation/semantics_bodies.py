"""Prove five complete instruction bodies from their pinned LLVM text.

The image also holds the three SEVL decoders and every function they reach.
semantics_threaded.py checks the proofs about those. This run lowers all
functions again, compiles the proofs with warnings as errors,
checks them with leanchecker and requires altered bodies, altered Sail
clauses and malformed text to fail. It also compares the Lean interpreter
with compiled code on fixed and pseudorandom states of the bodies and decoders. That comparison
is a test of the interpreter. It is not part of the proof.
"""
import argparse
import gzip
import json
import os
from pathlib import Path
import random
import re
import subprocess
from tempfile import TemporaryDirectory

import semantics_image as image
from operand_proofs import HERE, check, digest, read, serialized, validate

MODULES = ("TrajectoryRefl", "SemanticsPending", "SemanticsMachine", "SemanticsImage", "SemanticsBodies")
AUDITED = ("SemanticsMachine", "SemanticsBodies")
MODEL = "74b5d1e22aca1a8baaeadbc633f640eac2c1a6bba1ddf7afcf3a1a37fca46014"
CELLS = [("zPSTATE", "zC"), ("zPSTATE", "zZ"), ("zPSTATE", "zV"), ("zPSTATE", "zN"),
         ("zPSTATE", "zEL"), ("zEL0", None), ("zPSTATE", "zPAN"), ("zEventRegister", None),
         ("z__currentCond", None)]
CLAUSES = {
    "instrs64.sail": ["""function execute_aarch64_instrs_integer_flags_cfinv () = {
    PSTATE.C = not_vec(PSTATE.C)
}
""", """function execute_aarch64_instrs_integer_flags_axflag () = {
    let n : bits(1) = 0b0;
    let z : bits(1) = PSTATE.Z | PSTATE.V;
    let c : bits(1) = PSTATE.C & not_vec(PSTATE.V);
    let v : bits(1) = 0b0;
    PSTATE.N = n;
    PSTATE.Z = z;
    PSTATE.C = c;
    PSTATE.V = v
}
""", """function execute_aarch64_instrs_integer_flags_xaflag () = {
    let n : bits(1) = not_vec(PSTATE.C) & not_vec(PSTATE.Z);
    let z : bits(1) = PSTATE.Z & PSTATE.C;
    let c : bits(1) = PSTATE.C | PSTATE.Z;
    let v : bits(1) = not_vec(PSTATE.C) & PSTATE.Z;
    PSTATE.N = n;
    PSTATE.Z = z;
    PSTATE.C = c;
    PSTATE.V = v
}
"""],
    "instrs32.sail": ["""function execute_aarch32_instrs_SETPAN_Op_A_txt value_name = {
    if PSTATE.EL != EL0 then {
        PSTATE.PAN = value_name
    };
    ()
}
""", """function execute_aarch32_instrs_SEVL_Op_A_txt () = {
    SendEventLocal()
}
""", """function decode_aarch32_instrs_SEVL_A1enc_A_txt cond = {
    if ConditionPassed() then {
        assert(cond != 0b1111);
        execute_aarch32_instrs_SEVL_Op_A_txt()
    };
    ()
}
""", """function decode_aarch32_instrs_SEVL_T1enc_A_txt () = {
    if ConditionPassed() then {
        execute_aarch32_instrs_SEVL_Op_A_txt()
    };
    ()
}
""", """function decode_aarch32_instrs_SEVL_T2enc_A_txt () = {
    if ConditionPassed() then {
        execute_aarch32_instrs_SEVL_Op_A_txt()
    };
    ()
}
"""],
    "fetch.sail": ["""function AArch32_CurrentCond () = {
    return(__currentCond)
}
"""],
    "v8_base.sail": ["""function ConditionPassed () = {
    return(ConditionHolds(AArch32_CurrentCond()))
}
""", "register __currentCond : bits(4)\n", "register EventRegister : bits(1)\n",
                     "let EL0 : bits(2) = 0b00\n", """function SendEventLocal () = {
    EventRegister = 0b1;
    return()
}
"""],
}
PSTATE = "getelementptr inbounds nuw (%struct.zProcState, ptr @zPSTATE, i32 0, i32 "
# Function, original text, changed text, first theorem that must fail.
BODIES = (
    ("cfinv", "xor i64 %7, -1", "xor i64 %7, 0", "cfinv_cells"),
    ("cfinv", "and i64 %8, 1", "and i64 %8, 3", "cfinv_cells"),
    ("axflag", "or i64 %19, %20", "xor i64 %19, %20", "axflag_cells"),
    ("axflag", "  store i64 %33, ptr " + PSTATE + "28), align 8\n", "", "axflag_cells"),
    ("xaflag", "and i64 %49, %50", "or i64 %49, %50", "xaflag_cells"),
    ("SETPAN", "label %15, label %17", "label %17, label %15", "setpan_open"),
    ("SETPAN", "store i64 %16, ptr", "store i64 1, ptr", "compared_other"),
    ("zSendEventLocal", "store i64 1, ptr", "store i64 0, ptr", "sevl_cells"),
    ("SEVL", "store i32 %0, ptr %3, align 4", "store i32 %0, ptr null, align 4", None),
)
PROOFS = (
    ("SemanticsBodies", "with c := ~~~s.c}", "with c := s.c}", "cfinv"),
    ("SemanticsBodies", "let v := ~~~s.c &&& s.z", "let v := s.c &&& s.z", "xaflag"),
    ("SemanticsBodies", "if s.el ≠ Sail.EL0 then", "if s.el = Sail.EL0 then", "setpan"),
    ("SemanticsBodies", "Writes [6] l h k)", "Writes [] l h k)", "setpan"),
    ("SemanticsBodies", "(e = .aborted ∨ Refused l limit e) := by", "e = .aborted := by", "aborts"),
    ("SemanticsMachine", "(c.ty = .i1 → join bs < 2)", "True", "loads"),
    ("SemanticsMachine", "a % n == 0 && (l", "(l", "loads"),
    ("SemanticsMachine", "regions : ∀ p ∈ l.regions, p.base + p.size ≤ base ∨ base + 8*limit ≤ p.base",
     "regions : True", "allocs"),
    ("SemanticsMachine", "release n s := {s with live := s.live.filter (fun x => x.1 < n)}",
     "release n s := {s with live := s.live.filter (fun x => x.1 + 1 < n)}", "releases"),
)
MALFORMED = (
    ("cfinv", "store i64 %9, ptr", "store volatile i64 %9, ptr"),
    ("cfinv", "load i64, ptr %5, align 8", "load i64, ptr %5, align 4"),
    ("cfinv", "br label %10", "br label %11"),
    ("SETPAN", "icmp ne i64", "icmp ugt i64"),
    ("SETPAN", "zext i1 %11 to i8", "sext i1 %11 to i8"),
    ("SEVL", "call i32 @zSendEventLocal(i32 noundef 0)", "call i32 @zSendEventLocal(i64 noundef 0)"),
    ("SEVL", "@zSendEventLocal(", "@zsail_unknown("),
    (image.DECODERS[0], "ptr noundef @.str.", "ptr noundef @.str.9"),
    ("sail_assert", "@exit(i32 noundef 1)", "@exit(i32 noundef 0)"),
    ("safe_rshift", "icmp uge i64", "icmp sge i64"),
)


def module(name):
    return read(HERE/(name+".lean"), 1 << 20).decode()


def model(path):
    text = path.read_bytes()
    check(digest(text) == MODEL, "generated C digest")
    text = text.decode()
    start = text.index("\nstruct zProcState {\n")
    fields = re.findall(r"^  uint64_t (\w+);$", text[start:text.index("\n};", start)], re.M)
    check(len(fields) == 32, "structure fields")
    check(len(re.findall(r"\bzEL0 = ", text)) == 1 and
          re.search(r"  uint64_t (zgsz\d+);\n  \1 = UINT64_C\(0b00\);\n  zEL0 = \1;\n", text),
          "EL0 initializer")
    return fields


def clauses(folder):
    for name, rows in CLAUSES.items():
        text = (folder/name).read_text()
        for row in rows:
            check(text.count("\n"+row) == 1, "Sail clause "+row.splitlines()[0])


def layout(summary, fields):
    offsets = []
    for symbol, field in CELLS:
        k = [s[0] for s in summary["symbols"]].index(symbol)
        offsets.append((k, 8*fields.index(field) if field else 0, "i64"))
    check(summary["cells"] == offsets, "register layout")


def listings(folder):
    """The pinned listing of the model and of the runtime helpers."""
    def load(name, want):
        raw = gzip.decompress((folder/"ir"/(name+".ll.gz")).read_bytes())
        check(digest(raw) == want, "LLVM digest "+name)
        return raw.decode()
    return load("armv9", image.LL), {n: load(n, want) for n, want in image.RUNTIME.items()}


def change(texts, function, left, right):
    """Edit one function of the model or of the runtime."""
    text, runtime = texts
    if function in image.HELPERS:
        name = image.HELPERS[function]
        body = image.functions(runtime[name])[function]
        check(left in body, "missing control "+left)
        return text, runtime | {name: runtime[name].replace(body, body.replace(left, right, 1))}
    names = [n for n in image.functions(text) if function in n and
             (n in image.TARGETS or n == function)]
    check(len(names) == 1, "control function "+function)
    body = image.functions(text)[names[0]]
    check(left in body, "missing control "+left)
    return text.replace(body, body.replace(left, right, 1)), runtime


def cut(text, names, rows=()):
    """The named functions with the given and their own top-level lines, unchanged."""
    found = image.functions(text)
    names = [n for n in names if n in found]
    code = "\n".join(found[n] for n in names)
    head = [r for r in text.splitlines() if r.startswith("target ")]
    for row in rows:
        head += re.findall(r"^%s = [^\n]*$" % re.escape(row), text, re.M)
    for g in sorted(set(re.findall(r" (#\d+)(?: \{)?$", code, re.M))):
        head += re.findall(r"^attributes %s = [^\n]*$" % g, text, re.M)
    for name in sorted(set(re.findall(r"@([\w.]+)\(", code)) - set(names)):
        head += re.findall(r"^declare [^\n]*@%s\([^\n]*$" % re.escape(name), text, re.M)
    return "\n".join(head)+"\n\n"+code


def narrow(texts, summary):
    text, runtime = texts
    rows = ["%struct.zProcState"]+["@"+s for s, _ in summary["symbols"]]+summary["strings"]
    return cut(text, summary["functions"], rows), {
        n: cut(t, [f for f in summary["functions"] if image.HELPERS.get(f) == n], ("@__stderrp", "@.str.1"))
        for n, t in runtime.items()}


class Lean:
    def __init__(self, root, prefix):
        self.root, self.prefix = root, prefix.resolve()
        self.env = dict(os.environ, LEAN_PATH=str(root), LEAN_NUM_THREADS="2",
                        PATH=str(self.prefix/"bin")+":/usr/bin:/bin")

    def run(self, tool, *args):
        return subprocess.run([self.prefix/"bin"/tool, *args], cwd=self.root, env=self.env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    def build(self, name, text):
        (self.root/(name+".lean")).write_text(text)
        return self.run("lean", "-j1", "-DwarningAsError=true", "-o", name+".olean", name+".lean")

    def good(self, name, text):
        r = self.build(name, text)
        check(r.returncode == 0, name+"\n"+r.stdout[:2000])
        k = self.run("leanchecker", name)
        check(k.returncode == 0, "kernel replay "+name+"\n"+k.stdout[:2000])
        return r.stdout

    def bad(self, name, text, theorem):
        r = self.build(name, text)
        errors = re.findall(r"^%s\.lean:(\d+):\d+: error" % name, r.stdout, re.M)
        check(r.returncode and errors, "accepted change for "+theorem)
        line = int(errors[0])
        above = re.findall(r"^theorem (\w+)", "\n".join(text.splitlines()[:line]), re.M)
        check(above and above[-1] == theorem, "failure in %s, expected %s\n%s" %
              (above[-1:], theorem, r.stdout[:1500]))


def rejections(lean, texts, source):
    for function, left, right in MALFORMED:
        try:
            image.lower(*change(texts, function, left, right))
        except image.Reject as e:
            print("Reader rejected", function, "-", str(e)[:70], flush=True)
        else:
            check(False, "reader accepted "+right)
    proofs = module("SemanticsBodies")
    for function, left, right, theorem in BODIES:
        changed = change(texts, function, left, right)
        if theorem is None:
            try:
                image.lower(*changed)
            except image.Reject:
                print("Reader rejected a changed target in", function, flush=True)
                continue
            check(False, "reader accepted "+right)
        lean.good("SemanticsImage", image.lower(*changed)[0])
        lean.bad("SemanticsBodies", proofs, theorem)
        print("Changed body rejected by", theorem, flush=True)
    lean.good("SemanticsImage", source)
    for name, left, right, theorem in PROOFS:
        original = module(name)
        check(left in original, "missing control "+left)
        at = original.index(left) if theorem != "setpan" or "Writes" not in left else \
            original.index(left, original.index("theorem setpan "))
        lean.bad(name, original[:at]+right+original[at+len(left):], theorem)
        print("Changed statement rejected by", theorem, flush=True)
    for name in ("SemanticsMachine", "SemanticsImage", "SemanticsBodies"):
        lean.good(name, source if name == "SemanticsImage" else module(name))


CASES = """import SemanticsBodies
open NiuePay.SemanticsMachine NiuePay.SemanticsImage NiuePay.SemanticsBodies
def layout : Layout := sample
def names := [Cfinv,Axflag,Xaflag,Setpan,Sevl]
def decoders := ["zdecode_aarch32_instrs_SEVL_A1enc_A_txt","zdecode_aarch32_instrs_SEVL_T1enc_A_txt",
  "zdecode_aarch32_instrs_SEVL_T2enc_A_txt"]
def words (s : String) : List Word := (s.splitOn " ").map (fun x => BitVec.ofNat 64 x.toNat!)
def step (s : String) : String :=
  match words s with
  | f::x::xs =>
    let h := putWords (fun _ => some 0) ((List.range 9).zipWith (fun i x => (layout.place i,x)) xs)
    match invoke (bytes layout) (program (fun _ => 4096)) 40 5 ((names ++ decoders).getD f.toNat "") [x] ⟨h,[],0⟩ with
    | .ok (v,s) => " ".intercalate ((v::(List.range 9).map (fun i => read s.heap (layout.place i) 8)).map
        (fun w => toString w.toNat))
    | .error .aborted => "aborted"
    | .error e => reprStr e
  | _ => "empty"
partial def loop (i o : IO.FS.Stream) : IO Unit := do
  let s ← i.getLine
  if s.isEmpty then return
  o.putStrLn (step s.trimAscii.toString)
  loop i o
def main : IO Unit := do loop (← IO.getStdin) (← IO.getStdout)
"""


def native(fields, summary):
    names = image.TARGETS+image.DECODERS
    check(names == summary["functions"][:len(names)], "function order")
    protos = "".join("int %s(%s);\n" % (n, "unsigned long long" if "SETPAN" in n or "A1enc" in n else "int")
                     for n in names)
    calls = "".join("    case %d: r = %s(x); break;\n" % (i, n) for i, n in enumerate(names))
    place = ["zPSTATE[%d]" % fields.index(f) if f else s for s, f in CELLS]
    n = len(CELLS)
    # A failed Sail assertion calls exit(1), so each decoder runs in a child.
    return ("#include <stdio.h>\n#include <unistd.h>\n#include <sys/wait.h>\n"
            "extern unsigned long long zPSTATE[32], zEL0, zEventRegister, z__currentCond;\n" + protos +
            "int main(void) { unsigned long long f, x, c[%d]; int r, child;\n" % n +
            '  while (scanf("%llu %llu", &f, &x) == 2) {\n'
            '    for (int i = 0; i < ' + str(n) + '; i++) if (scanf("%llu", c+i) != 1) return 2;\n' +
            "    for (int i = 0; i < 32; i++) zPSTATE[i] = 0xa5a5a5a5a5a5a500ull+i;\n" +
            "".join("    %s = c[%d];\n" % (p, i) for i, p in enumerate(place)) +
            "    child = f >= %d;\n" % len(image.TARGETS) +
            "    if (child) { int s; fflush(stdout); pid_t p = fork(); if (p < 0) return 5;\n"
            "      if (p) { if (waitpid(p, &s, 0) != p || !WIFEXITED(s) || WEXITSTATUS(s) > 1) return 6;\n"
            '        if (WEXITSTATUS(s)) printf("aborted\\n");\n        continue; } }\n'
            "    switch (f) {\n" + calls + "    default: return 3; }\n"
            '    printf("%u", (unsigned)r);\n' +
            "".join('    printf(" %%llu", %s);\n' % p for p in place) +
            '    printf("\\n");\n' +
            "    for (int i = 0; i < 32; i++) if (" +
            " && ".join("i != %d" % fields.index(f) for _, f in CELLS if f) +
            ") if (zPSTATE[i] != 0xa5a5a5a5a5a5a500ull+i) return 4;\n"
            "    if (child) { fflush(stdout); _exit(0); }\n  }\n  return 0; }\n")


def inputs():
    rows, rng = [], random.Random(20261222)
    for f in range(5):
        for bits in range(1 << 6):
            b = [bits >> i & 1 for i in range(6)]
            rows.append([f, b[5], b[0], b[1], b[2], b[3], (bits*7) & 3, 0, b[4], b[5], bits & 15])
        for _ in range(200):
            rows.append([f]+[rng.choice((rng.getrandbits(64), rng.getrandbits(2), 2**64-1, 0)) for _ in range(10)])
            if rng.random() < .3:
                rows[-1][7] = rows[-1][6]
    # Every flag and condition value. The other registers are arbitrary words.
    for f, operands in ((5, (15, None)), (6, (None,)), (7, (None,))):
        for i in range(256):
            for x in operands:
                rows.append([f, rng.randrange(15) if x is None else x, i >> 1 & 1, i >> 2 & 1, i & 1, i >> 3 & 1] +
                            [rng.getrandbits(64) for _ in range(4)]+[i >> 4])
    return "".join(" ".join(map(str, r))+"\n" for r in rows)


def conform(lean, small, fields, summary, cc):
    text, runtime = small
    (lean.root/"bodies.ll").write_text(text)
    for name, listing in runtime.items():
        (lean.root/(name+".ll")).write_text(listing)
    (lean.root/"native.c").write_text(native(fields, summary))
    subprocess.run([cc, "-O0", "-w", "native.c", "bodies.ll", *(n+".ll" for n in runtime), "-o", "native"], cwd=lean.root, check=True)
    rows = inputs()
    real = subprocess.run([lean.root/"native"], input=rows, text=True, capture_output=True)
    check(real.returncode == 0, "native bodies %d" % real.returncode)
    # Each stop prints the source span that the Sail path model gives it.
    stops = real.stdout.splitlines().count("aborted")
    check(stops and real.stderr == "Assertion failed: src/instrs32.sail:43243.29-43243.30\n"*stops,
          "assertion messages")
    (lean.root/"Cases.lean").write_text(CASES)
    r = subprocess.run([lean.prefix/"bin/lean", "--run", "Cases.lean"], cwd=lean.root, env=lean.env,
                       input=rows, text=True, capture_output=True)
    check(r.returncode == 0, "interpreter\n"+r.stderr[:1000]+r.stdout[:300])
    # The C harness prints the 32-bit result, which is zero in every case.
    check(real.stdout == r.stdout, "native and Lean bodies differ")
    count = len(rows.splitlines())
    check(len(real.stdout.splitlines()) == count, "case count")
    print("Matched compiled and interpreted code on", count, "states with", stops, "stops.", flush=True)
    return {"cases": count, "stops": stops, "inputs": digest(rows.encode()), "outputs": digest(real.stdout.encode())}


def report(source, summary, logs, native_result):
    files = {n: module(n) for n in AUDITED}
    claims = validate(files, {n: logs[n] for n in AUDITED})
    return serialized({"modules": {n: digest((source if n == "SemanticsImage" else module(n)).encode())
                                   for n in MODULES},
                       "logs": logs, "claims": claims, "summary": summary, "native": native_result,
                       "controls": [len(MALFORMED), len(BODIES), len(PROOFS)],
                       "driver": digest(read(Path(__file__), 1 << 20))})


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--semantics", type=Path, required=True)
    p.add_argument("--model", type=Path, required=True)
    p.add_argument("--sail", type=Path, required=True)
    p.add_argument("--lean", type=Path)
    p.add_argument("--cc", default="/usr/bin/clang")
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path)
    mode.add_argument("--archive", type=Path)
    a = p.parse_args()
    check(bool(a.lean) == bool(a.out), "use --lean with --out")
    texts, fields = listings(a.semantics), model(a.model)
    clauses(a.sail)
    source, summary = image.lower(*texts)
    layout(summary, fields)
    summary = json.loads(json.dumps(summary))
    print("Matched the LLVM bodies, C layout and Sail clauses.", flush=True)
    if a.archive:
        old = read(a.archive/"report.json", 1 << 20)
        value = json.loads(old)
        check(report(source, summary, value["logs"], value["native"]) == old, "changed report")
        check(read(a.archive/"SemanticsImage.lean", 1 << 20) == source.encode(), "changed image")
        print("Matched", value["claims"], "proof records", digest(old))
        return
    with TemporaryDirectory() as tmp:
        lean = Lean(Path(tmp).resolve(), a.lean)
        logs = {n: lean.good(n, source if n == "SemanticsImage" else module(n)) for n in MODULES}
        validate({n: module(n) for n in AUDITED}, {n: logs[n] for n in AUDITED})
        print("Compiled and kernel-checked", len(logs), "modules.", flush=True)
        # The test and the controls use the extracted functions, which lower to the same data.
        small = narrow(texts, summary)
        check(image.lower(*small)[0] == source, "extracted functions")
        result = conform(lean, small, fields, summary, a.cc)
        rejections(lean, small, source)
    data = report(source, summary, logs, result)
    a.out.mkdir(parents=True)
    (a.out/"report.json").write_bytes(data)
    (a.out/"SemanticsImage.lean").write_text(source)
    print("Report", digest(data))


if __name__ == "__main__":
    main()
