"""Prove the CFINV, AXFLAG, XAFLAG and SETPAN decoders from their LLVM text.

This run lowers the five decoders and every function they reach, compiles the
proofs with warnings as errors, checks them with leanchecker and requires
altered functions, altered statements and malformed text to fail. It also
compares the Lean interpreter with compiled code that uses the real GMP and
the real allocator. That comparison is a test of the model. It is not part of
the proof.

`--out` first rebuilds the modules below InnerEntry and compares each
transcript with the recorded report. `--closure` accepts their compiled form
for repeated work on the new modules. Such a run writes no report.
"""
import argparse
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

import semantics_bodies as bodies
import semantics_link as link
from operand_proofs import HERE, check, digest, read, serialized

FLAG = "zdecode_%s_aarch64_instrs_integer_flags_%s"
DECODERS = [FLAG % (k, k) for k in ("cfinv", "axflag", "xaflag")]
DECODERS += ["zdecode_aarch32_instrs_SETPAN_%senc_A_txt" % k for k in ("A1", "T1")]
SAIL = ("safe_rshift", "kill_sail_string", "copy_sail_string", "create_sail_string", "sail_int_get_ui",
        "convert_sail_int_of_mach_int", "recreate_sail_int", "sail_free", "sail_malloc")
HELPERS = {n: "sail.c" for n in SAIL} | {"sail_assert": "sail_failure.c"}
# Library functions that the block memory and the byte memory define.
OUTSIDE = ("free", "malloc", "realloc", "strlen", "__strcpy_chk", "llvm.objectsize.i64.p0",
           "__gmpz_set_ui", "__gmpz_set_si", "__gmpz_get_ui")
# The native reader that lowers the image.
READER = tuple("semantics_images/src/%s.mkt" % n for n in ("image", "listing", "main", "scan"))
IMAGE = "SemanticsFlagImage"
NEW = ("SemanticsFlagMachine", "SemanticsFlagMemory", "SemanticsFlagSimulation", IMAGE, "SemanticsFlagHeap",
       "SemanticsFlagInstance", "SemanticsFlagQuick", "SemanticsFlagRuns", "SemanticsFlagThumb",
       "SemanticsFlagResult", "SemanticsFlagBlocks", "SemanticsFlagDecoder")
# Modules of definitions have no axiom audit.
PLAIN = ("SemanticsFlagMachine", "SemanticsFlagMemory", IMAGE)
AUDITED = tuple(n for n in NEW if n not in PLAIN)
# Checked by semantics_bodies.py and by runtime_mixed.py.
EARLIER = ("TrajectoryRefl", "SemanticsMachine", "SemanticsImage", "SemanticsBodies")
CONTRACTS = "RuntimeMixedModel"
BODIES = ("report.json", "SemanticsImage.lean")
ROOTS = ("InnerEntry", "SemanticsPending")

DECODE = """function decode_%s CRm = {
    if not_bool(%s()) then {
        throw(Error_Undefined())
    };
    execute_%s()
}
"""
SETPAN = """function decode_aarch32_instrs_SETPAN_%senc_A_txt imm1 = {
%s    if not_bool(HavePANExt()) then {
        throw(Error_Undefined())
    };
    let value_name : bits(1) = imm1;
    execute_aarch32_instrs_SETPAN_Op_A_txt(value_name)
}
"""
HAVE = """function %s () = {
    return(IsFeatureImplemented(%s))
}
"""
CLAUSES = {
    "instrs64.sail": [DECODE % ("%s_aarch64_instrs_integer_flags_%s" % (k, k), f, "aarch64_instrs_integer_flags_"+k)
                      for k, f in (("cfinv", "HaveFlagManipulateExt"), ("axflag", "HaveFlagFormatExt"),
                                   ("xaflag", "HaveFlagFormatExt"))],
    "instrs32.sail": [SETPAN % ("A1", ""), SETPAN % ("T1", """    if InITBlock() then {
        throw(Error_Unpredictable())
    };
""")],
    "v8_base.sail": [HAVE % row for row in (("HaveFlagManipulateExt", "FEAT_FlagM"),
                                            ("HaveFlagFormatExt", "FEAT_FlagM2"), ("HavePANExt", "FEAT_PAN"))]+[
        """function IsFeatureImplemented feat = {
    return(FeatureImpl[num_of_Feature(feat)])
}
""", """function InITBlock () = {
    if CurrentInstrSet() == InstrSet_T32 then {
        return(PSTATE.IT[3 .. 0] != 0b0000)
    } else {
        return(false)
    }
}
""", """function CurrentInstrSet () = {
    result : InstrSet = undefined;
    if UsingAArch32() then {
        result = if PSTATE.T == 0b0 then InstrSet_A32 else InstrSet_T32
    } else {
        result = InstrSet_A64
    };
    return(result)
}
""", """function UsingAArch32 () = {
    let aarch32 : bool = PSTATE.nRW == 0b1;
    if not_bool(HaveAArch32()) then {
        assert(not_bool(aarch32))
    };
    if not_bool(HaveAArch64()) then {
        assert(aarch32)
    };
    return(aarch32)
}
"""]}
# The numbers of the features and of the exceptions in the generated C.
ENUMS = {
    "zFeature": {"zFEAT_AA64EL0": 4, "zFEAT_AA64EL1": 5, "zFEAT_AA64EL2": 6, "zFEAT_AA64EL3": 7, "zFEAT_PAN": 51,
                 "zFEAT_FlagM": 108, "zFEAT_FlagM2": 131},
    "kind_zexception": {"Kind_zError_ConstrainedUnpredictable": 0, "Kind_zError_ExceptionTaken": 1,
                        "Kind_zError_ImplementationDefined": 2, "Kind_zError_ReservedEncoding": 3,
                        "Kind_zError_SError": 4, "Kind_zError_See": 5, "Kind_zError_Undefined": 6,
                        "Kind_zError_Unpredictable": 7}}
CELLS = {9: "current_exception", 10: "have_exception", 11: "throw_location", 19: "zghz3561", 20: "zFeatureImpl"}
FIELDS = {18: "zIT", 21: "zT", 22: "znRW"}

# Library functions that would extend the result to more decoders, in the
# order of the counts that `census` reports.
LIBRARY = (
    ("bits and memory", """__assert_rtn __gmpz_add __gmpz_and __gmpz_clrbit __gmpz_cmp __gmpz_get_si __gmpz_mul_2exp
     __gmpz_set __gmpz_setbit __gmpz_sub __gmpz_sub_ui __gmpz_tstbit llvm.abs.i32 llvm.memcpy.p0.p0.i64
     llvm.memset.p0.i64"""),
    ("division and text", """__gmpz_cdiv_q __gmpz_clear __gmpz_combit __gmpz_fdiv_q __gmpz_fdiv_q_2exp __gmpz_init
     __gmpz_init_set_ui __gmpz_mod __gmpz_mul __gmpz_neg __gmpz_pow_ui __gmpz_tdiv_q __strcat_chk printf strcmp"""),
    ("the emulator's memory", """__gmpz_add_ui __gmpz_init_set __gmpz_ior __gmpz_out_str __gmpz_tdiv_q_2exp
     emulator_read_mem emulator_read_mem_exclusive emulator_read_mem_ifetch emulator_read_tag emulator_write_mem
     emulator_write_mem_exclusive emulator_write_tag fflush fputc putchar"""),
    ("xor", "__gmpz_xor"),
    ("rationals", """__gmp_sscanf __gmpq_add __gmpq_canonicalize __gmpq_clear __gmpq_cmp __gmpq_div __gmpq_init __gmpq_inv
     __gmpq_mul __gmpq_neg __gmpq_set __gmpq_set_ui __gmpq_set_z __gmpq_sub __gmpz_ui_pow_ui llvm.abs.i64"""),
    ("abs", "__gmpz_abs"), ("set_str", "__gmpz_set_str"), ("rational abs", "__gmpq_abs"),
    ("rational parts", "__gmpq_div_2exp __gmpq_set_den __gmpq_set_num __gmpq_swap __gmpz_sqrt"))

# Function, original text, changed text.
MALFORMED = (
    ("zdecode_cfinv_aarch64_instrs_integer_flags_cfinv", "call zeroext i1 @zHaveFlagManipulateExt(i32 noundef 0)",
     "call zeroext i1 @zHaveFlagManipulateExt(i64 noundef 0)"),
    ("zdecode_cfinv_aarch64_instrs_integer_flags_cfinv", "load [2 x i64], ptr", "load [3 x i64], ptr"),
    ("zdecode_cfinv_aarch64_instrs_integer_flags_cfinv", "store i8 1, ptr @have_exception, align 1",
     "store volatile i8 1, ptr @have_exception, align 1"),
    ("zError_Undefined", "%struct.zexception, ptr %5, i32 0, i32 0", "%struct.zexception, ptr %5, i32 0, i32 2"),
    ("zError_Undefined", "getelementptr inbounds nuw", "getelementptr"),
    ("copy_zexception", "store [2 x i64] %1, ptr %3, align 8", "store [2 x i64] %1, ptr %3, align 4"),
    ("vector_access_zz5vecz8z5boolz9", "getelementptr inbounds i8", "getelementptr i8"),
    ("copy_sail_string", "@realloc(ptr noundef %9, i64 noundef %11)", "@reallocf(ptr noundef %9, i64 noundef %11)"),
    ("copy_sail_string", "@strlen(ptr noundef %6)", "@strlen(i64 noundef %6)"),
    ("convert_sail_int_of_mach_int", "@__gmpz_set_si(", "@__gmpz_set("),
    ("sail_assert", "@exit(i32 noundef 1)", "@exit(i32 noundef 0)"),
)
CFINV, _, _, _, SETPAN_T1 = DECODERS
SIM, MEM = "SemanticsFlagSimulation", "SemanticsFlagMemory"
# Function, original text, changed text, module and first theorem that must fail.
IMAGES = (
    (CFINV, "br i1 %16, label %17, label %21", "br i1 %16, label %21, label %17", "SemanticsFlagRuns", "cfinv_on"),
    ("zHaveFlagManipulateExt", "i32 noundef 108", "i32 noundef 109", "SemanticsFlagRuns", "cfinv_on"),
    ("zexecute_aarch32_instrs_SETPAN_Op_A_txt", "icmp ne i64", "icmp eq i64", "SemanticsFlagRuns", "a1_on"),
    ("zError_Undefined", "store i32 6, ptr", "store i32 7, ptr", "SemanticsFlagRuns", "cfinv_off"),
    (CFINV, "store i8 1, ptr @have_exception", "store i8 0, ptr @have_exception", "SemanticsFlagRuns", "cfinv_off"),
    ("copy_zexception", "%8 = icmp eq i32 %7, 2", "%8 = icmp eq i32 %7, 3", "SemanticsFlagRuns", "cfinv_off"),
    ("copy_sail_string", "add i64 %10, 1", "add i64 %10, 2", "SemanticsFlagRuns", "cfinv_off"),
    ("zUsingAArch32", "icmp eq i64 %13, 1", "icmp eq i64 %13, 0", "SemanticsFlagThumb", "inside"),
    ("zInITBlock", "i64 noundef 60", "i64 noundef 61", "SemanticsFlagThumb", "inside"),
    ("zError_Unpredictable", "store i32 7, ptr", "store i32 6, ptr", "SemanticsFlagThumb", "unpredictable"),
)
# Changed module, original text, changed text, module and first theorem that must fail.
MUTATIONS = (
    (MEM, "if valid l s 1 a (k+1) then .ok k else", "if valid l s 1 a (k+1) then .ok (k+1) else", SIM, "strlens"),
    (MEM, ".ok (q.2,{s with objs := s.objs.filter fun x => x.1 != q.1})", ".ok (q.2,s)", SIM, "drops"),
    (MEM, "(RuntimeMixed.put value a (RuntimeMixed.setSi x))", "(RuntimeMixed.put value a (RuntimeMixed.setUi x))",
     SIM, "externs"),
    (MEM, "(spans l s).all (apart p) &&\n    (List.range p.size).all (fun i => !l.arena (p.base + i))",
     "(spans l s).all (apart p)", SIM, "fresh_iff"),
    ("SemanticsFlagHeap", "location : Points h (l.place 11) (l.place 27)", "location : Points h (l.place 11) (l.place 26)",
     "SemanticsFlagHeap", "initial_holds"),
    ("SemanticsFlagInstance", "(split 4 1 ++ split 4 (signed m.scratch))", "(split 4 0 ++ split 4 (signed m.scratch))",
     "SemanticsFlagInstance", "sample_shows"),
    ("SemanticsFlagRuns", "(dead 29)", "(dead 28)", "SemanticsFlagRuns", "cfinv_on"),
    ("SemanticsFlagRuns", "[none,none,some ⟨width k,16,literal k,false⟩]", "[none,none,some ⟨width k,16,literal 13,false⟩]",
     "SemanticsFlagRuns", "cfinv_off"),
    ("SemanticsFlagThumb", "[slot 4,some ⟨8,8,", "[slot 8,some ⟨8,8,", "SemanticsFlagThumb", "opened"),
    ("SemanticsFlagThumb", "if i = 4 ∧ j = 0 then .error .aborted else", "if i = 4 ∧ j = 1 then .error .aborted else",
     "SemanticsFlagThumb", "inside"),
    ("SemanticsFlagResult", 'undefined : Names "Undefined" 6', 'undefined : Names "Undefined" 5', "SemanticsFlagResult",
     "threw"),
    ("SemanticsFlagBlocks", "| cfinv => 108", "| cfinv => 109", "SemanticsFlagBlocks", "cfinv_blocks"),
    ("SemanticsFlagBlocks", "| a1 => w.extractLsb' 9 1", "| a1 => w.extractLsb' 8 1", "SemanticsFlagDecoder", "operands"),
    ("SemanticsFlagDecoder", "if k = .t1 ∧ reply a s ≠ 0 then", "if k = .t1 ∧ reply a s = 0 then",
     "SemanticsFlagDecoder", "sail_run"),
    ("SemanticsFlagDecoder", "k = .t1 → ∃ b, block m = some b ∧ reply", "k = .t1 → ∃ b, (block m = some b ∨ True) ∧ reply",
     "SemanticsFlagDecoder", "follows"),
    ("SemanticsFlagDecoder", "∀ i ∈ [0,1,2,3,4,5,6,7,8,10,19,26,27], ¬ Contains", "∀ i ∈ [0,1,2,3,4,5,6,7,8,10,26,27], ¬ Contains",
     "SemanticsFlagDecoder", "duty"),
    ("SemanticsFlagDecoder", "∃ b, block (booted a m) = some b) :", "∃ b, block (booted a m) = some b ∨ True) :",
     "SemanticsFlagDecoder", "instances"),
)


def module(name):
    return read(HERE/(name+".lean"), 1 << 20).decode()


def clauses(folder):
    bodies.clauses(folder)
    for name, rows in CLAUSES.items():
        text = (folder/name).read_text()
        for row in rows:
            check(text.count("\n"+row) == 1, "Sail clause "+row.splitlines()[0])


def layout(model, summary, fields, old):
    """Match the numbered cells and constants with the C model."""
    names = [s for s, _ in summary["symbols"]]
    check(summary["cells"][:9] == [[k, o, 8] for k, o, _ in old["cells"]], "register cells")
    for k, field in FIELDS.items():
        check(summary["cells"][k] == [names.index("zPSTATE"), 8*fields.index(field), 8], "field "+field)
    for k, name in CELLS.items():
        i, offset, size = summary["cells"][k]
        check((names[i], offset) == (name, 0) and size == summary["symbols"][i][1], "object "+name)
    for name, values in ENUMS.items():
        rows = re.findall(r"^enum %s \{ ([^}]*) \};$" % name, model, re.M)
        check(len(rows) == 1, "enumeration "+name)
        rows = rows[0].split(", ")
        check(all(rows.index(k) == v for k, v in values.items()), "numbers of "+name)
        check(name == "zFeature" or len(rows) == len(values), "exceptions")


class Listing:
    """A pinned LLVM text, split once into functions and top-level lines."""

    def __init__(self, text):
        self.functions = bodies.functions(text)
        self.calls = {n: list(dict.fromkeys(re.findall(r"(?:call|invoke)[^\n@]*@([\w.]+)\(", b)))
                      for n, b in self.functions.items()}
        self.rows, self.declared, self.attributes, self.target = {}, {}, {}, []
        for line in re.findall(r"^(?:[%@]|declare|attributes|target)[^\n]*$", text, re.M):
            kind, key = "rows", re.match(r"([%@][\w.]+) = ", line)
            if line.startswith("target"):
                self.target.append(line)
                continue
            if line.startswith("declare"):
                kind, key = "declared", re.search(r"@([\w.]+)\(", line)
            elif line.startswith("attributes"):
                kind, key = "attributes", re.match(r"attributes (#\d+) = ", line)
            if key:
                getattr(self, kind).setdefault(key[1], []).append(line)

    def cut(self, wanted):
        """The wanted functions and every line that they need, unchanged."""
        def one(rows, key):
            check(len(rows[key]) == 1, "repeated line "+key)
            return rows[key][0]
        chosen = [n for n in self.functions if n in wanted]
        code = "\n".join(self.functions[n] for n in chosen)
        need, todo = {}, [code]
        while todo:
            for key in re.findall(r"[%@][A-Za-z_.][\w.]*", todo.pop()):
                if key in self.rows and key not in need:
                    need[key] = one(self.rows, key)
                    todo.append(need[key])
        # A type stands before the globals that use it.
        out = self.target+sorted(need.values(), key=lambda x: x[0] == "@")
        out += [one(self.declared, n) for n in sorted({y for n in chosen for y in self.calls[n]}-set(chosen))]
        for key in sorted(set(re.findall(r" (#\d+)(?= \{$|$)", "\n".join([*out, code]), re.M))):
            out.append(one(self.attributes, key))
        return "\n".join(out)+"\n\n"+code


def graph(listings):
    """The calls of every function. A header function may occur twice with one text."""
    calls, bodies_ = {}, {}
    for x in listings:
        for name, body in x.functions.items():
            body = re.sub(r" #\d+", "", body)
            check(bodies_.setdefault(name, body) == body, "two functions "+name)
        calls |= x.calls
    return calls


def below(calls, roots):
    seen = list(roots)
    for name in seen:
        seen += [y for y in calls.get(name, ()) if y not in seen]
    return seen


def narrow(main, runtime, calls):
    """The functions of the earlier image and of this one."""
    wanted = below(calls, [*DECODERS, *bodies.TARGETS, *bodies.DECODERS,
                           *bodies.HELPERS])
    return main.cut(wanted), {n: x.cut(wanted) for n, x in runtime.items()}


def census(calls, names):
    """Library functions below each decoder, and the decoders that a set of them completes."""
    library = sorted({y for x in calls.values() for y in x}-set(calls))
    code = {n: 1 << i for i, n in enumerate(library)}
    masks, changed = {n: sum(code[y] for y in x if y in code) for n, x in calls.items()}, True
    while changed:
        changed = False
        for n, x in calls.items():
            new = masks[n]
            for y in x:
                new |= masks.get(y, 0)
            if new != masks[n]:
                masks[n], changed = new, True
    have = sum(code[n] for n in {*OUTSIDE, "fprintf", "exit"} if n in code)
    done = [n for n in names if masks[n] | have == have]
    rows = [["modelled", 0, len(done)]]
    for title, row in LIBRARY:
        row = row.split()
        check(all(n in code for n in row), "library function "+" ".join(n for n in row if n not in code))
        have |= sum(code[n] for n in row)
        rows.append([title, len(row), sum(masks[n] | have == have for n in names)])
    check(rows[-1][2] == len(names) == 3909 and
          sorted(done) == sorted(DECODERS+bodies.DECODERS), "decoder counts "+str(rows))
    return rows


def reach(calls, summary):
    """What each of the five decoders calls, directly or not."""
    out = {}
    for name in DECODERS:
        seen = below(calls, [name])
        out[name] = {"functions": [n for n in seen if n in calls], "library": sorted(n for n in seen if n not in calls)}
    check({f for r in out.values() for f in r["functions"]} == set(summary["functions"]), "reached functions")
    return out


class Proof(bodies.Lean):
    def fails(self, name, text, theorem):
        """`theorem` must be the first that the change breaks."""
        r = self.build("Changed", text)
        errors = re.findall(r"^Changed\.lean:(\d+):\d+: error([^\n]*)", r.stdout, re.M)
        check(r.returncode and errors, "accepted change for "+theorem)
        check(not re.search("unknown|timeout", errors[0][1].lower()), "broken control "+r.stdout[:600])
        above = re.findall(r"^(?:theorem|def) (\w+)", "\n".join(text.splitlines()[:int(errors[0][0])]), re.M)
        check(above and above[-1] == theorem, "failure in %s, expected %s\n%s" % (above[-1:], theorem, r.stdout[:1200]))


def until(text, theorem):
    """The module up to `theorem`, without earlier theorems that nothing kept refers to."""
    parts, names, last = re.sub(r"^(?=end\b)", "\n", text, flags=re.M).split("\n\n"), [], None
    for k, part in enumerate(parts):
        found = re.findall(r"^(?:omit [^\n]* in )?theorem ([\w.]+)", part, re.M)
        names.append(found)
        if theorem in found:
            last = k
            break
    check(last is not None, "missing theorem "+theorem)
    where = {n.split(".")[-1]: k for k, row in enumerate(names) for n in row}
    keep = {k for k in range(last+1) if not names[k] or k == last}
    queue = sorted(keep)
    for k in queue:
        for word in set(re.findall(r"\w+", re.sub(r"/-.*?-/", "", parts[k], flags=re.S))):
            if where.get(word, last) < last and where[word] not in keep:
                keep.add(where[word])
                queue.append(where[word])
    return "\n\n".join(parts[k] for k in sorted(keep))+"\n"


def rejections(lean, small, source):
    for function, left, right in MALFORMED:
        try:
            bodies.lower(*change(small, function, left, right), "flags")
        except bodies.Reject as e:
            print("Reader rejected", function, "-", str(e)[:70], flush=True)
        else:
            check(False, "reader accepted "+right)
    # Without a change, every shortened module is accepted.
    goals = list(dict.fromkeys(row[-2:] for row in (*MUTATIONS, *IMAGES)))
    for goal, theorem in goals:
        r = lean.build("Changed", until(module(goal), theorem))
        check(r.returncode == 0, "shortened module for %s\n%s" % (theorem, r.stdout[:600]))
    print("Accepted", len(goals), "shortened modules.", flush=True)
    for name, left, right, goal, theorem in MUTATIONS:
        text = module(name)
        check(text.count(left) == 1, "control %s %d" % (theorem, text.count(left)))
        text = text.replace(left, right)
        if name == goal:
            lean.fails(name, until(text, theorem), theorem)
        else:
            before = (lean.root/(name+".olean")).read_bytes()
            r = lean.build(name, text)
            check(r.returncode == 0, "changed definition\n"+r.stdout[:600])
            lean.fails(goal, until(module(goal), theorem), theorem)
            (lean.root/(name+".olean")).write_bytes(before)
        print("Rejected altered statement in", theorem, flush=True)
    # The modules between the image and the proofs use its tables only.
    check(not re.search(r"\b(program|p\d+)\b", "".join(module(n) for n in ("SemanticsFlagHeap", "SemanticsFlagInstance"))),
          "use of the program")
    for function, left, right, name, theorem in IMAGES:
        changed = bodies.lower(*change(small, function, left, right), "flags")[0]
        rows = [(a, b) for a, b in zip(source.splitlines(), changed.splitlines(), strict=True) if a != b]
        check(rows and all(re.match(r" |/-- SHA", a) for a, _ in rows), "changed table")
        r = lean.build(IMAGE, changed)
        check(r.returncode == 0, "changed image\n"+r.stdout[:600])
        lean.fails(name, until(module(name), theorem), theorem)
        print("Rejected altered", function, "in", theorem, flush=True)


def change(texts, function, left, right):
    text, runtime = texts
    for name, listing in (("", text), *runtime.items()):
        body = bodies.functions(listing).get(function)
        if body and (name == "" or HELPERS.get(function) == name):
            check(left in body, "missing control "+left)
            new = listing.replace(body, body.replace(left, right, 1))
            return (new, runtime) if name == "" else (text, runtime | {name: new})
    check(False, "control function "+function)


CASES = """import SemanticsFlagInstance
import SemanticsFlagResult
open NiuePay
open SemanticsFlagMachine SemanticsFlagMemory SemanticsFlagHeap SemanticsFlagInstance SemanticsFlagRuns SemanticsFlagResult
open SemanticsFlagImage
open SemanticsMachine (Ty join fetch)
open SemanticsPending (Heap)
def names : Array String := #[%s]
def machine (xs : Array String) : Machine :=
  let n := fun i => (xs.getD i "0").toNat!
  let bits := (xs.getD 18 "").toUTF8
  { regs := { c := .ofNat 1 (n 4), z := .ofNat 1 (n 5), v := .ofNat 1 (n 6), n := .ofNat 1 (n 7), el := .ofNat 2 (n 8),
              pan := .ofNat 1 (n 9), event := .ofNat 1 (n 10), cond := .ofNat 4 (n 11) }
    it := .ofNat 8 (n 12), thumb := .ofNat 1 (n 13), nrw := .ofNat 1 (n 14), pending := .ofNat 8 (n 15)
    tag := Fin.ofNat 8 (n 16), scratch := (xs.getD 17 "0").toInt!, feature := fun i => bits.get! i == 49 }

/-! Named blocks -/
def word (s : Blocks) (t : Ty) (r : Ref) : String :=
  match s.get (.int t) r with
  | .ok (.word w) => toString w.toNat
  | _ => "-"
def named (s : Blocks) (r : Ref) : String :=
  match s.get .ptr r with
  | .ok (.ref r) =>
    match s.at r.loc with
    | none => "freed"
    | some b => if b.kept then "old" else
      match s.strlen r with
      | .ok n => String.ofList ((List.range n).map fun i => match b.find (r.off+i) with
        | some ⟨_,_,.word w⟩ => Char.ofNat w.toNat
        | _ => '?')
      | _ => "open"
  | _ => "-"
def shown (v : String) (s : Blocks) : String :=
  let tag := word s .i32 ⟨.glob 26,0⟩
  let big := match s.get .mpz ⟨.glob 19,0⟩ with
    | .ok (.big z) => toString z
    | _ => "-"
  " ".intercalate ([v]++((List.range 9)++[18,21,22]).map (fun k => word s .i64 ⟨.glob k,0⟩)++
    [word s .i8 ⟨.glob 10,0⟩,tag,if tag == "2" || tag == "5" then named s ⟨.glob 26,8⟩ else word s .i32 ⟨.glob 26,8⟩,
     named s ⟨.glob 27,0⟩,big])

/-! Bytes with the one-limb GMP -/
def number (h : Heap) (a n : Nat) : Nat := match fetch h a n with
  | some bs => join bs
  | none => 0
def cstring (h : Heap) (a : Nat) : Nat → List Char
  | 0 => []
  | n+1 => match h a with
    | some b => if b = 0 then [] else Char.ofNat b.toNat :: cstring h (a+1) n
    | none => ['?']
def bytes (v : String) (h : Heap) : String :=
  let tag := number h (samplePlace 26) 4
  let size := number h (samplePlace 19 + 4) 4
  let limb := toString (number h (number h (samplePlace 19 + 8) 8) 8)
  let owned := number h (samplePlace 26 + 8) (if tag = 2 ∨ tag = 5 then 8 else 4)
  let place := number h (samplePlace 27) 8
  " ".intercalate ([v]++((List.range 9)++[18,21,22]).map (fun k => toString (number h (samplePlace k) 8))++
    [toString (number h (samplePlace 10) 1),toString tag,
     if owned = 14400 then (if tag = 2 ∨ tag = 5 then "old" else "-") else toString owned,
     if place = 14336 then "old" else String.ofList (cstring h place 64),
     if size = 0 then "0" else if size < 2^31 then limb else "-"++limb])

def result {σ P : Type} (show_ : String → σ → String) :
    SemanticsMachine.Res (Option (SemanticsMachine.Val P) × σ) → String
  | .ok (some (.int v),s) => show_ (toString v.toNat) s
  | .ok _ => "other"
  | .error .aborted => "aborted"
  | .error e => reprStr e
def step (line : String) : String :=
  let xs := (line.splitOn " ").toArray
  let m := machine xs
  let name := names[(xs.getD 0 "").toNat!]!
  let x := BitVec.ofNat 64 (xs.getD 1 "").toNat!
  let known := xs.getD 3 "" == "1"
  if xs.getD 2 "" == "0" then result shown (Run known name x (initial m ⟨⟨0,10⟩,⟨0,12⟩⟩))
  else
    -- `sampleHeap m` as a table, for speed.
    let table := (sampleWrites m).foldl (fun t w => (w.2.foldl (fun (t,a) b => (t.set! a (some b),a+1)) (t,w.1)).1)
      (Array.replicate 32768 (some (0 : UInt8)))
    let h : Heap := fun a => if a < 32768 then table[a]! else some 0
    result (fun v (s : State) => bytes v s.heap) (Compiled (sampleSpace m known) small name x h m sampleStrings)
partial def loop (i o : IO.FS.Stream) : IO Unit := do
  let s ← i.getLine
  if s.isEmpty then return
  o.putStrLn (step s.trimAscii.toString)
  loop i o
def main : IO Unit := do loop (← IO.getStdin) (← IO.getStdout)
""" % ",".join('"%s"' % n for n in DECODERS)

NATIVE = """#include <stdbool.h>
#include <stdio.h>
#include <gmp.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>
typedef unsigned long long word;
struct vec { size_t len; bool *data; };
struct exc { int kind; union { int unit; char *text; }; };
extern word zPSTATE[32], zEL0, zEventRegister, z__currentCond;
extern struct vec zFeatureImpl;
extern mpz_t zghz3561;
extern struct exc *current_exception;
extern char **throw_location;
extern bool have_exception;
/*PROTOTYPES*/
static word *const cell[] = {/*CELLS*/};
enum { CELLS = sizeof cell/sizeof *cell };
#define SENTINEL 0x5a5a5a5a

static int run(int f, word x, const word *c, int pending, int tag, const char *scratch, const char *features) {
  for (int i = 0; i < 32; i++) zPSTATE[i] = 0xa5a5a5a5a5a5a500ull+i;
  for (int i = 0; i < CELLS; i++) *cell[i] = c[i];
  have_exception = pending;
  current_exception = malloc(sizeof *current_exception);
  current_exception->text = NULL;
  current_exception->unit = SENTINEL;
  current_exception->kind = tag;
  if (tag == 2 || tag == 5) current_exception->text = strdup("old payload");
  throw_location = malloc(sizeof *throw_location);
  *throw_location = strdup("old place");
  zFeatureImpl.len = strlen(features);
  zFeatureImpl.data = malloc(zFeatureImpl.len);
  for (size_t i = 0; i < zFeatureImpl.len; i++) zFeatureImpl.data[i] = features[i] == '1';
  if (zFeatureImpl.len != 258 || mpz_init_set_str(zghz3561, scratch, 10)) return 3;
  int r;
  switch (f) {
/*CALLS*/
  default: return 3;
  }
  printf("%u", (unsigned)r);
  for (int i = 0; i < CELLS; i++) printf(" %llu", *cell[i]);
  tag = current_exception->kind;
  printf(" %d %d ", have_exception, tag);
  if (tag == 2 || tag == 5)
    printf("%s", strcmp(current_exception->text, "old payload") ? current_exception->text : "old");
  else if (current_exception->unit == SENTINEL) printf("-");
  else printf("%d", current_exception->unit);
  printf(" %s ", strcmp(*throw_location, "old place") ? *throw_location : "old");
  mpz_out_str(stdout, 10, zghz3561);
  printf("\\n");
  for (int i = 0; i < 32; i++) {
    int used = 0;
    for (int k = 0; k < CELLS; k++) used |= cell[k] == zPSTATE+i;
    if (!used && zPSTATE[i] != 0xa5a5a5a5a5a5a500ull+i) return 4;
  }
  for (size_t i = 0; i < 258; i++) if (zFeatureImpl.data[i] != (features[i] == '1')) return 4;
  fflush(stdout);
  return 0;
}

int main(void) {
  int f, mode, known, pending, tag;
  word x, c[CELLS];
  static char scratch[256], features[300];
  while (scanf("%d %llu %d %d", &f, &x, &mode, &known) == 4) {
    for (int i = 0; i < CELLS; i++) if (i != 5 && scanf("%llu", c+i) != 1) return 2;
    c[5] = 0;
    if (scanf("%d %d %255s %299s", &pending, &tag, scratch, features) != 4) return 2;
    /* A failed Sail assertion calls exit(1), so each case has a process. */
    fflush(stdout);
    pid_t child = fork();
    if (child < 0) return 5;
    if (!child) _exit(run(f, x, c, pending, tag, scratch, features));
    int s;
    if (waitpid(child, &s, 0) != child || !WIFEXITED(s) || WEXITSTATUS(s) > 1) return 6;
    if (WEXITSTATUS(s)) printf("aborted\\n");
  }
  return 0;
}
"""


def native(fields):
    place = ["zPSTATE+%d" % fields.index(f) if f else "&"+s for s, f in bodies.CELLS]
    place += ["zPSTATE+%d" % fields.index(FIELDS[k]) for k in sorted(FIELDS)]
    return (NATIVE.replace("/*PROTOTYPES*/", "\n".join("int %s(word);" % n for n in DECODERS))
            .replace("/*CELLS*/", ", ".join(place))
            .replace("/*CALLS*/", "\n".join("  case %d: r = %s(x); break;" % x for x in enumerate(DECODERS))))


def inputs():
    """Decoder, operand, memory, objectsize reply, state, record, integer and features."""
    rng, rows = random.Random(20261222), []
    gate = [108, 131, 131, 51, 51]

    def add(f, on, x=None, tag=None, pending=None, el=None, it=None, t=None, nrw=None, arm=None, wide=True):
        bits = [rng.getrandbits(1) for _ in range(258)]
        bits[gate[f]] = on
        if arm is not None:
            bits[4:8] = arm
        elif not any(bits[4:8]):
            bits[4+rng.randrange(4)] = 1

        def pick(v, n):
            return rng.getrandbits(n) if v is None else v
        size = rng.choice((0, 1, 31, 32, 33, 63, 64, 200 if wide else 64))
        scratch = rng.choice((1, -1))*rng.getrandbits(size) if size else 0
        x = x if x is not None else rng.getrandbits(1 if f > 2 else 64)
        flags = [rng.getrandbits(1) for _ in range(4)]
        rows.append([f, x, int(not wide), rng.getrandbits(1), *flags, pick(el, 2), rng.getrandbits(1), rng.getrandbits(1),
                     rng.getrandbits(4), pick(it, 8), pick(t, 1), pick(nrw, 1), pick(pending, 1), pick(tag, 3), scratch,
                     "".join(map(str, bits))])
    for f in range(5):
        for on in (0, 1):
            for tag in range(8):
                for pending in (0, 1):
                    add(f, on, tag=tag, pending=pending)
        for _ in range(30):
            add(f, rng.getrandbits(1))
        # The same decoders on bytes.
        for on in (0, 1):
            for tag in (2, 5, 6):
                add(f, on, tag=tag, wide=False)
    for f in (3, 4):
        for el in range(4):
            for x in (0, 1):
                for on in (0, 1):
                    add(f, on, x=x, el=el, t=0)
    for nrw in (0, 1):
        for t in (0, 1):
            for it in (0, 1, 8, 16, 240, 255):
                for arm in ([0]*4, [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1]*4):
                    for on in (0, 1):
                        add(4, on, it=it, t=t, nrw=nrw, arm=arm)
            for arm in ([0]*4, [0, 0, 0, 1]):
                add(4, 1, it=255, t=t, nrw=nrw, arm=arm, wide=False)
    return "".join(" ".join(map(str, r))+"\n" for r in rows)


def states(rows):
    return {"cases": len(rows), "bytes": sum(r.split()[2] == "1" for r in rows), "inputs": digest("\n".join(rows).encode())}


def conform(lean, small, fields, a):
    """Compare compiled code with the interpreter on named blocks and on bytes."""
    text, runtime = small
    (lean.root/"flags.ll").write_text(text)
    for name, listing in runtime.items():
        (lean.root/(name+".ll")).write_text(listing)
    (lean.root/"native.c").write_text(native(fields))
    subprocess.run([a.cc, "-O0", "-w", "-I", a.gmp/"include", "native.c", "flags.ll", *(n+".ll" for n in runtime),
                    "-L", a.gmp/"lib", "-lgmp", "-o", "native"], cwd=lean.root, check=True)
    rows = inputs()
    # Freed memory is overwritten, so a later read of it would show.
    real = subprocess.run([lean.root/"native"], input=rows, text=True, capture_output=True,
                          env=dict(os.environ, MallocScribble="1"))
    check(real.returncode == 0, "native decoders %d" % real.returncode)
    out = real.stdout.splitlines()
    stops = out.count("aborted")
    message = re.findall(r'^@\.str\.20 = [^\n]* c"([^"]*)\\00", align 1$', text, re.M)
    check(len(message) == 1 and stops and real.stderr == ("Assertion failed: %s\n" % message[0])*stops, "assertion messages")
    (lean.root/"Cases.lean").write_text(CASES)
    r = subprocess.run([lean.prefix/"bin/lean", "--run", "Cases.lean"], cwd=lean.root, env=lean.env,
                       input=rows, text=True, capture_output=True)
    check(r.returncode == 0, "interpreter\n"+r.stderr[:1000]+r.stdout[:600])
    rows, got = rows.splitlines(), r.stdout.splitlines()
    check(len(rows) == len(out) == len(got), "case count")
    for row, x, y in zip(rows, out, got):
        check(x == y, "different results\n%s\nnative %s\nmodel  %s" % (row, x, y))
    facts = states(rows)
    thrown = sum("src/" in r for r in out)
    print("Matched compiled and interpreted code on", len(rows), "states,", facts["bytes"], "of them in bytes, with", thrown,
          "exceptions and", stops, "stops.", flush=True)
    return facts | {"exceptions": thrown, "stops": stops, "outputs": digest(real.stdout.encode())}


def sources(a):
    """The modules below ROOTS."""
    (parents, _, _, _), added, _, _ = link.inputs(a.semantics, a.integrated)
    old, _, _, _ = link.decode_inputs(a.packet, a.arm, a.integrated)
    every = old | parents | added | {"SemanticsPending": module("SemanticsPending")}
    chosen, queue = {}, list(ROOTS)
    while queue:
        name = queue.pop()
        if name in every and name not in chosen:
            chosen[name] = every[name]
            queue += re.findall(r"^import (\w+)", every[name], re.M)
    return chosen


def rebuild(a, chosen, work, lean):
    """Check these modules again and compare the recorded transcripts."""
    logs = json.loads(read(a.semantics/"reached/report.json", 4 << 20, link.REACHED_REPORT))["logs"]
    # leanchecker starts lean by name.
    os.environ["PATH"] = str(lean)+os.pathsep+os.environ.get("PATH", "")
    got = link.audit.replay(chosen, work, lean, a.jobs)
    check(got == {n: logs[n] for n in chosen}, "changed proof transcript")
    print("Rechecked", len(got), "parent modules.", flush=True)


def parents(a, small):
    """The earlier modules that this proof imports, with the digests of their own reports."""
    value = json.loads(read(a.bodies/"report.json", 1 << 20))["modules"]
    source, summary = bodies.lower(*small)
    check(read(a.bodies/"SemanticsImage.lean", 1 << 20) == source.encode(), "earlier image")
    files = {n: source if n == "SemanticsImage" else module(n) for n in EARLIER}
    files[CONTRACTS] = module(CONTRACTS)
    want = {n: value[n] for n in EARLIER}
    want[CONTRACTS] = json.loads(read(a.runtime/"report.json", 8 << 20))["files"][CONTRACTS+".lean"]
    check({n: digest(t.encode()) for n, t in files.items()} == want, "changed earlier module")
    return files, summary


def audit(logs):
    """Every theorem of the audited modules, each with the allowed axioms only."""
    count = 0
    for name in AUDITED:
        text = module(name)
        theorems = re.findall(r"^theorem ([\w.]+)", text, re.M)
        check(theorems and re.findall(r"^#print axioms (.+)$", text, re.M) == theorems, "unaudited theorem in "+name)
        lines = re.sub(r"\n +", " ", logs[name]).splitlines()
        check(len(lines) == len(theorems), "audit output of "+name)
        for theorem, line in zip(theorems, lines):
            m = re.fullmatch(re.escape("'NiuePay.%s.%s' " % (name, theorem)) +
                             r"(?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", line)
            check(m and set((m[1] or "propext").split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
                  "dependency "+line)
        count += len(theorems)
    check(all(not logs[n] for n in PLAIN), "output of a module of definitions")
    check(not any(re.search(r"\b(sorry|admit|axiom|native_decide|bv_decide)\b", module(n)) for n in NEW if n != IMAGE),
          "forbidden proof step")
    return count


def report(source, facts, logs, native_result, recorded=None):
    drivers = {n: digest(read(HERE/n, 1 << 20)) for n in ("semantics_flags.py", *READER)}
    if recorded is not None:
        # Compare old reports only after authenticating the active driver and reader.
        drivers = json.loads(link.ir.record("flags", drivers, recorded, args=(link.ir.PLAN,)))
    check(states(inputs().splitlines()).items() <= native_result.items(), "changed test states")
    return serialized(facts | {
        "parent": link.REACHED_REPORT,
        "modules": {n: digest((source if n == IMAGE else module(n)).encode()) for n in NEW},
        "logs": logs, "claims": audit(logs), "native": native_result,
        "controls": [len(MALFORMED), len(MUTATIONS), len(IMAGES)],
        "drivers": drivers})


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("semantics", "integrated", "packet", "arm", "model", "sail", "runtime"):
        p.add_argument("--"+name, type=Path, required=True)
    for name in ("bodies", "gmp", "lean"):
        p.add_argument("--"+name, type=Path)
    p.add_argument("--cc", default="/usr/bin/clang")
    p.add_argument("--jobs", type=int, choices=range(1, 11), default=1)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path)
    mode.add_argument("--archive", type=Path)
    mode.add_argument("--closure", type=Path)
    a = p.parse_args()
    # A recorded run holds a copy of the report of semantics_bodies.py.
    a.bodies = a.archive/"bodies" if a.archive else a.bodies
    check(a.archive or (a.bodies and a.gmp and a.lean), "missing --bodies, --gmp or --lean")
    text, runtime = bodies.listings(a.semantics)
    main_, runtime = Listing(text), {n: Listing(x) for n, x in runtime.items()}
    calls = graph([main_, *runtime.values()])
    clauses(a.sail)
    small = narrow(main_, runtime, calls)
    earlier, old = parents(a, small)
    source, summary = bodies.lower(*small, "flags")
    fields = bodies.model(a.model)
    layout(a.model.read_text(), summary, fields, old)
    chosen = sources(a)
    names = re.findall(r'"(zdecode_\w+)"', chosen["InnerJoinRows"])
    facts = {"below": {n: digest(t.encode()) for n, t in chosen.items()}, "summary": summary,
             "reach": reach(calls, summary), "census": census(calls, names),
             "earlier": {n: digest(t.encode()) for n, t in earlier.items()},
             "bodies": digest(read(a.bodies/"report.json", 1 << 20))}
    print("Matched the LLVM text, C layout, Sail clauses and earlier modules.", flush=True)
    if a.archive:
        raw = read(a.archive/"report.json", 1 << 20)
        value = json.loads(raw)
        check(report(source, facts, value["logs"], value["native"], value["drivers"]) == raw, "changed report")
        check(read(a.archive/(IMAGE+".lean"), 1 << 20) == source.encode(), "changed image")
        check({x.name for x in a.archive.iterdir()} == {IMAGE+".lean", "report.json", "bodies"} and
              {x.name for x in (a.archive/"bodies").iterdir()} == set(BODIES), "archive inventory")
        print("Matched", value["claims"], "proof records", digest(raw))
        return
    with TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()/"proof"
        if a.closure:
            shutil.copytree(a.closure, work, ignore=lambda _, names: [n for n in names if not n.endswith(".olean")])
        else:
            rebuild(a, chosen, work, a.lean.resolve()/"bin")
        lean = Proof(work, a.lean)
        for name, text in earlier.items():
            lean.good(name, text)
        logs = {}
        for name in NEW:
            logs[name] = lean.good(name, source if name == IMAGE else module(name))
            print("Checked", name, flush=True)
        audit(logs)
        result = conform(lean, small, fields, a)
        rejections(lean, small, source)
    data = report(source, facts, logs, result)
    if a.out:
        a.out.mkdir(parents=True)
        (a.out/"report.json").write_bytes(data)
        (a.out/(IMAGE+".lean")).write_text(source)
        (a.out/"bodies").mkdir()
        for name in BODIES:
            shutil.copyfile(a.bodies/name, a.out/"bodies"/name)
    print("Checked", len(NEW), "new modules.", "Report", digest(data))


if __name__ == "__main__":
    main()
