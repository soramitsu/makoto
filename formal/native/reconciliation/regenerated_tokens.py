"""Host bindings for the generated C inventory and branch-token observations.

The Lean reader independently checks complete token lists against both
grammars. No compiler-generated name, expression or statement becomes
executable Lean source.
"""
import json
from functools import lru_cache
import os
import subprocess
import tempfile
from pathlib import Path
import re
import sys

if __package__:
    from . import decode_syntax as syntax
else:
    import decode_syntax as syntax

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import check, digest, read_regular, checker_path, encoded, run_checker
sys.path.pop(0)

CHECKER = "reconciliation/branch_readback"
RECORDER = "reconciliation/recorder_checks"
EMULATOR = "reconciliation/emulator_readback"


EMISSIONS = "reconciliation/compiler_views"
ARGUMENTS = "reconciliation/sail_arguments"

# The scope and translation readers still match individual token spellings.
LABEL = rb"(?:case|cleanup|end_cleanup|end_function|end_block_exception|finish_match|for_start|for_end|loop_start|loop_end)_"
NAME = re.compile(rb"("+LABEL+rb"|z(?:cb|gs|ga|gh|u|\w+shadow)z3)([0-9]+)")


# Arm revision, Makefile digest, digest of the ordered [path, sha256] pairs.
ARM = {
    "old": ("f7e11ae2622b099bfe5211aa7c37e38b9a653afb",
            "28f70f519e57290ee8f4af195854d199c8e4779957f37fba0eb0a4add462facc",
            "f64aeea7fa0b91f53aa31aae28b3ec9496e816a3a5b1159c61dddb54cd445f26"),
    "new": ("329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8",
            "4ab40e13ea02ac70bf77d64b826dfe0536b072cd0f5f67b57452c6b9dc325fee",
            "608b5c63ec23966e0a2cdfa6627ecd3b6b174800907563c7627322409203d196"),
}
# Compiler commit and compressed source archive digests from the opam packages.
SAIL = {
    "0.17.1": ("8217b279ef55b3c32e792b9683a75f2ce0cfad29",
               "11463fe0bb4a494dab408598d37e7a065ffab348753e3134e964edb56da896a2"),
    "0.19": ("7ac8131a08d46be253625755d5a985be6920e876",
             "5458e69ac0a5d9f52738d1946509c501897f5487accb9610b1f20c30305d23e0"),
}
OBSERVATIONS = "e363125ebbc8d00dc4c035ea59af7eb546c1833448d442ffc655198365b9b5de"
BASE_HELPERS = (
    "Mem_read", "Mem_read__1", "Mem_read__2", "Mem_set", "Mem_set__1", "Mem_set__2",
    "AArch64_MemSingle_read", "AArch64_MemSingle_set", "AArch64_MemSingle_read__1",
    "AArch64_MemSingle_set__1", "NewAccDesc", "CreateAccDescASIMD",
    "CreateAccDescGPR", "AlignmentEnforced", "TranslationRegime", "AArch64_UnalignedAccessFaults",
    "DecodeRegExtend", "ExtendReg", "IsAligned__1", "AllInAlignedQuantity", "ConditionHolds",
    "AddWithCarry", "X_read", "X_set", "V_read", "Vpart_read", "V_set", "CurrentVL_read",
    "IsSVEEnabled",
)


def read(path, limit, pin=None):
    data = read_regular(path, limit, "bad input " + path.name)
    if pin:
        check(digest(data) == pin, "different bytes for " + path.name)
    return data


def _reader(package, *args):
    tool = os.environ.get(package.upper())
    if not tool:
        tool = checker_path("reconciliation/" + package)
    result = subprocess.run([tool, *args], stdout=subprocess.PIPE)
    check(result.returncode == 0, "invalid Sail input or destination")
    return result.stdout


def stage_library(archive, folder):
    if archive.is_symlink():
        raise OSError("linked Sail archive")
    stage = HERE / "sail_library/stage.sh"
    result = subprocess.run(["sh", stage, archive, folder], stdout=subprocess.PIPE)
    check(result.returncode == 0, "different bytes for "+archive.name+" or staging failure")
    return json.loads(result.stdout)


def arm_info(directory, version, destination=None):
    root = directory.parent if directory.name == "src" else directory
    args = ("inspect", version, root) if destination is None else ("stage", version, root, destination)
    info = json.loads(_reader("arm_sources", *args))
    for key in ("inputs", "include_sites"):
        info[key] = list(map(tuple, info[key]))
    return info


def arguments(arm, *, no_constant_fold=False):
    mode = "no-fold" if no_constant_fold else "fixed"
    return _reader("arm_sources", "recipe", mode, arm["commands"][1]).decode().split()


def file_sha(path):
    return _reader("sail_generation", "hash", path).decode()


def write(path, obj):
    # Order keys before integer indices become strings on the wire.
    with tempfile.TemporaryDirectory(prefix="sail-report-") as folder:
        data = Path(folder) / "ordered"
        data.write_bytes(encoded(obj))
        _reader("sail_generation", "report", data, path)


def arm(directory, version):
    root = directory.parent if directory.name == "src" else directory
    info = arm_info(directory, version)
    pins = dict(info["inputs"])
    # Bind all bytes supplied separately to the C and Lean observers.
    code = read(root/"src/instrs64.sail", 12 << 20, pins["src/instrs64.sail"])
    parts = {key: read(root/key, 12 << 20, pins[key])
             for key in ("src/v8_base.sail", "src/builtins.sail", "src/prelude.sail")}
    return info, code, parts


def reached(code, observations):
    return json.loads(run_checker("reconciliation/sail_preflight", ["reached"],
                                  [code, encoded(observations)]))


def preflight(old, new, early, later, bundle):
    proc = subprocess.run(["sh", HERE/"sail_preflight.sh", "--old", old, "--new", new,
                           "--sail-0171", early, "--sail-019", later, "--bundle", bundle],
                          stdout=subprocess.PIPE)
    check(proc.returncode == 0, "invalid Sail preflight")
    return proc.stdout


def index(code):
    spans = json.loads(run_checker(EMISSIONS, ["index"], [code]))
    return {name:slice(*span) for name,span in spans.items()}


def lex(raw):
    data = run_checker(EMISSIONS, ["tokens"], [raw])
    return iter(data.split(b"\n")[1:-1])


def compare(left, right):
    return json.loads(run_checker(EMISSIONS, ["category"], [left, right]))


def correspond(left, right):
    mapping = json.loads(run_checker(EMISSIONS, ["mapping"], [left,right]))
    return {k.encode():v.encode() for k,v in mapping.items()}


def rename(raw, mapping):
    if not raw:
        return raw
    names = {k.decode():v.decode() for k,v in mapping.items()}
    return run_checker(EMISSIONS, ["rename"], [encoded(names),raw])


def group_sizes():
    return json.loads(run_checker(ARGUMENTS, ["groups"], []))


def decoder_cases(code, group, current):
    return json.loads(run_checker(ARGUMENTS, ["layout", group, str(int(current))], [code]))


def groups(code, reached):
    masks = run_checker("reconciliation/sail_masks", ["table"], [code])
    tables, calls, _ = json.loads(run_checker(ARGUMENTS, ["source"], [code, masks]))
    inputs = dict(calls=calls,reached=reached,groups=list(tables),
                  profiles=list(branch_signatures()),helpers=BASE_HELPERS)
    return json.loads(run_checker(EMISSIONS, ["targets"], [encoded(inputs)]))


def inventory(prior, fresh, selected, complete=False):
    mode = "complete" if complete else "selected"
    return json.loads(run_checker(EMISSIONS, [mode], [encoded(selected),prior,fresh]))


def callback(mode, *inputs, paths=()):
    return json.loads(run_checker(RECORDER, [mode], inputs, trailing=paths))


def protocol(sources):
    return callback("checked", (HERE/"step_stream.h").read_bytes(), encoded(sources))


def emulator_projection(lib, root, model):
    src = root if root.name == "src" else root/"src"
    pins = dict(arm_info(src,"new")["inputs"])
    library = lib/"concurrency_interface"
    common = read(library/"common.sail", 1<<20, "3abd5b1214933b7011623df54bea79f0f04441df384e4d909cd1b81fe0a671f8")
    outcomes = read(library/"translation.sail", 1<<20, "39bb6ac26b99466406dfb26186fcd53d389aebb7fe72b3f702ef6e003e7ff658")
    interface = read(src/"interface.sail", 1<<20, pins["src/interface.sail"])
    return json.loads(run_checker(EMULATOR, ["project"], [common,outcomes,interface,model]))


def emulator_witness(data):
    template = HERE/"emulator_readback/EmulatorReadback.lean.in"
    return run_checker(EMULATOR, ["witness"], [encoded(data)], trailing=[template]).decode()


def recorder_witness(data):
    header = (HERE/"regenerated_run.h").read_bytes()
    template = HERE/"recorder_checks/RecorderReadback.lean.in"
    return run_checker(RECORDER, ["witness"], [header, encoded(data)], trailing=[template]).decode()


def _tokens(mode, value):
    return run_checker(CHECKER, [mode], [encoded(value)]).decode()


def tokens(text, c):
    return json.loads(run_checker(CHECKER, ["c" if c else "sail"], [text.encode()]))


def one(pattern, text, label):
    matches = list(re.finditer(pattern, text, re.M | re.S))
    check(len(matches) == 1, "expected one "+label)
    return matches[0]


def sail_tokens(directory, version):
    _, stubs, fetch = branch_inputs(directory, version)
    hint = one(r"^function Hint_Branch\b.*?^}", stubs, "hint")
    reset = one(r"if Branchtypetaken == BranchType_RESET then \{.*?__InstructionExecute\(\)",
                fetch, "reset")
    return [tokens(m[0], False) for m in (hint, reset)]


def suffix(word, prefix):
    return int(_tokens("suffix", [word, prefix]))


def c_tokens(hint, fetch):
    h = tokens(hint, True)
    check(45 < len(h) < 80, "unexpected hint size")
    anchor = one(r"\bbool (zgaz3[0-9]+);\s+\1 = eq_zBranchType\(zBranchtypetaken, zBranchType_RESET\);",
                 fetch, "guard")
    tail = fetch[anchor.start():]
    stop = one(r"\}\s*\}\s*\{\s*zgsz3[0-9]+ = z__InstructionExecute\(UNIT\);", tail, "continuation")
    r = tokens(tail[:stop.start()+1], True)
    check(45 < len(r) < 90, "unexpected reset size")
    ids = json.loads(run_checker(CHECKER, ["labels"], [encoded([h, r]), fetch.encode()]))
    return [h, r], ids


def string_list(ts):
    return _tokens("strings", ts)


def literal(pair):
    return _tokens("literal", pair)


def declarations(name, a, b, nums, current):
    return _tokens("declare", [name, a, b, nums, current])


def routes(rows):
    return _tokens("routes", rows)


def witness(old, fresh, sail, generated):
    return _tokens("witness", [old, fresh, sail["table"], generated["table"]])


def verdict(bits, fn, *args):
    try:
        fn(*args)
    except ValueError as err:
        bits.append(1)
        return str(err)
    bits.append(0)
    return ""


def probes():
    return json.loads(run_checker(CHECKER, ["probes"], []))


def report(mode, facts, bits, *extra):
    print(run_checker(CHECKER, [mode], [encoded(facts), bytes(bits), *extra]).decode(), end="")


# Keep the shared C and Sail grammars independent of branch execution.
def branch_routes(mode, *inputs, args=()):
    return run_checker("reconciliation/branch_routes", [mode, *args],
                       (value.encode() if isinstance(value, str) else encoded(value) for value in inputs))


@lru_cache(maxsize=1)
def branch_manifest():
    return json.loads(branch_routes("manifest"))


def branch_pins(revision):
    return branch_manifest()[0][revision]


def branch_signatures():
    return branch_manifest()[1]


def branch_inputs(directory, revision):
    files = [directory/(name+".sail") for name in ("v8_base", "stubs", "fetch")]
    return json.loads(branch_routes(revision, args=files))


def branch_profile(text, c):
    return branch_routes("profile", text, args=["c" if c else "sail"]).decode()


def branch_extract(files, c):
    return json.loads(branch_routes("extract", *files, args=["c" if c else "sail"]))


def branch_parse(key, text, c):
    body = branch_routes("body", text, args=["c" if c else "sail", key]).decode()
    reader = syntax.Reader(body, c)
    reader.execution = False
    block = reader.block()
    check(reader.peek() == "<end>", "trailing statements")
    args = branch_signatures()[key][0]
    params = args.strip("()").split(", ") if args != "()" else []
    return params, syntax.flatten(block)


def branch_result(procs, dest, mode):
    rows = [[name, *proc] for name, proc in procs.items()]
    answer = json.loads(branch_routes(mode, rows, args=[dest]))
    answer["table"] = [tuple(row) for row in answer["table"]]
    return answer


def branch_project(parts, c):
    procs = {key: branch_parse(key, parts[key], c) for key in branch_signatures()}
    return branch_result(procs, parts["reset"], "generated" if c else "sail")


def branch_text(mode, trees):
    return run_checker("reconciliation/branch_programs", [mode], [encoded(trees)]).decode()


def portable(proj):
    """Observe the host APIs on inputs supplied by the Makoto reader."""
    scan = proj.census
    inputs, bits = probes(), bytearray()
    header = (HERE/"regenerated_run.h").read_bytes()
    row = dict(old=["a"], current=["b"], **callback("record",header))
    facts = ["zBranchType_RET" in row["body"]]
    for extra in [*map(str.encode, inputs["recorder"]), header]:
        verdict(bits, callback, "record", header+extra)
    row["body"].remove("<<")
    verdict(bits, recorder_witness, row)

    a, b, comment, *rest = map(str.encode, inputs["family"])
    kinds = [scan.compare(a, other) for other in (a, comment, b, *rest)]
    facts.extend([len(scan.correspond(a, b)), kinds])
    for sample in ("capture", "literals"):
        a, *others = map(str.encode, inputs[sample])
        kinds.extend(scan.compare(a, other) for other in others)
    a, b, c, *bad = map(str.encode, inputs["definitions"])
    subset = {"sample": ["zf"]}
    inventory = scan.inventory(a+b, c+a, subset, True)
    facts.append([inventory[k] for k in ("added", "removed", "totals")])
    for text in (*bad, b):
        verdict(bits, scan.inventory, a, text, subset)

    expected = branch_signatures()["AddrTop"][1]+"\n{\n  foo(zcbz3776);\n}"
    other = expected.replace("zcbz3776", "zcbz3801")
    facts.append(proj.normalized("AddrTop", other) == expected)
    for pair in inputs["signatures"]:
        verdict(bits, proj.normalized, "AddrTop", other.replace(*pair))

    def program(body):
        head = "function BranchNotTaken (branchtype, branch_conditional) = {"
        return json.loads(branch_text("fall", branch_parse("BranchNotTaken", head+body+" }", False)))

    facts.extend([program(inputs["bodies"][0]), suffix("cleanup_0", "cleanup_")])
    for body in inputs["bodies"][1:]:
        verdict(bits, program, body)
    for label in inputs["labels"]:
        verdict(bits, suffix, label, "cleanup_")
    for text in inputs["unsafe"]:
        verdict(bits, string_list, [text])
        verdict(bits, branch_text, "render", [[text], [".done (.lit .unit)"]])
    for row in inputs["routes"]:
        verdict(bits, routes, [row]*64)
    verdict(bits, declarations, "old", ([], []), ([], []), [True]*10, True)
    report("controls", facts, bits)


def dispatch_slots(model, tables, current):
    return json.loads(run_checker(ARGUMENTS, ["slots", str(int(current))], [model, encoded(tables)]))


def emission(proj, path):
    bits, sizes, reports = bytearray(), [], []
    groups = group_sizes()
    raw = proj.pin.read(path, 512 << 20, proj.MODEL)
    index = proj.census.index(raw)
    spans = {name.encode(): (part.start, part.stop) for name, part in index.items()}
    tables = {key: [(tag,) for tag in range(n)] for key, n in groups.items()}
    first, last = spans[b"z__DecodeA64_Reserved"]
    entries = re.findall(rb"zghz3\d+", raw[first:last])
    a, b = entries[0], entries[2]
    check(len(a) == len(b), "different dispatch storage widths")

    def observe(code):
        try:
            dispatch_slots(code, tables, True)
        except ValueError as err:
            return str(err)
        return ""

    reports.append(observe(raw[:first]+raw[first:last].replace(a, b)+raw[last:]))
    for text in (b"  CREATE(sail_int)(&"+a+b");", b"  KILL(sail_int)(&"+b+b");"):
        check(raw.count(text) == 1, "ambiguous dispatch lifetime")
        reports.append(observe(raw.replace(text, b" "*len(text))))
    reports.append(observe(raw+b"\nvoid unexpected(void) { KILL(sail_int)(&"+a+b"); }\n"))

    def guard(code, group):
        entries = decoder_cases(code.encode(), group, True)
        row, skip, *_ = entries[0]
        clause = re.search(r"&zSEE, INT64_C\((\d+)\)", row)
        if clause is None:
            raise RuntimeError("missing first dispatch clause")
        head = row.split("CONVERT_OF(sail_int, mach_int)(&zSEE,")[0]
        packet = run_checker(ARGUMENTS, ["guard"], [head.encode()], trailing=[clause[1], skip])
        run_checker("reconciliation/hidden_graph", ["guards"], [b"["+packet+b"]"])

    changes = probes()["guard"]
    for group in groups:
        original = raw[index["z__DecodeA64_"+group]].decode()
        rows = decoder_cases(original.encode(), group, True)
        sizes.append(len(rows))
        verdict(bits, decoder_cases, original.encode(), group, False)
        for pair in changes:
            before, after = [s.replace("#", rows[0][1]).replace("@", rows[0][2]) for s in pair]
            changed = original.replace(before, after, 1)
            check(original != changed, "dispatch control missed its target")
            verdict(bits, guard, changed, group)
    report("emission", [sizes, reports], bits)


def ledger(mode, *inputs, paths=()):
    return run_checker("reconciliation/operand_checks", ["replay-"+mode,HERE,*paths], inputs)


@lru_cache(maxsize=1)
def replay_plan():
    return json.loads(ledger("plan"))


def verify_reports(reports):
    return int(ledger("count",encoded(reports)))


def retained(proj, root):
    from copy import deepcopy

    inputs, bits = probes(), bytearray()
    obs = json.loads(proj.pin.read(root/"observations.json", 2 << 20, proj.REPORT))
    reports = json.loads((root/"reports.json").read_bytes())
    count = verify_reports(reports)
    declared = json.loads((root/"summary.json").read_bytes())["conclusions"]
    for key, text in reports.items():
        verdict(bits, verify_reports, {**reports, key: text+"unexpected axiom\n"})
    address, context = obs["address"], obs["context"]
    actual = [
        branch_text("witness", obs["programs"]),
        witness(obs["old"], obs["fresh"], obs["sail"], obs["generated"]),
        proj.translation_flow.witness(address),
        proj.translation_context.witness(context),
    ]
    names = ("BranchCode", "BranchObservations", "AddressInstances", "ContextTables")
    saved = [(root/(name+".lean")).read_text() for name in names]
    facts = [
        obs["old"][1] != obs["fresh"][1], obs["sail"] == obs["generated"],
        obs["sail"] != obs["prior"], address["current"] == address["output"],
        address["current"] != address["snapshot"], context["sail"] == context["generated"],
        len(context["controls"]),
    ]
    for op in inputs["ops"]:
        changed = deepcopy(address)
        changed["current"][0][0] = op
        verdict(bits, proj.translation_flow.witness, changed)
    changed = deepcopy(context)
    changed["generated"]["contexts"][0][0] = "changed.axiom"
    verdict(bits, proj.translation_context.witness, changed)
    for key in inputs["keys"]:
        changed = dict(obs)
        del changed[key]
        facts.append(proj.digest(proj.canonical(changed)) != proj.REPORT)
    report("retained", [len(reports), count, declared, facts], bits, encoded(actual), encoded(saved))


def observe():
    import os
    if __package__:
        from . import regenerated_projection as proj
    else:
        import regenerated_projection as proj

    portable(proj)
    if code := os.getenv("MAKOTO_TEST_SAIL_C"):
        emission(proj, Path(code))
    if data := os.getenv("MAKOTO_TEST_REGENERATED"):
        retained(proj, Path(data))


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", action="store_true", required=True)
    parser.parse_args()
    observe()
