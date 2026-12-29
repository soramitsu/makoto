"""Host bindings for the generated C inventory and branch-token observations.

The Lean reader independently checks complete token lists against both
grammars. No compiler-generated name, expression or statement becomes
executable Lean source.
"""
import json
from pathlib import Path
import re
import sys

if __package__:
    from . import sail_preflight as pin
    from . import branch_project
else:
    import sail_preflight as pin
    import branch_project

check = pin.check
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, run_checker
sys.path.pop(0)

CHECKER = "reconciliation/branch_readback"
RECORDER = "reconciliation/recorder_checks"


EMISSIONS = "reconciliation/compiler_views"

# The scope and translation readers still match individual token spellings.
LABEL = rb"(?:case|cleanup|end_cleanup|end_function|end_block_exception|finish_match|for_start|for_end|loop_start|loop_end)_"
NAME = re.compile(rb"("+LABEL+rb"|z(?:cb|gs|ga|gh|u|\w+shadow)z3)([0-9]+)")


def index(code):
    spans = json.loads(run_checker(EMISSIONS, ["index"], [code]))
    return {name:slice(*span) for name,span in spans.items()}


def lex(raw):
    data = run_checker(EMISSIONS, ["tokens"], [raw])
    return iter(data.split(b"\n")[1:-1])


def correspond(left, right):
    mapping = json.loads(run_checker(EMISSIONS, ["mapping"], [left,right]))
    return {k.encode():v.encode() for k,v in mapping.items()}


def rename(raw, mapping):
    if not raw:
        return raw
    names = {k.decode():v.decode() for k,v in mapping.items()}
    return run_checker(EMISSIONS, ["rename"], [encoded(names),raw])


def groups(code, reached):
    if __package__:
        from . import sail_correspondence as tables
    else:
        import sail_correspondence as tables
    _,calls,_ = tables.source_tables(code.decode())
    inputs = dict(calls=calls,reached=reached,groups=list(tables.GROUPS),
                  profiles=list(branch_project.SIGNATURES),helpers=pin.BASE_HELPERS)
    return json.loads(run_checker(EMISSIONS, ["targets"], [encoded(inputs)]))


def inventory(prior, fresh, selected, complete=False):
    mode = "complete" if complete else "selected"
    return json.loads(run_checker(EMISSIONS, [mode], [encoded(selected),prior,fresh]))


def callback(mode, *inputs, paths=()):
    return json.loads(run_checker(RECORDER, [mode], inputs, trailing=paths))


def protocol(sources):
    return callback("checked", (HERE/"step_stream.h").read_bytes(), encoded(sources))


def recorder_witness(data):
    header = (HERE/"regenerated_run.h").read_bytes()
    template = HERE/"recorder_checks/RecorderReadback.lean.in"
    return run_checker(RECORDER, ["witness"], [header, encoded(data)], trailing=[template]).decode()


def read(mode, value):
    return run_checker(CHECKER, [mode], [encoded(value)]).decode()


def tokens(text, c):
    return json.loads(run_checker(CHECKER, ["c" if c else "sail"], [text.encode()]))


def one(pattern, text, label):
    matches = list(re.finditer(pattern, text, re.M | re.S))
    check(len(matches) == 1, "expected one "+label)
    return matches[0]


def sail_tokens(directory, version):
    _, stubs, fetch = branch_project.inputs(directory, version)
    hint = one(r"^function Hint_Branch\b.*?^}", stubs, "hint")
    reset = one(r"if Branchtypetaken == BranchType_RESET then \{.*?__InstructionExecute\(\)",
                fetch, "reset")
    return [tokens(m[0], False) for m in (hint, reset)]


def suffix(word, prefix):
    return int(read("suffix", [word, prefix]))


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
    return read("strings", ts)


def literal(pair):
    return read("literal", pair)


def declarations(name, a, b, nums, current):
    return read("declare", [name, a, b, nums, current])


def routes(rows):
    return read("routes", rows)


def witness(old, fresh, sail, generated):
    return read("witness", [old, fresh, sail["table"], generated["table"]])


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


def portable(proj):
    """Observe the host APIs on inputs supplied by the Makoto reader."""
    p, scan = proj.program, proj.census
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

    expected = proj.bp.SIGNATURES["AddrTop"][1]+"\n{\n  foo(zcbz3776);\n}"
    other = expected.replace("zcbz3776", "zcbz3801")
    facts.append(proj.normalized("AddrTop", other) == expected)
    for pair in inputs["signatures"]:
        verdict(bits, proj.normalized, "AddrTop", other.replace(*pair))

    def program(body):
        head = "function BranchNotTaken (branchtype, branch_conditional) = {"
        return list(p.program("BranchNotTaken", head+body+" }", False))

    facts.extend([program(inputs["bodies"][0]), suffix("cleanup_0", "cleanup_")])
    for body in inputs["bodies"][1:]:
        verdict(bits, program, body)
    for label in inputs["labels"]:
        verdict(bits, suffix, label, "cleanup_")
    for text in inputs["unsafe"]:
        verdict(bits, string_list, [text])
        verdict(bits, p.render, [[text], [".done (.lit .unit)"]])
    for row in inputs["routes"]:
        verdict(bits, routes, [row]*64)
    verdict(bits, declarations, "old", ([], []), ([], []), [True]*10, True)
    report("controls", facts, bits)


def emission(proj, path):
    if __package__:
        from . import regenerated_handlers as reader
    else:
        import regenerated_handlers as reader

    sc, bits, sizes, reports = reader.sc, bytearray(), [], []
    raw = proj.pin.read(path, 512 << 20, proj.MODEL)
    index = proj.census.index(raw)
    spans = {name.encode(): (part.start, part.stop) for name, part in index.items()}
    tables = {key: [(tag,) for tag in range(n)] for key, n in sc.GROUPS.items()}
    first, last = spans[b"z__DecodeA64_Reserved"]
    entries = reader.rb.SLOT.findall(raw[first:last])
    a, b = entries[0], entries[2]
    check(len(a) == len(b), "different dispatch storage widths")

    def observe(code):
        try:
            reader.dispatch_slots(code, spans, tables, True)
        except ValueError as err:
            return str(err)
        return ""

    reports.append(observe(raw[:first]+raw[first:last].replace(a, b)+raw[last:]))
    for text in (b"  CREATE(sail_int)(&"+a+b");", b"  KILL(sail_int)(&"+b+b");"):
        check(raw.count(text) == 1, "ambiguous dispatch lifetime")
        reports.append(observe(raw.replace(text, b" "*len(text))))
    reports.append(observe(raw+b"\nvoid unexpected(void) { KILL(sail_int)(&"+a+b"); }\n"))

    def guard(code, group):
        entries = list(sc.generated_cases(code, group, sail019=True))
        row, skip, *_ = entries[0]
        clause = re.search(r"&zSEE, INT64_C\((\d+)\)", row)
        if clause is None:
            raise RuntimeError("missing first dispatch clause")
        head = row.split("CONVERT_OF(sail_int, mach_int)(&zSEE,")[0]
        sc.generated_guard(head, int(clause[1]), skip)

    changes = probes()["guard"]
    for group in sc.GROUPS:
        original = raw[index["z__DecodeA64_"+group]].decode()
        rows = list(sc.generated_cases(original, group, sail019=True))
        sizes.append(len(rows))
        verdict(bits, lambda: list(sc.generated_cases(original, group)))
        for pair in changes:
            before, after = [s.replace("#", rows[0][1]).replace("@", rows[0][2]) for s in pair]
            changed = original.replace(before, after, 1)
            check(original != changed, "dispatch control missed its target")
            verdict(bits, guard, changed, group)
    report("emission", [sizes, reports], bits)


def retained(proj, replay, root):
    from copy import deepcopy

    inputs, bits = probes(), bytearray()
    obs = json.loads(proj.pin.read(root/"observations.json", 2 << 20, proj.REPORT))
    reports = json.loads((root/"reports.json").read_bytes())
    count = replay.verify(reports)
    declared = json.loads((root/"summary.json").read_bytes())["conclusions"]
    for key, text in reports.items():
        verdict(bits, replay.verify, {**reports, key: text+"unexpected axiom\n"})
    address, context = obs["address"], obs["context"]
    actual = [
        proj.program.witness(*obs["programs"]),
        witness(obs["old"], obs["fresh"], obs["sail"], obs["generated"]),
        replay.translation_flow.witness(address),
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
        verdict(bits, replay.translation_flow.witness, changed)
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
        from . import regenerated_projection as proj, regenerated_replay as replay
    else:
        import regenerated_projection as proj
        import regenerated_replay as replay

    portable(proj)
    if code := os.getenv("MAKOTO_TEST_SAIL_C"):
        emission(proj, Path(code))
    if data := os.getenv("MAKOTO_TEST_REGENERATED"):
        retained(proj, replay, Path(data))


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", action="store_true", required=True)
    parser.parse_args()
    observe()
