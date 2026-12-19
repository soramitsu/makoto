"""Translate the checked fallback using its actual eager Core calls."""
from pathlib import Path

if __package__:
    from . import delta_core as delta
else:
    import delta_core as delta

core, source = delta.core, delta.source
require, expect = core.require, source.expect


def project(program):
    interpreter = delta.count.grouped.GroupedTranslation(program)
    bindings = {
        "ADD": (source.ADD, [("hi", "lo"), "v"]),
        "ROW": (source.ONE, [core.totals("t"), *core.ROW]),
    }
    expected, terms = set(), {}
    for key, (fid, values) in bindings.items():
        fn = program["fns"][fid]
        expect(key + " parameter order", [p["local"] for p in fn["params"]], list(range(len(values))))
        terms[key] = interpreter.run(fid, dict(enumerate(values)), fn["body"])
        expected.update((fid, site) for site, _ in core.sites(fn["body"]))
    require(interpreter.visited == expected and len(expected) == 147, "incomplete checked fallback")
    return terms


def generate(package: Path, baseline: Path):
    program, digest = delta.room.carry_core.read(package)
    previous, pinned = delta.room.carry_core.read(baseline)
    expect("checked Core", [digest, pinned], [delta.CORE, delta.count.CORE])
    expect("checked types", program["types"], previous["types"])
    table = delta.patterns()
    sites = {table[f][0]: delta.check_function(program, f, table[f]) for f in (source.ADD, source.ONE)}
    terms = project(program)
    expect("unchanged checked helper expressions", terms, project(previous))
    return render(terms), {"core": digest, "baseline": pinned, "sites": sites}


def render(terms):
    terms = dict(terms)
    text = Path(__file__).with_name("DeltaChecked.lean.in").read_text()
    # Share the guarded-subtraction equivalence with the earlier grouped proof.
    grouped = Path(__file__).with_name("GroupedCore.lean.in").read_text()
    start = grouped.index("private theorem conservation ")
    terms["CONSERVATION"] = grouped[start:grouped.index("/-- Eager evaluation", start)].rstrip()
    for key, expr in terms.items():
        token = "@" + key + "@"
        require(text.count(token) == 1, "missing or repeated token " + token)
        text = text.replace(token, expr)
    return text

