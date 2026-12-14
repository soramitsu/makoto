"""Exercise the batch Core projection independently of the release digest pins."""

import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import source
else:
    import source


def rejected(label, run, arg, reason):
    try:
        run(arg)
    except ValueError as exc:
        if reason not in str(exc):
            raise
    else:
        raise ValueError(f"accepted changed {label}")


def statements(body):
    for index, statement in enumerate(body):
        kind = statement["kind"]
        if "Ghost" in kind:
            continue
        yield body, index, statement
        if "If" in kind:
            yield from statements(kind["If"]["then_block"])
            yield from statements(kind["If"]["else_block"])
        if "While" in kind:
            yield from statements(kind["While"]["head"])
            yield from statements(kind["While"]["body"])
        if "Switch" in kind:
            for arm in kind["Switch"]["arms"]:
                yield from statements(arm["body"])


def projection_controls(core):
    source.project(core)
    removed = {}
    sites = {}
    for i in (source.ADD, source.ONE, source.BATCH):
        fn = core["fns"][i]
        name = fn["name"]["name"]
        sites[name] = {}
        for block, index, stmt in statements(fn["body"]):
            sites[name][stmt["site"]] = stmt["kind"]
            del block[index]
            rejected(f"{name} site {stmt['site']}", source.project, core, name + " executable")
            block.insert(index, stmt)
        removed[name] = len(sites[name])

    # Keep each statement and change just one operand. These must fail even
    # when fed directly to the projector with no artifact or Ofuda to consult.
    add, one, batch = (sites[name] for name in ("add_wide", "record_one", "record_batch"))
    functions = core["fns"]
    types = core["types"]
    controls = [
        ("limb order", types[0]["Struct"]["fields"][0], "name", "lo", "Wide"),
        ("counter width", types[1]["Struct"]["fields"][4], "ty", source.U8, "Totals"),
        ("return width", types[3]["Struct"]["fields"][1], "ty", source.U64, "Outcome"),
        ("slice access", functions[source.BATCH]["params"][1], "mode", "RefMut", "parameters"),
        ("slice type", functions[source.BATCH]["locals"][1], "ty", {"Slice": source.U64}, "locals"),
        ("new precondition", functions[source.ONE], "requires", [True], "conditions"),
        ("helper type", functions[source.ADD], "ret", source.WIDE, "result"),
        ("carry boundary", add[4]["Let"]["rv"]["Binary"], "op", "Lt", "executable"),
        ("high limb increment", add[21]["Let"]["rv"]["Binary"], "rhs", source.integer(2), "executable"),
        ("flag check", one[25]["If"], "cond", {"Copy": 17}, "executable"),
        ("overflow code", one[46]["Return"], "value", source.integer(4, source.U8), "executable"),
        ("sum operand", one[43]["Call"]["args"][1], "Value", {"Copy": 3}, "executable"),
        ("write destination", one[64]["Assign"]["place"]["proj"][0], "Field", 3, "executable"),
        ("batch cap", batch[36]["Let"]["rv"]["Binary"], "rhs", source.integer(65536, source.SIZE), "executable"),
        ("loop guard", batch[44]["Let"]["rv"]["Binary"], "op", "Le", "executable"),
        ("index", batch[45]["BoundsCheck"], "index", {"Copy": 9}, "executable"),
        ("callee", batch[61]["Call"], "callee", {"Fn": source.ADD}, "executable"),
        ("column order", batch[61]["Call"]["args"][2], "Value", {"Copy": 42}, "executable"),
        ("exit code", batch[80]["Let"]["rv"]["Struct"]["fields"], 1, source.integer(0, source.U8), "executable"),
        ("boolean as index", batch[105]["Assign"]["place"], "local", False, "executable"),
        ("exit count", batch[118]["Let"]["rv"]["Cast"], "arg", {"Copy": 35}, "executable"),
    ]
    for name, dest, key, value, reason in controls:
        old, dest[key] = dest[key], value
        rejected(name, source.project, core, reason)
        dest[key] = old
    source.project(core)
    return {"deleted_statements": removed, "changed_operands_or_declarations": len(controls)}


def check(package: Path):
    source.check(package)
    relative = Path("target/release") / source.PACKAGE
    result = projection_controls(json.loads((package / relative).read_bytes()))
    with TemporaryDirectory(prefix="batch-source-") as tmp:
        root = Path(tmp)
        artifact = root / relative
        receipt = artifact.with_suffix(".ofuda")
        for name in [*source.SOURCES, relative, relative.with_suffix(".ofuda")]:
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_bytes((package / name).read_bytes())
        source.check(root)
        for suffix, old, new in (
            (".mkt", "if len > 65535", "if len > 65534"),
            (".spec.mkt", "pub code: u8", "pub code: u64"),
        ):
            path = root / ("src/reconciliation" + suffix)
            original = path.read_bytes()
            path.write_bytes(original.replace(old.encode(), new.encode(), 1))
            rejected(old, source.check, root, "source tree")
            path.write_bytes(original)
        original = receipt.read_bytes()
        ofuda = json.loads(original)
        ofuda["obligations"][0]["status"] = "open"
        receipt.write_bytes(source.canonical(ofuda))
        rejected("proof with unchanged summary", source.check, root, ofuda["obligations"][0]["id"])
        receipt.write_bytes(original)
        # Alter only a contract. The executable projection intentionally
        # ignores this, so update both Ofuda references to test the Core pin.
        core = json.loads(artifact.read_bytes())
        core["fns"][source.ONE]["ensures"].pop()
        source.project(core)
        raw = source.canonical(core)
        artifact.write_bytes(raw)
        ofuda = json.loads(original)
        ofuda["artifact"].update(size=len(raw), digest=source.digest("artifact", raw))
        ofuda["core"] = source.digest("core", raw)
        receipt.write_bytes(source.canonical(ofuda))
        rejected("contract and matching digests", source.check, root, "Core")
    result["release_mutations"] = 4
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, required=True)
    print(json.dumps(check(parser.parse_args().package), sort_keys=True))
