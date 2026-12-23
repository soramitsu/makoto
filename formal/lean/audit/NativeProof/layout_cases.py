"""Compare real vector element layouts with the checked ABI graph.

Generate ordinary 0.2 source, validate it and observe its ordered reserve
calls. Measure the actual C types passed to mk_vec_grow without running
the program. Recompute each stride from the interpreter source and derive
an independent graph from the validated Core declaration table. Also
check the complete nominal type inventory of the linked store.
"""
import argparse
import hashlib
import json
from os import pathsep
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import byte_reserve
from linked_goals import lean_environment, observer, prove_models

HERE = Path(__file__).resolve().parent
INTS = {"Usize": 64, **{sign + str(n): n for n in (8, 16, 32, 64, 128) for sign in ("I", "U")}}
GROW = re.compile(r"sizeof\((\w+)\), _Alignof\((\w+)\), &ok\);$")
DECLARATIONS = """
type Count = u32 where self > 0;
struct Empty {}
struct Entry { key: Vec<u8>, value: Vec<u8> }
struct Node { head: u8, tail: Option<Box<Node>> }
enum Tag { A, B }
enum Mixed { Empty, Long([u8; 17]), Aligned(u128) }
enum Payload { Empty, Pair(u8, u64), Many([u8; 17]) }
"""


def require(ok, message):
    if not ok:
        raise ValueError(message)


def corpus():
    cases = ["()", "bool", "usize", "Empty", "Entry", "Node", "Tag", "Mixed", "Payload", "Count",
             "Vec<u8>", "Box<Node>", "Shared<u8>", "Option<Box<Node>>", "Option<Shared<u8>>",
             "Option<Option<Box<Node>>>", "Option<Option<Shared<u8>>>", "[u128; 0]", "[u8; 65535]",
             "BigInt", "BigUint", "Option<BigInt>", "[BigUint; 3]", "Vec<BigInt>", "Total", "Option<Total>"]
    declarations = [DECLARATIONS]
    for width in (8, 16, 32, 64, 128):
        ty = f"u{width}"
        cases.extend([ty, f"i{width}", f"Option<{ty}>", f"Mutex<{ty}>"])
        if width < 128:
            cases.append(f"Atomic<{ty}>")
        for length in (0, 1, 3, 7, 9, 17):
            name = f"Pad{width}x{length}"
            declarations.append(f"struct {name} {{ a: [u8; {length}], b: {ty}, c: u8 }}")
            cases.extend([name, f"[{name}; 3]", f"Option<{name}>"])
    for t in ("Mixed", "Payload", "Entry", "Node", "Count", "Option<Box<Node>>", "Option<Vec<u8>>"):
        cases.extend([f"Option<{t}>", f"[{t}; 2]", f"Vec<{t}>"])
    # Last, so that the type indices in controls() stay the same.
    declarations.append("struct Total { exact: bool, sum: BigInt, count: BigUint }")
    cases = list(dict.fromkeys(cases))
    body = ["fn main() -> u8 uses alloc, io {"]
    for i, t in enumerate(cases):
        body.extend([f"  let mut v{i}: Vec<{t}> = vec_new();",
                     f"  let ok{i} = vec_try_reserve(&mut v{i}, 1);",
                     f"  print_bool(ok{i});"])
    return cases, "\n".join(declarations + body + ["  0", "}", ""])


def reserve_type(program, fid):
    fn = program["fns"][fid]
    if fn["intrinsic"] != {"Heap": "VecTryReserve"}:
        return None
    param, count = fn["params"]
    require(param["mode"] == "RefMut" and count["mode"] == "Value", "changed reserve parameters")
    require(fn["locals"][count["local"]]["ty"] == {"Int": "Usize"}, "changed reserve count")
    return fn["locals"][param["local"]]["ty"]["Vec"]


def elements(program):
    main = program["fns"][program["entry"]]
    for statement in main["body"]:
        call = statement["kind"].get("Call")
        if call:
            t = reserve_type(program, call["callee"]["Fn"])
            if t is not None:
                place = call["args"][0]["Mut"]
                require(not place["proj"] and main["locals"][place["local"]]["ty"] == {"Vec": t},
                        "unexpected projection or substituted vector")
                yield t


def growth_sites(source):
    result = []
    for line in source.splitlines():
        if " = mk_vec_grow(" in line:
            match = GROW.search(line)
            require(match and match[1] == match[2], f"unexpected C size or alignment in {line}")
            result.append(match[1])
    return result


def c_layouts(work, path, names):
    require(all(re.fullmatch(r"\w+", name) for name in names), "unexpected emitted C identifier")
    rows = [f'    printf("%zu %zu\\n", sizeof({t}), _Alignof({t}));' for t in names]
    (work / "probe.c").write_text("\n".join([
        "#include <stdio.h>", "#define main layout_entry", f'#include "{path.name}"',
        "#undef main", "int main(void) {", *rows, "    return 0;", "}", ""]), encoding="utf-8")
    subprocess.run(["cc", "-std=c11", "-O1", "probe.c", "-o", "measure"], cwd=work, check=True)
    lines = subprocess.check_output([work / "measure"], cwd=work, text=True).splitlines()
    return [[int(x) for x in line.split()] for line in lines]


def probe(work, exe, core, types, emitted):
    path = work / "elements.json"
    path.write_text(json.dumps(types), encoding="utf-8")
    return json.loads(subprocess.check_output([exe, "probe", core, path, emitted]))


def build(work, exe):
    labels, text = corpus()
    src = work / "main.mkt"
    src.write_text(text, encoding="utf-8")
    subprocess.run([exe, "build", src, work], check=True)
    core = work / "core.json"
    program = json.loads(core.read_bytes())
    types = list(elements(program))
    check_labels(program, labels, types)
    observed = probe(work, exe, core, types, work / "release.c")
    for mode in ("checked", "release"):
        path = work / (mode + ".c")
        names = growth_sites(path.read_text(encoding="utf-8"))
        check_names(program, types, names)
        measured = c_layouts(work, path, names)
        for name, rust, c in zip(labels, observed, measured, strict=True):
            require(rust == c, f"{mode} {name} interpreter {rust}, generated C {c}")
    return program, labels, types, observed


def nominal(program, ty):
    kind, index = next(iter(ty.items()))
    tag = "Refine" if kind == "Refined" else kind
    require(type(index) is int and 0 <= index < len(program["types"]), f"invalid {kind} slot")
    return program["types"][index][tag]


def base(program, ty):
    seen = set()
    while isinstance(ty, dict) and "Refined" in ty:
        require(ty["Refined"] not in seen, "cyclic refinement")
        seen.add(ty["Refined"])
        ty = nominal(program, ty)["base"]
    return ty


def spelling(program, ty):
    """Keep distinctions that disappear at the ABI, including refinements and pointer options."""
    if ty in ("Unit", "Bool"):
        return "()" if ty == "Unit" else "bool"
    if ty in ("BigInt", "BigUint"):
        return ty
    (kind, value), = ty.items()
    if kind == "Int":
        return value.lower()
    if kind in ("Struct", "Enum", "Refined"):
        name = nominal(program, ty)["name"]
        require(name["module"] == "main", f"unexpected corpus module {name}")
        return name["name"]
    if kind == "Array":
        return f"[{spelling(program, value[0])}; {value[1]}]"
    require(kind in ("Vec", "Box", "Shared", "Option", "Mutex", "Atomic"), f"unexpected wrapper {kind}")
    return f"{kind}<{spelling(program, value)}>"


def check_labels(program, labels, types):
    require(len(types) == len(labels), f"unexpected reserve count {len(types)}")
    require(len(set(labels)) == len(labels), "duplicate corpus labels")
    for label, ty in zip(labels, types, strict=True):
        require(spelling(program, ty) == label, f"changed source element {label}: {ty}")


def c_name(program, ty):
    ty = base(program, ty)
    if ty in ("Unit", "Bool"):
        return "mk_unit" if ty == "Unit" else "uint8_t"
    if ty in ("BigInt", "BigUint"):
        return "mk_big"
    (kind, value), = ty.items()
    if kind == "Int":
        bits = INTS[value]
        return "mk_u128" if bits == 128 else f"uint{bits}_t"
    if kind in ("Struct", "Enum"):
        return ("mk_s" if kind == "Struct" else "mk_e") + str(value)
    if kind == "Array":
        return f"mk_a{value[1]}_{c_name(program, value[0])}"
    if kind == "Option":
        payload = base(program, value)
        prefix = "" if isinstance(payload, dict) and ("Box" in payload or "Shared" in payload) else "mk_opt_"
        return prefix + c_name(program, value)
    require(kind in ("Vec", "Box", "Shared", "Mutex", "Atomic"), f"unexpected element {ty}")
    return f"mk_{kind.lower()}_{c_name(program, value)}"


def check_names(program, types, names):
    for ty, name in zip(types, names, strict=True):
        require(c_name(program, ty) == name, f"changed emitted element {ty}: {name}")


def calls(tree):
    if isinstance(tree, dict):
        if "Call" in tree and isinstance(tree["Call"], dict) and "callee" in tree["Call"]:
            yield tree["Call"]["callee"]["Fn"]
        for value in tree.values():
            yield from calls(value)
    elif isinstance(tree, list):
        for value in tree:
            yield from calls(value)


def store_sites(program, source):
    expected = []
    for fid, fn in enumerate(program["fns"]):
        for callee in calls(fn["body"]):
            t = reserve_type(program, callee)
            if t is not None:
                expected.append((fid, c_name(program, t)))
    actual = []
    owner = None
    for line in source.splitlines():
        match = re.fullmatch(r"static \w+ mk_fn(\d+)\(.*\) \{", line)
        if match:
            owner = int(match[1])
        elif line == "}":
            owner = None
        elif " = mk_vec_grow(" in line:
            actual.append((owner, growth_sites(line)[0]))
    require(len(expected) == 6 and actual == expected, f"changed growth sites {actual} vs {expected}")
    return actual


def store(work, exe, core, process):
    program = json.loads(core.read_bytes())
    source = process.read_text(encoding="utf-8")
    sites = store_sites(program, source)
    types = []
    for i, definition in enumerate(program["types"]):
        kind, = definition
        types.append({"Refined" if kind == "Refine" else kind: i})
    n = len(types)
    require(n == 14, "review the store type inventory")
    types.extend(t for i in range(len(program["fns"])) if (t := reserve_type(program, i)) is not None)
    require(len(types) == n + 2, "expected byte and bucket entry reserve specializations")
    names = [c_name(program, t) for t in types]
    require(sorted(name for _, name in sites) == ["mk_s6"] + ["uint8_t"] * 5, "changed element types")
    observed = probe(work, exe, core, types, process)
    measured = c_layouts(work, process, names)
    require(measured == observed, f"changed store layouts: {measured} vs {observed}")
    return program, [f"store_{i}_{t}" for i, t in enumerate(names)], types, observed


class Graph:
    """Topological order with back references to earlier shared representations."""
    def __init__(self, program):
        self.program = program
        self.nodes = []
        self.active = set()
        self.cache = {}

    def add(self, ty):
        key = json.dumps(ty, sort_keys=True)
        if key in self.cache:
            return self.cache[key]
        require(key not in self.active, "cyclic by-value dependency")
        self.active.add(key)
        if ty in ("Unit", "Bool"):
            op, children = "leaf", ty.lower()
        elif ty in ("BigInt", "BigUint"):
            op, children = "leaf", "big"
        else:
            require(isinstance(ty, dict) and len(ty) == 1, f"invalid type {ty}")
            (kind, value), = ty.items()
            if kind == "Int":
                op, children = "leaf", "i" + str(INTS[value])
            elif kind in ("Vec", "Task", "Box", "Shared", "Slice"):
                op, children = "leaf", "vector" if kind == "Vec" else kind.lower()
            elif kind == "Atomic":
                width = INTS[base(self.program, value)["Int"]]
                require(width <= 64, "unsupported wide atomic")
                # The interpreter looks up the payload itself. Erasing a
                # refinement here would hide a write to the nominal cache.
                op, children = "atomic", self.add(value)
            elif kind in ("Mutex", "Option"):
                op, children = kind.lower(), self.add(value)
            elif kind == "Array":
                elem, length = value
                require(type(length) is int and 0 <= length <= 65535, "invalid array bound")
                op, children = "array", (self.add(elem), length)
            elif kind == "Refined":
                op, children = "refine", self.add(nominal(self.program, ty)["base"])
            elif kind == "Struct":
                op, children = "record", [self.add(x["ty"]) for x in nominal(self.program, ty)["fields"]]
            elif kind == "Enum":
                info = nominal(self.program, ty)
                arms = info.get("payloads", [[] for _ in info["variants"]])
                require(arms and len(arms) == len(info["variants"]), "wrong number of payloads")
                op, children = "variants", [[self.add(x) for x in arm] for arm in arms]
            else:
                raise ValueError(f"unsupported element {ty}")
        self.active.remove(key)
        self.cache[key] = len(self.nodes)
        self.nodes.append((op, children))
        return self.cache[key]

    def lean(self, ty):
        self.add(ty)
        expr = "Graph.empty"
        for index, (op, arg) in enumerate(self.nodes):
            def ref(child):
                require(0 <= child < index, "non-preceding dependency")
                return f"⟨{index - 1 - child}, by decide⟩"

            def fields(xs):
                return "[" + ", ".join(map(ref, xs)) + "]"

            if op == "leaf":
                value = "." + arg
            elif op == "record":
                value = fields(arg)
            elif op == "variants":
                value = "[" + ", ".join(map(fields, arg)) + "]"
            elif op == "array":
                value = f"{ref(arg[0])} {arg[1]}"
            else:
                value = ref(arg)
            expr = f"(Graph.push {expr} (.{op} {value}))"
        return f"Graph {len(self.nodes)} :=\n  {expr}"


def declarations(batches):
    lines = ["import audit.NativeProof.LayoutCache", "namespace NativeProof.ObservedLayouts",
             "open ElementLayout", "open ByteReserve (Word)", "open WideReserve (nativePlan interpPlan)"]
    for batch, (program, labels, types, observed) in enumerate(batches):
        for index, (label, ty, (size, align)) in enumerate(zip(labels, types, observed, strict=True)):
            name = f"case{batch}_{index}"
            graph = Graph(program)
            definition = graph.lean(ty)
            lines.extend([
                f"-- {label}",
                f"def {name} : {definition}",
                f"theorem {name}_size : (native {name} 0).layout = ⟨{size}, {align}⟩ ∧",
                f"    (checked {name} 0).layout = some ⟨{size}, {align}⟩ := by",
                f"  rw [graph_eq]; exact ⟨rfl, rfl⟩",
                f"run_cmd checkNativeProofAxioms \x60\x60{name}_size",
                f"theorem {name}_cache (ids : List (Fin {len(graph.nodes)})) :",
                f"    (LayoutCache.walk {name} 0 (LayoutCache.requests {name} ids LayoutCache.empty).2).1 =",
                f"      some ⟨{size}, {align}⟩ := by",
                f"  rw [LayoutCache.warm_layout, {name}_size.2]",
                f"run_cmd checkNativeProofAxioms \x60\x60{name}_cache",
            ])
            if label.startswith("store_") and index >= len(program["types"]):
                lines.extend([
                    f"theorem {name}_reserve (len cap add : Word) (h : len ≤ cap) :",
                    f"    nativePlan len cap add {size} = interpPlan len.toNat cap.toNat add.toNat",
                    f"      ((stride {name} 0).getD 0) := by",
                    f"  have eq := reservation {name} 0 len cap add h (by rw [{name}_size.1]; decide)",
                    f"  rw [{name}_size.1] at eq",
                    f"  exact eq",
                    f"run_cmd checkNativeProofAxioms \x60\x60{name}_reserve",
                ])
    return "\n".join([*lines, "end NativeProof.ObservedLayouts", ""])


def sources():
    # Recheck the correspondence when a representation, integer width or
    # refinement rule changes. These are source pins, not a Rust semantics.
    src = HERE.parents[3] / "crates"
    byte_reserve.review("layout", (src / "makoto-interp/src/layout.rs").read_text().partition("#[cfg(test)]")[0])
    for path, start, end, expected in [
        ("makoto-cgen/src/layout.rs", "    fn define(", "    fn scalar_name(",
         "5e5f3c44d1d19b0a209866a000bcc6b23b287c2eb3e06cc6498b8b71502f8d7a"),
        ("makoto-core/src/ty.rs", "    pub fn bits(", "\n    }",
         "681777d65c44d2cd792a181baddfb936a0d28ca58af0b5d574d7d5c8718d7928"),
        ("makoto-core/src/ty.rs", "    pub fn base<'a>", "\n    }",
         "287225c9f0693cf7ca828c2e5c1edb2a75713d23412b9aa0cc3ca9a8cd94708c"),
    ]:
        code = byte_reserve.section((src / path).read_text(encoding="utf-8"), start, end)
        require(hashlib.sha256(code.encode()).hexdigest() == expected, f"review changed {path} {start}")


def controls(work, generated, linked):
    program, labels, types, observed = generated
    graph = Graph(program)
    graph.add({"Atomic": types[labels.index("Count")]})
    require(graph.nodes == [("leaf", "i32"), ("refine", 0), ("atomic", 1)],
            "lost the refined atomic dependency")
    release = (work / "release.c").read_text(encoding="utf-8")
    names = growth_sites(release)
    # Measure the edited type itself. A compiler diagnostic is not a size counterexample.
    edits = [
        ("Entry", "mk_vec_uint8_t f0; mk_vec_uint8_t f1; } mk_s2;",
         "mk_vec_uint8_t f0; mk_vec_uint8_t f1; uint8_t extra; } mk_s2;"),
        ("Mixed", "mk_u128 f0; } v2; } u; } mk_e5;", "uint64_t f0; } v2; } u; } mk_e5;"),
        ("Pad64x1", "mk_a1_uint8_t f0; uint64_t f1; uint8_t f2;",
         "mk_a1_uint8_t f0; uint8_t f2; uint64_t f1;"),
        ("Option<Option<Box<Node>>>", "uint8_t tag; mk_box_mk_s3 value;",
         "uint8_t tag; mk_box_mk_s3 value; uint8_t extra;"),
        ("Total", "uint8_t f0; mk_big f1; mk_big f2;", "uint8_t f0; mk_big f1; mk_big f2; uint8_t extra;"),
    ]
    for label, before, after in edits:
        require(release.count(before) == 1, f"review C control for {label}")
        changed = work / "changed.c"
        changed.write_text(release.replace(before, after), encoding="utf-8")
        i = labels.index(label)
        measured, = c_layouts(work, changed, [names[i]])
        require(measured != observed[i], f"unchanged layout after mutation of {label}")
    # BigInt and BigUint share one C type. Only the source labels tell them apart.
    i, j = labels.index("BigInt"), labels.index("BigUint")
    require(names[i] == names[j] == "mk_big", "review the shared big integer representation")
    swapped = types.copy()
    swapped[i], swapped[j] = swapped[j], swapped[i]
    try:
        check_labels(program, labels, swapped)
    except ValueError as exc:
        require(str(exc).startswith("changed source element"), f"unexpected swap failure {exc}")
    else:
        raise ValueError("accepted exchanged big integer elements")
    # Unit and Bool are both one byte. Size and alignment alone cannot detect a swap.
    i, j = labels.index("()"), labels.index("bool")
    require(observed[i] == observed[j] and names[i] != names[j], "review equal-size control")
    for items, check, error in [
        (types, lambda xs: check_labels(program, labels, xs), "changed source element"),
        (names, lambda xs: check_names(program, types, xs), "changed emitted element"),
    ]:
        swapped = items.copy()
        swapped[i], swapped[j] = swapped[j], swapped[i]
        try:
            check(swapped)
        except ValueError as exc:
            require(str(exc).startswith(error), f"unexpected swap failure {exc}")
        else:
            raise ValueError(f"accepted {error} of the same size")
    core = linked[0]
    process = (work / "process.c").read_text(encoding="utf-8")
    for before, after in [
        ("sizeof(mk_s6), _Alignof(mk_s6), &ok", "sizeof(uint8_t), _Alignof(uint8_t), &ok"),
        ("sizeof(mk_s6), _Alignof(mk_s6), &ok", "sizeof(mk_s6), _Alignof(uint8_t), &ok"),
    ]:
        require(process.count(before) == 1, "review bucket growth control")
        try:
            store_sites(core, process.replace(before, after))
        except ValueError:
            continue
        raise ValueError(f"accepted changed growth site {after}")
    # A cyclic pointer is permitted, a by-value cycle has no finite layout.
    recursive = types[labels.index("Node")]
    require("Struct" in recursive, "expected a nominal node")
    fields = nominal(program, recursive)["fields"]
    saved = fields[-1]["ty"]
    try:
        fields[-1]["ty"] = recursive
        Graph(program).add(recursive)
    except ValueError as exc:
        require(str(exc) == "cyclic by-value dependency", "unexpected cycle error")
    else:
        raise ValueError("expanded a by-value cycle")
    finally:
        fields[-1]["ty"] = saved
    print("Detected five changed C layouts, two changed growth sites, three equal-size type swaps "
          "and a by-value cycle.", flush=True)


def cache_controls(work, release):
    # The probe needs private map entries, including the distinction between
    # a missing key and a cached oversized layout. Append it to an unmodified
    # copy of the module. The original interpreter has no audit hooks.
    root = HERE.parents[3]
    source = work / "cache.rs"
    module = root / "crates/makoto-interp/src/layout.rs"
    source.write_bytes(module.read_bytes() + b"\n" + (HERE / "layout_cache.rs").read_bytes())
    probe = observer(work, source, release, execution=True, root=root)
    subprocess.run([probe, work.parent / "core.json"], check=True)


def check(work, release, env, export=None):
    sources()
    dest = work / "layouts"
    dest.mkdir()
    cache_controls(dest, release)
    exe = observer(dest, HERE / "layout_cases.rs", release, execution=True)
    shutil.copyfile(work / "process.c", dest / "process.c")
    linked = store(dest, exe, work / "core.json", dest / "process.c")
    generated = build(dest, exe)
    controls(dest, generated, linked)
    module = "ObservedLayouts"
    file = dest / (module + ".lean")
    file.write_text(declarations([linked, generated]), encoding="utf-8")
    subprocess.run(["lean", "-DwarningAsError=true", "-DautoImplicit=false", "-o",
                    module + ".olean", file.name], cwd=dest, env=env, check=True)
    # The local module must be visible before the imported audit directory.
    replay = dict(env, LEAN_PATH=str(dest) + pathsep + env["LEAN_PATH"])
    subprocess.run(["leanchecker", module], cwd=dest, env=replay, check=True)
    if export is not None:
        export.mkdir()
        for name in (file.name, "main.mkt", "core.json", "checked.c", "release.c"):
            shutil.copyfile(dest / name, export / name)
        (export / "layouts.json").write_text(json.dumps([
            dict(label=label, element=ty, size=size, alignment=align)
            for _, labels, types, observed in (linked, generated)
            for label, ty, (size, align) in zip(labels, types, observed, strict=True)
        ], indent=2) + "\n", encoding="utf-8")
    print(f"Lean and leanchecker matched {len(generated[1])} element types in checked and release C, "
          "14 store declarations and both reservation specializations at six sites.", flush=True)


def models(work, env):
    prove_models(work, env, "ByteReserve", "WideReserve", "LayoutArithmetic", "ElementLayout", "LayoutCache")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--release", action="store_true", help="use release-mode Rust libraries")
    cli.add_argument("--store", type=Path, required=True, help="directory with linked core.json and process.c")
    cli.add_argument("--export", type=Path, help="new directory for the checked graphs and generated source")
    args = cli.parse_args()
    with tempfile.TemporaryDirectory(prefix="layout-check-") as temp:
        directory = Path(temp)
        for filename in ("core.json", "process.c"):
            shutil.copyfile(args.store / filename, directory / filename)
        environment = lean_environment(directory)
        models(directory, environment)
        check(directory, args.release, environment, args.export)
