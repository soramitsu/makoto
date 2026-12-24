#!/usr/bin/env python3
"""Bind complete Arm dispatch field lists to both actual callee signatures.

This is a data-only check. It reads no compiler object or cached proof state.
The sole generated model accepted is the compiler-repaired Sail 0.19 output.
"""
import argparse
from collections import Counter
from dataclasses import dataclass, replace
from hashlib import sha256
import json
from pathlib import Path
import re

import dispatch_c as emitted
import dispatch_source as source

check = source.check
MODEL = "296a03192944291f21b8619ef83c49e3a71a9bd6b17910c5a5c58c46a4d08b76"
FORMALS = "abd527e3a207b3ec5f12d48bada309f4259748971247875646b60fc309156c7d"
REPORT = "e4f2e9a66c58e9149537eb64bcbfc8e6c2f7131c637b370404637525b71bc5ae"
COUNT = 3939
FIELD_COUNT = 21597


def encode(name):
    check(re.fullmatch(r"[A-Za-z_]\w*", name, re.ASCII), "illegal source binder")
    return "z" + name.replace("z", "zz")


def insert(mapping, name, data):
    check(name not in mapping, "duplicate name " + name)
    mapping[name] = data


def shape(values):
    """The Sail unit, singleton and product patterns have distinct syntax."""
    if len(values) == 1:
        return values[0]
    return "(" + ", ".join(values) + ")"


@dataclass(frozen=True)
class Source:
    file: str
    group: str
    tag: int
    name: str
    signature: str
    pattern: str
    args: tuple
    slices: tuple


@dataclass(frozen=True)
class Target:
    prototype: str
    definition: str
    args: tuple
    slices: tuple


def read_source(files):
    """Independently resolve every source selector, val and function pattern."""
    signatures, definitions, sites = {}, {}, {}
    for filename, text in files.items():
        for m in re.finditer(r"^val (decode_\w+) : (.+)$", text, re.M):
            insert(signatures, m[1], (filename, m[2]))
        for m in re.finditer(r"^function (decode_\w+) ([^=\n]+) = \{$", text, re.M):
            insert(definitions, m[1], (filename, m[2]))
        for m in source.HEAD.finditer(text):
            group, _, _, tag, body = m.groups()
            calls = re.findall(r"^ +(decode_\w+)\(([\w, ]*)\)$", body, re.M)
            check(len(calls) == 1, "ambiguous Sail destination")
            name, raw = calls[0]
            actual = tuple(raw.split(", ")) if raw else ()
            bindings = {}
            for key, low, width in source.FIELD.findall(body):
                insert(bindings, key, (int(low), int(width)))
            check(Counter(actual) == Counter(bindings.keys()), "unbound or repeated Sail actual")
            fields = tuple(bindings[key] for key in actual)
            insert(sites, name, (filename, group, int(tag), actual, fields))
    check(signatures.keys() == definitions.keys() == sites.keys() and len(sites) == COUNT,
          "uncovered Sail decoder declaration")
    result = {}
    for name, (filename, group, tag, actual, fields) in sites.items():
        check(signatures[name][0] == definitions[name][0] == filename, "cross-file declaration")
        insert(result, encode(name), Source(filename, group, tag, name, signatures[name][1],
                                           definitions[name][1], actual, fields))
    return result


def read_target(model, tables, regions):
    """Retain the actual C local names before resolving them to operand slices."""
    signatures, definitions, calls = {}, {}, {}
    heads = re.compile(rb"^unit (zdecode_\w+)\(([^;\n]+)\)(;|\n\{)$", re.M)
    for m in heads.finditer(model):
        where = signatures if m[3] == b";" else definitions
        insert(where, m[1].decode("ascii"), m[2].decode("ascii"))
        if m[3] != b";" and m[2].startswith(b"unit "):
            formal = m[2].split(b" ")[-1]
            body = model[m.end():model.index(b"\n}\n", m.end())]
            check(not re.search(rb"\b"+re.escape(formal)+rb"\b", body), "used unit dummy")
    # The group parser has already rejected rebinding, unaccounted effects
    # and missing checks. Re-read each named slice and call independently.
    binding = re.compile(
        rb"^ +uint64_t (z\w+);\s+\1 = \(safe_rshift\(UINT64_MAX, 64 - ([0-9]+)\) "
        rb"& \((z\w+) >> INT64_C\(([0-9]+)\)\)\);$", re.M)
    actual = re.compile(rb"\bzcbz3\d+ = (zdecode_\w+)\(([\w, ]*)\);")
    for group, rows in tables.items():
        region = regions[group]
        operands = set(re.findall(rb"^ +(z\w+) = zmergez3var\.ztup1;$", region, re.M))
        variables = {}
        for m in binding.finditer(region):
            if m[3] in operands:
                insert(variables, m[1].decode("ascii"), (int(m[4]), int(m[2])))
        sites = list(actual.finditer(region))
        check(len(sites) == len(rows), "C call inventory " + group)
        for row, m in zip(rows, sites, strict=True):
            name = m[1].decode("ascii")
            check(row.target == name and name in signatures and name in definitions,
                  "unbound C target " + name)
            params = tuple(m[2].decode("ascii").split(", "))
            if params == ("UNIT",):
                slices = ()
            else:
                check(all(x in variables for x in params), "unresolved C local " + name)
                slices = tuple(variables[x] for x in params)
            insert(calls, name, Target(signatures[name], definitions[name], params, slices))
    check(signatures.keys() == definitions.keys() == calls.keys() and len(calls) == COUNT,
          "uncovered C decoder declaration")
    return calls


def bind(group, srow, crow, sail, c):
    """Check all four signature spellings and the two ordered call lists."""
    check(group == sail.group and srow.tag == crow.tag == sail.tag and
          srow.target == crow.target == encode(sail.name), "different decoder identity")
    arity = len(srow.fields)
    check(arity == len(sail.args) == len(sail.slices) == len(crow.fields) == len(c.slices)
          and len(set(sail.args)) == arity and len(set(c.args)) == len(c.args), "arity or alias")
    check(tuple(srow.fields) == sail.slices == c.slices and
          tuple((lo, 64-high) for high, lo in crow.fields) == sail.slices,
          "changed source or C argument slice")
    check(sail.pattern == shape(sail.args), "Sail formal order")
    if not arity:
        check(sail.signature == "unit -> unit" and c.args == ("UNIT",) and c.prototype == "unit",
              "unit signature or actual")
        stub = re.fullmatch(r"unit (zgsz3\d+)", c.definition)
        check(stub, "unit C formal")
        return [], stub[1]
    check(1 <= arity <= 12 and len(c.args) == arity, "non-unit arity")
    bits = [width for _,width in sail.slices]
    check(all(1 <= n <= 26 and 0 <= lo <= (16 if group == "T16" else 32)-n
              for lo,n in sail.slices), "invalid operand width")
    expected = shape(["bits("+str(n)+")" for n in bits]) + " -> unit"
    check(sail.signature == expected, "Sail formal types")
    check(c.prototype == ", ".join(["uint64_t"]*arity), "C prototype types")
    params = c.definition.split(", ")
    check(len(params) == arity and all(re.fullmatch(r"uint64_t z\w+", k) for k in params),
          "C definition types")
    names = [item.split(" ")[1] for item in params]
    check(names == list(map(encode, sail.args)) and len(set(names)) == arity, "C formal order")
    return [[s, t, width] for s,t,width in zip(sail.args, names, bits, strict=True)], None



def mutations(entries):
    """Independent post-binding controls, including equal-width permutations."""
    results = {}

    def reject(title, item, side, **edits):
        changed = list(item)
        changed[side] = replace(changed[side], **edits)
        check(tuple(changed) != item, "inactive control " + title)
        try:
            bind(*changed)
        except ValueError as exc:
            results[title] = {"target": item[1].target, "reason": str(exc)}
        else:
            raise ValueError("accepted wrong formal " + title)

    zero = next(e for e in entries if not e[3].args)
    single = next(e for e in entries if len(e[3].args) == 1)
    entry = next(e for e in entries if len(e[3].args) >= 2 and
                 e[3].slices[0][1] == e[3].slices[1][1] and e[3].slices[0] != e[3].slices[1])
    escape = next(e for e in entries if any("z" in k for k in e[3].args))
    s, c = entry[3:]
    names = c.definition.split(", ")

    def swap(xs):
        return (xs[1], xs[0], *xs[2:])

    reject("missing unit actual", zero, 4, args=())
    reject("wrong unit actual", zero, 4, args=("0",))
    reject("unit represented as word", zero, 4, definition="uint64_t zgsz300")
    reject("unit prototype omitted", zero, 4, prototype="")
    reject("unit source pattern", zero, 3, pattern="x")
    reject("unit source result", zero, 3, signature="unit -> bool")
    reject("singleton as tuple", single, 3, pattern="(" + single[3].pattern + ")")
    reject("different entry name", entry, 3, name=s.name+"_other")
    reject("swapped equal-width source formals", entry, 3, pattern=shape(swap(s.args)))
    reject("wrong source width", entry, 3,
           signature=re.sub(r"bits\(\d+\)", "bits(0)", s.signature, count=1))
    reject("C prototype signed", entry, 4, prototype=c.prototype.replace("uint64_t", "int64_t", 1))
    reject("C definition signed", entry, 4, definition=c.definition.replace("uint64_t", "int64_t", 1))
    reject("swapped equal-width C formals", entry, 4, definition=", ".join(swap(names)))
    reject("repeated C formal", entry, 4, definition=", ".join([names[0], names[0], *names[2:]]))
    reject("shortened C definition", entry, 4, definition=", ".join(names[:-1]))
    reject("incorrect z escaping", escape, 4,
           definition=", ".join("uint64_t z"+k for k in escape[3].args))
    reject("swapped actual slices", entry, 4, args=swap(c.args), slices=swap(c.slices))
    reject("alias at C call", entry, 4, args=(c.args[0], c.args[0], *c.args[2:]))
    reject("wrong source dispatch slices", entry, 1, fields=list(swap(entry[1].fields)))
    reject("wrong C dispatch slices", entry, 2, fields=list(swap(entry[2].fields)))
    reject("changed C SEE", entry, 2, tag=entry[2].tag+1)
    reject("changed dispatch target", entry, 1, target=entry[1].target+"_other")
    return results


def extract(packet, model_path):
    arm = packet/"inputs/new/arm-v9.4-a"
    info, _, _ = source.pin.arm(arm, "new")
    hashes = dict(info["inputs"])
    files = {name: source.pin.read(arm/name, 12 << 20, hashes[name]).decode()
             for name in source.INSTRUCTIONS}
    model = source.pin.read(model_path, 512 << 20, MODEL)
    original, _, _ = source.read(arm)
    generated, _, _, _, regions = emitted.read(model)
    check(original.keys() == generated.keys(), "unmatched dispatch group")
    sail = read_source(files)
    c = read_target(model, generated, regions)
    check(sail.keys() == c.keys(), "unmatched handler symbol")
    entries, formals, bindings = [], {}, {}
    groups, arities, widths = {}, Counter(), Counter()
    escaped = renamed = 0
    for group, rows in original.items():
        targets = generated[group]
        check(len(rows) == len(targets), "different dispatcher lengths")
        groups[group] = {"handlers": len(rows), "nullary": 0, "fields": 0}
        for a, b in zip(rows, targets, strict=True):
            key = a.target
            check(key in sail and key in c, "undeclared handler")
            sa, ca = sail[key], c[key]
            row = (group, a, b, sa, ca)
            vector, dummy = bind(*row)
            entries.append(row)
            insert(formals, key, vector)
            insert(bindings, key, {"group": group, "tag": a.tag, "file": sa.file,
                                   "name": sa.name, "actuals": list(ca.args),
                                   "slices": [list(pair) for pair in sa.slices],
                                   "unit_formal": dummy})
            arities[len(vector)] += 1
            widths.update(item[2] for item in vector)
            groups[group]["fields"] += len(vector)
            groups[group]["nullary"] += int(dummy is not None)
            if dummy is None:
                escaped += sum("z" in k for k in sa.args)
                renamed += sum(local != param for local, (_, param, _) in
                               zip(ca.args, vector, strict=True))
    check(len(formals) == COUNT and formals.keys() == c.keys()
          and sorted(v["tag"] for v in bindings.values()) == list(range(1, COUNT+1)),
          "incomplete formal environment")
    check(arities[0] == 33 and arities[1] == 54 and sum(widths.values()) == FIELD_COUNT,
          "wrong formal counts")
    report = {
        "model": MODEL, "instructions": {k: hashes[k] for k in files}, "groups": groups,
        "handlers": COUNT, "nullary": arities[0], "fields": FIELD_COUNT,
        "escaped_names": escaped, "renamed_call_locals": renamed,
        "arities": {str(n): arities[n] for n in sorted(arities)},
        "widths": {str(n): widths[n] for n in sorted(widths)},
        "controls": mutations(entries),
        "scope": "Formal parameters, positional call operands and return signatures only. "
                 "Handler bodies and execution semantics are separate obligations.",
    }
    return formals, bindings, report


def documents(packet, model_path):
    formals, bindings, report = extract(packet, model_path)
    data = {"formals.json": (json.dumps(formals, indent=2, sort_keys=True)+"\n").encode(),
            "bindings.json": (json.dumps(bindings, separators=(",", ":"), sort_keys=True)+"\n").encode()}
    report["files"] = {k: sha256(v).hexdigest() for k,v in data.items()}
    check(report["files"]["formals.json"] == FORMALS, "changed formal vector")
    data["report.json"] = (json.dumps(report, indent=2, sort_keys=True)+"\n").encode()
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", required=True, type=Path)
    parser.add_argument("--model", required=True, type=Path)
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("--out", type=Path)
    target.add_argument("--archive", type=Path)
    args = parser.parse_args()
    docs = documents(args.packet, args.model)
    if args.out:
        args.out.mkdir(parents=True, exist_ok=False)
        for name, data in docs.items():
            (args.out/name).write_bytes(data)
    else:
        for name, data in docs.items():
            check(source.pin.read(args.archive/name, 8 << 20, REPORT if name == "report.json" else None)
                  == data, "changed signature audit " + name)
    print("Matched 3,939 decoder entry signatures, 21,597 fields and 33 unit entries. "
          "Rejected 22 mutations.", sha256(docs["report.json"]).hexdigest())


if __name__ == "__main__":
    main()
