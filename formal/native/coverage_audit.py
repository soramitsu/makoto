"""Bind proof evidence to Core and recover interprocedural calls from linked words."""
from graphlib import CycleError, TopologicalSorter
from hashlib import sha256

from flow import signed, words
from macho import require


def proof_inventory(image, core, results):
    entries = image.core_entries(core)
    names = {}
    evidence = {}
    for i, (address, body) in entries.items():
        fn = core["fns"][i]["name"]
        name = fn["module"] + "::" + fn["name"]
        require(name not in names.values(), "ambiguous qualified Core name " + name)
        names[address] = name
        evidence[name] = []
    for group, items in results.items():
        for item in items:
            name = item["name"]
            require(name in evidence, "proof for unknown Core function " + name)
            require(all(row["checker"] != group for row in evidence[name]), "duplicate proof row " + name)
            require("checker" not in item, "reserved proof identity field")
            deps = item.get("requires_entries", [])
            require(isinstance(deps, list) and all(isinstance(s, str) for s in deps), "invalid proof dependencies")
            # Some specialized checkers also document dependencies alongside
            # external ABI hypotheses. Preserve the hypotheses and resolve the
            # qualified Core names to the same inventory as structured edges.
            dependencies = set(deps)
            for assumption in item.get("assumes", []):
                label = assumption.removeprefix("certified ")
                if "::" in label:
                    dependencies.add(label)
            require(dependencies <= evidence.keys(), "assumed unknown Core function in " + name)
            evidence[name].append({**item, "checker": group, "requires_entries": sorted(dependencies)})
    for i, (address, body) in entries.items():
        name = names[address]
        ident = {"id": i, "address": address, "bytes": len(body), "machine_sha256": sha256(body).hexdigest()}
        for row in evidence[name]:
            for k, value in ident.items():
                require(row.get(k, value) == value, f"{name}: mismatched proof {k}")
            require(all(evidence[dep] for dep in row["requires_entries"]), "unproved callee in " + name)
    # A corroborating row can discharge a function even if a second checker
    # uses it indirectly. Every certificate still needs grounded dependencies.
    known = set()
    while True:
        progress = {name for name, rows in evidence.items() if name not in known and
                    any(known.issuperset(row["requires_entries"]) for row in rows)}
        if not progress:
            break
        known.update(progress)
    require(all(not rows or name in known and all(known.issuperset(r["requires_entries"]) for r in rows)
                for name, rows in evidence.items()), "circular or ungrounded proof dependencies")

    # Follow statically resolved BL and out-of-routine B instructions through
    # compiler helpers. All instructions and these destinations were already
    # checked by the separate whole-image control-flow certificate.
    calls = {addr: set() for addr in image.starts}
    for addr, dests in calls.items():
        body = image._function_bytes(addr)
        for ix, word in enumerate(words(body)):
            if word & 0x7C000000 == 0x14000000:
                dest = addr + ix * 4 + 4 * signed(word & 0x03FFFFFF, 26)
                if dest in calls and (word >> 31 or not addr <= dest < addr + len(body)):
                    dests.add(dest)
    try:
        order = list(TopologicalSorter(calls).static_order())
    except CycleError as err:
        raise ValueError("recursive native calls require a termination certificate") from err
    frontier = {}
    for addr in order:
        frontier[addr] = set()
        for callee in calls[addr]:
            frontier[addr].update({names[callee]} if callee in names else frontier[callee])
    return evidence, {names[addr]: sorted(frontier[addr]) for addr in names}
