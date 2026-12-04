"""Compose released payload, collection, tag, array and encoder refinement evidence."""

from flow import linkage, signed, words
from macho import require
from release.container_domains import Domains
from release import (container_arrays, container_bulk, container_collections, container_readers,
                     container_spans, container_tags, container_writers)


def outgoing(start, code, entries, stubs):
    """Resolve all interprocedural branches, including those in bounded fallback code."""
    targets = set()
    imports = set()
    for index, word in enumerate(words(code)):
        if word >> 26 in (5, 37):
            target = start + 4 * (index + signed(word & 0x3ffffff, 26))
            if not start <= target < start+len(code):
                if target in stubs:
                    require(stubs[target] in {"_memcpy", "_memmove"}, "unmodeled container import")
                    imports.add(stubs[target])
                else:
                    require(target in entries, "unresolved release container callee")
                    targets.add(entries[target])
    return targets, imports


def run(image, core, out, available, replay_domains=None):
    domains = Domains(image, core)
    entries = image.core_entries(core)
    routines = {core["fns"][i]["name"]["module"]+"::"+core["fns"][i]["name"]["name"]: v
                for i, v in entries.items()}
    by_address = {v[0]: k for k, v in routines.items()}
    stubs, _ = linkage(image)
    rows = []
    established = set(available)
    for name, check, needs in (
        ("writers", container_writers.check, False),
        ("readers", container_readers.check, False),
        ("bulk", container_bulk.check, False),
        ("arrays", container_arrays.check, False),
        ("collections", container_collections.check, True),
        ("tags", container_tags.check, True),
        ("spans", container_spans.check, True),
    ):
        args = (image, core, out / name)
        counts = check(*args, established, domains) if needs else check(*args)
        # These groups verify some callees and callers together. Publish only
        # in topological order, and fail if the machine has an uncovered edge.
        pending = dict(counts)
        while pending:
            ready = []
            for entry, count in pending.items():
                deps, linked = outgoing(*routines[entry], by_address, stubs)
                if deps <= established:
                    row = {"name":entry, "reachable_words":count, "requires_entries":sorted(deps)}
                    if linked:
                        row.update(linked_imports=sorted(linked), requires_imports=["_memcpy"])
                    rows.append(row)
                    ready.append(entry)
            require(ready, "missing release native dependency for " + str(sorted(pending)))
            established.update(ready)
            for entry in ready:
                del pending[entry]
    require(len(rows) == len({row["name"] for row in rows}) == 39, "incomplete container evidence")
    domains.prove(out / "reader-domains", replay_domains)
    return rows
