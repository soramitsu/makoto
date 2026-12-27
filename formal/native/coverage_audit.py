"""Pass linked routines and proof observations to the Makoto inventory checker."""
import json
import struct

from core_binding import run_checker
from macho import require


def proof_inventory(image, core, results):
    entries = image.core_entries(core)
    by_address = {}
    evidence = {}
    for i, (address, _) in entries.items():
        fn = core["fns"][i]["name"]
        name = fn["module"] + "::" + fn["name"]
        by_address[address] = (i, name)
        evidence[name] = []
    table = [by_address.get(address) for address in image.starts]
    require(sum(entry is not None for entry in table) == len(entries), "incomplete native entry table")
    code = bytearray()
    for address, entry in zip(image.starts, table):
        body = image._function_bytes(address)
        code.extend(struct.pack("<QQQ", address, len(body), entry is not None))
        code.extend(body)

    groups = {group: list(items) for group, items in results.items()}
    document = json.dumps({"entries": table, "groups": list(groups.values())}, separators=(",", ":"))
    rows, calls = json.loads(run_checker("inventory", [], [document.encode(), code]))

    # The checker returns function-start ordinals. Preserve the original
    # checker-specific metadata and the inventory's lexical output order.
    def names(indices):
        return sorted(table[i][1] for i in indices)

    items = ((group, item) for group, group_rows in groups.items() for item in group_rows)
    for (group, item), (owner, *deps) in zip(items, rows, strict=True):
        evidence[table[owner][1]].append({**item, "checker": group, "requires_entries": names(deps)})
    return evidence, {entry[1]: names(edges) for entry, edges in zip(table, calls, strict=True) if entry}
