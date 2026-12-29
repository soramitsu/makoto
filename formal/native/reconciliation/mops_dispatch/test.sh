#!/bin/sh
# Exercise the audit's Python dispatch reader against the same 480 paths
# checked independently by the Makoto mops_trials package. The selector
# predicates here model the MOPS subset, not the complete Sail decoder.
set -eu
cd "$(dirname "$0")/.."
python3 -B - <<'PY'
import json
from dataclasses import replace
from pathlib import Path

from dispatch_c import Row
from integrated_memory_binding import KIND, binding, check

fixtures = Path("mops_trials/fixtures")
selectors = json.loads((fixtures / "selectors.json").read_bytes())
words = json.loads((fixtures / "words.json").read_bytes())
tags = {(kind, option): tag for kind, option, tag in selectors}
check(len(tags) == len(selectors) == 40, "selector inventory")
check(len({row[4] for row in words}) == len(words) == 480, "opcode inventory")

# Copy selectors also match SET and SETG. Only the retry after the copy
# tag can select a set handler, and only when the size bits are zero.
routes = [([(27, 3, 3), (24, 2, 1)], "A64_LoadStore"), ([], "other")]
rows = []
for kind, option, tag in selectors:
    need = [(26, 1, int(kind in (0, 3))), (21, 1, 0), (10, 2, 1)]
    if kind < 2:
        need.append((12, 4, option))
    else:
        need.extend([(22, 2, 3), (30, 2, 0), (12, 2, option)])
    rows.append(Row(tag, need, [], False, [], KIND[kind], [], "fixture"))

retries = 0
for kind, option, stage, size, word, expected in words:
    actual = binding(word, routes, rows, tags, kind, option, stage, size)
    check(actual == expected, f"wrong dispatch for {word:#x}")
    retries += len(actual) == 2
check(retries == 24, "SET retry inventory")

def reject(reason, word, table=rows, kind=0):
    try:
        binding(word, routes, table, tags, kind, 0, 0, 0)
    except ValueError as error:
        check(str(error) == reason, str(error))
        return
    raise ValueError(f"accepted mutation: {reason}")

copy = 0x1d000400
reject("wrong root route", copy ^ (1 << 27))
reject("wrong root route", copy | 1)
reject("wrong copy tag", copy | (1 << 12))
reject("opcode route depends on register bits", copy,
       [replace(rows[0], need=[(5, 5, 0)]), *rows[1:]])
reject("additional selector predicate", copy, [replace(rows[0], nested=True), *rows[1:]])
reject("missing copy retry", 0x19c00400, rows[32:], kind=2)
reject("no LoadStore route", 0x19c00400, rows[:32], kind=2)
print("Checked 480 MOPS dispatch paths, 24 SET retries and seven refusals.")
PY
