"""Track the original descriptor copies between caller, bucket operations and drops."""
from copy import deepcopy
from itertools import combinations
from pathlib import Path
import re
import shutil

import arena_capture
import transfer_capture
from retry_c import require

HERE = Path(__file__).resolve().parent
MARK = " /* local observation */"


# (containing function, exact anchor, before/after, site, lvalue, guard).
# Observe the inner value of each populated option, excluding tag padding.
SITES = [
    ("main", "if (insert) {", "before", 1, "key", ""),
    ("main", "if (insert) {", "before", 2, "value", ""),
    ("mk_fn22", "v3 = mk_fn25(&(v1));", "before", 3, "v1", ""),
    ("mk_fn24", "v2 = mk_fn25(&((*v1)));", "before", 3, "*v1", ""),
    ("mk_fn22", "v3 = mk_fn25(&(v1));", "before", 4, "v2", ""),
    ("mk_fn22", "v15 = (mk_s6){ v1, v2 };", "after", 5, "v15", ""),
    ("mk_fn29", "v4 = mk_fn28(&((*v0)), v1);", "before", 6, "v1", ""),
    ("mk_fn28", "uint8_t ok;", "before", 7, "v1", ""),
    ("mk_fn28", "v2 = ok;", "after", 8, "v1", ""),
    ("mk_fn31", "v6 = mk_fn30(&((*v0).ptr[v5]), v2);", "before", 9, "v2", ""),
    ("mk_fn30", "mk_vec_uint8_t v4;", "before", 10, "v1", ""),
    ("mk_fn30", "transfer_end(&previous);"+transfer_capture.MARK, "after", 11, "previous", ""),
    ("mk_fn30", "transfer_end(&previous);"+transfer_capture.MARK, "after", 12, "v1", ""),
    ("mk_fn30", "v4 = previous;", "after", 13, "v4", ""),
    ("mk_fn30", "v5 = v4;", "after", 14, "v5", ""),
    ("mk_fn31", "v6 = mk_fn30(&((*v0).ptr[v5]), v2);", "after", 15, "v6", ""),
    ("mk_fn31", "v7 = v6;", "after", 16, "v7", ""),
    ("mk_fn22", "v10 = mk_fn31(&((*v0).f0.data[v9]), v8, v2);", "after", 17, "v10", ""),
    ("mk_fn22", "v11 = v10;", "after", 18, "v11", ""),
    ("mk_fn22", "v12 = (mk_opt_mk_vec_uint8_t){ .tag = 1, .value = v11 };", "after", 19, "v12.value", ""),
    ("mk_fn22", "v7 = v13;", "before", 20, "v13.u.v0.f0.value", ""),
    ("mk_fn22", "v7 = v13;", "after", 21, "v7.u.v0.f0.value", ""),
    ("mk_fn22", "mk_drop_mk_s5(&(v1));", "before", 22, "v1", ""),
    ("main", "error = r.tag;", "after", 23, "r.u.v0.f0.value", "!error && r.u.v0.f0.tag"),
    ("main", "inside = 0;", "before", 24, "old.value", "old.tag"),
    ("mk_fn32", "transfer_end(&removed);"+transfer_capture.MARK, "after", 25, "removed", ""),
    ("mk_fn32", "v4 = removed;", "before", 26, "removed", ""),
    ("mk_fn32", "v4 = removed;", "after", 27, "v4", ""),
    ("mk_fn32", "v5 = v4;", "after", 28, "v5", ""),
    ("mk_fn24", "v9 = mk_fn32(&((*v0).f0.data[v8]), v7);", "after", 29, "v9", ""),
    ("mk_fn24", "v10 = v9;", "after", 30, "v10", ""),
    ("mk_fn24", "v11 = (mk_vec_uint8_t){0};", "after", 31, "v11", ""),
    ("mk_fn24", "v12 = v11;", "after", 32, "v12", ""),
    ("mk_fn24", "mk_vec_uint8_t previous = v10.f1;", "after", 33, "previous", ""),
    ("mk_fn24", "v10.f1 = v12;", "after", 34, "v10", ""),
    ("mk_fn24", "v13 = previous;", "after", 35, "v13", ""),
    ("mk_fn24", "v14 = v13;", "after", 36, "v14", ""),
    ("mk_fn24", "mk_drop_mk_s6(&(v10));", "before", 37, "v15.value", ""),
    ("mk_fn24", "v6 = v15;", "after", 38, "v6.value", ""),
    ("mk_drop_mk_s6", "mk_drop_mk_s5(&(x->f0));", "before", 39, "*x", "row <= ROWS"),
    ("mk_drop_mk_s5", "mk_drop_mk_vec_uint8_t(&(x->f0));", "before", 40, "*x", "row <= ROWS"),
    ("mk_drop_mk_vec_uint8_t", "if (x->cap) mk_heap_free(x->ptr, x->cap * sizeof(uint8_t), _Alignof(uint8_t));",
     "before", 41, "*x", "row <= ROWS"),
]


def instrument(source, harness=False):
    require(MARK not in source, "duplicate local instrumentation")
    expected = [s for s in SITES if (s[0] == "main") == harness]
    lines, seen = [], []
    function = None
    for raw in source.splitlines(keepends=True):
        start = re.match(r"^(?:static \w+|int) (\w+)\(.*\) \{$", raw)
        if start:
            function = start[1]
        key = raw.strip()
        if key == '#include "header_observe.c" /* header observation */':
            lines.extend([raw, '#include "local_observe.c"'+MARK+"\n"])
            continue
        selected = [s for s in expected if s[:2] == (function, key)]
        for place in ("before", "after"):
            if place == "after":
                lines.append(raw)
            for desc in selected:
                _, _, when, site, expr, condition = desc
                if place == when:
                    seen.append(desc)
                    guard = f"if ({condition}) " if condition else ""
                    spaces = raw[:len(raw)-len(raw.lstrip())]
                    lines.append(spaces+guard+f"local_sample({site}, &({expr}), sizeof({expr}));"+MARK+"\n")
        if raw.startswith("}"):
            function = None
    require(sorted(seen) == sorted(expected), "missing or duplicate local site")
    result = "".join(lines)
    require(result.count(MARK) == len(expected)+int(not harness), "wrong local insertion count")
    require("".join(line for line in lines if not line.endswith(MARK+"\n")) == source, "local hook changed C")
    return result


def prepare(directory, code, fixture):
    code = instrument(code)
    fixture = instrument(fixture, True)
    shutil.copyfile(HERE / "local_observe.c", directory / "local_observe.c")
    (directory / "process.c").write_text(code)
    (directory / "table_cases.c").write_text(fixture)
    return code, fixture


def split(lines):
    # Each ordinal counts all B, S, W, T, F and E markers, including a
    # zero-byte transfer. Caller drops may still have local inputs after E.
    groups = [[] for _ in range(35)]
    other = []
    row = ordinal = clock = 0
    for line in lines:
        tag, *parts = line.split(" ")
        require(len(parts) >= 2 and all(re.fullmatch(r"0|[1-9][0-9]{0,19}", x) and
                                        int(x) < 2**64 for x in parts[:2]), "bad local timestamp")
        n, tick = map(int, parts[:2])
        if n != row:
            require(n == row+1 and (tag == "B" if n <= 35 else n == 36 and tag == "F"),
                    "bad local row boundary")
            row, ordinal, clock = n, 0, 0
        require(tick >= clock, "local clock went backwards")
        clock = tick + int(tag == "F")
        if tag != "L":
            other.append(line)
            ordinal += 1
            continue
        require(1 <= n <= 35 and len(parts) == 6 and
                all(re.fullmatch(r"[1-9][0-9]{0,19}", x) and int(x) < 2**64 for x in parts[2:5]),
                "malformed local observation")
        site, address, width = map(int, parts[2:5])
        require(site <= 41 and width in (24, 48), "wrong local site or width")
        groups[n-1].append([site, tick, ordinal, address, transfer_capture.words(parts[5], width)])
    return other, groups


def route(row, call, old, hit, slot):
    """Each item gives site, tick, preceding markers, owners and optional earlier object."""
    k, v = call["key"], call["value"]
    start = int(bool(k)) + int(bool(v))
    # Site 2 records the caller's zero initializer even on removal.
    yield 1, start, 1, [k], 0, 0
    yield 2, start, 1, [v], 0, 0
    insert = row["op"] == "insert"
    yield 3, start, 1, [k], 0 if insert else 1, 0

    def key(tick, position, owner, src):
        yield 40, tick, position, [owner], src, 0
        yield 41, tick, position, [owner], 40, 0

    def entry(tick, position, a, b, src):
        yield 39, tick, position, [a, b], src, 0
        yield from key(tick, position, a, 39)
        d = int(bool(a))
        yield 41, tick+d, position+d, [b], 39, 24

    if insert:
        yield 4, start, 1, [v], 0, 0
    if hit is None:
        if insert:
            for site in (5, 6, 7):
                yield site, start, 2, [k, v], 0, 0
            ready = start + int(bool(call["grant"])) + len(call["retired"])
            place = 3 + int(bool(call["grant"])) + 2*len(call["retired"])
            yield 8, ready, place, [k, v], 7, 0
            if call["error"]:
                yield from entry(ready, place, k, v, 8)
        else:
            yield from key(start, 3, k, 1)
        return

    first, prior = old[slot][hit]
    if insert:
        yield 9, start, 2, [v], 0, 0
        yield 10, start, 2, [v], 0, 0
        yield 11, start, 3, [prior], 0, 0
        yield 12, start, 3, [v], 10, 0
        for site in range(13, 22):
            yield site, start, 4, [prior], 0, 0
        yield 22, start, 4, [k], 3, 0
        yield from key(start, 4, k, 22)
        finish, place = start+int(bool(k)), 4+int(bool(k))
        yield 23, finish, place, [prior], 0, 0
    else:
        yield 25, start, 3, [first, prior], 0, 0
        for site in range(26, 31):
            yield site, start, 5, [first, prior], 25 if site == 26 else 0, 0
        for site in (31, 32):
            yield site, start, 5, [0], 0, 0
        yield 33, start, 5, [prior], 0, 0
        yield 34, start, 5, [first, 0], 30, 0
        for site in (35, 36, 37):
            yield site, start, 5, [prior], 0, 0
        yield from entry(start, 5, first, 0, 34)
        finish, place = start+int(bool(first)), 5+int(bool(first))
        yield 38, finish, place, [prior], 0, 0
    yield 24, finish, place, [prior], 0, 0
    if not insert:
        yield from key(finish, place+1, k, 1)
        place += int(bool(k))
        finish += int(bool(k))
    yield 41, finish, place+1, [prior], 24, 0


def decode(rows, owners, record, groups):
    """Resolve each descriptor against the allocations live at that observation."""
    live, old = {}, [[], [], [], []]
    for n, (row, call, events, observed) in enumerate(zip(rows, owners["calls"], record["calls"], groups,
                                                          strict=True), 1):
        base = record["tables"][n-1]
        slot = 0
        for byte in row["key"]:
            slot = (3*slot+byte) % 4
        hit = record["results"][n-1]
        plan = list(route(row, call, old, hit, slot))
        fail = f"wrong local route at call {n}"
        require(len(plan) == len(observed), fail)
        tick = 0
        seen = {}

        def advance(end):
            nonlocal tick
            require(tick <= end <= len(events), fail)
            for kind, serial, p, size in events[tick:end]:
                if kind == "A":
                    live[serial] = p, size
                else:
                    del live[serial]
            tick = end

        def packed(owner):
            if not owner:
                return 0
            require(owner in live, fail)
            p, length = live[owner]
            return p + (length << 64) + (length << 128)

        for (site, t, order, ids, earlier, offset), sample in zip(plan, observed, strict=True):
            advance(t)
            addr, words = sample[3:]
            end = addr + 24*len(ids)
            require(sample[:3] == [site, t, order] and words == list(map(packed, ids)), fail)
            require(addr > 0 and addr % 8 == 0 and end <= 2**64 and
                    (end <= base or base+96 <= addr) and
                    all(end <= p or p+size <= addr for p, size in live.values()), fail)
            if earlier:
                require(addr == seen[earlier][0]+offset, fail)
            seen[site] = addr, words

        # The hash input, each local side of a transfer, and the returned
        # descriptor have their own independently captured addresses.
        p, q, size, cap = record["queries"][n-1]
        require(seen[3] == (p, [q+(size << 64)+(cap << 128)]), fail)
        for op, _, src, dst, _, before, after in record["transfers"][n-1]:
            if op in (transfer_capture.APPEND, transfer_capture.REPLACE):
                require(seen[8 if op == transfer_capture.APPEND else 12] == (src, before), fail)
            if op in (transfer_capture.REMOVE, transfer_capture.SAVE):
                require(seen[25 if op == transfer_capture.REMOVE else 11] == (dst, after), fail)
        # Include nested arguments while their callers are live. Two
        # observations of one object are linked above. Expired slots
        # (for example previous at site 33) may be reused after return
        # from the helper or exit from the block.
        scopes = [[1, 2, 23, 24]]
        if row["op"] == "insert":
            if hit is None:
                scopes.append([1, 2, 3, 4, 5, 6, 7])
            else:
                scopes.extend([[1, 2, 3, 4, 9, 10, 11, 13],
                               [1, 2, 3, 4, 9, 10, 13, 14],
                               [1, 2, 3, 4, 9, 15, 16],
                               [1, 2, 3, 4, 17, 18, 19, 20, 21]])
        elif hit is not None:
            scopes.extend([[1, 2, 25, 27], [1, 2, 27, 28],
                           [1, 2, 29, 30, 31, 32, 33, 35],
                           [1, 2, 29, 30, 31, 32, 35, 36, 37, 38]])
        for scope in scopes:
            for left, right in combinations((i for i in scope if i in seen), 2):
                x, xs = seen[left]
                y, ys = seen[right]
                require(x+24*len(xs) <= y or y+24*len(ys) <= x, fail)
        advance(len(events))
        old = call["buckets"]
    flat = [a for group in groups for a in group]
    require(len(flat) == 548 and sum(len(s[4]) for s in flat) == 693 and
            {s[0] for s in flat} == set(range(1, 42)), "wrong local observation coverage")
    return groups


def at(group, site):
    item, = [a for a in group if a[0] == site]
    return item


def reject(rows, owners, record, n, good, bad, controls):
    require(good != bad, "ineffective local edit")
    groups = record["locals"].copy()
    groups[n-1] = bad
    try:
        decode(rows, owners, record, groups)
    except ValueError as exc:
        if str(exc) != f"wrong local route at call {n}":
            raise
    else:
        raise ValueError("accepted changed local route")
    groups[n-1] = good
    decode(rows, owners, record, groups)
    if controls is not None:
        controls.append((record, n, good, bad))


def edits(rows, owners, record, controls):
    count = 0

    def changed(n, mutate):
        nonlocal count
        good = record["locals"][n-1]
        bad = deepcopy(good)
        mutate(bad)
        reject(rows, owners, record, n, good, bad, controls)
        count += 1

    def edit(n, site, index, f):
        def mutate(bad):
            target = at(bad, site)
            target[index] = f(bad)
        changed(n, mutate)

    changed(2, lambda g: g.pop())                        # absent drop of an empty value
    changed(3, lambda g: g.insert(5, g[5]))              # duplicate forwarded argument
    changed(5, lambda g: at(g, 6)[4].reverse())          # equal lengths, different sources
    edit(5, 4, 3, lambda g: at(g, 3)[3])                # simultaneous stack objects
    # Keep the two observations of the parameter at the same address.
    # Only the independent append-source address distinguishes the edit.
    def move_input(group):
        at(group, 7)[3] = at(group, 8)[3] = 8

    changed(5, move_input)
    edit(7, 39, 3, lambda g: at(g, 6)[3])               # wrong entry at refusal
    edit(10, 8, 1, lambda _: 2)                         # before release
    edit(10, 8, 2, lambda _: 5)                         # before pointer assignment
    edit(16, 11, 3, lambda g: at(g, 13)[3])             # save at a different address
    edit(16, 12, 2, lambda _: 4)                        # after replacement
    edit(16, 21, 3, lambda g: at(g, 22)[3])             # result aliases the key awaiting drop
    edit(16, 22, 4, lambda g: at(g, 11)[4])             # stored value instead of query
    edit(22, 26, 2, lambda _: 4)                        # length still unchanged
    edit(23, 26, 3, lambda g: at(g, 29)[3])             # moved save on zero-width shift
    edit(23, 31, 3, lambda g: at(g, 30)[3]+24)          # zero overlaps the unsaved value
    edit(23, 33, 3, lambda g: at(g, 32)[3])             # saved value aliases its replacement
    edit(23, 37, 3, lambda g: at(g, 34)[3])             # option aliases the entry awaiting drop
    edit(23, 34, 4, lambda g: at(g, 30)[4])             # extraction never cleared the value
    edit(23, 38, 1, lambda g: g[-1][1]+1)               # impossible return tick
    edit(24, 24, 0, lambda _: 38)                       # missing present-empty return
    edit(26, 24, 3, lambda _: record["tables"][25])     # overlap with inline table
    edit(26, 24, 3, lambda _: record["searches"][25][1])  # overlap with live buffer
    edit(28, 34, 3, lambda g: at(g, 29)[3])             # address changed when clearing
    edit(32, 3, 3, lambda g: at(g, 2)[3])               # empty borrowed key, wrong location
    return count


def variants(directory, code, fixture, rows, owners, commands, sanitize, observe, controls):
    # Corrupt a real intermediate assignment, then restore its result
    # before the next generated use. All of the table checks still pass.
    cases = [
        (5, 5, "v15 = (mk_s6){ v1, v2 };", "v15 = (mk_s6){ {v2}, v1.f0 };", 6),
        (16, 13, "v4 = previous;", "v4 = v1;", 14),
        (23, 28, "v5 = v4;", "v5.f1 = (mk_vec_uint8_t){0};", 27),
        (26, 34, "v10.f1 = v12;", "v10.f1 = previous;", None),
        (28, 35, "v13 = previous;", "v13 = v12;", 33),
    ]
    for i, (n, site, stmt, change, _) in enumerate(cases, 1):
        probe, = [line for line in code.splitlines() if f"local_sample({site}," in line]
        anchor = " "+stmt+"\n"+probe
        require(code.count(anchor) == 1, "review changed local assignment")
        code = code.replace(anchor, " "+stmt+f"\n        if (variant == {i} && row == {n}) "+change+
                            "\n"+probe+"\n        "+stmt)
    # These two changes pass a different object to the real destructor.
    # Its bytes, the released address and all visible effects are identical.
    def redirect(source, stmt, condition, block):
        require(source.count(stmt) == 1, "review local drop")
        return source.replace(stmt, f"if ({condition}) {{ {block} }} else "+stmt)

    fixture = redirect(fixture, "mk_drop_mk_vec_uint8_t(&old.value);", "variant == 6 && row == 16",
                       "mk_vec_uint8_t twin = old.value; mk_drop_mk_vec_uint8_t(&twin);")
    fixture = redirect(fixture, "mk_drop_mk_s5(&key);", "variant == 7 && row == 23",
                       "mk_s5 twin = key; mk_drop_mk_s5(&twin);")
    loop = "    for (row = 1; row <= count; ++row) {"
    require(fixture.count(loop) == fixture.count("#define main store_entry") == 1, "review local controls")
    fixture = fixture.replace("#define main store_entry", "static size_t variant;\n#define main store_entry")
    fixture = fixture.replace(loop, "    variant = number();\n"+loop)
    (directory / "process.c").write_text(code)
    (directory / "table_cases.c").write_text(fixture)
    arena_capture.build(directory, sanitize, True, True)
    for case, n in enumerate([c[0] for c in cases]+[16,23], 1):
        data = [f"{case} "+commands[0], *commands[1:]]
        record = observe(data)
        bad = record["locals"][n-1]
        fixed = deepcopy(bad)
        if case <= len(cases):
            _, site, _, _, src = cases[case-1]
            if src is None:
                at(fixed, site)[4][1] = 0
            else:
                at(fixed, site)[4] = at(fixed, src)[4].copy()
        elif case == 6:
            fixed[-1][3] = at(fixed, 24)[3]
        else:
            fixed[-3][3] = fixed[-2][3] = at(fixed, 1)[3]
        reject(rows, owners, record, n, fixed, bad, controls)
    return len(cases)+2
