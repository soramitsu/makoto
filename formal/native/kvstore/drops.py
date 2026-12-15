"""Check concrete UndoNode ownership at every reached linked destructor.

Allocation numbers refer to requests in the unmodified demo. A refused
box leaves a node on the stack. The node destructor consumes its fields,
including the tail box, while the enclosing caller owns the root storage.
"""
from copy import copy
import struct

from linked import require
from machine import DropPoint, Machine, STACK


def roots(image, failure):
    """Yield the expected outer calls, in order, from the failed operation."""
    main = image.entry
    put = image.symbols["_mk_fn13"]
    store = image.symbols["_mk_drop_mk_s2"]
    # Site, history from head to tail, bytes below initial SP, frame depth,
    # offset of an unboxed local below initial SP, outer free instruction.
    if failure in (6, 15):
        yield put + 0x234, [failure], 0x3d0, 3, 0x308, None
    if failure == 20:
        yield main + 0x32c, [20], 0x230, 2, 0x148, None
    if failure is None or failure > 26:
        # Undo detaches one node. The earlier two remain live until exit.
        yield main + 0x42c, [20], 0x230, 2, None, main + 0x434
        yield store + 0x20, [15, 6], 0x250, 3, None, store + 0x30
    elif failure >= 21:
        yield store + 0x20, [20, 15, 6], 0x250, 3, None, store + 0x30
    elif failure >= 8:
        site = main + (0x358 if failure >= 18 else 0xa4)
        yield site, [15, 6] if failure > 15 else [6], 0x230, 2, None, main + 0xac
    elif failure == 7:
        # A refused insertion drops the pending box via the out-of-line helper.
        yield put + 0x220, [6], 0x3d0, 3, None, None


def contents(point, pointer, history, local, granted):
    index = history[0]
    depth = {6: 0, 15: 1, 20: 2}[index]
    key = {6: 2, 15: 9, 20: 19}[index]
    # Delete constructs the node with None. Only after box allocation
    # does it move the removed, spare-capacity vector into the node.
    previous = 14 if index == 15 else 13 if index == 20 and not local else None
    rest = history[1] if len(history) > 1 else None
    if local:
        start = STACK - local - point.sp
        require(pointer == STACK - local and 0 <= start and start + 72 <= len(point.stack),
                "wrong unboxed local")
        require(all(point.initialized[start:start + 72]), "uninitialized unboxed node")
        raw = point.stack[start:start + 72]
    else:
        require(pointer == granted[index], "wrong history box")
        raw = point.heap.get(pointer, b"")
    require(len(raw) == 72, "missing or truncated history node")

    def vector(offset, allocation, data, capacity):
        ptr, length, cap = struct.unpack_from("<QQQ", raw, offset)
        require((ptr, length, cap) == (granted[allocation], len(data), capacity), "wrong vector header")
        block = point.heap.get(ptr, b"")
        require(len(block) == cap and block[:length] == data, "wrong vector allocation or payload")

    vector(0, key, b"colour", 6)
    require(raw[24] == int(previous is not None), "wrong saved option")
    if previous == 14:
        vector(32, previous, b"red", 3)
    elif previous == 13:
        vector(32, previous, b"green", 8)
    # Ignore option padding and inactive payload bytes.
    require(struct.unpack_from("<QQ", raw, 56) == (granted[rest] if rest else 0, depth),
            "wrong history tail or depth")
    return dict(allocation=None if local else index, depth=depth, key=key, previous=previous, rest=rest,
                node_bytes=[raw.hex()])


def detach(image, before, entry, granted):
    """Check undo from the first load up to and including BL to the node helper."""
    pc = image.entry + 0x41c
    require((before.pc, before.target, entry.pc) == (pc - 4, pc, pc + 16) and
            [image.code[pc + i] for i in range(0, 16, 4)] == [
                ("ldr", ["x8", "[x20, #0x38]"]), ("str", ["xzr", "[x20, #0x38]"]),
                ("str", ["x8", "[sp, #0xc0]"]), ("mov", ["x0", "x20"])],
            "unexpected detach sequence")
    require((before.sp, before.depth + 1, before.saved, before.allocations, before.output, before.flushes) ==
            (entry.sp, entry.depth, entry.saved, entry.allocations, entry.output, entry.flushes),
            "detach changed caller state")

    # Follow the links in the incoming image. X0 still holds the address
    # of the store, so only X20 identifies the head at this point.
    history = [20, 15, 6]
    root = before.registers.get("x20")
    require(root == before.saved[1] == granted[20], "wrong detach owner")
    pointer = root
    node_bytes = []
    for i in range(len(history)):
        fields = contents(before, pointer, history[i:], None, granted)
        node_bytes.extend(fields["node_bytes"])
        pointer, = struct.unpack_from("<Q", before.heap[pointer], 56)
    raw = before.heap[root]
    tail, = struct.unpack_from("<Q", raw, 56)
    require(entry.heap == {**before.heap, root: raw[:56] + bytes(8) + raw[64:]},
            "detach must clear only the head link")
    slot = 192
    require(before.stack[slot:slot + 8] == bytes(8) and before.initialized[slot:slot + 8] == b"\1" * 8 and
            entry.initialized == before.initialized and
            entry.stack == before.stack[:slot] + struct.pack("<Q", tail) + before.stack[slot + 8:],
            "wrong detach slot or caller stack")
    require(entry.registers == dict(before.registers, x0=root, x8=tail, x30=entry.link) and
            entry.flags == before.flags, "wrong detach registers or flags")
    return dict(load_pc=hex(pc), history=history, slot=slot, saved=15, node_bytes=node_bytes)


def check(machine, trace):
    image, failure = machine.image, trace["fail_at"]
    node = image.symbols["_mk_drop_mk_s0"]
    box = image.symbols["_mk_drop_mk_box_mk_s0"]
    store = image.symbols["_mk_drop_mk_s2"]
    stub = image.stubs.addr + 0x30
    granted = machine.granted
    require(machine.fail_at == failure and not machine.drop_returns, "incomplete drop run")
    require(set(granted) == set(range(1, failure or 29)) and len(set(granted.values())) == len(granted),
            "unexpected allocation identities")
    rows = []
    released = []
    events = iter(machine.drop_events)

    def point(kind):
        p = next(events, None)
        require(isinstance(p, DropPoint) and p.event == kind, f"expected drop {kind}")
        return p

    def expect(*event):
        require(next(events, None) == event, f"wrong stack effect at {event[1]:#x}")

    def frame(point, saved, stack, initialized):
        require((point.saved, point.stack, point.initialized) == (saved, stack, initialized),
                "drop changed saved registers or caller stack")

    def helper(pc, history, used, depth, local=None, outer=None, wrapper=False):
        before = point("detach") if pc == image.entry + 0x42c else None
        entry = point("call")
        fn = box if wrapper else node
        require((entry.pc, entry.target, entry.link, entry.depth, entry.sp) ==
                (pc, fn, pc + 4, depth, STACK - used) and image.code[pc] == ("bl", [hex(fn)]),
                "wrong destructor edge or frame")
        require(len(entry.stack) == len(entry.initialized) == used, "wrong live stack range")
        live = {granted[i]: machine.calls[i - 1][1] for i in granted if i <= entry.allocations}
        require(all(live.get(ptr) == len(data) for ptr, data in entry.heap.items()), "unknown live allocation")
        fields = contents(entry, entry.pointer, history, local, granted)
        pointer = granted[fields["previous"]] if fields["previous"] else 0
        record = [entry.pointer, granted[fields["key"]], len(entry.heap[granted[fields["key"]]]),
                  int(bool(pointer)), pointer, len(entry.heap[pointer]) if pointer else 0, fields["depth"]]
        first = len(released)
        row = dict(fields, helper="box" if wrapper else "node", call_pc=hex(pc), stack_bytes=used,
                   frame_bytes=32, frees=[], caller_free=None, nodes=[record], peak_bytes=32)
        if before is not None:
            row["detach"] = detach(image, before, entry, granted)
        rows.append(row)
        sp = entry.sp - 32
        push = fn + (4 if wrapper else 0)
        saved = struct.pack("<QQQQ", entry.saved[1], entry.saved[0], entry.saved[-1], entry.link)
        expect("sp", push, sp)
        expect("store", push, sp, saved[:16])
        expect("store", push + 4, sp + 16, saved[16:])
        heap = entry.heap.copy()

        def unchanged(p):
            require(p.heap == heap, "drop changed unrelated heap bytes")
            require((p.allocations, p.output, p.flushes) == (entry.allocations, entry.output, entry.flushes),
                    "drop allocated or performed I/O")

        def active(p, root):
            registers = (root, *entry.saved[1:-1], sp + 16)
            frame(p, registers, saved + entry.stack, b"\1" * 32 + entry.initialized)

        def release(site, number, tail=False, caller=False):
            p = point("free")
            link = entry.link if tail else site + 4
            expected_sp, expected_depth = (entry.sp, depth) if tail or caller else (sp, depth + 1)
            if caller and site == store + 0x30:
                # The enclosing store destructor pops its own frame and tail-calls free.
                link = image.entry + (0x45c if history[0] == 15 else 0x4c8)
                expected_sp, expected_depth = entry.sp + 32, depth - 1
                tail = True
                x20, x19, x29, x30 = struct.unpack_from("<QQQQ", entry.stack)
                require(x30 == link and all(entry.initialized[:32]), "wrong store return frame")
                frame(p, (x19, x20, *entry.saved[2:-1], x29), entry.stack[32:], entry.initialized[32:])
            elif caller or tail:
                frame(p, entry.saved, entry.stack, entry.initialized)
            else:
                active(p, entry.pointer)
            require(image.code[site] == ("b" if tail else "bl", [hex(stub)]) and
                    (p.pc, p.pointer, p.target, p.link, p.sp, p.depth) ==
                    (site, granted[number], link, link, expected_sp, expected_depth), "wrong free edge or owner")
            require(heap.pop(p.pointer, None) is not None, "missing owned block")
            released.append(p.pointer)
            unchanged(p)
            if caller:
                row["caller_free"] = number
            else:
                row["frees"].append(number)

        if not wrapper:
            release(node + 0x1c, fields["key"])
            if fields["previous"]:
                release(node + 0x34, fields["previous"])
        child = history if wrapper else history[1:]
        if child:
            child_pc = box + 0x14 if wrapper else node + 0x44
            start, after, nested = helper(child_pc, child, used + 32, depth + 1)
            unchanged(start)
            active(start, granted[child[0]])
            heap = after
            if not wrapper:
                row["nodes"].extend(nested["nodes"])
                row["node_bytes"].extend(nested["node_bytes"])
            row["peak_bytes"] += nested["peak_bytes"]
            expect("sp", box + 0x20 if wrapper else node + 0x50, entry.sp)
            release(box + 0x24 if wrapper else node + 0x54, child[0], tail=True)
        else:
            expect("sp", node + 0x5c, entry.sp)
        end = point("return")
        require((end.pc, end.target, end.link, end.depth, end.sp) ==
                (stub + 8 if child else node + 0x60, entry.link, entry.link, depth - 1, entry.sp),
                "wrong destructor return")
        frame(end, entry.saved, entry.stack, entry.initialized)
        unchanged(end)
        row["released"] = released[first:]
        if outer:
            release(outer, history[0], caller=True)
        return entry, heap, row

    # Inside a call every release must match the next field or child.
    detached = None
    for pc, history, used, depth, local, outer in roots(image, failure):
        wrapper = failure == 7
        start, _, _ = helper(pc, history, used, depth, local, outer, wrapper)
        pops = pc == image.entry + 0x42c
        output = b"green\n-\n" if pops else bytes(machine.output)
        require((start.allocations, start.output, start.flushes) ==
                (26 if pops else len(machine.calls), output, output.count(b"\n")), "wrong cleanup point")
        if pops:
            detached = start
        elif detached is not None:
            # The final read runs between the two cleanups. At the store
            # destructor, the slot and every surviving allocation must agree.
            slot = detached.sp + 192 - start.sp
            require(start.pointer == start.saved[0] == granted[15] and
                    start.stack[slot:slot + 8] == detached.stack[192:200] and
                    start.initialized[slot:slot + 8] == b"\1" * 8 and
                    all(start.heap.get(granted[i]) == detached.heap[granted[i]] for i in (15, 9, 14, 6, 2)),
                    "detached tail changed before final cleanup")
    require(next(events, None) is None, "unexpected destructor observation")
    return rows


def controls(image, series):
    """Edit immutable observations only, keeping the image and its runs intact."""
    checked = []

    def sample(failure):
        trace, = (t for t in series if t["fail_at"] == failure)
        machine = Machine(image, failure)
        require(machine.run() == trace, "unexpected reference run for drop controls")
        check(machine, trace)
        return machine, trace

    def reject(name, i, replacement, reason):
        changed = copy(machine)
        changed.drop_events = machine.drop_events.copy()
        require(changed.drop_events[i] != replacement, f"unchanged drop control {name}")
        if replacement is None:
            changed.drop_events.pop(i)
        else:
            changed.drop_events[i] = replacement
        try:
            check(changed, trace)
        except ValueError as exc:
            require(reason in str(exc), f"unexpected rejection of {name}: {exc}")
            checked.append("drop " + name)
            return
        raise ValueError(f"accepted changed {name}")

    machine, trace = sample(21)
    events = machine.drop_events
    top = events[0]
    root = top.pointer
    for label, offset, reason in [
        ("key length", 8, "vector header"), ("key capacity", 16, "vector header"),
        ("option tag", 24, "saved option"), ("value pointer", 32, "vector header"),
        ("value capacity", 48, "vector header"), ("tail", 56, "history tail"),
        ("depth", 64, "history tail"),
    ]:
        data = bytearray(top.heap[root])
        data[offset] ^= 1
        reject(label, 0, top._replace(heap={**top.heap, root: bytes(data)}), reason)
    ptr = machine.granted[13]
    reject("saved bytes", 0, top._replace(heap={**top.heap, ptr: b"black\0\0\0"}), "payload")
    reject("frame size", 1, ("sp", events[1][1], top.sp - 16), "stack effect")
    first, second = (i for i, p in enumerate(events) if isinstance(p, DropPoint) and
                     p.event == "free" and p.pointer in (machine.granted[19], ptr))
    free = events[first]
    reject("free order", first, events[second], "free edge")
    reject("unrelated heap write", first, free._replace(heap={**free.heap, machine.granted[2]: b"purple"}),
           "unrelated heap")
    reject("extra allocation", first, free._replace(allocations=22), "allocated or performed")
    reject("caller stack write", first, free._replace(stack=free.stack[:-1] + bytes([free.stack[-1] ^ 1])),
           "caller stack")
    reject("wrong return", -2, events[-2]._replace(target=top.link + 4), "destructor return")
    reject("saved register", -2, events[-2]._replace(saved=top.saved[:-1] + (0,)), "saved registers")
    reject("missing outer free", -1, None, "expected drop free")

    machine, trace = sample(15)
    local = machine.drop_events[0]
    reject("uninitialized stack node", 0, local._replace(initialized=bytes(len(local.stack))),
           "uninitialized unboxed")
    machine, trace = sample(7)
    reject("box release skipped", -2, None, "expected drop free")
    machine, trace = sample(None)
    before, call = machine.drop_events[:2]
    root = machine.granted[20]
    raw = bytearray(before.heap[root])
    struct.pack_into("<Q", raw, 56, machine.granted[6])
    reject("detach tail", 0, before._replace(heap={**before.heap, root: bytes(raw)}), "wrong history tail")
    reject("detach slot", 1, call._replace(stack=before.stack), "wrong detach slot")
    return checked
