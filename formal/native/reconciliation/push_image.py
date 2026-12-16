#!/usr/bin/env python3
"""Check push_row in the bounded Apple ARM64 relink as data.

Bind the caller's length resets and link to the helper. Walk the encoded
branches for each ladder outcome, both with room and at each first full
column. A reached BL counts as a visited word. The walk stops at the
growth call and makes no claim about allocation or its return.
"""
import argparse
from copy import copy
import json
from pathlib import Path

if __package__:
    from . import boundary_image as caller, boundary_storage as storage
else:
    import boundary_image as caller
    import boundary_storage as storage

code, require = storage.code, storage.require
START, SUFFIX, _push = storage.FUNCTIONS["push_row"]
MODES = ("absent", "account", "month", "revision", "match")
RESETS = (86, 87, 89, 90, 91, 92, 97, 98)


def _extract(program):
    require(program.is_file() and not program.is_symlink(), "missing push image")
    image = caller.arm.Image(program)
    base, words = code._code(image, SUFFIX)
    entry, bounded = code._code(image, caller.SUFFIX)
    require(base == START and entry == caller.BASE, "changed push or caller address")
    byte, _ = code._code(image, "6RawVechE8grow_oneB7_")
    word, _ = code._code(image, "6RawVecyE8grow_one" + storage.CRATE)
    require((byte, word) == (0x10003a0f4, 0x100039d40), "changed growth targets")
    return image, bounded, words, {"grow_byte": byte, "grow_word": word}


def _match(words, calls):
    r = code._Reader(START, words)
    sites = _push(r, calls)
    r.done()
    return sites


def _relative(word, bits, shift):
    return caller.arm.signed((word >> shift) & ((1 << bits) - 1), bits)


def _link(words):
    require(len(words) == 290, "changed push caller length")
    offsets = []
    for col, pc in enumerate(RESETS):
        inst = words[pc]
        require(inst & 0xffc003ff == 0xf90003ff, "expected STR XZR through SP")
        offsets.append(((inst >> 10) & 4095) * 8)
        require(offsets[-1] == 224 + 24 * col + 16, "wrong length reset")
    require(words[185:187] == [code._add(0, 31, 224), code._add(1, 31, 416)],
            "changed push arguments")
    target = caller.BASE + 4 * (187 + _relative(words[187], 26, 0))
    require(words[187] >> 26 == 0x25 and target == START, "wrong push BL")
    require(words[188] == 0xf1000739 and words[189] & 0xff00001f == 0x54000001
            and 189 + _relative(words[189], 19, 5) == 101, "changed push countdown")
    return {"start": caller.BASE, "length_offsets": offsets, "reset_pcs": list(RESETS),
            "headers": 224, "receipt": 416, "call": 187, "target": target,
            "return_address": caller.BASE + 4 * 188}


def _trace(words, calls, pushes, mode, full):
    """Resolve signed branch fields. Only the compare outcomes are inputs."""
    pc, column, trace = 0, 0, []
    while True:
        require(0 <= pc < len(words) and pc not in trace, "invalid push successor")
        trace.append(pc)
        w = words[pc]
        if w == 0xd65f03c0:
            require(full is None and column == 8, "unexpected push return")
            break
        if w >> 26 == 0x25:  # BL to grow_one
            require(full is not None and pc == pushes[full]["grow"], "unexpected growth call")
            target = START + 4 * (pc + _relative(w, 26, 0))
            name = "grow_byte" if full in (0, 7) else "grow_word"
            require(target == calls[name], "wrong growth destination")
            break
        if w >> 26 == 5:  # B
            pc += _relative(w, 26, 0)
            continue
        if w & 0xff000010 == 0x54000000:
            if w & 15 == 0:  # B.EQ on length vs capacity
                require(column < 8 and pc + 2 == pushes[column]["store"], "wrong guard site")
                take = full == column
                column += 1
            else:  # B.NE on account or month
                require(w & 15 == 1 and pc in (79, 83), "wrong comparison branch")
                take = mode == ("account" if pc == 79 else "month")
        elif w & 0x7e000000 == 0x34000000:  # CBZ W21
            require(w & 0xff00001f == 0x34000015 and pc == 75, "wrong absence test")
            take = mode == "absent"
        else:
            pc += 1
            continue
        pc += _relative(w, 19, 5) if take else 1
    # Revision equality controls CSEL, so both outcomes see the same PCs.
    for col, push in enumerate(pushes):
        written = full is None or col < full
        require(all((push["store"] + k in trace) == written for k in (0, 2)),
                "wrong payload or length store prefix")
    return trace


def _paths(words, calls, sites):
    success, full = {}, {}
    normal, stopped = [0] * len(words), [0] * len(words)
    for mode in MODES:
        path = _trace(words, calls, sites["pushes"], mode, None)
        success[mode] = len(path)
        for pc in path:
            normal[pc] += 1
        full[mode] = []
        for col in range(8):
            cut = _trace(words, calls, sites["pushes"], mode, col)
            full[mode].append(len(cut))
            for pc in cut:
                stopped[pc] += 1
    require(list(success.values()) == [94, 99, 103, 108, 108], "changed success traces")
    require(all(full[k] == [14, 23, 32, 41, 50, 62, 73, success[k]-7] for k in MODES),
            "changed first-full traces")
    unseen = [pc for pc in range(len(words)) if not (normal[pc] or stopped[pc])]
    require(sum(bool(n) for n in normal) == 115 and len(words)-len(unseen) == 131,
            "changed push path coverage")
    return {"success": success, "full": full, "success_visits": normal, "full_visits": stopped,
            "success_words": sum(bool(n) for n in normal), "combined_words": len(words)-len(unseen),
            "unvisited": unseen}


def check(image: Path) -> dict:
    _, bounded, words, calls = _extract(image)
    link = _link(bounded)
    caller._bounded(bounded)
    sites = _match(words, calls)
    return {"start": START, "words": words, **sites, "growth": calls, "caller": link,
            "paths": _paths(words, calls, sites),
            "rejected_bits": code._changes(words, lambda candidate: _match(candidate, calls))}


def controls(image: Path) -> list[str]:
    """Exercise each reader directly so that an outer byte check cannot mask a bad walk."""
    linked, bounded, words, calls = _extract(image)
    sites = _match(words, calls)
    _link(bounded)
    _paths(words, calls, sites)
    rejected = []

    def reject(label, run, reason):
        try:
            run()
        except ValueError as exc:
            require(reason in str(exc), f"wrong rejection for {label}: {exc}")
            rejected.append(label)
            return
        raise ValueError("accepted changed " + label)

    reject("short helper", lambda: _match(words[:-1], calls), "truncated instruction stream")
    reject("trailing helper word", lambda: _match(words + [0], calls), "trailing instructions")
    for label, pc, bit in (("save displacement", 1, 15), ("kind read", 7, 10),
                           ("assessment select", 55, 12), ("revision weight", 90, 5),
                           ("cold copy", 118, 16), ("restore register", 138, 0)):
        changed = words.copy()
        changed[pc] ^= 1 << bit
        reject(label, lambda: _match(changed, calls), f"wrong instruction at {START:#x} word {pc}")

    reject("short caller", lambda: _link(bounded[:-1]), "changed push caller length")
    for label, pc, bit, reason in (
            ("reset source", 86, 0, "expected STR XZR"), ("reset base", 87, 5, "expected STR XZR"),
            ("last length", 98, 10, "wrong length reset"), ("header pointer", 185, 10, "changed push arguments"),
            ("input pointer", 186, 10, "changed push arguments"), ("lost link", 187, 31, "wrong push BL"),
            ("wrong target", 187, 0, "wrong push BL"), ("countdown", 188, 10, "changed push countdown"),
            ("wrong loop target", 189, 5, "changed push countdown")):
        changed = bounded.copy()
        changed[pc] ^= 1 << bit
        reject(label, lambda: _link(changed), reason)

    for label, pc, inst, reason in (
            ("branch to self", 94, 0x14000000, "invalid push successor"),
            ("comparison skip", 79, words[79] + 32, "changed success traces"),
            ("inverted absence", 75, words[75] ^ (1 << 24), "wrong absence test"),
            ("shifted growth call", 98, words[98] ^ 1, "wrong growth destination")):
        changed = words.copy()
        changed[pc] = inst
        reject(label, lambda: _paths(changed, calls, sites), reason)

    for label, suffix, address in (("overlapping entry fixup", SUFFIX, START - 4),
                                   ("last word fixup", SUFFIX, START + 4*(len(words)-1)),
                                   ("caller BL fixup", caller.SUFFIX, caller.BASE + 4*187)):
        variant = copy(linked)
        variant.patches = set(linked.patches) | {address}
        reject(label, lambda: code._code(variant, suffix), "fixup in function")
    return rejected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True, help="bounded caller project file")
    parser.add_argument("--controls", action="store_true", help="check focused reader mutations")
    args = parser.parse_args()
    result = check(args.image)
    if args.controls:
        result["controls"] = controls(args.image)
    print(json.dumps(result, indent=2, sort_keys=True))
