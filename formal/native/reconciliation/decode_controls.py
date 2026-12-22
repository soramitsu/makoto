"""Mutation checks over the actual reached decoder and execution functions."""
if __package__:
    from . import decode_export, decode_paths, execute_bodies
else:
    import decode_export
    import decode_paths
    import execute_bodies

require = decode_paths.require


def altered(texts, c, old, new):
    pair = list(texts)
    require(old in pair[c] and old != new, "ineffective edit "+old)
    pair[c] = pair[c].replace(old, new, 1)
    return pair


def actual(bodies, routines, tables, requests):
    fields = {i: fs for group in tables.values() for i, _, _, fs in group}
    targets = {i: key for key, i in decode_export.TARGETS.items()}
    successes = []

    def reject(label, fn, *args):
        try:
            fn(*args)
        except ValueError as e:
            successes.append(label)
            print(f"Refused {label} ({str(e)[:100]}).")
        else:
            raise ValueError("accepted edit "+label)

    def decoder(tag, c, old, new, label):
        args = next(row[3] for row in requests if row[2] == tag)
        reject(label, decode_paths.compare, *altered(bodies[tag], c, old, new), fields[tag], args)

    def execution(i, c, old, new, label, predicate=lambda _: True):
        args = next(row[5] for row in requests if row[4] == i and predicate(row[5]))
        reject(label, execute_bodies.compare, altered(routines[i], c, old, new), targets[i], args)

    decoder(69, True, "zimm19 << 2", "zimm19 << 1", "branch scaling")
    decoder(69, False, "imm19 @ 0b00", "imm19 @ 0b01", "branch low bit")
    decoder(69, True, "return zcbz37994", "return INT64_C(1)", "decoder return")
    decoder(20, False, "op == 0b1", "op == 0b0", "addition direction")
    decoder(20, True, "zS == UINT64_C(0b1)", "zS != UINT64_C(0b1)", "flag condition")
    decoder(78, False, "s, tmask, wmask", "s, wmask, tmask", "bitfield mask order")
    decoder(295, True, "zrounding = zundefined_FPRounding(UNIT);", "", "uninitialized rounding")
    decoder(295, True, "zundefined_FPRounding", "zundefined_other", "unknown rounding")
    place = "zgaz3215763.ztup0 = "
    ty = "(ztuple_z8z5bvzCz0z5bvz9)(&zgsz3322043);"
    decoder(78, True, place, "KILL"+ty+" CREATE"+ty+place, "stale tuple")
    execution(2, True, "zBranchNotTaken(zBranchType_DIR", "zBranchNotTaken(zBranchType_RET",
              "not-taken event")
    execution(2, False, "PC_read() + offset", "PC_read() + offset + 4", "taken target")
    execution(8, True, "zghz386467, zcarry_in);", "zghz386467, UINT64_C(0));",
              "carry input", lambda args: args[5] == 1)
    execution(9, True, "znzzcv >> INT64_C(3)", "znzzcv >> INT64_C(2)",
              "negative flag", lambda args: args[4] == 1)
    guard = "if (zgaz3216776) {"
    execution(12, True, guard,
              "if ((UINT64_C(16) + zflags) != zflags) zgaz3216776 = false; "+guard,
              "mixed-width condition")
    execution(12, True, guard,
              "if ((zflags << INT64_C(64)) != UINT64_C(0)) zgaz3216776 = false; "+guard,
              "undefined shift")
    execution(12, True, guard,
              "if ((UINT64_MAX + UINT64_C(1)) == UINT64_C(0)) zgaz3216776 = false; "+guard,
              "machine overflow")
    execution(12, True, "uint64_t zflags;", "bool zflags;", "narrowed flag cell")
    execution(15, True, "zPSTATE.zN =", "zPSTATE.zPAN =", "different PSTATE member",
              lambda args: args[5] == 1)
    execution(17, False, "data2 @ data1", "data1 @ data2",
              "little-endian pair", lambda args: args[1] == 140)
    execution(17, True, "zMem_read__1(&zghz397153, zaddress,", "zMem_read__1(&zghz397153, z_PC,",
              "memory address", lambda args: args[1] == 139)
    execution(25, False, "element1 == element2", "element1 != element2",
              "SIMD equality", lambda args: args[0] == 0)
    execution(6, False, "Vpart_read(n, part, fsize)", "Vpart_read(n, part + 1, fsize)", "FMOV part")
    print(f"Rejected all {len(successes)} reached body mutations.")
