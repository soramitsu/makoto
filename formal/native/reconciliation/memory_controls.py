"""Change both instruction bodies together, then challenge their independent plan.
Also check one-sided instruction and inner-helper mutations on live paths.
"""
if __package__:
    from . import memory_sources as ms, memory_single as inner, memory_alignment, memory_offset
else:
    import memory_sources as ms
    import memory_single as inner
    import memory_alignment
    import memory_offset


def changed(text, old, new):
    ms.check(text.count(old) == 1 and old != new, "bad mutation "+old)
    return text.replace(old, new)


def generate(pairs, rows):
    args = {i: [a for a, _, _ in row] for i, row in rows.items()}
    load = args[17][0]
    store = next(a for a in args[17] if a[1] == 140 and a[8] != a[9])
    post = next(a for a in args[18] if a[5] == 1 and a[-1] == 1)
    vector = args[18][0]
    offset = next(a for a in args[20] if a[4] != 0 and a[1] == 139)
    witnesses = [
        ("repeatAddress", 17, load, False, False,
         ("data2 = Mem_read(address + dbytes,", "data2 = Mem_read(address + 0,"),
         ("zMem_read(&zghz397144, zgaz3225261,", "zMem_read(&zghz397144, zgaz3225260,")),
        ("reverseLittle", 17, store, True, False,
         ("full_data = data2 @ data1", "full_data = data1 @ data2"),
         ("&zghz397203, zdata2, true", "&zghz397203, zdata1, true"),
         ("&zghz397204, zdata1, true", "&zghz397204, zdata2, true")),
        ("reverseBig", 17, store, True, True,
         ("full_data = data1 @ data2", "full_data = data2 @ data1"),
         ("&zghz397205, zdata1, true", "&zghz397205, zdata2, true"),
         ("&zghz397206, zdata2, true", "&zghz397206, zdata1, true")),
        ("badWriteback", 18, post, False, False,
         ("SP_set() = address", "SP_set() = address + 1"),
         ("zSP_set(zaddress)", "zSP_set(zaddress + UINT64_C(1))")),
        ("swappedDest", 18, vector, False, False,
         ("V_set(t, datasize) = data1;\n          V_set(t2, datasize) = data2",
          "V_set(t, datasize) = data2;\n          V_set(t2, datasize) = data1"),
         ("zV_set(zghz396888, zdatasizze, zghz396883)", "zV_set(zghz396888, zdatasizze, zghz396884)"),
         ("zV_set(zghz396887, zdatasizze, zghz396884)", "zV_set(zghz396887, zdatasizze, zghz396883)")),
        ("lostOffset", 20, offset, False, False,
         ("Mem_read(address, DIV", "Mem_read(address + 1, DIV"),
         ("zMem_read(&zghz397781, zaddress,", "zMem_read(&zghz397781, zaddress + UINT64_C(1),")),
    ]
    lines = ["import MemoryCallsRun", "namespace NiuePay.MemoryCalls.Controls",
             "set_option maxRecDepth 65536", "set_option maxHeartbeats 100000000",
             "private def probe (calls : Paths) (c lse big : Bool) : Option Trace :=",
             "  ((calls.side c).pick lse big).run (fun i => i+3) (fun a => some (a%256))",
             "private def differs (good bad : Paths) (lse big : Bool) : Bool :=",
             "  [true,false].all fun c =>",
             "    match probe good c lse big, probe bad c lse big with",
             "    | some a, some b => decide (a ≠ b)",
             "    | _, _ => false"]
    for name, tag, a, lse, big, sail, *changes in witnesses:
        left, right = pairs[tag]
        left = changed(left, *sail)
        for change in changes:
            right = changed(right, *change)
        bad, paths, hist = ms.project(tag, (left, right), a)
        good, n, counts = ms.project(tag, pairs[tag], a)
        ms.check(paths == n and counts == hist and bad != good, "ineffective mutation "+name)
        key = f"({tag},{ms.array(map(ms.nat, a))})"
        lines += [f"private def {name} : Paths := "+bad,
                  f"theorem reject_{name} :",
                  f"    (Body.access {key}).bind extract ≠ some {name} ∧",
                  f"    ((lookup {key}).map fun ps => differs ps {name} {ms.bit(lse)} {ms.bit(big)}) =",
                  "      some true := by decide +kernel",
                  f"#print axioms reject_{name}"]
    lines += [
        "/-- A successful synthetic retail store illustrates why unitBytes is",
        "not a general description of the inner calls at unaligned addresses. -/",
        "private def unaligned : Option RetailDecode.Effect := do",
        f"  let p ← Body.access (17,{ms.array(map(ms.nat,store))})",
        f"  SailMemory.issue (fun n => if n = {store[2]} then 1 else 0) (fun _ => none) 0 p",
        "theorem unitBoundary :",
        "    ((unaligned.bind (·.data)).map fun t =>",
        "      let ps := Parts.pieces ⟨false,true,true⟩ t.address t.bytes true",
        "      (t.address,t.bytes,t.unitBytes,ps.map (·.bytes))) =",
        "      some (1,16,8,List.replicate 16 1) := by decide +kernel",
        "#print axioms unitBoundary",
        "end NiuePay.MemoryCalls.Controls", ""]
    return "\n".join(lines), [r[0] for r in witnesses]


def reject(pairs, rows, helpers, offsets, align):
    rejected = {}
    def expect(label, reason, trial):
        try:
            trial()
        except ValueError as exc:
            ms.check(reason in str(exc), f"wrong rejection {label}: {exc}")
            rejected[label] = str(exc)
        else:
            raise ValueError("mutation survived: "+label)

    def outer(label, tag, args, c, old, new, why):
        pair = list(pairs[tag])
        pair[c] = changed(pair[c], old, new)
        expect(label, why, lambda: ms.project(tag, pair, args))

    def subcall(label, name, c, old, new, params, why):
        altered = dict(helpers)
        pair = list(helpers[name])
        pair[c] = changed(pair[c], old, new)
        altered[name] = pair
        baseline = inner.Case(helpers, c, *params).program()
        def trial():
            actual = inner.Case(altered, c, *params).program()
            ms.check(actual == baseline, "wrong partition or metadata")
        expect(label, why, trial)

    outer("guard", 17, rows[17][0][0], False,
          "if HaveLSE2Ext() & not_bool(is_signed)", "if not_bool(HaveLSE2Ext()) & not_bool(is_signed)",
          "symbolic difference in branch")
    outer("offsetRegister", 21, rows[21][0][0], False,
          "ExtendReg(m, extend_type,", "ExtendReg(n, extend_type,", "different ExtendReg argument")
    outer("mask", 21, rows[21][0][0], True,
          "if (zgaz3227037) {\n      zaddress = ((zaddress + zoffset) & UINT64_C(0xFFFFFFFFFFFFFFFF));",
          "if (zgaz3227037) {\n      zaddress = ((zaddress + zoffset) & UINT64_C(0xFFFFFFFFFFFFFFFE));", "symbolic difference")
    outer("duplicateReply", 17, rows[17][0][0], True,
          "zX_set(zghz397129, zdatasizze, zdata2)", "zX_set(zghz397129, zdatasizze, zdata1)",
          "symbolic difference")
    # store, width, SIMD descriptor, pair, residue, LSE2, DEVPAGE2=NONE, LRCPC3
    subcall("reverseVectorLoad", "Mem_read__2", True,
            "append(&zghz313115, zghz313237, zghz313238)",
            "append(&zghz313115, zghz313238, zghz313237)",
            (False, 16, True, False, 8, True, True, False), "wrong load assembly")
    subcall("lostStoreHigh", "Mem_set__2", True,
            "&zghz313476, zhighhalf, true", "&zghz313476, zlowhalf, true",
            (True, 16, True, False, 8, True, True, False), "wrong single store bits")
    subcall("byteLoopAddress", "Mem_read__2", True,
            "&zghz313121, zgaz314780, INT64_C(1)", "&zghz313121, zaddress, INT64_C(1)",
            (False, 8, False, False, 13, True, True, False), "wrong single address")
    subcall("highFirst", "Mem_read__1", False,
            "highestAddressfirst : bool = false", "highestAddressfirst : bool = true",
            (False, 16, False, True, 8, True, False, True), "wrong single address")
    subcall("pairFlag", "Mem_set__1", True,
            "zaccdesc, zispair, zhighestAddressfirst, zvalue_in_name",
            "zaccdesc, false, zhighestAddressfirst, zvalue_in_name",
            (True, 16, False, True, 0, True, False, True), "wrong partition")
    subcall("alignmentFlag", "Mem_set__2", False,
            "aligned = true", "aligned = false",
            (True, 8, False, False, 15, True, True, True), "wrong partition")
    def helper(label, table, name, c, old, new, why):
        pair = list(table[name])
        pair[c] = changed(pair[c], old, new)
        altered = table | {name: pair}
        if table is offsets:
            expect(label, why, lambda: memory_offset.generate(altered))
        else:
            expect(label, why, lambda: memory_alignment.compare(altered))

    helper("uxType", offsets, "DecodeRegExtend", True, "zExtendType_UXTX", "zExtendType_UXTW",
           "wrong extension type")
    helper("uxLength", offsets, "ExtendReg", False,
           "ExtendType_UXTX => {\n          is_unsigned = true;\n          len = 64",
           "ExtendType_UXTX => {\n          is_unsigned = true;\n          len = 32",
           "wrong UXTX displacement")
    helper("uxSuffix", offsets, "ExtendReg", True,
           "append_ss(zgaz319339, zgaz319340)", "append_ss(zgaz319340, zgaz319339)",
           "wrong UXTX displacement")
    helper("endByte", align, "AllInAlignedQuantity", True,
           "zghz310634, INT64_C(1)", "zghz310634, INT64_C(0)", "wrong alignment predicate")
    helper("ignoreAlignment", align, "IsAligned__1", False,
           "x == Align(x, y)", "x == Align(x, 1)", "wrong alignment predicate")
    helper("wrongZeros", align, "Zeros", False, "sail_zeros(n)", "sail_zeros(0)",
           "wrong zero extension helper")
    return rejected


def guards():
    """Run the Makoto guard plan against the independent symbolic interpreters."""
    import argparse
    import json
    from pathlib import Path
    import struct

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--guards", action="store_true", required=True,
                        help="exercise coordinated edits and enforced alignment")
    for argument in ("archive", "sail", "snapshot"):
        parser.add_argument("--"+argument, type=Path, required=True)
    args = parser.parse_args()
    pairs, rows, helpers, _, _ = ms.inputs(args.archive, args.sail, args.snapshot)
    ms.generate(pairs, rows)
    base = ms.read_regular(args.sail.parent/"v8_base.sail", 6 << 20, "missing base helpers")
    ms.check(ms.digest(base) == ms.sc.BASE, "changed base helpers")
    model = ms.sc.hidden_dispatch.model(args.snapshot)
    profiles = inner.profile_sources(base.decode("ascii"), model, ms.sc.vector_hidden.boundaries(model))
    del base, model

    def native(mode, *values):
        return ms.bodies.trajectory.run_checker("reconciliation/memory_guards", [mode],
                                               map(ms.bodies.canonical, values))

    def observe(test, *inputs):
        try:
            test(*inputs)
        except ValueError as error:
            return str(error)
        return ""

    sources = {str(tag): pair for tag, pair in pairs.items()} | helpers | profiles
    outer, probes, changes = json.loads(native("edits", [row[0] for row in rows[20]], sources))
    errors = []
    for tag, index, sail, c in outer:
        request = rows[tag][index][0]
        pair = sail, c
        # These changes must survive pairwise comparison first.
        ms.execution.compare(pair, ms.NAMES[tag], request)
        errors.append(observe(ms.project, tag, pair, request))

    partitions = []
    for row in struct.iter_unpack("<??B??B????", native("alignment")):
        params, baseline = row[:-1], row[-1]
        actual = inner.Case(helpers, *params, enforced=True).program()
        reference = inner.Case(helpers, *params).program() if baseline else None
        partitions.append((actual, reference))

    def edited(table, name, c, text):
        pair = list(table[name])
        pair[c] = text
        return table | {name: pair}

    for name, params, enforced, text in probes:
        case = inner.Case(edited(helpers, name, params[0], text), *params, enforced=enforced)
        errors.append(observe(case.program))
    for name, c, text in changes:
        errors.append(observe(inner.check_profile, edited(profiles, name, c, text)))
    print(native("check", errors, partitions).decode(), end="")


if __name__ == "__main__":
    guards()
