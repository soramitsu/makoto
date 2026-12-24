"""Cross checks and local corruption tests for the complete dispatch readers."""
from dataclasses import replace

import dispatch_c as emitted
import dispatch_proof as proof
import dispatch_source as sail

check = sail.check


def fields(items):
    return [(lo, 64-shift if shift else 0, *v) for shift,lo,*v in items]


def convert(row):
    return replace(row, need=fields(row.need), avoid=fields(row.avoid), fields=fields(row.fields))


def compare(src, gen):
    a, b, c = src
    x, y, z, checked, _ = gen
    check(b == y and a.keys() == x.keys() and c.keys() == z.keys(), "different entry or catch-all")
    for entry, routes in c.items():
        check([(fields(fs), t) for fs,t in z[entry]] == [*routes[:-1], ([],routes[-1][1])],
              "changed selector outside the two proved final arms")
    for name, rows in a.items():
        check(rows == list(map(convert, x[name])), "changed handler dispatch "+name)
    all_rows = [r for rows in a.values() for r in rows]
    return dict(groups={k:len(v) for k,v in a.items()}, clauses=len(all_rows),
                call_exception_checks=len(checked), fields=sum(len(r.fields) for r in all_rows),
                negative_guards=sum(len(r.avoid) for r in all_rows),
                nested=[r.tag for r in all_rows if r.nested],
                post_match=sum(bool(r.invalid) for r in all_rows),
                exception_bits=sum(len(r.invalid) for r in all_rows),
                forced=proof.classify(a), scratch_integers=2*len(all_rows))


def mutations(src, gen, root):
    passed = []
    def refuse(label, f):
        try:
            f()
        except (ValueError, KeyError):
            passed.append(label)
        else:
            raise ValueError("accepted control "+label)

    def edit(g, label, old, new):
        data = gen[4][g]
        raw = data[data.index(b"unit z__Decode"+g.encode()+b"("):]
        raw = raw[:raw.index(b"\n}")+2]
        check(old in raw, "missing control: "+label)
        def attempt():
            rows, miss = emitted.Reader(g, raw.replace(old,new,1)).read()
            a,b,c,checked,regions = gen
            if g in a:
                altered = ({**a,g:rows},{**b,g:miss},c,checked,regions)
            else:
                altered = (a,b,{**c,g:rows},checked,regions)
            compare(src,altered)
        refuse(label,attempt)

    for g,label,old,new in [
        ("A64_Reserved","guard comparison",b"lt(zSEE,",b"gt(zSEE,"),
        ("A64_Reserved","guard tag",b"INT64_C(1017)",b"INT64_C(1018)"),
        ("A64_Reserved","guard skip",b"goto case_149943",b"goto case_149942"),
        ("A64_Reserved","limit alias",b"zghz3254629",b"zghz3254628"),
        ("A64_Reserved","signed write",b"&zSEE, INT64_C(1017)",b"&zSEE, INT64_C(1)"),
        ("A64_Reserved","opcode width",b"64 - 16",b"64 - 15"),
        ("A64_Reserved","argument shift",b">> INT64_C(0)",b">> INT64_C(1)"),
        ("A64_Reserved","C octal literal",b"64 - 16",b"64 - 016"),
        ("A64_Reserved","handler path",b"if (have_exception)",b"if (false)"),
        ("A64_Reserved","exception cleanup",b"KILL(ztuple",b"CREATE(ztuple"),
        ("A64_Reserved","miss exception",b"zError_Undefined",b"zError_See"),
        ("A64_Unallocated1","flag on miss",b"have_exception = true",b"have_exception = false"),
        ("A64_Unallocated2","lose throw",b"goto end_block_exception",b"goto end_function"),
        ("A64","selector target",b"= z__DecodeA64_SME(",b"= z__DecodeA64_SVE("),
        ("A64","selector PC",b"(zpc, zopcode);",b"(zopcode, zopcode);"),
        ("A32","selector literal",b"0b11110",b"0b11111"),
        ("A32_DataProMisc","negative guard",b"!= UINT64_C(0xF)",b"== UINT64_C(0xF)"),
        ("T16","tuple type",b"bv16z9",b"bv32z9"),
        ("T32","singleton builder",b"= update_fbits(",b"= update_lbits("),
        ("T32","post-match bit",b"!= UINT64_C(0b0)",b"!= UINT64_C(0b1)"),
        ("A64_LoadStore","nested match",b"zb__0 >> INT64_C(3)",b"zb__0 >> INT64_C(2)"),
        ("A64_LoadStore","negation",b"not(zgaz3323971)",b"not(zgaz3323970)"),
        ("A64_LoadStore","short circuit",b"zgsz3237974 = true",b"zgsz3237974 = false"),
        ("A64_LoadStore","throw constructor",b"zError_ConstrainedUnpredictable",b"zError_Undefined"),
        ("A64_DataProcReg","swapped arguments",b"(zRd, zRn, zsf)",b"(zRn, zRd, zsf)"),
        ("A64_SME","SME target",b"= zdecode_",b"= zdecode_BAD_"),
        ("A64_SVE","SVE target",b"= zdecode_",b"= zdecode_BAD_"),
    ]:
        edit(g,label,old,new)

    text = (root/"src/instrs64.sail").read_text()
    m = next(m for m in sail.HEAD.finditer(text) if m[4] == "661")
    for label,old,new in [("source nested guard","0, 5) {","0, 4) {"),
                          ("source SEE update","SEE = 661;", "SEE = 660;"),
                          ("source hidden effect","SEE = 661;","SEE = 661; f();")]:
        sample = m[0].replace(old,new,1)
        check(sample != m[0], "bad source control")
        refuse(label,lambda: sail.clause("instrs64.sail",sample,sail.HEAD.fullmatch(sample)))
    return passed
