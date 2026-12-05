"""Prove the release Text.write and put_span preflight, inlined prefix and disjoint copy."""

from arrays import fixed
from release.container_writers import execute
from flow import linkage
from length_write import Trace, arith, core_binding, lit, prove, width_partition_lemmas
from macho import require
from span_calls import bind
from text_object import call
from utf8 import Routine


def preflight(r, text):
    if text:
        # Read Text.used at aligned offset 65536. Enforce used/65536=0,
        # cursor<=len and used<=len-cursor-width. Failure has no stores.
        fixed(r, 0, """a9be4ff4 a9017bfd 910043fd f9400408 52a00029 f8696873 2a0203ea b40001ca
                       52800029 f102027f 540000c3 aa1303eb d34efd6c d347fd6b 91000529 b5ffffac
                       d350fe6b f100017f fa410100 540000e2 1400000a 52800109 d350fe6b f100017f
                       fa410100 540000a3 cb01010b eb090169 fa492262 540000c9 d2800000 d2800001
                       a9417bfd a8c24ff4 d65f03c0 f9400009""")
        # used fits 16 bits. Fixed LE encoding uses two data bytes and six
        # literal zero bytes at offsets 2..7. This path bypasses the varint.
        fixed(r, 0xf8, """f100217f 54fffbe3 8b01012a 39000153 d348fe6b 3900054b
                         b800215f 79000d5f 91002034 1400000d""")
    else:
        # Stash slice length in X19 and X2. Compute width=8 or groups(n).
        # CCMPs guard at<=lim, width<=lim-at and size<=lim-(at+width).
        fixed(r, 0, """a9be4ff4 a9017bfd 910043fd aa0203e9 aa0103e8 f940040a f9400473 aa1303e2
                       340001a9 5280002b f102027f 540000c3 aa0203ec d34efd8d d347fd8c 9100056b
                       b5ffffad eb08014c fa4c2162 540000c9 14000009 5280010b eb08014c fa4c2162
                       540000a8 8b08016b eb0b014b fa4b2262 540000c9 d2800000 d2800001
                       a9417bfd a8c24ff4 d65f03c0 f940000b f9400061""")


def copy_tail(r, text, imports):
    # When size>0 the prefix preflight gives size<=lim-next, and the loans
    # are disjoint. Compare |src-dst| against size: B.HS resolves to memcpy.
    # When size=0, CBZ jumps past all data accesses. LR and X19/X20 restore
    # on each return. The copy result is Some(prefix_end+size).
    if text:
        fixed(r, 0x150, """eb14010a b40002d3 540002a3 eb0a027f 54000268 8b140120 eb03001f
                          540004e0 cb00006a eb03000b 9a8a816a eb13015f 540004e2""")
        fixed(r, 0x1ac, "b40002f3")
        fixed(r, 0x208, "8b130281 52800020 a9417bfd a8c24ff4 d65f03c0 aa0303e1 aa1303e2")
        site = 0x224
    else:
        fixed(r, 0x13c, """eb140148 b4000282 54000263 eb08027f 54000228 8b140160 eb01001f
                          540003e0 cb000028 eb010009 9a888128 eb13011f 54000322""")
        fixed(r, 0x190, "b4000222")
        site = 0x1d0
    require(imports.get(call(r, site)) == "_memcpy", "wrong release bulk copy import")
    fixed(r, site+4, "8b130281 52800020 a9417bfd a8c24ff4 d65f03c0")


def check(image, core, out):
    core_binding(core)
    ids = bind(core)
    entries = image.core_entries(core)
    imports, _ = linkage(image)
    rows = {}
    lemmas = width_partition_lemmas()
    for module, name in (("payload", "put_span"), ("text", "write")):
        r = Routine(*entries[ids[module, name]])
        text = module == "text"
        preflight(r, text)
        for compact in (False, True):
            for k in range(1, (4 if text else 11) if compact else 2):
                t = Trace(k, "fit", compact)
                if text:
                    t.hi = min(t.hi, 65536)
                room = arith(t.end, "-", t.start)
                if text:
                    regs = {1:t.start, 3:"src", 8:t.end, 9:"data", 10:lit(int(compact)), 11:room, 19:t.value}
                    if not compact:
                        # CBZ X10 at +90 selects the fixed block above.
                        fixed(r, 0x90, "b400034a")
                        continue
                    start, stop = 0x90, 0x150
                else:
                    regs = {1:"src", 2:t.value, 8:t.start, 9:lit(int(compact)), 10:t.end, 11:"data",
                            12:room, 19:t.value}
                    start, stop = 0x90, 0x13c
                execute(r, t, name, int(compact), False, False, False, (start, stop, regs))
                # No prefixed-store trace may clobber source, size, output base
                # or capacity consumed by the succeeding disjoint-copy check.
                require((regs[3], regs[8], regs[9]) == ("src", t.end, "data") if text else
                        (regs[1], regs[2], regs[10], regs[11]) == ("src", t.value, t.end, "data"),
                        "prefix clobbered copy operands")
                lemmas.append(t.lemma(f"{module}_{int(compact)}_{k}"))
        copy_tail(r, text, imports)
        rows[module+"::"+name] = len(r.seen)
    lemmas.append("""
theorem span_admit (pos width size lim : Nat) (word : lim < 2^64) :
    (pos ≤ lim ∧ width ≤ lim-pos ∧ size ≤ lim-(pos+width)) ↔
    (pos+width+size ≤ lim ∧ pos+width+size < 2^64) := by omega

theorem fixedTextEncoding (v : BitVec 64) (small : v < 65536) :
    (((v.setWidth 8).zeroExtend 64) ||| ((((v >>> 8).setWidth 8).zeroExtend 64) <<< 8)) = v := by
  bv_decide

theorem disjointBulk (dst src size : Nat) (positive : 0 < size)
    (separate : dst+size ≤ src ∨ src+size ≤ dst) :
    dst ≠ src ∧ size ≤ (if src < dst then dst-src else src-dst) := by
  split <;> omega
""")
    prove(lemmas, out)
    return rows
