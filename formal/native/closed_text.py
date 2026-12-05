"""Prove the closed Text fixture's large private stack frame and returned Unit."""
from pathlib import Path
from hashlib import sha256

from core_arm import run as execute
from core_closed import Terms, closed_theorem
from core_expr import Unsupported, boolean, num
from core_stack import Saved, StackPointer, stack_read, stack_write
from flow import linkage, signed
from macho import require
from text_object import call, got
from utf8 import Routine

SAVE = 48
CAP = 65535


def initialized(r, image, imports, probes, *, release=False):
    text, temp, frame = (0x40,0x10048,0x20050) if release else (0x50,0x10058,0x20060)
    fp = frame + 32
    r.fixed(0, [0xa9bd57f6, 0xa9014ff4, 0xa9027bfd, 0x910083fd, 0x52800009 | ((frame & 65535)<<5), 0x72a00049])
    require(r.base+0x20 in probes and image.bind_names.get(got(r, 0x18, 16)) == ("___chkstk_darwin",1,0),
            "unbound large frame probe")
    r.fixed(0x20, [0xd63f0200, 0xd14083ff, 0xd10003ff | ((frame & 0xfff)<<10)])
    guard = got(r, 0x2c, 8)
    require(image.bind_names.get(guard) == ("___stack_chk_guard",1,0), "unbound guard")
    r.fixed(0x34, [0xf9400108, 0xf81d83a8, 0x914043e9, 0x91000129 | ((temp & 0xfff)<<10), 0x91403d28,
                   0x529fffea, 0x910003eb | (text<<10), 0x8b0a0173])
    word = r.get(0x54)
    require(word & 0xffe0001f == 0x9280000a, "loop initial MOVN")
    initial = signed((~(word >> 5 & 65535)) & ((1 << 64)-1), 64)
    r.fixed(0x58, [0x6f00e400, 0x8b0a012b])
    offsets = []
    for pc in range(0x60, 0x70, 4):
        word = r.get(pc)
        require(word & 0xffc003ff == 0x3d800160, "zero loop vector store")
        offsets.append((word >> 10 & 4095)*16)
    word = r.get(0x70)
    require(word & 0xffc003ff == 0xb100014a, "zero loop increment")
    stride = word >> 10 & 4095
    r.fixed(0x74,[0x54ffff41, 0x6f00e400])
    r.fixed(0x80,[0x6f00e401])
    tails = []
    for pc, size, shape in ((0x7c,16,0x3d800100),(0x84,16,0x3d800100),(0x88,16,0x3d800100),
                            (0x8c,8,0xfd000101),(0x90,4,0xb900011f),(0x94,2,0x7900011f),(0x98,1,0x3900011f)):
        word = r.get(pc)
        require(word & 0xffc003ff == shape, "tail store register or addressing")
        tails.append((0xf000 + (word >> 10 & 4095)*size, size))
    r.fixed(0x9c,[0x910003f5 | (text<<10), 0x910003e0 | (text<<10), 0x914043e1, 0x91000021 | ((temp & 0xfff)<<10), 0x529fffe2])
    require(imports.get(call(r,0xb0)) == "_memcpy", "large fixture copy provider")
    # Trip count follows from signed negative start, positive stride, no wrap,
    # and the first zero after ADDS. Compare all decoded writes at this cut.
    require(initial < 0 and stride > 0 and (-initial) % stride == 0, "zero loop termination")
    trips = -initial // stride
    require(trips <= CAP, "unbounded initial loop")
    zeroes = bytearray(CAP)
    for offset, count in ([(initial+k*stride+o, 16) for k in range(trips) for o in offsets] + tails):
        require(0 <= offset <= CAP-count and not any(zeroes[offset:offset+count]), "zero loop address")
        zeroes[offset:offset+count] = bytes([1])*count
    require(all(zeroes) and text+CAP <= temp and temp+CAP <= fp-40 < frame, "temporary aliases other state")
    batch = ", ".join(f"(k*{stride}+{initial+o},16)" for o in offsets)
    tail = ", ".join(f"({off},{count})" for off,count in tails)
    theorem = f"""
open Norito.Native.TextObject
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
def fixtureStores : List (Nat × Nat) :=
  ((List.range {trips}).flatMap fun k => [{batch}]) ++ [{tail}]
theorem fixtureCover : covering 0 fixtureStores = some {CAP} := by decide +kernel
theorem fixtureInitialized (m : Memory) (s : Nat) :
  stores m s fixtureStores = zeroRange m s {CAP} := by
  simpa using stores_cover m s 0 {CAP} fixtureStores fixtureCover
theorem fixtureFrame (sp : Nat) :
  sp+{text}+{CAP} ≤ sp+{temp} ∧ sp+{temp}+{CAP} ≤ sp+{fp-40} ∧
  sp+{fp-40}+8 ≤ sp+{frame} ∧ (sp+{frame}+{SAVE}) - sp = {frame+SAVE} := by omega
"""
    return guard, theorem


def run(image, core, available, calls_model, *, release=False):
    text, temp, frame = (0x40,0x10048,0x20050) if release else (0x50,0x10058,0x20060)
    fp = frame + 32
    restore = (0x914083ff, 0x910003ff | ((frame & 0xfff)<<10), 0xa9427bfd, 0xa9414ff4, 0xa8c357f6)
    delta = 4 if release else 0
    name = "text::owns_validated_bytes_and_preserves_failures"
    i = next(i for i, f in enumerate(core["fns"]) if f["name"] == {"module":"text", "name":name.split("::")[1]})
    f = core["fns"][i]
    require(f["ret"] == "Unit" and not any(f[k] for k in ("params", "requires", "effects")), "open Text fixture")
    address, data = image.core_entries(core)[i]
    r = Routine(address, data)
    imports, probes = linkage(image)
    guard, initialization = initialized(r, image, imports, probes, release=release)
    require(got(r,0x194+delta,9) == guard, "mismatched canary slot")
    r.fixed(0x1ac+delta,[*restore, 0xd65f03c0])
    require(imports.get(call(r,0x1c4+delta)) == "___stack_chk_fail" and len(data)==0x1c8+delta,"unexpected epilogue")

    class Calls(calls_model):
        def step(self, word, regs, get, put):
            # The linked epilogue was checked above. No other instruction in
            # the suffix may begin or enter its restoration sequence.
            k = regs.get("_restoreIndex", 0)
            if word == restore[0] or k:
                if k >= len(restore) or word != restore[k]:
                    raise Unsupported("unexpected stack restore")
                if k == 0 and len(regs[-3]) != frame + SAVE:
                    raise Unsupported("wrong stack size at return")
                if k >= 2:
                    a, b, off = ((29, 30, 32), (20, 19, 16), (22, 21, 0))[k-2]
                    for index, reg in enumerate((a,b)):
                        regs[reg] = stack_read(self.t, regs, frame+off+8*index,64)
                if k == len(restore)-1:
                    if any(regs[j] != Saved(j) for j in range(19,31)):
                        raise Unsupported("ABI restoration changed an incoming register")
                    del regs[-3]
                    del regs["_restoreIndex"]
                else:
                    regs["_restoreIndex"] = k+1
                return True
            return super().step(word, regs, get, put)

    t = Terms()
    t.concrete_stack = True
    # None poisons any unaccounted read; it cannot silently supply a value.
    cells = [None]*(frame+SAVE)
    cells[temp:temp+CAP] = cells[text:text+CAP] = [num(0, 8)]*CAP
    regs = {-3:tuple(cells), **{j:Saved(j) for j in range(19,31)}}
    for j, off in ((22,0), (21,8), (20,16), (19,24), (29,32), (30,40)):
        stack_write(t, regs, frame+off, 64, regs[j])
    stack_write(t, regs, fp-40, 64, t.var("processCanary",64))
    regs[19], regs[21], regs[29], regs[30] = StackPointer(text+CAP), StackPointer(text), StackPointer(fp), Saved(-1)
    calls = Calls(core, image, t, available)
    paths, bad = execute(data[0xb4:], regs, t, boolean(True), 1, True, address+0xb4, image, calls=calls)
    require(paths, f"no returning Text path: {bad}")
    claim, _ = t.outcomes(paths, 1)
    return {"id":i, "name":name, "address":address, "machine_sha256":sha256(data).hexdigest(),
            "requires_entries":sorted(calls.used), "excluded_paths":bad,
            "proof":"bounded stack initialization loop and Lean-kernel call, exit and private-memory obligations",
            "domain":f"valid Darwin private stack ({frame+SAVE} bytes plus callee frames), stable canary, stack probe and memcpy ABI"}, initialization + closed_theorem(t, "textFixture", claim)
