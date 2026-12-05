"""Lift each checksum call's actual incoming registers, stack offset and link PC."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from core_expr import Terms, boolean, num
from flow import signed
from frame_read import Reader, bind
from macho import require
from prepared_frame import Stack
from release.checksum_domains import Sites, cases
from release.frame_seal_progress import bindings


class Capture(Sites, Reader):
    def access(self, address, size, value=None):
        # Every prefix scratch access remains in the caller's observed 96-byte frame.
        if isinstance(address, Stack):
            require(-96 <= address.offset and address.offset+size <= 0, 'reader scratch outside caller frame')
        elif value is not None:
            self.published = True
        return super().access(address, size, value)

    def call(self, target):
        if target == self.ids['inspect_header_bounded']:
            require(self.sp == Stack(-96) and self.reg[8] == Stack(-96),
                    'invalid nested header frame or indirect result slot')
        if target == self.ids['crc']:
            require(self.saved_call is None and not self.published, 'unexpected public write or repeated CRC before BL')
            require(isinstance(self.sp, Stack), 'invalid caller SP at CRC')
            self.saved_call = self.current_pc, self.sp.offset, tuple(self.reg[i].term for i in range(3))
        return super().call(target)


def projection(image, core):
    symbols, targets = bind(image, core)
    terms = Terms()
    rows = {}
    locations = set()
    for sample in cases('open_frame'):
        cpu = Capture(image, targets, terms, 'open_frame', sample)
        cpu.published = False
        cpu.saved_call = None
        guard, _, _ = cpu.result(symbols['open_frame'])
        if cpu.saved_call is not None:
            pc, sp, regs = cpu.saved_call
            locations.add((pc,sp))
            require(rows.setdefault(guard,regs) == regs, 'ambiguous selected CRC registers')
    require(len(locations)==1 and rows, 'expected one read-only CRC BL')
    (pc,sp), = locations
    bl = int.from_bytes(image.read(pc,4),'little')
    require(bl >> 26 == 37 and pc+4*signed(bl % 2**26,26)==targets['crc'] and sp == -96,
            'changed CRC transfer or spill depth')
    route = boolean(False)
    values = [num(0,64)]*3
    for guard,regs in rows.items():
        route=terms.either(route,guard)
        for i in range(3):
            values[i]=terms.select(guard,regs[i],values[i])
    names='input schema capacity schemaLen used align tag layout size checksum allPaddingZero actualCRC'
    expr=bindings(terms,'⟨'+route.name+','+','.join(v.name for v in values)+'⟩')
    text=f'''import FrameOpenCalls
import Std.Tactic.BVDecide
namespace Norito.Release.OpenRegisters
open Norito.Release.FrameOpen Norito.Release.FramePrimitives
set_option linter.unusedVariables false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
def callPc : Nat := {pc}
def calleePc : Nat := {targets['crc']}
def callStack : Int := {sp}
structure Handoff where
  taken : Bool
  destination : BitVec 64
  source : BitVec 64
  length : BitVec 64
def capture ({names} : BitVec 64) : Handoff :=
{expr}

theorem selected ({names} : BitVec 64)
    (abi : validABI input schema capacity schemaLen tag layout allPaddingZero = true) :
    let args := capture {names}
    let start := offsetValue (layout.setWidth 32) align
    let active := called {names}
    (args.taken == active && (!active || (args.destination == 0 && args.source == input+start && args.length == used-start))) = true := by
  dsimp only
  rw [calls _ _ _ _ _ _ _ _ _ _ _ _ abi]
  unfold capture needs offsetValue validABI at *
  bv_decide (config := {{binaryProofs := false,trimProofs := false,timeout := 900}})

end Norito.Release.OpenRegisters
'''
    return text, dict(pc=pc,callee=targets['crc'],bl=bl,caller_stack=sp,selected_guards=len(rows))


def header_stack(image, entries):
    from flow import words
    from release.streaming_header import Bounded, bounded_cases

    limits = set()
    class Header(Bounded):
        def access(self, address, size, value=None):
            if isinstance(address, Stack):
                require(-64 <= address.offset and address.offset + size <= 0,
                        'bounded header accesses memory outside its frame')
            return super().access(address, size, value)

        def call(self, target):
            require(self.sp == Stack(-64), 'bounded header moved SP before read_word')
            limits.add(target)
            return super().call(target)

    fid, _, body = entries['inspect_header_bounded']
    ids = {key: entry[1] for key, entry in entries.items()}
    symbol = f'_mk_fn{fid}'
    seen = set()
    for sample, maximum in bounded_cases():
        cpu = Header(image, ids, Terms(), sample, maximum)
        cpu.result(symbol)
        seen.update(cpu.seen)
    require(seen == {(symbol, ix) for ix in range(len(body)//4)} and limits == {ids['read_word']},
            'unaccounted bounded header instruction or nested call')
    # StreamingHeader.fastReadBinds and bothReadable bind this leaf path to offsets 23 and 31.
    word_code = words(entries['read_word'][2])
    require(word_code[:3] == [0xa9402408,0xeb01012a,0xfa472940] and
            word_code[3] == 0x540006c8 and word_code[57:69] ==
            [0x8b010108,0xb9400109,0x3940110a,0xaa0a8129,0x3940150a,0xaa0aa129,
             0x3940190a,0xaa0ac12b,0x91001d08,0x39400108,0xaa08e160,0xd65f03c0],
            'changed read_word leaf path')
    return dict(caller=96, bounded_header=64, read_word=0, crc=32, maximum=160)


def controls(image, core):
    from frame_read import Sample
    from release.frame_open_source import crc_mutations
    import struct

    symbols, targets = bind(image,core)
    symbol = symbols['open_frame']
    base, body = image.symbol(symbol)
    tests = [
        ('read_mode', 0x4958, 0xd2800000, 0xd2800020),
        ('input_offset', 0x4954, 0x8b1802e1, 0x8b1702e1),
        ('input_length', 0x491c, 0xf9400be2, 0xf9400fe2),
        ('transfer', 0x495c, 0x94001677, 0x94000001),
        ('stack', 0x4878, 0xd10183ff, 0xd101c3ff),
    ]
    checked = {}
    for label, pc, original, bad in tests:
        changed = bytearray(body)
        require(struct.unpack_from('<I', changed, pc-base)[0] == original, 'changed mutation site '+label)
        struct.pack_into('<I', changed, pc-base, bad)
        class Mutant:
            address = image.address
            def symbol(self, name):
                require(name == symbol, 'unexpected mutation symbol')
                return base,changed
        cpu = Capture(Mutant(), targets, Terms(), 'open_frame', Sample())
        cpu.saved_call = None
        cpu.published = False
        try:
            cpu.result(symbol)
        except ValueError as exc:
            expected = {'transfer':'uncertified reader call','stack':'invalid nested header frame or indirect result slot'}
            require(str(exc) == expected.get(label,'header witness disagrees with its contract'),
                    'misdirected '+label+' rejection: '+str(exc))
            checked[label] = dict(pc=pc, rejection=str(exc))
        else:
            raise ValueError('accepted corrupted CRC caller '+label)
    return dict(caller=checked, result=crc_mutations(image,core))
