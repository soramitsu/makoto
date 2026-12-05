"""Reject changes to the actual writer words, including a witness-preserving bug."""
import argparse
import json
from pathlib import Path
import struct
import tempfile
from subprocess import CalledProcessError

from length_write import core_binding, prove, text_write, trace_routine, wrapper
from macho import Image
from utf8 import Routine


def check(path, core):
    img = Image(path)
    ids = core_binding(core)
    entries = img.core_entries(core)
    def addr(mod, name):
        return entries[ids[mod,name]][0]
    prefix = addr("payload","put_prefix")
    text = addr("text","write")
    length = addr("payload","write_length")
    cases = [
        ("width threshold",prefix+0x10,1<<10),
        ("width shift",prefix+0x24,1<<16),
        ("length comparison",prefix+0x3c,1),
        ("varint termination bit",prefix+0x58,1<<10),
        ("advance destination",prefix+0x5c,1<<12),
        ("advance source",prefix+0x64,1<<16),
        ("last varint byte",prefix+0xf4,1),
        ("fixed store width",prefix+0xac,1<<30),
        ("fixed result cursor",prefix+0xb8,1<<10),
        ("fixed span check",prefix+0xa4,1<<16),
        ("layout dispatch",length+0x18,1<<12),
        ("wrapper target",length+0x20,1),
        ("Text layout",text+0x18,1<<5),
        ("Text cap",text+0x4c,1<<16),
        ("Text insufficient destination",text+0x84,2),
        ("Text prefix failure",text+0xac,1),
        ("Text copy target",text+0xc8,1),
        ("Text result",text+0xcc,1<<16),
    ]
    with tempfile.TemporaryDirectory(prefix="length-write-mut-") as tmp:
        tmp = Path(tmp)
        target = tmp/"mut.dylib"
        def changed(address, mask):
            contents = bytearray(img.data)
            offset = img.text.offset+address-img.text.addr
            before, = struct.unpack_from("<I",contents,offset)
            struct.pack_into("<I",contents,offset,before^mask)
            target.write_bytes(contents)
            return Image(target).core_entries(core)
        for label,address,mask in cases:
            modified = changed(address,mask)
            try:
                trace_routine(Routine(*modified[ids["payload","put_prefix"]]),"mut",[])
                wrapper(Routine(*modified[ids["payload","write_length"]]),prefix,False)
                text_write(Routine(*modified[ids["text","write"]]),prefix,addr("text","copy"))
            except (ValueError, KeyError):
                print("Rejected", label)
            else:
                raise AssertionError("accepted "+label)
        # B.HS -> B.HI allows a write when room == continuation count. The
        # witnesses in *all* width classes avoid this equality, so executable
        # samples would pass. The universal short-span Lean obligation fails.
        modified = changed(prefix+0x44, 0x2 ^ 0x8)
        lemmas = []
        trace_routine(Routine(*modified[ids["payload","put_prefix"]]), "boundary", lemmas)
        try:
            with (tmp/"lean-rejection.log").open("w") as log:
                prove(lemmas,tmp/"proof",log)
        except CalledProcessError:
            message = (tmp/"lean-rejection.log").read_text()
            if "omega could not prove" not in message:
                raise AssertionError("expected universal arithmetic counterexample: "+message[:800])
            print("Rejected unsampled boundary at equality in Lean")
        else:
            raise AssertionError("accepted writer with an off-by-one capacity check")
    return len(cases)+1


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("artifact", type=Path)
    p.add_argument("core", type=Path)
    args = p.parse_args()
    print(f"{check(args.artifact,json.loads(args.core.read_bytes()))} mutations rejected.")
