"""Change checked diagnostics and their guards in private ARM64 library copies."""

import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from verify import Image, addr_page, require, words

HERE = Path(__file__).resolve().parent


def check(imagefile, core, ofuda, guard_only=False, cases=()):
    selected, completed = set(cases), set()
    image = Image(imagefile)
    rotate, code = image.symbol("_mk_fn11")
    high, zero = rotate + 56, rotate + 96
    require(len(code) == 136, "changed rotate routine")
    first = words(image.read(high, 40))
    text = addr_page(high + 12, first[3]) + ((first[4] >> 10) & 4095)
    with tempfile.TemporaryDirectory(prefix="norito-diagnostic-controls-") as temp:
        work = Path(temp)
        candidate = work / "candidate.dylib"

        def refuse(label, pc, new, expected):
            if selected and label not in selected:
                return
            mutant = bytearray(image.data)
            offset = image.text.offset + pc - image.text.addr
            mutant[offset : offset + len(new)] = new
            candidate.write_bytes(mutant)
            out = work / label
            result = subprocess.run(
                [
                    sys.executable,
                    HERE / "verify.py",
                    "--image",
                    candidate,
                    "--core",
                    core,
                    "--ofuda",
                    ofuda,
                    "--out",
                    out,
                ],
                capture_output=True,
                text=True,
            )
            require(
                result.returncode != 0
                and not (out / "diagnostics.json").exists()
                and expected in (result.stdout + result.stderr),
                f"{label}: unexpected verdict {result.stdout[-500:]} {result.stderr[-500:]}",
            )
            completed.add(label)
            print("Rejected", label, flush=True)

        def encoded(n):
            return struct.pack("<I", n)

        if not guard_only:
            refuse(
                "wrong-source-span",
                text + len("sha2::rotate_right#s0.shift.1 src/sha2.mkt:"),
                b"9",
                "differs from every certified Core record",
            )
            refuse("wrong-status", high + 32, encoded(first[8] ^ (1 << 5)), "decode " + str(high))
            refuse("wrong-stream", high + 4, encoded(first[1] + (1 << 10)), "decode " + str(high))
            # Both branch targets print valid source diagnostics. This still reverses
            # which Makoto shift failed, including for a zero rotation count.
            branch_pc = rotate + 12
            branch = words(image.read(branch_pc, 4))[0]
            mask = (2**19 - 1) << 5

            def into(dest):
                return encoded((branch & ~mask) | (((dest - branch_pc) // 4) << 5))

            refuse("wrong-fault-site", branch_pc, into(zero), "guards " + str(rotate))
            refuse("interior-branch", branch_pc, into(high + 4), "enters a partial diagnostic")

        loaded = json.loads(core.read_bytes())
        entries = {}
        for fid,(pc,data) in image.core_entries(loaded).items():
            name = loaded["fns"][fid]["name"]
            entries[name["module"] + "::" + name["name"]] = pc, words(data)
        header, data = entries["frame::write_header"]
        refuse("header-accepts-short-output", header+4*14, encoded(data[14]^1), "headerGuards " + str(header))
        utf, data = entries["simdutf8::utf8_words"]
        # Swap two certified UTF diagnostics. Each still renders a genuine source statement.
        pc1, pc2 = utf+4*31, utf+4*34
        br1, br2 = data[31], data[34]
        mask = ((1<<19)-1) << 5
        destination = pc2 + 4 * ((br2 >> 5) % (1<<19))
        refuse("utf-eight-byte-wrong-site", pc1, encoded((br1 & ~mask) | ((((destination-pc1)//4) << 5) & mask)),
               "chunkGuards " + str(utf+88))
        refuse("shorten-UTF-chunk-step",utf+216,encoded(data[54] ^ (12<<10)), "utfLinks "+str(utf))
        fast = utf+56
        slow = utf+232
        reroute = (data[14] & ~mask) | (((slow-fast)//4 << 5) & mask)
        refuse("valid-UTF-path-to-diagnostic",fast,encoded(reroute),"unexpected call in UTF fast region")
        owner, data = entries["payload::read_array"]
        mul = next(i for i,w in enumerate(data) if w & 0xffe0fc00 == 0x9bc07c00)
        refuse("wrong-high-product-input", owner+mul*4, encoded(data[mul] ^ (1<<16)), "arithmeticGuard " + str(owner+mul*4+4))
        owner, data = entries["payload::get_le"]
        n = next(i for i,w in enumerate(data[:-1]) if w & 0xffe0fc1f == 0xeb00001f and data[i+1] & 0xff00001f == 0x54000002)
        refuse("wrong-source-slice-length",owner+4*n,encoded(data[n]^(1<<16)), "indexGuard " + str(owner+4*n+4))

        frame, data = entries["frame::read_word"]
        refuse("short-frame-fast-path",frame+8,encoded(data[2]^(1<<16)), "frameWordGuard false " + str(frame))
        writer, data = entries["payload::put_le"]
        refuse("skip-little-endian-capacity",writer+60,encoded(data[15]+(1<<5)), "putLEGuard " + str(writer))
        reader, data = entries["payload::get_le"]
        refuse("allow-wrapped-read",reader+40,encoded(data[10]^1), "getLEGuard " + str(reader))
        wide, data = entries["payload::write_wide"]
        ins = next(i for i,w in enumerate(data) if w & 0xffc0001f == 0xb100001f and ((w>>10)&4095) == 16)
        refuse("wrong-wide-addend",wide+ins*4,encoded(data[ins]^(8<<10)), "immediateGuard " + str(wide+ins*4+4))

        char, data = entries["encoder::write_char"]
        count = data.index(0xf940042a)  # output length at descriptor + 8
        refuse("char-takes-length-from-data-pointer", char+4*count, encoded(data[count]^(1<<10)), "scalarBody"+str(char))
        tag, data = entries["payload::write_tag"]
        load = data.index(0xf94007e8)  # length of the saved SIMD descriptor
        refuse("tag-takes-length-from-stack-base", tag+4*load, encoded(data[load]^(1<<10)), "scalarBody"+str(tag))
        char, data = entries["payload::write_char"]
        ccmp = data.index(0xfa442900)
        refuse("char-allows-three-byte-capacity", char+4*ccmp, encoded(data[ccmp]^(7<<16)), "scalarBody"+str(char))

        field, data = entries["payload::begin_field"]
        refuse("fixed-field-needs-eight-bytes",field+40,encoded(data[10] ^ (4<<16)), "beginGuard false "+str(field))
        fixture, data = entries["collections::map_entry_boundaries"]
        refuse("reverse-closed-map-result",fixture+456,encoded(data[114] ^ (1<<24)), "mapRoute "+str(fixture))
        wide, data = entries["payload::read_wide"]
        refuse("wide-read-accepts-fifteen-bytes",wide+44,encoded(data[11] ^ (1<<10)), "wideCode false")
        reader,data = entries["payload::read_word"]
        refuse("skip-word-remaining-width",reader+60,encoded(data[15] ^ (1<<16)), "wordRoutes "+str(reader))
        copy,data = entries["text::copy"]
        i = next(i for i,w in enumerate(data) if w & 0xff00001f == 0xb400000b)
        refuse("change-copy-remaining-counter",copy+4*i,encoded(data[i]^2), "liveGate "+str(copy+4*i))
        array,data=entries["payload::read_array"]
        fall=next(i for i,w in enumerate(data) if w==0xab0a01ef)
        refuse("change-array-fallthrough-addend",array+4*fall,encoded(data[fall]^(1<<16)), "liveGate "+str(array+4*(fall+1)))
        dec=next(i for i,w in enumerate(data) if w==0xd1000842)
        refuse("change-inlined-get-le-decrement",array+4*dec,encoded(data[dec]^(3<<10)), "liveGate "+str(array+4*(dec+2)))
        quotient=next(i for i,w in enumerate(data) if w==0x9aca09a8)
        refuse("accept-overlarge-array-count",array+4*(quotient+2),encoded(data[quotient+2]^0xb), "arrayRoutes "+str(array))
        lag=next(i for i,w in enumerate(data) if w==0xd100042f)
        refuse("initialize-wrong-array-lag",array+4*lag,encoded(data[lag]^(1<<30)), "arrayRoutes "+str(array))
        writer,data=entries["payload::write_array"]
        header=next(i for i,w in enumerate(data) if w==0xeb1a01bf)
        refuse("invert-array-header-capacity",writer+4*(header+1),encoded(data[header+1]^1), "writeRoutes "+str(writer))
        fid=next(i for i,fn in enumerate(loaded["fns"]) if fn["name"]=={"module":"literal","name":"format"})
        fmt,raw=image.symbol(f"_mk_reuse_fn{fid}")
        data=words(raw)
        n=next(i for i,w in enumerate(data) if w==0xeb16027f)
        refuse("change-format-overflow-comparator",fmt+4*n,encoded(data[n]^(3<<16)), "liveGate "+str(fmt+4*(n+1)))

    require(not (selected - completed), "unknown or disabled negative control: " + str(selected - completed))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("image", "core", "ofuda"):
        p.add_argument("--" + key, type=Path, required=True)
    p.add_argument("--source-guards-only", action="store_true")
    p.add_argument("--case", action="append", default=[], help="Replay a named image mutation (repeatable)")
    a = p.parse_args()
    check(a.image, a.core, a.ofuda, a.source_guards_only, a.case)
