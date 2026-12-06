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
        frame, data = entries["frame::write_frame"]
        for label, old, mask in (
            ("frame-copy-compares-wrong-capacity", 0xeb16029f, 1 << 16),
            ("frame-copy-reverses-tail-bound", 0xeb16017f, 1 << 5),
            ("frame-copy-wrong-vector-tail", 0xf240152a, 1 << 10),
            ("frame-copy-adds-wrong-count", 0xab130281, 1 << 16),
        ):
            index = data.index(old)
            refuse(label,frame+4*index,encoded(old^mask),"frame copy capacity or cursor guard rejected")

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

        word, data = entries["encoder::write_word"]
        load = data.index(0xf9400808)  # cursor in the encoder at byte offset 16
        refuse("word-loads-wrong-encoder-cursor", word+4*load, encoded(data[load]^(3<<10)), "wordBody"+str(word))
        word, data = entries["payload::write_nonzero"]
        inc = data.index(0x91000508)  # advance the data pointer, preserving the ABI cursor
        refuse("word-loop-overwrites-cursor", word+4*inc, encoded(0x91000421), "wordBody"+str(word))
        word, data = entries["payload::write_signed"]
        cmp = data.index(0xfa472900)  # remaining must exceed seven for the eight-byte arm
        refuse("signed-word-allows-seven-bytes", word+4*cmp, encoded(data[cmp]^(1<<16)), "wordBody"+str(word))

        element,data = entries["collections::next_element"]
        load = data.index(0xf9400c29)  # Entries.left lives at +24
        refuse("iterator-checks-field-end-as-count", element+4*load, encoded(data[load]^(1<<10)),
               "iteratorBody"+str(element))
        entry,data = entries["collections::next_entry"]
        pair = data.index(0xa941268a)  # LDP X10,X9,[X20,#16] reloads left from its second slot
        refuse("iterator-reloads-wrong-count", entry+4*pair, encoded(data[pair]^(1<<15)),
               "iteratorBody"+str(entry))

        crc, data = entries["frame::crc64_xz"]
        saturate = data.index(0x9a8a33ea)  # CSEL chooses zero when unsigned length is below start.
        refuse("crc-saturates-the-wrong-path", crc+4*saturate, encoded(data[saturate]^(1<<12)),
               "CRC entry dispatch rejected")
        destination = 37  # The valid nonempty range tail-calls the private runtime helper.
        refuse("crc-tail-calls-wrong-address", crc+4*destination, encoded(data[destination]+1),
               "CRC entry dispatch rejected")

        prefix, data = entries["payload::put_prefix"]
        width_shift = data.index(0xd34efd0b)
        refuse("prefix-counts-a-different-shift", prefix+4*width_shift, encoded(data[width_shift]^(1<<16)),
               "prefix writer entry, capacity or loop rejected")
        counter = data.index(0xd1000508)
        refuse("prefix-increments-complemented-cursor", prefix+4*counter, encoded(data[counter]^(1<<30)),
               "prefix writer entry, capacity or loop rejected")
        minimum = data.index(0xfa482900)
        refuse("prefix-reserves-seven-fixed-bytes", prefix+4*minimum, encoded(data[minimum]^(15<<16)),
               "prefix writer entry, capacity or loop rejected")

        text_writer, data = entries["text::write"]
        stash = data.index(0xaa0103f4)  # X20 saves the prefix result, live across the copy.
        refuse("text-saves-the-wrong-prefix-result", text_writer+4*stash, encoded(data[stash]^(3<<16)),
               "text writer entry guard or returned cursor rejected")
        residual = data.index(0xfa492262)
        refuse("text-ignores-prefix-in-remaining-room", text_writer+4*residual, encoded(data[residual]^(3<<16)),
               "text writer entry guard or returned cursor rejected")

        validator, data = entries["simdutf8::valid_utf8"]
        second_end = 17  # The rejected-range arm must repeat CMP X2,X8.
        refuse("utf-cold-edge-rechecks-wrong-length", validator+4*second_end, encoded(data[second_end]^(1<<16)),
               "checked UTF entry control closure rejected")
        jump = 48  # The short scalar hardware tail cannot enter a diagnostic.
        require(data[jump]>>26 == 5, "changed UTF tail entry")
        refuse("utf-short-fast-tail-enters-fault", validator+4*jump, encoded((5<<26)|(271-jump)),
               "checked UTF entry control closure rejected")
        partial = 94  # Optional SIMD tail goes through the private stack copy, via memcpy.
        refuse("utf-tail-copy-transfers-to-wrong-stub", validator+4*partial, encoded(data[partial]+1),
               "checked UTF entry control closure rejected")

        parser, data = entries["literal::parse"]
        load = data.index(0xa9405009)
        refuse("literal-tests-wrong-tag-length", parser+4*load, encoded(data[load]^(1<<10)),
               "checked literal parser capacity or cursor rejected")
        inc = data.index(0xb100069f)
        refuse("literal-checks-wrong-saved-register", parser+4*inc, encoded(data[inc]^(1<<5)),
               "checked literal parser capacity or cursor rejected")

        header, data = entries["frame::write_header"]
        compare = data.index(0xeb0a013f)
        refuse("header-schema-checks-pointer-as-length", header+4*compare, encoded(data[compare]^(1<<5)),
               "header schema copy, metadata or padding guard rejected")
        decrement = data.index(0xd1000529)
        refuse("header-padding-increases-remaining-capacity", header+4*decrement, encoded(data[decrement]^(1<<30)),
               "header schema copy, metadata or padding guard rejected")
        word_call = data.index(0xaa0403e2)+1
        refuse("header-checks-a-different-word-writer", header+4*word_call, encoded(data[word_call]+1),
               "header schema copy, metadata or padding guard rejected")

        span_writer, data = entries["payload::put_span"]
        size = data.index(0xf9400473)
        refuse("span-writes-source-pointer-as-size", span_writer+4*size, encoded(data[size]^(1<<10)),
               "span writer prefix or copy route rejected")
        cursor = data.index(0xcb09026b)
        refuse("span-copy-tail-uses-wrong-count", span_writer+4*cursor, encoded(data[cursor]^(1<<16)),
               "span writer prefix or copy route rejected")
        restore = data.index(0xaa1503e1)
        refuse("span-forgets-post-copy-prefix-cursor", span_writer+4*restore, encoded(data[restore]^(1<<16)),
               "span writer prefix or copy route rejected")

        span, data = entries["payload::get_span"]
        load_size = data.index(0xf9400be9)
        refuse("span-checks-next-as-size", span+4*load_size, encoded(data[load_size]^(1<<10)),
               "span-reader cursor or capacity rejected")
        add = data.index(0xab090109)
        refuse("span-adds-end-instead-of-size", span+4*add, encoded(data[add]^(29<<16)),
               "span-reader cursor or capacity rejected")

        opening, data = entries["collections::open_map"]
        reload = data.index(0xf9400fe8)
        refuse("map-subtracts-decoded-length-as-cursor", opening+4*reload, encoded(data[reload]^(1<<10)),
               "openBody"+str(opening))
        opening, data = entries["collections::open_entries"]
        sub = data.index(0xeb0802aa)
        refuse("opening-subtracts-from-wrong-end", opening+4*sub, encoded(data[sub]^(1<<5)),
               "openBody"+str(opening))
        prefix, data = entries["payload::get_prefix"]
        refuse("prefix-stores-wrong-next-cursor",prefix+4*data.index(0xa900a909),
               encoded(0xa900a909^(1<<10)),"changed checked collection prefix reader")

        finish, data = entries["payload::finish_field"]
        sub = data.index(0xeb01004e)  # X14 := child end minus the entry cursor
        refuse("field-reserves-from-wrong-cursor", finish+4*sub, encoded(data[sub]^(1<<16)),
               "fieldBody"+str(finish))
        back = data.index(0x54ffff08)  # the reverse-copy backedge follows a non-flag-setting decrement
        refuse("field-reverse-loop-increments", finish+4*(back-1), encoded(data[back-1]^(1<<30)),
               "fieldBody"+str(finish))
        save = data.index(0xaa0803f5)  # X21 must preserve the child end over prefix calls
        refuse("field-saves-wrong-final-cursor", finish+4*save, encoded(data[save]^(9<<16)),
               "fieldBody"+str(finish))
        call = data.index(0xaa0303f9)+1  # first libc arm must resolve to memcpy
        refuse("field-copy-calls-wrong-stub", finish+4*call, encoded(data[call]+3),
               "fieldBody"+str(finish))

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
