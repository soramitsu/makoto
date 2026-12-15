"""Read-only counterexamples. Modified bytes are interpreted, never launched."""
import json
import struct

import reads
from linked import StoreImage, require
from machine import Machine


def mutations(path, image, traces, core, generated_c, series):
    checked = []

    def reject(label, data):
        try:
            traces(data, core, generated_c)
        except ValueError:
            checked.append(label)
            return
        raise ValueError(f"accepted {label}")

    def edited(runs):
        return json.dumps(dict(core=core, generated_c=generated_c, runs=runs)).encode()

    reject("other Core", edited(series).replace(core.encode(), b"other"))
    reject("other generated C", edited(series).replace(generated_c.encode(), b"other"))
    reject("duplicate key", b'{"runs":[],' + edited(series)[1:])
    reject("missing final failure", edited(series[:-1]))
    reject("reordered runs", edited(series[::-1]))
    reject("wrong first failure index", edited([series[0], dict(series[1], fail_at=True), *series[2:]]))
    for name, value in (("allocations", 22), ("status", 0), ("stdout", []), ("stderr", [1])):
        reject("changed " + name, edited([*series[:21], dict(series[21], **{name: value}), *series[22:]]))

    def changed(label, data, failure, count, output, status):
        path.write_bytes(data)
        machine = Machine(StoreImage(path), failure)
        run = machine.run()
        require(run != series[failure or 0] and
                (run["allocations"], bytes(run["stdout"]), run["status"]) == (count, output, status),
                f"missing expected counterexample for {label}")
        try:
            reads.check(machine, series[failure or 0])
        except ValueError:
            pass
        else:
            raise ValueError(f"read check missed {label}")
        checked.append(label)

    def word(symbol, delta, before, after):
        # This qualification is specific to the observed lowering. Refuse
        # another layout instead of applying edits to unrelated instructions.
        data = bytearray(image.data)
        offset = image.text.offset + image.symbols[symbol] - image.text.addr + delta
        require(struct.unpack_from("<I", data, offset)[0] == before, "review changed ARM64 control site")
        struct.pack_into("<I", data, offset, after)
        return data

    # Toggle tbz to tbnz on the read after delete. Execution wrongly continues to undo.
    changed("ignored read error", word("_main", 0x2ac, 0x360010a0, 0x370010a0),
            21, 28, b"green\nout of memory\ngreen\n", 0)
    # Redirect the failed key branch to the normal missing-key path.
    changed("key error as miss", word("_mk_fn6", 0x9c, 0x1400000b, 0x14000052),
            21, 28, b"green\n-\ngreen\n", 0)
    # Change the unrolled first-byte comparison from 0x67 to 0x66.
    changed("wrong byte comparison", word("_mk_fn6", 0x1a8, 0x71019d3f, 0x7101993f),
            None, 17, b"green\n", 1)
    # The lookup writes this little-endian Err tag into its result buffer.
    tag = next(address for address, raw in image.constants.items() if raw.startswith(b"\1" + b"\0" * 7))
    data = bytearray(image.data)
    data[image.text.offset + tag - image.text.addr] = 0
    changed("value error as miss", data, 17, 17, b"-\n", 1)
    return checked
