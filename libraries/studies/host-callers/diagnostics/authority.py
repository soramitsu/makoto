"""Compare both ordered peer authority frames with independent Norito encodings."""
import argparse
from pathlib import Path
import struct

if __package__:
    from .check import run_comparisons
else:
    from check import run_comparisons
from libraries.studies.qualification import require
from report import inventory
from writers.compare import crc64


def field(data):
    require(len(data) < 128, "Expected a single compact length byte")
    return bytes([len(data)]) + data


def array(data):
    return field(b"".join(field(bytes([v])) for v in data))


def peer(key):
    return field(field(struct.pack("<Q", len(key) + 1) + b"\x01\x02" + array(key)[1:]))


def frame(network, sender, receiver, session, transport, geometry, bind):
    schema = bytes.fromhex("28fc2f45c0fc16e3ee4a7979edfa50c3" if bind else "dfe791f784383d80f841561d62d6a0dc")
    domain = b"iroha:p2p:receive-credit-" + (b"binding" if bind else b"geometry") + b":v1|"
    body = field(struct.pack("<Q", len(domain)) + domain) + field(network)
    body += peer(sender) + peer(receiver) + array(session) + array(transport)
    if bind:
        body += array(geometry) + field(b"\x01")
    return b"NRT0\0\0" + schema + struct.pack("<BQQB", 0, len(body), crc64(body), 2) + body


def cases():
    network, session, transport, geometry = [bytes(range(i, i + 32)) for i in (0, 32, 64, 96)]
    sender = bytes(range(128, 176))
    for bind in (False, True):
        size = 531 if bind else 465

        def line(a, b, capacity):
            out = bytes((i * 73 + 13) % 256 for i in range(capacity))
            inputs = (out, network, a, b, session, transport, geometry)
            wire = frame(*inputs[1:], bind)
            require(len(wire) == size, "Wrong reference frame size")
            ok = a != b and capacity >= size
            final = wire + out[size:] if ok else out
            raw = " ".join(data.hex() or "-" for data in inputs)
            return f"{raw} {int(bind)} {size if ok else '-'} {final.hex() or '-'}"

        for index in range(48):
            receiver = bytearray(sender)
            receiver[index] ^= 0x80
            yield line(sender, bytes(receiver), size + index % 3)
        receiver = sender[::-1]
        yield line(sender, receiver, size)
        yield line(receiver, sender, size)
        for capacity in (0, size - 1, size, size + 1):
            yield line(sender, sender, capacity)
        for capacity in (0, size - 1):
            yield line(sender, receiver, capacity)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with authority.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name == "iroha_p2p", "Expected a linked peer trial")
    print(f"Source tree {tree}", flush=True)
    data = ("\n".join(cases()) + "\n").encode()
    require(data.count(b"\n") == 112, "Review the peer authority comparison inventory")
    run_comparisons("authority", args.driver, source / name, tree, data, {"credit_record::authority": 112})


if __name__ == "__main__":
    main()
