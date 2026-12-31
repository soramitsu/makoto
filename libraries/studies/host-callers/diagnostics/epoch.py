"""Compare the linked epoch readers with Rust activation, cancellation and retention fixtures."""
import argparse
from hashlib import blake2b, sha256
from pathlib import Path
import struct
import tempfile

from check import compile_driver, run_driver
from libraries.studies.qualification import require
from report import inventory
from writers.compare import crc64


# Concatenation of the nine upstream files in the exact order below.
FIXTURES = "296abd6f8603289616d6dd3ecfb425b30adb4dccb8f76b0c7fda545637fa2ed9"
TRANSCRIPT = [
    "0 tests, 4 examples", "Matched activate", "Matched cancel", "Matched retain", "Matched changed-possession",
    "Matched 3 epoch transitions, 23 malformed or unrelated inputs, one oversized span and one altered proof payload",
    "Checked 62 linked calls",
]


def fields(data, start, end, count):
    """Locate compact fields without invoking any fixture code."""
    spans = []
    while start < end:
        size = 0
        shift = 0
        while True:
            require(start < end and shift <= 63, "Truncated compact field length")
            byte = data[start]
            start += 1
            size |= (byte & 127) << shift
            if byte < 128:
                require(not shift or byte, "Noncanonical compact length")
                break
            shift += 7
        require(size <= end - start, "Truncated compact field")
        spans.append((start, start + size))
        start += size
    require(start == end and len(spans) == count, "Unexpected compact field inventory")
    return spans


def context_hash(context):
    name = b"iroha_data_model::sumeragi::epoch::ValidatorEpochContextV1"
    schema = sha256(b"norito:v1:type-name\0" + name).digest()[:16]
    header = b"NRT0\0\0" + schema + struct.pack("<BQQB", 0, len(context), crc64(context), 2)
    digest = bytearray(blake2b(b"iroha:native-validator-epoch:v1\0" + header + context, digest_size=32).digest())
    digest[-1] |= 1
    return bytes(digest)


def descriptor(data, extent, decision, expected, root):
    """All epoch fields, the generation digest and every ordered key and proof byte."""
    layout, version, network, mode, auth, roster, seed = fields(data, *extent, 7)
    parts = fields(data, *auth, 11)

    def raw(span):
        return data[slice(*span)]

    a = [raw(s) for s in parts]
    require(raw(version) == a[0] == b"\1\0" and raw(mode) == (1).to_bytes(4, "little"),
            "Unexpected epoch mode or version")
    require(raw(network) == a[1] == data[16:48] and any(raw(seed)), "Network or seed mismatch")
    numbers = b"".join(a[2:6])
    coordinates = (1, 4, 13, int(decision == 1)) if decision else (0, 1, 3, 0)
    require(numbers == struct.pack("<QQQQ", *coordinates),
            "Unexpected epoch, heights or generation")
    require(a[10] == decision.to_bytes(4, "little"), "Unexpected validator decision")
    installed = int(decision != 0)
    require(a[7][:4] == installed.to_bytes(4, "little"), "Unexpected binding")
    binding = bytes(64)
    if installed:
        body, = fields(data, parts[7][0] + 4, parts[7][1], 1)
        binding = b"".join(raw(s) for s in fields(data, *body, 2))
    authorization = numbers + a[1] + a[6] + a[8] + a[9] + bytes([decision, installed]) + binding
    require(len(authorization) == 226, "Unexpected authorization length")
    require(raw(roster)[:8] == (4).to_bytes(8, "little"), "Unexpected seat count")
    members = fields(data, roster[0] + 8, roster[1], 4)
    keys = bytearray(struct.pack(">I", 4))
    proofs = bytearray()
    generation = sha256(b"iroha:validator-generation:v1\0\1\0" + a[1] + a[5] + struct.pack("<I", 4))
    for member in members:
        peer, possession = fields(data, *member, 2)
        key, = fields(data, *peer, 1)
        encoded = raw(key)
        require(encoded[:10] == struct.pack("<QBB", 49, 1, 2) and encoded[10::2] == bytes([1]) * 48,
                "Unexpected key encoding")
        public = encoded[11::2]
        generation.update(public)
        keys.extend(b"\0\x30" + public)
        proof = raw(possession)
        require(proof[:8] == struct.pack("<Q", 96) and len(proof) == 104, "Unexpected proof width")
        proofs.extend(proof[8:])
    require(generation.digest() == a[6], "Wrong generation digest")
    require(len(keys) == 204 and len(root) == 32, "Unexpected roster or root length")
    require(context_hash(raw(extent)) + keys == expected, "Wrong context hash or roster")
    offsets = struct.pack("<6I", *extent, *layout, *roster)
    return offsets + authorization + expected + proofs + root


def fixture_rows(source):
    directory = source / "iroha_data_model/conformance/epoch/fixtures"
    files = {name: [(directory / name / f"{item}.bin").read_bytes()
                    for item in ("preimage", "trusted", "expected")]
             for name in ("activate", "cancel", "retain")}
    require(sha256(b"".join(x for row in files.values() for x in row)).hexdigest() == FIXTURES,
            "Review Rust epoch fixtures")
    active, _, _ = files["activate"]
    _, _, retained = files["retain"]
    old_root, new_root = active[149:181], active[189:221]
    require(active[64] == 3 and old_root != new_root, "Missing activation roots")
    for name, decision in (("activate", 1), ("cancel", 3), ("retain", 2)):
        data, trusted, expected = files[name]
        body = bytearray(blake2b(b"iroha/sumeragi/result-body/v1" + data[221:], digest_size=32).digest())
        body[-1] |= 1
        require(sha256(b"iroha/sumeragi/result/v1" + data[:221] + body).digest() == trusted[32:],
                "Wrong outer result commitment")
        result = fields(data, 261, len(data), 5)
        schedule = fields(data, *result[2], 5)
        boundary, = fields(data, schedule[2][0] + 1, schedule[2][1], 1)
        candidate = fields(data, *boundary, 6)[4]
        current = descriptor(data, schedule[1], 0, trusted[:32] + retained[32:], old_root)
        upcoming = descriptor(data, candidate, decision, expected, new_root if decision == 1 else old_root)
        # Bind the successor to its incumbent independently of the linked auth_id.
        a = current[24:250]
        previous = sha256(b"iroha:validator-epoch-authorization:v1\0\1\0" + a[32:64] + a[:32]
                          + a[64:96] + a[161:] + a[96:161]).digest()
        require(previous == upcoming[120:152], "Wrong preceding authorization")
        yield name, data, current, upcoming


def cases(source):
    """Mutate the inner payloads only. The outer result is not the subject of these calls."""
    original = list(fixture_rows(source))
    for row in original:
        yield "valid", *row
    _, data, current, upcoming = original[0]
    extent = struct.unpack_from("<2I", upcoming)
    layout, version, net, mode, auth, roster, seed = fields(data, *extent, 7)
    parts = fields(data, *auth, 11)
    members = fields(data, roster[0] + 8, roster[1], 4)
    peer, possession = fields(data, *members[0], 2)
    key, = fields(data, *peer, 1)
    octets = fields(data, key[0] + 8, key[1], 49)

    def changed(at, replacement):
        result = data[:at] + replacement + data[at + len(replacement):]
        require(result != data and len(result) == len(data), "Empty or oversized edit")
        return result

    for label, at, replacement in (
        ("version", version[0], b"\2"),
        ("network", net[0], bytes(32)),
        ("mode", mode[0], b"\0"),
        ("auth-version", parts[0][0], b"\0"),
        ("short-range", parts[4][0], b"\5"),
        ("binding", parts[7][0], b"\2"),
        ("no-previous", parts[8][0], bytes(32)),
        ("no-transition", parts[9][0], bytes(32)),
        ("decision", parts[10][0], b"\4"),
        ("seed", seed[0], bytes(32)),
        ("seed-width", seed[0] - 1, b"\x1f"),
    ):
        yield "epoch", label, changed(at, replacement), current, upcoming
    for label, at, replacement in (
        ("too-few", roster[0], b"\3"),
        ("too-many", roster[0], b"\x20"),
        ("key-length", key[0], b"\x30"),
        ("algorithm", octets[0][0], b"\3"),
        ("wide-final-octet", octets[-1][0] - 1, b"\2"),
        ("changed-key", octets[1][0], bytes([data[octets[1][0]] ^ 1])),
        ("proof-length", possession[0], b"\x5f"),
    ):
        yield "roster", label, changed(at, replacement), current, upcoming

    # Resize a real zero octet and all enclosing fields. A permissive reader
    # that turns an empty or wide field into zero would still see the same
    # public key and generation digest. Keep all other bytes of the context.
    target = members[1]
    peer, _ = fields(data, *target, 2)
    public, = fields(data, *peer, 1)
    at, = [start for start, _ in fields(data, public[0] + 8, public[1], 49) if not data[start]]
    for label, replacement in (
        ("empty-octet", b"\0"),
        ("wide-octet", b"\2\0\0"),
        ("overlong-octet-length", b"\x81\0\0"),
    ):
        delta = len(replacement) - 2
        broken = bytearray(data)
        broken[at - 1:at + 1] = replacement
        for span, width in ((roster, 2), (target, 2), (peer, 1), (public, 1)):
            index = span[0] - width
            require(1 <= (broken[index] & 127) <= 126, "Compact field width would change")
            broken[index] += delta
        spans = struct.pack("<6I", extent[0], extent[1] + delta, *layout, roster[0], roster[1] + delta)
        yield "roster", label, broken, current, spans + upcoming[24:]
    yield "related", "different-layout", changed(layout[0], b"\5"), current, upcoming

    # Proof bytes are opaque to the structural reader. Changing one must affect
    # the context digest and the returned proof only, not the ordered keys or root.
    at = possession[0] + 8
    edited = changed(at, bytes([data[at] ^ 1]))
    digest = context_hash(edited[slice(*extent)])
    require(digest != upcoming[250:282], "Proof edit did not change the digest")
    expected = digest + upcoming[282:486]
    altered = descriptor(edited, extent, 1, expected, upcoming[-32:])
    yield "proof", "changed-possession", edited, current, altered

    # Retention demands byte-identical incumbent and successor rosters.
    _, data, current, upcoming = original[2]
    start, end = struct.unpack_from("<2I", upcoming, 16)
    last = fields(data, start + 8, end, 4)[-1]
    at = fields(data, *last, 2)[1][1] - 1
    yield "related", "different-retained-proof", changed(at, bytes([data[at] ^ 1])), current, upcoming


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with epoch.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name in ("iroha", "iroha_p2p"), "Expected a client or peer trial")
    print(f"Source tree {tree}", flush=True)
    rows = "".join(f"{mode} {label} {data.hex()} {current.hex()} {upcoming.hex()}\n"
                   for mode, label, data, current, upcoming in cases(source))
    with tempfile.TemporaryDirectory(prefix="epoch-") as tmp:
        work = Path(tmp).resolve()
        driver = args.driver.resolve() if args.driver else compile_driver(work, "epoch", source / name, tree)
        output = run_driver(driver, "epoch", tree, rows.encode(), work)
        # The labels name every case that reached both rosters.
        require(output.splitlines() == TRANSCRIPT, f"Unexpected epoch comparison results\n{output}")
        print(output, end="")


if __name__ == "__main__":
    main()
