"""Reconstruct compact account and query fixtures, marked hashes and Merkle trees."""
from hashlib import blake2b, sha256
from struct import pack

from .stream_blake2 import _array


def _field(value):
    """The fixture only uses single-byte compact lengths."""
    if len(value) >= 128:
        raise ValueError("Expected a short compact field")
    return bytes([len(value)]) + value


def _octets(data):
    return b"".join(_field(bytes([b])) for b in data)


def _account(key):
    """Single(PublicKey) with the Ed25519 algorithm byte and a fixed-width count."""
    if len(key) != 32:
        raise ValueError("Expected a 32-byte Ed25519 key")
    tagged = b"\0" + key
    return pack("<I", 0) + _field(pack("<Q", len(tagged)) + _octets(tagged))


def _account_cases():
    # The transaction authority is followed by a sentinel in the input buffer.
    key = bytes.fromhex("1f857fe980524a2ee4fe65e5d346f7aaadcb636a640f1d191d1c6e158607ba1e")
    record = _account(key)
    data = record + b"\xff"
    cases = set()
    for used in range(len(data) + 2):
        result = f"Some({_array(key)})" if used == len(record) else "None"
        cases.add(f"({_array(data)},{used}) => ({result})")
    for tag in (1, 1 << 24):
        other = pack("<I", tag) + data[4:]
        cases.add(f"({_array(other)},{len(record)}) => (None)")
    return cases


def _marked(data):
    digest = blake2b(data, digest_size=32).digest()
    return digest[:-1] + bytes([digest[-1] | 1])


def _merkle_root(digests):
    """Split at the largest complete left subtree, promoting lone right nodes."""
    if not digests:
        raise ValueError("An empty tree has no root")
    if len(digests) == 1:
        return _marked(b"iroha:merkle:leaf:v1\0" + digests[0])
    split = 1 << ((len(digests) - 1).bit_length() - 1)
    left = _merkle_root(digests[:split])
    right = _merkle_root(digests[split:])
    return _marked(b"iroha:merkle:internal:v1\0" + left + right)


def _merkle_cases():
    # Each append writes just the largest complete subtree ending at that leaf.
    # Rebuild it from the leaves, retaining stale bytes in lower storage slots.
    nodes = bytearray(64 * 32)
    before = f"(0,{_array(nodes)})"
    empty = {f"() => ({before})"}
    appends = {f"({before},{_array(bytes(32))}) => (false,{before})"}
    roots = {f"({before}) => (None)"}
    digests = []
    for count in range(1, 8):
        digest = bytes([2 * count - 1]) * 32
        digests.append(digest)
        width = count & -count
        offset = (width.bit_length() - 1) * 32
        nodes[offset:offset + 32] = _merkle_root(digests[-width:])
        after = f"({count},{_array(nodes)})"
        appends.add(f"({before},{_array(digest)}) => (true,{after})")
        roots.add(f"({after}) => (Some({_array(_merkle_root(digests))}))")
        before = after
    return {"iroha_merkle::empty": empty, "iroha_merkle::append": appends, "iroha_merkle::root": roots}


def equations() -> dict[str, set[str]]:
    # Singular(FindAssetDefinitionById { id }) in the signed query payload.
    asset = bytes.fromhex("e35d839efea4489da55fe37748a49e0e")
    network = bytes([5]) * 32
    key = bytes.fromhex("8a88e3dd7409f195fd52db2d3cba5d72ca6709bf1d94121bf3748801b40f6f5c")
    created, ttl = 0x123456789, 60000
    nonce = bytes([0x2f]) * 32
    find = pack("<I", 10) + _field(_field(_octets(asset)))
    query = pack("<I", 0) + _field(find)
    fields = (network, _account(key), pack("<Q", created), pack("<Q", ttl), nonce, query)
    payload = b"".join(map(_field, fields))
    parameters = f"{_array(network)},{_array(key)},{_array(query)},{created},{ttl},{_array(nonce)}"
    cases = {
        "account_id::ed25519_key": _account_cases(),
        "definition_query::request": {f"({_array(asset)}) => (Some({_array(query)}))"},
        "query_envelope::payload_bytes": {
            f"({parameters},{_array(bytes(208))}) => (Some({len(payload)}),{_array(payload)})"
        },
        "iroha_hash::hash_bytes": {
            f"({_array(data)}) => ({_array(_marked(data))})" for data in (b"", b"123", b"abc", payload)
        },
        "iroha_hash::hash_prefix": {f"({_array(b'abcXYZ')},3) => ({_array(_marked(b'abc'))})"},
    }
    source = b"p123s"
    ranges = set()
    for start, size in ((1, 3), (2, 4)):
        end = start + size
        result = f"Some({_array(_marked(source[start:end]))})" if end <= len(source) else "None"
        ranges.add(f"({_array(source)},{start},{size}) => ({result})")
    cases["iroha_hash::hash_range"] = ranges

    names = (
        b"iroha.torii.v1.ledger.resource-names.response",
        b"iroha_data_model::transaction::signed::model::TransactionPayload",
        b"iroha_data_model::block::model::SignedBlock",
        b"iroha_data_model::block::stream::model::BlockMessage",
    )
    domain = b"norito:v1:type-name\0"
    cases["sha256::schema_hash"] = {
        f"({_array(name)}) => ({_array(sha256(domain + name).digest()[:16])})" for name in names
    }
    cases["sha2::digest"] = {f"({_array(bytes(64))}) => ({_array(sha256(bytes(64)).digest())})"}
    return cases | _merkle_cases()
