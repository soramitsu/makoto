"""Conformance of the Makoto webauthn package against reference.py.

Known answers: every vector of the eight unit tests in
niue-core/operator-gateway/src/webauthn.rs (the CBOR test runs in the ciborium
harness) and the FI backend's WebAuthn vectors from niue-fi-core/backend/src/main_tests.rs,
with the expected outcomes written down here from the Rust assertions. Corpus: seeded
registrations and assertions for both algorithms with varied credential ids, flags,
counters, COSE maps (member order, extra, missing and mistyped members, coordinate
lengths, non-canonical labels, duplicates), extensions, trailing bytes, attestation
object shapes and byte mutations, each under the gateway policy and four backend
policies; every flags byte; counter edges; stored key shapes; transports;
attachments; clientDataJSON members; base64url forms and signed messages.

A record fails when the accept/reject decision or any accepted output (algorithm,
public key, flags, counter, positions, bytes) differs from the reference. Refusal
reasons are compared too and reported separately (with `Policy.flags_first` the library
checks in each verifier's order, so the expected count is zero).

Run from anywhere (standard library only):
    python3.12 libraries/webauthn/conformance/compare.py --kamotsu <path to kamotsu>
"""
import argparse
import base64
import hashlib
import random
import struct
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import reference as ref  # noqa: E402

cbor = ref.cbor
BINARY = HERE / "target/debug/webauthn_conformance"
RP_ID = b"niue-gateway.soramitsu.io"
ORIGIN = b"https://niue-gateway.soramitsu.io"
RP_HASH = hashlib.sha256(RP_ID).digest()
OTHER_HASH = hashlib.sha256(b"niue-ndb.soramitsu.io").digest()
GATEWAY = ("gateway",)
BACKENDS = [("backend", True, True, True), ("backend", False, True, True),
            ("backend", True, True, False), ("backend", True, False, True)]
POLICIES = [GATEWAY] + BACKENDS


def policy_byte(policy):
    if policy[0] == "gateway":
        return 0
    return 1 | (2 if policy[1] else 0) | (4 if policy[2] else 0) | (8 if policy[3] else 0)


def field(b):
    return struct.pack(">H", len(b)) + b


def b64(raw):
    return base64.urlsafe_b64encode(raw).rstrip(b"=")


# ---------------------------------------------------------------- builders

def enc(value):
    return cbor.encode(value)


def I(v):
    return ref.integer(v)


def B(b):
    return ("b", b)


def T(s):
    return ("t", s.encode() if isinstance(s, str) else s)


def M(*entries):
    return ("m", tuple(entries))


def cose_es256(x, y):
    # {1: 2, 3: -7, -1: 1, -2: x, -3: y}, the authenticator's byte layout in the Rust test.
    return bytes([0xA5, 0x01, 0x02, 0x03, 0x26, 0x20, 0x01, 0x21, 0x58, 0x20]) + x + bytes([0x22, 0x58, 0x20]) + y


def cose_ed25519(x):
    # {1: 1, 3: -8, -1: 6, -2: x}
    return bytes([0xA4, 0x01, 0x01, 0x03, 0x27, 0x20, 0x06, 0x21, 0x58, 0x20]) + x


def auth_data(rp_hash, flags, count, credential=b"", key=b"", tail=b"", aaguid=bytes(16)):
    out = rp_hash + bytes([flags]) + count.to_bytes(4, "big")
    if credential is not None:
        out += aaguid + len(credential).to_bytes(2, "big") + credential + key
    return out + tail


def attestation_none(auth):
    # {"fmt": "none", "attStmt": {}, "authData": bytes} exactly as the Rust test writes it.
    out = bytes([0xA3, 0x63]) + b"fmt" + bytes([0x64]) + b"none"
    out += bytes([0x67]) + b"attStmt" + bytes([0xA0])
    out += bytes([0x68]) + b"authData" + bytes([0x59]) + len(auth).to_bytes(2, "big") + auth
    return out


# ---------------------------------------------------------------- records and expectations

class Cases:
    def __init__(self):
        self.records, self.wants, self.names = [], [], []

    def add(self, name, record, want, fixed=None):
        """`want` is the reference's line; `fixed` an expectation from a Rust test."""
        self.names.append(name)
        self.records.append(record)
        self.wants.append((want, fixed))


def line_registration(result):
    if result[0] == "err":
        return "err " + result[1]
    return "ok %d %d %d %s" % (result[1], result[2], result[3], result[4].hex())


def add_registration(cases, name, policy, attestation, rp_hash, credential_id, fixed=None):
    record = bytes([1, policy_byte(policy)]) + rp_hash + field(credential_id) + field(attestation)
    cases.add(name, record, line_registration(ref.registration(policy, attestation, rp_hash, credential_id)), fixed)


def add_assertion(cases, name, policy, data, rp_hash, valid, stored, fixed=None):
    record = bytes([2, policy_byte(policy)]) + rp_hash + bytes([1 if valid else 0]) + struct.pack(">Q", stored) + field(data)
    result = ref.assertion(policy, data, rp_hash, valid, stored)
    want = "ok %d" % result[1] if result[0] == "ok" else "err " + result[1]
    cases.add(name, record, want, fixed)


def flags_reason(flags, policy):
    if not flags & 1:
        return "err user-presence"
    if (policy[0] == "gateway" or policy[1]) and not flags & 4:
        return "err user-verification"
    if policy[0] == "gateway" and flags & 0x18:
        return "err backup"
    return "ok"


def add_flags(cases, policy, flags):
    want = ("1 " if ref.flags_ok(flags, policy) else "0 ") + flags_reason(flags, policy)
    cases.add("flags", bytes([3, policy_byte(policy), flags]), want)


def add_counter(cases, name, exempt, stored, count, fixed=None):
    record = bytes([4, 1 if exempt else 0]) + struct.pack(">QQ", stored, count)
    cases.add(name, record, "1" if ref.counter_ok(stored, count, exempt) else "0", fixed)


def add_stored(cases, name, alg, key, fixed=None):
    record = bytes([5]) + struct.pack(">q", alg) + field(key)
    cases.add(name, record, "1" if ref.gateway_stored(alg, key) else "0", fixed)


CROSS = {"absent": 0, False: 1, True: 2, "other": 3}


def add_client(cases, name, backend, registration, kind, challenge, origin, cross, top,
               expected_challenge, expected_origin, fixed=None):
    mask = (1 if kind is not None else 0) | (2 if challenge is not None else 0) | (4 if origin is not None else 0)
    record = bytes([6, 1 if backend else 0, 1 if registration else 0, CROSS[cross], 1 if top else 0, mask])
    for part in (kind, challenge, origin, expected_challenge, expected_origin):
        record += field(part or b"")
    result = ref.client(backend, kind, challenge, origin, cross, top, registration, expected_challenge, expected_origin)
    cases.add(name, record, "ok" if result[0] == "ok" else "err " + result[1], fixed)


def add_transport(cases, name, t, fixed=None):
    cases.add(name, bytes([7]) + field(t), "1" if t in ref.TRANSPORTS else "0", fixed)


def add_attachment(cases, name, value, fixed=None):
    record = bytes([8, 0 if value is None else 1]) + field(value or b"")
    cases.add(name, record, "1" if ref.gateway_attachment(value) else "0", fixed)


def add_signed(cases, data, client_hash):
    cases.add("signed-message", bytes([9]) + field(data) + client_hash, (data + client_hash).hex())


def auth_positions(data, registration, policy):
    """The library's `auth_data`: the gateway's parse_authenticator_data, or the backend's
    registration and assertion parses without the rpIdHash and flag checks; positions of
    the parts."""
    gateway = policy[0] == "gateway"
    limits = ref.GATEWAY_LIMITS if gateway else ref.BACKEND_LIMITS
    try:
        ref.ensure(len(data) >= 37, "too-short")
        flags = data[32]
        count = int.from_bytes(data[33:37], "big")
        if registration:
            ref.ensure(flags & 0x40, "attested-flag")
        elif gateway:
            ref.ensure(not flags & 0x40, "attested-flag")
        pos = 37
        ids = keys = (37, 37)
        if registration:
            ref.ensure(len(data) >= 55, "too-short")
            length = int.from_bytes(data[53:55], "big")
            low, high = (1, 1023) if gateway else (0, 65535)
            ref.ensure(low <= length <= high and len(data) >= 55 + length, "credential-id")
            key, used = ref.prefix(data[55 + length:], limits)
            # The COSE key is decoded inside the parse, before the extensions and the end.
            if gateway:
                ref.gateway_cose(key)
            else:
                ref.backend_cose(key, policy[2], policy[3])
            ids = (55, 55 + length)
            keys = (55 + length, 55 + length + used)
            pos = keys[1]
        ext = (pos, pos)
        end = pos
        if gateway:
            if flags & 0x80:
                value, used = ref.prefix(data[pos:], limits)
                ref.ensure(value[0] == "m", "extensions")
                ext = (pos, pos + used)
                end = pos + used
            ref.ensure(end == len(data), "trailing")
        return "ok %d %d %d %d %d %d %d %d %d %d" % (flags, count, 1 if registration else 0, ids[0], ids[1],
                                                     keys[0], keys[1], ext[0], ext[1], end)
    except ref.Refused as refusal:
        return "err " + str(refusal)


def add_auth(cases, policy, registration, data):
    record = bytes([10, policy_byte(policy), 1 if registration else 0]) + field(data)
    cases.add("auth-data", record, auth_positions(data, registration, policy))


def add_b64(cases, textual, raw):
    want = "1" if ref.b64url_decode_canonical(textual) == raw else "0"
    cases.add("b64url", bytes([11]) + field(textual) + field(raw), want)


# ---------------------------------------------------------------- known answers

def gateway_known_answers(cases, rng):
    ok_reg = lambda alg: lambda line: line.startswith("ok %d " % alg)  # noqa: E731
    err = lambda line: line.startswith("err")  # noqa: E731
    ok = lambda line: line.startswith("ok")  # noqa: E731
    good = 0x05
    # registration_then_assertion_round_trip_for_both_algorithms
    for alg, credential in ((-7, b"es256-credential"), (-8, b"eddsa-credential")):
        x, y = rng.randbytes(32), rng.randbytes(32)
        key = cose_es256(x, y) if alg == -7 else cose_ed25519(x)
        public = b"\x04" + x + y if alg == -7 else x
        att = attestation_none(auth_data(RP_HASH, good | 0x40, 0, credential, key))
        add_registration(cases, "gw-round-trip-register", GATEWAY, att, RP_HASH, credential,
                         lambda line, alg=alg, public=public: line == "ok %d %d 0 %s" % (alg, 0x45, public.hex()))
        add_stored(cases, "gw-round-trip-stored", alg, public, lambda line: line == "1")
        assertion = auth_data(RP_HASH, good, 1, None)
        add_assertion(cases, "gw-round-trip-assert", GATEWAY, assertion, RP_HASH, True, 0, lambda line: line == "ok 1")
        add_assertion(cases, "gw-round-trip-replay", GATEWAY, assertion, RP_HASH, True, 1, err)
    # assertion_is_bound_to_challenge_origin_rp_and_key
    assertion = auth_data(RP_HASH, good, 1, None)
    add_client(cases, "gw-bound-challenge", False, False, b"webauthn.get", b64(b"challenge-a"), ORIGIN, False, False,
               b"challenge-b", ORIGIN, err)
    add_client(cases, "gw-bound-origin", False, False, b"webauthn.get", b64(b"challenge-a"), ORIGIN, False, False,
               b"challenge-a", b"https://evil.example", err)
    add_assertion(cases, "gw-bound-rp", GATEWAY, assertion, OTHER_HASH, True, 0, err)
    add_assertion(cases, "gw-bound-key", GATEWAY, assertion, RP_HASH, False, 0, err)
    add_assertion(cases, "gw-bound-tampered", GATEWAY, assertion, RP_HASH, False, 0, err)
    add_client(cases, "gw-bound-good-client", False, False, b"webauthn.get", b64(b"challenge-a"), ORIGIN, False, False,
               b"challenge-a", ORIGIN, ok)
    add_assertion(cases, "gw-bound-good", GATEWAY, assertion, RP_HASH, True, 0, ok)
    # ceremonies_require_pin_touch_and_a_device_bound_credential
    for flags in (0x01, 0x04, good | 0x08, good | 0x18):
        key = cose_ed25519(rng.randbytes(32))
        att = attestation_none(auth_data(RP_HASH, flags | 0x40, 0, b"credential", key))
        add_registration(cases, "gw-flags-register-%#x" % flags, GATEWAY, att, RP_HASH, b"credential", err)
        add_assertion(cases, "gw-flags-assert-%#x" % flags, GATEWAY, auth_data(RP_HASH, flags, 1, None), RP_HASH, True, 0, err)
    # registration_refuses_platform_authenticators_and_unknown_transports
    att = attestation_none(auth_data(RP_HASH, good | 0x40, 0, b"credential", cose_es256(rng.randbytes(32), rng.randbytes(32))))
    add_attachment(cases, "gw-platform", b"platform", lambda line: line == "0")
    add_transport(cases, "gw-internal", b"internal", lambda line: line == "0")
    add_registration(cases, "gw-wrong-id", GATEWAY, att, RP_HASH, b"another-credential", err)
    add_attachment(cases, "gw-no-attachment", None, lambda line: line == "1")
    add_attachment(cases, "gw-cross-platform", b"cross-platform", lambda line: line == "1")
    for t in (b"usb", b"nfc"):
        add_transport(cases, "gw-transport", t, lambda line: line == "1")
    add_registration(cases, "gw-no-attachment-register", GATEWAY, att, RP_HASH, b"credential", ok_reg(-7))
    # counters_must_advance_unless_the_authenticator_never_counts
    add_assertion(cases, "gw-counter-advance", GATEWAY, auth_data(RP_HASH, good, 10, None), RP_HASH, True, 9, lambda line: line == "ok 10")
    add_assertion(cases, "gw-counter-equal", GATEWAY, auth_data(RP_HASH, good, 10, None), RP_HASH, True, 10, err)
    add_assertion(cases, "gw-counter-behind", GATEWAY, auth_data(RP_HASH, good, 10, None), RP_HASH, True, 11, err)
    add_assertion(cases, "gw-counterless", GATEWAY, auth_data(RP_HASH, good, 0, None), RP_HASH, True, 0, lambda line: line == "ok 0")
    add_assertion(cases, "gw-counterless-regress", GATEWAY, auth_data(RP_HASH, good, 0, None), RP_HASH, True, 5, err)
    # client_data_reads_named_members_and_refuses_embedding
    c = b"challenge"
    add_client(cases, "gw-client-good", False, False, b"webauthn.get", b64(c), ORIGIN, "absent", False, c, ORIGIN, ok)
    add_client(cases, "gw-client-kind", False, True, b"webauthn.get", b64(c), ORIGIN, "absent", False, c, ORIGIN, err)
    add_client(cases, "gw-client-cross", False, False, b"webauthn.get", b64(c), ORIGIN, True, False, c, ORIGIN, err)
    add_client(cases, "gw-client-top", False, False, b"webauthn.get", b64(c), ORIGIN, "absent", True, c, ORIGIN, err)
    add_client(cases, "gw-client-padded", False, False, b"webauthn.get", b64(c) + b"=", ORIGIN, "absent", False, c, ORIGIN, err)
    # stored_keys_require_exact_shapes
    add_stored(cases, "gw-stored-ed", -8, bytes(32), lambda line: line == "1")
    add_stored(cases, "gw-stored-ed-33", -8, bytes(33), err_flag)
    add_stored(cases, "gw-stored-es", -7, b"\x04" * 65, lambda line: line == "1")
    add_stored(cases, "gw-stored-es-02", -7, b"\x02" * 65, err_flag)
    add_stored(cases, "gw-stored-rsa", -257, bytes(256), err_flag)


def err_flag(line):
    return line == "0"


def backend_known_answers(cases):
    err = lambda line: line.startswith("err")  # noqa: E731
    credential = b"test-passkey-credential"
    x = b"\x07" * 32
    cose = enc(M((I(1), I(1)), (I(3), I(-8)), (I(-1), I(6)), (I(-2), B(x))))
    for flags in (0x45, 0x41):
        att = enc(M((T("authData"), B(auth_data(RP_HASH, flags, 7, credential, cose)))))
        for policy in BACKENDS:
            accepted = policy[3] and (flags & 4 or not policy[1])
            want = "ok -8 %d 7 %s" % (flags, x.hex())
            add_registration(cases, "be-register-%#x" % flags, policy, att, RP_HASH, credential,
                             (lambda line, want=want: line == want) if accepted else err)
    for policy in BACKENDS:
        add_assertion(cases, "be-assert", policy, auth_data(RP_HASH, 0x05, 9, None), RP_HASH, True, 0,
                      lambda line: line == "ok 9")
    bad_keys = {
        "be-cose-kty-text": M((I(1), T("OKP")), (I(3), I(-8)), (I(-1), I(6)), (I(-2), B(x))),
        "be-cose-x-text": M((I(1), I(1)), (I(3), I(-8)), (I(-1), I(6)), (I(-2), T("x"))),
        "be-cose-unsupported": M((I(1), I(9)), (I(3), I(9)), (I(-1), I(9)), (I(-2), B(x))),
    }
    for name, key in bad_keys.items():
        att = enc(M((T("authData"), B(auth_data(RP_HASH, 0x45, 7, credential, enc(key))))))
        add_registration(cases, name, BACKENDS[0], att, RP_HASH, credential, err)
    att = enc(M((T("authData"), B(auth_data(RP_HASH, 0x45, 7, credential, cose)))))
    add_registration(cases, "be-cose-disallowed", ("backend", True, True, False), att, RP_HASH, credential, err)
    es = enc(M((I(1), I(2)), (I(3), I(-7)), (I(-1), I(1)), (I(-2), B(x)), (I(-3), B(x))))
    att = enc(M((T("authData"), B(auth_data(RP_HASH, 0x45, 7, credential, es)))))
    add_registration(cases, "be-cose-es256-disallowed", ("backend", True, False, True), att, RP_HASH, credential, err)


# ---------------------------------------------------------------- corpus

def random_cose(rng):
    """A COSE key map, usually valid, as bytes."""
    alg = rng.choice((-7, -8))
    lengths = [32] * 8 + [0, 31, 33, 64]
    x = rng.randbytes(rng.choice(lengths))
    y = rng.randbytes(rng.choice(lengths))
    if alg == -7:
        entries = [(I(1), I(2)), (I(3), I(-7)), (I(-1), I(1)), (I(-2), B(x)), (I(-3), B(y))]
    else:
        entries = [(I(1), I(1)), (I(3), I(-8)), (I(-1), I(6)), (I(-2), B(x))]
    roll = rng.random()
    if roll < 0.15:
        rng.shuffle(entries)
    elif roll < 0.25:
        entries.append((I(rng.choice((4, -4, 5, 2, -5))), rng.choice((I(1), B(b"k"), T("t")))))
    elif roll < 0.35:
        del entries[rng.randrange(len(entries))]
    elif roll < 0.45:
        i = rng.randrange(len(entries))
        entries[i] = (entries[i][0], rng.choice((T("2"), B(b"\x02"), I(rng.randrange(-10, 10)), ("s", 21))))
    elif roll < 0.5:
        entries.append(entries[rng.randrange(len(entries))])
    elif roll < 0.55:
        entries = [(I(1), I(3)), (I(3), I(-257)), (I(-1), B(x))]
    data = enc(("m", tuple(entries)))
    if rng.random() < 0.08:
        data = bytes([data[0] & 0xE0 | 24, data[0] & 0x1F]) + data[1:]   # non-canonical count
    if rng.random() < 0.05:
        data = rng.choice((enc(("a", ())), enc(I(5)), b"\xbf\xff", b"\xc0" + data))
    return data


def random_extensions(rng):
    return rng.choice([enc(M((T("credProtect"), I(2)))), enc(M()), enc(I(1)), b"", b"\xa1", enc(M((T("hmac-secret"), ("s", 21))))])


def random_registration(rng, gateway_like):
    flags = rng.choice([0x45, 0x45, 0x45, 0xC5, 0x41, 0x44, 0x4D, 0x5D, 0x05, rng.randrange(256) | 0x40, rng.randrange(256)])
    count = rng.choice([0, 1, 7, 2**31, 2**32 - 1, rng.randrange(2**32)])
    credential = rng.randbytes(rng.choice([0, 1, 16, 23, 64, 255, 1023, 1024, 1100]))
    key = random_cose(rng)
    tail = b""
    if flags & 0x80:
        tail = random_extensions(rng)
    if rng.random() < 0.1:
        tail += rng.choice((b"\x00", b"\xa0", rng.randbytes(3)))
    auth = auth_data(RP_HASH if rng.random() < 0.9 else OTHER_HASH, flags, count, credential, key, tail)
    if rng.random() < 0.05:
        auth = auth[:rng.randrange(len(auth))]
    if rng.random() < 0.05 and len(auth) > 54:
        cut = bytearray(auth)
        claimed = rng.choice((0, 1, 1023, 1024, 65535, len(credential) + 1))
        cut[53:55] = claimed.to_bytes(2, "big")
        auth = bytes(cut)
    shape = rng.random()
    fmt, statement = T("none"), M()
    if shape < 0.1:
        fmt, statement = T("packed"), M((T("alg"), I(-7)), (T("sig"), B(rng.randbytes(8))))
    elif shape < 0.15:
        statement = M((T("alg"), I(-7)))
    elif shape < 0.18:
        fmt = B(b"none")
    elif shape < 0.21:
        statement = ("a", ())
    entries = [(T("fmt"), fmt), (T("attStmt"), statement), (T("authData"), B(auth))]
    roll = rng.random()
    if roll < 0.1:
        rng.shuffle(entries)
    elif roll < 0.15:
        entries.append((T("extra"), I(1)))
    elif roll < 0.25:
        entries = [e for e in entries if e[0] != rng.choice((T("fmt"), T("attStmt")))]
    elif roll < 0.28:
        entries = [(T("authData"), B(auth))]
    elif roll < 0.3:
        entries[2] = (T("authData"), T("not bytes"))
    elif roll < 0.32:
        entries.append((T("authData"), B(auth)))
    att = enc(("m", tuple(entries)))
    if rng.random() < 0.04:
        att += b"\x00"
    if rng.random() < 0.03:
        att = enc(("a", (B(auth),)))
    if rng.random() < 0.08 and att:
        mutated = bytearray(att)
        mutated[rng.randrange(len(mutated))] ^= 1 << rng.randrange(8)
        att = bytes(mutated)
    expected_id = credential if rng.random() < 0.9 else rng.randbytes(len(credential) or 1)
    return att, expected_id


def random_assertion(rng):
    flags = rng.choice([0x05, 0x05, 0x01, 0x04, 0x0D, 0x1D, 0x45, 0x85, rng.randrange(256)])
    count = rng.choice([0, 1, 9, 10, 2**32 - 1, rng.randrange(2**32)])
    tail = b""
    if flags & 0x80 and rng.random() < 0.7:
        tail = random_extensions(rng)
    if flags & 0x40 and rng.random() < 0.5:
        tail = bytes(16) + b"\x00\x01k" + cose_ed25519(bytes(32)) + tail
    if rng.random() < 0.1:
        tail += rng.randbytes(rng.randrange(1, 4))
    data = auth_data(RP_HASH if rng.random() < 0.9 else OTHER_HASH, flags, count, None, tail=tail)
    if rng.random() < 0.05:
        data = data[:rng.randrange(len(data))]
    stored = rng.choice([0, count, max(count - 1, 0), count + 1, 2**32 + 5, rng.randrange(2**40)])
    return data, stored, rng.random() < 0.9


def corpus(cases, rng, count):
    for _ in range(count):
        att, expected_id = random_registration(rng, True)
        for policy in POLICIES:
            add_registration(cases, "corpus-registration", policy, att, RP_HASH, expected_id)
    for _ in range(count):
        data, stored, valid = random_assertion(rng)
        for policy in POLICIES:
            add_assertion(cases, "corpus-assertion", policy, data, RP_HASH, valid, stored)
    for _ in range(count // 2):
        att, _ = random_registration(rng, True)
        value = cbor.decode(att, 16, 256, False, False)
        auth = b""
        if value[0] == "ok" and value[1][0] == "m":
            for k, v in value[1][1]:
                if k == T("authData") and v[0] == "b":
                    auth = v[1]
        data, _, _ = random_assertion(rng)
        for policy in (GATEWAY, BACKENDS[0]):
            add_auth(cases, policy, True, auth)
            add_auth(cases, policy, False, data)
            add_auth(cases, policy, True, data)
            add_auth(cases, policy, False, auth)
    for policy in POLICIES:
        for flags in range(256):
            add_flags(cases, policy, flags)
    edges = [0, 1, 2, 9, 10, 11, 2**31, 2**32 - 2, 2**32 - 1]
    for exempt in (False, True):
        for stored in edges + [2**32, 2**63, 2**64 - 1]:
            for c in edges:
                add_counter(cases, "counter", exempt, stored, c)
    for alg in (-7, -8, -257, 7, 8, 0, -9):
        for n in list(range(0, 3)) + [31, 32, 33, 64, 65, 66]:
            for first in (0, 2, 4, 7):
                add_stored(cases, "stored", alg, bytes([first]) + bytes(max(n - 1, 0)) if n else b"")
    for t in [b"usb", b"nfc", b"ble", b"smart-card", b"hybrid", b"internal", b"USB", b"usb ", b"", b"cable",
              b"smart_card", b"hybri", b"hybrids", b"bl", b"nfc\x00"]:
        add_transport(cases, "transport", t)
    for value in [None, b"cross-platform", b"platform", b"", b"Cross-Platform", b"cross-platform "]:
        add_attachment(cases, "attachment", value)
    for _ in range(count // 4):
        raw = rng.randbytes(rng.choice([0, 1, 2, 3, 4, 9, 15, 16, 32, 33]))
        good = b64(raw)
        forms = [good, good + b"=", good + b"==", good.replace(b"-", b"+").replace(b"_", b"/"), good[:-1], good + b"A"]
        if good:
            last = good[-1:]
            alphabet = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"
            forms.append(good[:-1] + bytes([alphabet[(alphabet.index(last) + 1) % 64]]))
        for form in forms:
            add_b64(cases, form, raw)
        registration = rng.random() < 0.5
        right = b"webauthn.create" if registration else b"webauthn.get"
        kind = right if rng.random() < 0.7 else rng.choice([b"webauthn.get", b"webauthn.create", None, b"webauthn.Get", b""])
        cross = "absent" if rng.random() < 0.5 else rng.choice(["absent", False, True, "other"])
        top = rng.random() < 0.1
        for backend in (False, True):
            expected = good if backend else raw
            challenge = expected if rng.random() < 0.7 else rng.choice([good, raw, None, good + b"=", b64(raw + b"x")])
            origin = ORIGIN if rng.random() < 0.7 else rng.choice([ORIGIN + b"/", None, b"https://evil.example",
                                                                   b"HTTPS://niue-gateway.soramitsu.io"])
            add_client(cases, "client", backend, registration, kind, challenge, origin, cross, top, expected, ORIGIN)
    for _ in range(count // 4):
        add_signed(cases, rng.randbytes(rng.choice([0, 1, 37, 38, 200, 600])), rng.randbytes(32))


def run(binary, records):
    r = subprocess.run([str(binary)], input=b"".join(records), capture_output=True, env={"PATH": ""})
    if r.returncode != 0:
        raise RuntimeError(f"driver exited with {r.returncode}: {r.stderr[-400:]!r}")
    return r.stdout.decode().splitlines()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--kamotsu", type=Path, required=True)
    parser.add_argument("--skip-build", action="store_true")
    parser.add_argument("--count", type=int, default=3000)
    parser.add_argument("--seed", type=int, default=20261218)
    args = parser.parse_args()
    if not args.skip_build:
        subprocess.run([str(args.kamotsu.resolve()), "--package", str(HERE), "build"], check=True)
    rng = random.Random(args.seed)
    cases = Cases()
    gateway_known_answers(cases, rng)
    backend_known_answers(cases)
    known = len(cases.records)
    corpus(cases, rng, args.count)
    lines = run(BINARY, cases.records)
    if len(lines) != len(cases.records):
        print(f"{len(lines)} lines for {len(cases.records)} records")
        return 1
    failures = reasons = fixed_checked = 0
    tally = {}
    reason_pairs = {}
    for name, record, line, (want, fixed) in zip(cases.names, cases.records, lines, cases.wants):
        group = name.split("-")[0] if name.startswith(("gw", "be")) else name
        stats = tally.setdefault(group, [0, 0, 0])
        stats[0] += 1
        same_decision = line.split(" ")[0] == want.split(" ")[0]
        if line.startswith("err") and want.startswith("err"):
            if line != want:
                reasons += 1
                key = (name, line, want)
                reason_pairs[key] = reason_pairs.get(key, 0) + 1
        elif line != want:
            same_decision = False
        if not same_decision:
            failures += 1
            stats[1] += 1
            if stats[1] <= 4:
                print(f"{name}: {record.hex()[:120]}\n  makoto:    {line[:160]}\n  reference: {want[:160]}")
        if fixed is not None:
            fixed_checked += 1
            if not fixed(line):
                failures += 1
                stats[2] += 1
                print(f"{name}: Rust known answer not met: {line[:160]}")
    for group, (n, bad, bad_fixed) in sorted(tally.items()):
        print(f"{group}: {n} records, {bad} mismatches" + (f", {bad_fixed} known-answer failures" if bad_fixed else ""))
    for (name, got, want), n in sorted(reason_pairs.items(), key=lambda item: -item[1]):
        print(f"  different reason: {name}: makoto `{got}`, reference `{want}`: {n}")
    accepted = sum(1 for want, _ in cases.wants if want.startswith(("ok", "1")))
    print(f"known answers: {fixed_checked} checked ({known} records)")
    print(f"total: {len(lines)} records, {accepted} accepted by the reference, {failures} failures, "
          f"{reasons} refusals with a different reason")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
