"""Independent reference for the Makoto `webauthn` library. Standard library only.

Written from the two Rust verifiers, not from the Makoto source:
  gateway  niue-core/operator-gateway/src/webauthn.rs (verify_registration,
           verify_assertion, verify_client_data, parse_authenticator_data,
           parse_cose_key, CredentialKey::from_stored)
  backend  niue-fi-core/backend/src/auth.rs (parse_webauthn_client_data,
           parse_webauthn_attestation, parse_webauthn_auth_data_registration,
           parse_webauthn_auth_data_assertion, parse_webauthn_cose_key) and the
           counter rule of webauthn_assertion_finish

CBOR goes through ../../ciborium/conformance/reference.py. The gateway's own decoder
is that subset with depth 8 and 64 entries. The backend's ciborium crate is more
lenient (tags, floats, indefinite lengths, duplicate keys); the Makoto library keeps
the strict subset for it with depth 16 and 256 entries, a recorded deviation, and so
does this reference.

Signature verification is outside the library: the caller passes its verdict.
"""
import base64
import importlib.util
from pathlib import Path

_CBOR = Path(__file__).resolve().parents[2] / "ciborium" / "conformance" / "reference.py"
_spec = importlib.util.spec_from_file_location("ciborium_reference", _CBOR)
cbor = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(cbor)

GATEWAY_LIMITS = (8, 64)
BACKEND_LIMITS = (16, 256)


class Refused(Exception):
    pass


def ensure(condition, reason):
    if not condition:
        raise Refused(reason)


def prefix(data, limits):
    """A strict CBOR prefix decode: (value, bytes used)."""
    result = cbor.decode(data, limits[0], limits[1], False, False)
    ensure(result[0] == "ok", "cbor")
    return result[1], result[2]


def exact(data, limits):
    result = cbor.decode(data, limits[0], limits[1], False, True)
    ensure(result[0] == "ok", "cbor")
    return result[1]


def integer(v):
    return ("u", v) if v >= 0 else ("n", -1 - v)


def text(s):
    return ("t", s.encode())


def map_get(entries, key):
    for k, v in entries:
        if k == key:
            return v
    return None


def as_int(value):
    if value is None:
        return None
    if value[0] == "u":
        return value[1]
    if value[0] == "n":
        return -1 - value[1]
    return None


# ---------------------------------------------------------------- gateway

def gateway_cose(value):
    ensure(value[0] == "m", "cose-key")
    entries = value[1]

    def bytes32(label):
        v = map_get(entries, integer(label))
        ensure(v is not None and v[0] == "b" and len(v[1]) == 32, "cose-key")
        return v[1]

    kty, alg, crv = (map_get(entries, integer(label)) for label in (1, 3, -1))
    ensure(kty is not None and alg is not None and crv is not None, "cose-key")
    if kty == integer(2) and alg == integer(-7) and crv == integer(1):
        ensure(len(entries) == 5, "cose-key")
        return -7, b"\x04" + bytes32(-2) + bytes32(-3)
    if kty == integer(1) and alg == integer(-8) and crv == integer(6):
        ensure(len(entries) == 4, "cose-key")
        return -8, bytes32(-2)
    raise Refused("cose-key")


def gateway_auth_data(data, expect_attested):
    """parse_authenticator_data: (rp hash, flags, count, credential id, key)."""
    ensure(len(data) >= 37, "too-short")
    flags = data[32]
    count = int.from_bytes(data[33:37], "big")
    ensure(bool(flags & 0x40) == expect_attested, "attested-flag")
    offset = 37
    credential = key = None
    if expect_attested:
        ensure(len(data) >= offset + 18, "too-short")
        offset += 16
        length = int.from_bytes(data[offset:offset + 2], "big")
        offset += 2
        ensure(1 <= length <= 1023 and len(data) >= offset + length, "credential-id")
        credential = data[offset:offset + length]
        offset += length
        cose, used = prefix(data[offset:], GATEWAY_LIMITS)
        offset += used
        key = gateway_cose(cose)
    if flags & 0x80:
        extensions, used = prefix(data[offset:], GATEWAY_LIMITS)
        ensure(extensions[0] == "m", "extensions")
        offset += used
    ensure(offset == len(data), "trailing")
    return data[:32], flags, count, credential, key


def gateway_flags(rp_hash, flags, data_hash):
    ensure(data_hash == rp_hash, "rp-id-hash")
    ensure(flags & 0x01, "user-presence")
    ensure(flags & 0x04, "user-verification")
    ensure(flags & 0x18 == 0, "backup")


def gateway_registration(attestation, rp_hash, credential_id):
    """verify_registration after clientDataJSON: (alg, flags, count, public key)."""
    value = exact(attestation, GATEWAY_LIMITS)
    ensure(value[0] == "m", "attestation")
    entries = value[1]
    ensure(len(entries) == 3, "attestation")
    fmt = map_get(entries, text("fmt"))
    ensure(fmt is not None and fmt[0] == "t", "attestation")
    statement = map_get(entries, text("attStmt"))
    ensure(statement is not None and statement[0] == "m", "attestation")
    ensure(fmt[1] != b"none" or len(statement[1]) == 0, "attestation")
    auth = map_get(entries, text("authData"))
    ensure(auth is not None and auth[0] == "b", "attestation")
    data_hash, flags, count, credential, key = gateway_auth_data(auth[1], True)
    gateway_flags(rp_hash, flags, data_hash)
    ensure(credential == credential_id, "credential-id")
    return key[0], flags, count, key[1]


def gateway_assertion(data, rp_hash, signature_valid, stored):
    data_hash, flags, count, _, _ = gateway_auth_data(data, False)
    gateway_flags(rp_hash, flags, data_hash)
    ensure(signature_valid, "signature")
    ensure((stored == 0 and count == 0) or count > stored, "counter")
    return count


def b64url_decode_canonical(value: bytes):
    """decode_b64url: unpadded base64url that re-encodes to itself, else None."""
    alphabet = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"
    if any(c not in alphabet for c in value) or len(value) % 4 == 1:
        return None
    try:
        raw = base64.urlsafe_b64decode(value + b"=" * (-len(value) % 4))
    except Exception:
        return None
    if base64.urlsafe_b64encode(raw).rstrip(b"=") != value:
        return None
    return raw


def gateway_client(kind, challenge, origin, cross, top, registration, expected_challenge, expected_origin):
    """verify_client_data on already-extracted members (None = absent or not a string;
    cross: "absent", False, True or "other")."""
    ensure(kind == (b"webauthn.create" if registration else b"webauthn.get"), "type")
    ensure(challenge is not None, "challenge")
    ensure(b64url_decode_canonical(challenge) == expected_challenge, "challenge")
    ensure(origin == expected_origin, "origin")
    ensure(cross == "absent" or cross is False, "cross-origin")
    ensure(not top, "top-origin")


def gateway_stored(alg, key):
    return (alg == -7 and len(key) == 65 and key[0] == 4) or (alg == -8 and len(key) == 32)


TRANSPORTS = {b"usb", b"nfc", b"ble", b"smart-card", b"hybrid"}


def gateway_attachment(value):
    return value is None or value == b"cross-platform"


# ---------------------------------------------------------------- backend

def backend_cose(value, es256, ed25519):
    ensure(value[0] == "m", "cose-key")
    entries = value[1]

    def get(label):
        for k, v in entries:
            if as_int(k) == label:
                return v
        raise Refused("cose-key")

    def as_integer(v):
        ensure(v[0] in ("u", "n"), "cose-key")
        return as_int(v)

    def as_bytes(v):
        ensure(v[0] == "b", "cose-key")
        return v[1]

    kty, alg, crv = as_integer(get(1)), as_integer(get(3)), as_integer(get(-1))
    x = as_bytes(get(-2))
    if (kty, alg, crv) == (2, -7, 1):
        y = as_bytes(get(-3))
        ensure(es256, "algorithm")
        return -7, b"\x04" + x + y
    if (kty, alg, crv) == (1, -8, 6):
        ensure(ed25519, "algorithm")
        return -8, x
    raise Refused("cose-key")


def backend_registration(attestation, rp_hash, credential_id, require_uv, es256, ed25519):
    value, _ = prefix(attestation, BACKEND_LIMITS)
    ensure(value[0] == "m", "attestation")
    auth = None
    for k, v in value[1]:
        if k == text("authData"):
            auth = v
            break
    ensure(auth is not None and auth[0] == "b", "attestation")
    data = auth[1]
    ensure(len(data) >= 55, "too-short")
    ensure(data[:32] == rp_hash, "rp-id-hash")
    flags = data[32]
    ensure(flags & 0x01, "user-presence")
    ensure(not require_uv or flags & 0x04, "user-verification")
    ensure(flags & 0x40, "attested-flag")
    count = int.from_bytes(data[33:37], "big")
    length = int.from_bytes(data[53:55], "big")
    ensure(len(data) >= 55 + length, "credential-id")
    credential = data[55:55 + length]
    cose, _ = prefix(data[55 + length:], BACKEND_LIMITS)
    alg, key = backend_cose(cose, es256, ed25519)
    ensure(credential == credential_id, "credential-id")
    return alg, flags, count, key


def backend_assertion(data, rp_hash, signature_valid, stored, require_uv):
    ensure(len(data) >= 37, "too-short")
    ensure(data[:32] == rp_hash, "rp-id-hash")
    flags = data[32]
    ensure(flags & 0x01, "user-presence")
    ensure(not require_uv or flags & 0x04, "user-verification")
    count = int.from_bytes(data[33:37], "big")
    ensure(signature_valid, "signature")
    ensure(not (stored != 0 and count != 0 and count <= stored), "counter")
    return count


def backend_client(kind, challenge, origin, registration, expected_challenge):
    ensure(kind is not None, "type")
    ensure(kind == (b"webauthn.create" if registration else b"webauthn.get"), "type")
    ensure(challenge is not None, "challenge")
    # The challenge string is the key of the challenge store: it must be the issued one.
    ensure(challenge == expected_challenge, "challenge")
    ensure(origin is not None, "origin")
    # origin_allowed (URL origin against the configured list) is left to the caller.


# ---------------------------------------------------------------- policy-level helpers

def flags_ok(flags, policy):
    """policy: ("gateway",) or ("backend", require_uv, es256, ed25519)."""
    if policy[0] == "gateway":
        return bool(flags & 1) and bool(flags & 4) and not flags & 0x18
    return bool(flags & 1) and (not policy[1] or bool(flags & 4))


def counter_ok(stored, count, zero_exempt):
    if zero_exempt:
        return not (stored != 0 and count != 0 and count <= stored)
    return (stored == 0 and count == 0) or count > stored


def registration(policy, attestation, rp_hash, credential_id):
    try:
        if policy[0] == "gateway":
            return ("ok",) + gateway_registration(attestation, rp_hash, credential_id)
        return ("ok",) + backend_registration(attestation, rp_hash, credential_id, *policy[1:])
    except Refused as refusal:
        return ("err", str(refusal))


def assertion(policy, data, rp_hash, signature_valid, stored):
    try:
        if policy[0] == "gateway":
            return ("ok", gateway_assertion(data, rp_hash, signature_valid, stored))
        return ("ok", backend_assertion(data, rp_hash, signature_valid, stored, policy[1]))
    except Refused as refusal:
        return ("err", str(refusal))


def client(backend, kind, challenge, origin, cross, top, registration_, expected_challenge, expected_origin):
    try:
        if backend:
            backend_client(kind, challenge, origin, registration_, expected_challenge)
        else:
            gateway_client(kind, challenge, origin, cross, top, registration_, expected_challenge, expected_origin)
        return ("ok",)
    except Refused as refusal:
        return ("err", str(refusal))
