"""Installed client profile (kasumi-client src/profile.rs).

load            : load_with_sha256 (profile.rs:79-85) and validate (87-111).
require_binding : require_database_binding (profile.rs:115-132).
connection      : connection (profile.rs:167-183) with administrative_member
                  (134-141) and administrative_connections (143-165).

Not functions of the bytes, assumed to succeed: the profile file's owner,
mode, regular-file and no-symlink checks and the unchanged-during-read check
(profile.rs:242-279, only the 1..=128 KiB size is applied to the bytes);
loading the TLS identity (PEM parsing) and reading the CA file.

Outcomes: "ok" or "invalid" (anyhow error). Caller-typed arguments that the
Rust types cannot hold (non-UTF-8 &str, unparsable Uuid) are invalid_argument.
"""

import hashlib

from common import INVALID, INVALID_ARGUMENT, OK, Refused
import sjson
import whatwg_url
from sjson import (REQUIRED, SerdeError, enter, fail, t_set, t_str, t_struct, t_tagged, t_u16,
                   t_u32, t_uuid)

MAX_PROFILE_BYTES = 128 << 10
U64_MAX = (1 << 64) - 1

t_tls_files = t_struct([("certificate", t_str, REQUIRED), ("private_key", t_str, REQUIRED)], True)
t_authority_endpoint = t_struct([("endpoint", t_str, REQUIRED),
                                 ("certificate_pins", t_set(t_str), REQUIRED)], True)
# kasumi-types src/credential_resource.rs:7-14
t_resource = t_tagged("kind", {
    "database": [("incarnation", t_uuid, REQUIRED)],
    "control": [("incarnation", t_uuid, REQUIRED)],
    "authority": [("authority_id", t_uuid, REQUIRED), ("partition", t_u16, REQUIRED)],
    "custody": [("incarnation", t_uuid, REQUIRED)],
}, True)


def t_u64_map(value):
    """kasumi-types src/canonical_keys.rs:23-50 (deserialize_map, so `{` only)."""
    def f(node, mode, depth):
        if node.kind != "obj":
            fail("expected map")
        inner = enter(mode, depth)
        out = {}
        for k, v in node.items:
            key = t_str(k, mode, inner)
            body = key[1:] if key.startswith("+") else key
            if not body or not body.isascii() or not body.isdigit() or int(body) > U64_MAX:
                fail("invalid unsigned decimal object key")
            ident = int(body)
            if str(ident) != key or ident in out:
                fail("noncanonical or duplicate object key")
            out[ident] = value(v, mode, inner)
        return out
    return f


t_profile = t_struct([
    ("format", t_u32, REQUIRED),
    ("family_id", t_uuid, REQUIRED),
    ("tenant", t_str, REQUIRED),
    ("principal", t_str, REQUIRED),
    ("resource", t_resource, REQUIRED),
    ("native_endpoint", t_str, REQUIRED),
    ("administrative_members", t_u64_map(t_authority_endpoint), REQUIRED),
    ("mcp_endpoint", t_str, REQUIRED),
    ("identity", t_tls_files, REQUIRED),
    ("server_ca", t_str, REQUIRED),
    ("native_certificate_pin", t_str, REQUIRED),
    ("bearer_file", t_str, REQUIRED),
], True)


def invalid():
    raise Refused(INVALID)


def validate_name(value):
    """kasumi-types src/lib.rs:1233-1241 (char::is_control = Cc)."""
    if (not value or len(value.encode("utf-8")) > 256
            or any(ord(c) < 0x20 or 0x7F <= ord(c) <= 0x9F for c in value)):
        invalid()


def validate_resource(resource):
    """credential_resource.rs:16-35."""
    kind, fields = resource
    if kind == "authority":
        if fields["partition"] >= 1024:
            invalid()
        identity = fields["authority_id"]
    else:
        identity = fields["incarnation"]
    if identity == bytes(16):
        invalid()


def parse_url(value):
    try:
        return whatwg_url.parse(value)
    except whatwg_url.UrlError:
        invalid()


def credential_free_https(url):
    return (url is not None and url.scheme == "https" and url.host is not None
            and not url.credentials and not url.query and not url.fragment)


def origin(value):
    """profile.rs:196-209."""
    url = parse_url(value)
    if not credential_free_https(url) or url.path != [""]:
        invalid()
    return url


def absolute(path):
    """Path::is_absolute on Unix: the path starts with '/'."""
    if not path.startswith("/"):
        invalid()


def parse_pin(value):
    """profile.rs:211-220 with hex::decode (either case)."""
    if len(value.encode("utf-8")) != 64:
        invalid()
    try:
        if not value.isascii():
            raise ValueError()
        return bytes.fromhex(value)
    except ValueError:
        invalid()


def validate_members(members):
    """profile.rs:222-240."""
    if not 1 <= len(members) <= 64 or 0 in members:
        invalid()
    origins = set()
    for ident in sorted(members):
        member = members[ident]
        url = origin(member["endpoint"])
        text = url.to_string()
        if text in origins or not 1 <= len(member["certificate_pins"]) <= 8:
            invalid()
        origins.add(text)
        for pin in member["certificate_pins"]:
            parse_pin(pin)


def validate(p):
    """profile.rs:87-111, in order."""
    if p["format"] != 2 or p["family_id"] == bytes(16):
        invalid()
    validate_name(p["tenant"])
    validate_name(p["principal"])
    validate_resource(p["resource"])
    origin(p["native_endpoint"])
    if not credential_free_https(parse_url(p["mcp_endpoint"])):
        invalid()
    absolute(p["identity"]["certificate"])
    absolute(p["identity"]["private_key"])
    absolute(p["server_ca"])
    absolute(p["bearer_file"])
    parse_pin(p["native_certificate_pin"])
    validate_members(p["administrative_members"])


def _load(profile_bytes):
    data = bytes(profile_bytes)
    if not 0 < len(data) <= MAX_PROFILE_BYTES:
        invalid()
    digest = hashlib.sha256(data).hexdigest()
    try:
        p = sjson.from_slice(data, t_profile)
    except SerdeError:
        invalid()
    validate(p)
    return p, digest


def load(profile_bytes):
    """(outcome, sha256_hex)."""
    try:
        _, digest = _load(profile_bytes)
        return (OK, digest)
    except Refused as refused:
        return (refused.outcome, None)


def endpoints(profile_bytes):
    """(outcome, native_endpoint, mcp_endpoint): the two `String` fields as UTF-8, as serde_json
    decodes them; `ClientProfile` keeps them and never replaces them by a parsed URL."""
    try:
        p, _ = _load(profile_bytes)
        return (OK, p["native_endpoint"].encode("utf-8"), p["mcp_endpoint"].encode("utf-8"))
    except Refused as refused:
        return (refused.outcome, None, None)


def _text(value):
    if isinstance(value, str):
        return value
    try:
        return bytes(value).decode("utf-8")
    except UnicodeDecodeError:
        raise Refused(INVALID_ARGUMENT)


def _uuid(value):
    raw = sjson.uuid_parse(_text(value))
    if raw is None:
        raise Refused(INVALID_ARGUMENT)
    return raw


def require_binding(profile_bytes, tenant, incarnation, principal, family_id):
    """(outcome,)."""
    try:
        tenant = _text(tenant)
        principal = _text(principal)
        incarnation = _uuid(incarnation)
        family_id = _uuid(family_id)
        p, _ = _load(profile_bytes)
        validate(p)
        if (p["tenant"] != tenant or p["principal"] != principal
                or p["family_id"] != family_id or family_id == bytes(16)
                or p["resource"] != ("database", {"incarnation": incarnation})):
            invalid()
        return (OK,)
    except Refused as refused:
        return (refused.outcome,)


def connection(profile_bytes, administrative):
    """(outcome, endpoint, pins, certificate, private_key, server_ca).

    Byte values: endpoint and paths as UTF-8, pins as the sorted unique
    32-byte pins concatenated.
    """
    try:
        if administrative not in (0, 1, True, False):
            raise Refused(INVALID_ARGUMENT)
        p, _ = _load(profile_bytes)
        validate(p)
        if administrative:
            validate_members(p["administrative_members"])
            if len(p["administrative_members"]) != 1:
                invalid()
            validate(p)
            member = next(iter(p["administrative_members"].values()))
            endpoint = member["endpoint"]
            pins = sorted({parse_pin(pin) for pin in member["certificate_pins"]})
        else:
            endpoint = p["native_endpoint"]
            pins = [parse_pin(p["native_certificate_pin"])]
        return (OK, endpoint.encode("utf-8"), b"".join(pins),
                p["identity"]["certificate"].encode("utf-8"),
                p["identity"]["private_key"].encode("utf-8"),
                p["server_ca"].encode("utf-8"))
    except Refused as refused:
        return (refused.outcome, None, None, None, None, None)
