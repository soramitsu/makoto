#!/opt/homebrew/bin/python3.12
"""Differential run of the serde_urlencoded library against an independent Python
transcription of the Rust rules (see NOTES.md, "Conformance", for the source line of every
rule).

    $K --package conformance build
    /opt/homebrew/bin/python3.12 -I -B conformance/compare.py [--quick] [--seed N]

Modes (one record per line of harness output, see src/main.mkt):
  1 pairs        form_urlencoded::parse + decode + from_utf8_lossy
  2 scalars      str::parse for u8/u16/u32/u64, i8/i16/i32/i64, bool
  3 typed        serde derive's visit_map order and messages, with actix's frames
  5 languages    the gateway and FI Accept-Language choices and Language::from_tag
The reference for mode 5's per-item parsing is language_tags' own validated reference
(libraries/language_tags/conformance/compare.py, loaded by path); the folds are transcribed
here.
"""

import argparse
import importlib.util
import os
import random
import subprocess
import sys
import urllib.parse

HERE = os.path.dirname(os.path.abspath(__file__))
BINARY = os.path.join(HERE, "target", "debug", "serde_urlencoded_vectors")
LT_REF = os.path.join(HERE, "..", "..", "language_tags", "conformance", "compare.py")

MAX_INPUT = 131072

# ---------------------------------------------------------------------------------------
# String::from_utf8_lossy (Rust 1.99.1 core/src/str/lossy.rs, Utf8Chunks::next)
# ---------------------------------------------------------------------------------------


def utf8_char_width(b):
    if b < 0x80:
        return 1
    if 0xC2 <= b <= 0xDF:
        return 2
    if 0xE0 <= b <= 0xEF:
        return 3
    if 0xF0 <= b <= 0xF4:
        return 4
    return 0


def from_utf8_lossy(src):
    out = bytearray()
    i = 0
    n = len(src)

    def get(k):
        return src[k] if k < n else 0

    def cont(k):
        # `safe_get(i) as i8 >= -64` breaks: a continuation byte is 0x80..=0xBF
        return 0x80 <= get(k) <= 0xBF

    while i < n:
        valid_start = i
        valid_up_to = i
        while i < n:
            byte = src[i]
            i += 1
            if byte >= 128:
                w = utf8_char_width(byte)
                if w == 2:
                    if not cont(i):
                        break
                    i += 1
                elif w == 3:
                    b2 = get(i)
                    if not ((byte == 0xE0 and 0xA0 <= b2 <= 0xBF)
                            or (0xE1 <= byte <= 0xEC and 0x80 <= b2 <= 0xBF)
                            or (byte == 0xED and 0x80 <= b2 <= 0x9F)
                            or (0xEE <= byte <= 0xEF and 0x80 <= b2 <= 0xBF)):
                        break
                    i += 1
                    if not cont(i):
                        break
                    i += 1
                elif w == 4:
                    b2 = get(i)
                    if not ((byte == 0xF0 and 0x90 <= b2 <= 0xBF)
                            or (0xF1 <= byte <= 0xF3 and 0x80 <= b2 <= 0xBF)
                            or (byte == 0xF4 and 0x80 <= b2 <= 0x8F)):
                        break
                    i += 1
                    if not cont(i):
                        break
                    i += 1
                    if not cont(i):
                        break
                    i += 1
                else:
                    break
            valid_up_to = i
        out += src[valid_start:valid_up_to]
        if i > valid_up_to:
            out += "\ufffd".encode()
    return bytes(out)


# ---------------------------------------------------------------------------------------
# form_urlencoded 1.2.3 parse / decode
# ---------------------------------------------------------------------------------------

HEXV = {c: int(chr(c), 16) for c in b"0123456789abcdefABCDEF"}


def percent_decode(b):
    # percent-encoding 2.3.2: `%` followed by two hex digits (either case) is a byte.
    out = bytearray()
    i = 0
    while i < len(b):
        c = b[i]
        if c == 0x25 and i + 2 < len(b) and b[i + 1] in HEXV and b[i + 2] in HEXV:
            out.append(HEXV[b[i + 1]] * 16 + HEXV[b[i + 2]])
            i += 3
        else:
            out.append(c)
            i += 1
    return bytes(out)


def form_decode(b):
    return from_utf8_lossy(percent_decode(b.replace(b"+", b" ")))


def form_pairs(inp):
    """form_urlencoded::parse: (ks, ke, vs, ve) per non-empty `&` sequence."""
    out = []
    p = 0
    n = len(inp)
    while p < n:
        amp = inp.find(b"&", p)
        end = n if amp < 0 else amp
        nxt = n if amp < 0 else amp + 1
        if end > p:
            eq = inp.find(b"=", p, end)
            if eq < 0:
                out.append((p, end, end, end))
            else:
                out.append((p, eq, eq + 1, end))
        p = nxt
    return out


# ---------------------------------------------------------------------------------------
# Rust 1.99.1 integer and bool parsing (core/src/num/mod.rs from_ascii_radix)
# ---------------------------------------------------------------------------------------

E_EMPTY, E_INVALID, E_LARGE, E_SMALL, E_BOOL = 1, 2, 3, 4, 5

MSG = {
    E_EMPTY: "cannot parse integer from empty string",
    E_INVALID: "invalid digit found in string",
    E_LARGE: "number too large to fit in target type",
    E_SMALL: "number too small to fit in target type",
    E_BOOL: "provided string was not `true` or `false`",
}


def rust_parse_int(s, lo, hi):
    if len(s) == 0:
        return (E_EMPTY, 0)
    signed = lo < 0
    if s in (b"+", b"-"):
        return (E_INVALID, 0)
    positive = True
    digits = s
    if s[:1] == b"+":
        digits = s[1:]
    elif s[:1] == b"-" and signed:
        positive = False
        digits = s[1:]
    result = 0
    for c in digits:
        mul = result * 10
        if not (0x30 <= c <= 0x39):
            return (E_INVALID, 0)
        x = c - 0x30
        if positive:
            if mul > hi:
                return (E_LARGE, 0)
            result = mul + x
            if result > hi:
                return (E_LARGE, 0)
        else:
            if mul < lo:
                return (E_SMALL, 0)
            result = mul - x
            if result < lo:
                return (E_SMALL, 0)
    return (0, result)


def rust_parse_bool(s):
    if s == b"true":
        return 1
    if s == b"false":
        return 0
    return 2


UNSIGNED = [255, 65535, 4294967295, 18446744073709551615]
SIGNED = [(-128, 127), (-32768, 32767), (-2147483648, 2147483647),
          (-9223372036854775808, 9223372036854775807)]

# ---------------------------------------------------------------------------------------
# serde 1.0.229 messages and derive order
# ---------------------------------------------------------------------------------------


def one_of(names):
    # serde_core de/mod.rs `OneOf`
    if len(names) == 1:
        return "`%s`" % names[0]
    if len(names) == 2:
        return "`%s` or `%s`" % (names[0], names[1])
    return "one of " + ", ".join("`%s`" % x for x in names)


def unknown_field(key, names):
    if not names:
        return "unknown field `%s`, there are no fields" % key
    return "unknown field `%s`, expected %s" % (key, one_of(names))


def unknown_variant(value, names):
    if not names:
        return "unknown variant `%s`, there are no variants" % value
    return "unknown variant `%s`, expected %s" % (value, one_of(names))


def frame_text(frame, text):
    # actix-web 4.15 error/mod.rs: QueryPayloadError / UrlencodedError::Parse
    if frame == 1:
        return "Query deserialize error: " + text
    if frame == 2:
        return "Parse error: " + text + "."
    return text


KIND_MAX = {1: 18446744073709551615, 2: 255, 3: 4294967295}
KIND_SIGNED = {4: SIGNED[3], 5: SIGNED[2]}


def model_typed(frame, deny, fields, inp):
    """fields: list of (name, kind, opt, variants). Returns the harness line."""
    if len(inp) > MAX_INPUT:
        return "D L"
    names = [f[0] for f in fields]
    vals = {}

    def err(text):
        return "D ERR " + (frame_text(frame, text).encode().hex() or "-")

    for (ks, ke, vs, ve) in form_pairs(inp):
        key = form_decode(inp[ks:ke]).decode("utf-8")
        value_b = form_decode(inp[vs:ve])
        if key in names:
            idx = names.index(key)
        else:
            if deny:
                return err(unknown_field(key, names))
            continue
        if idx in vals:
            return err("duplicate field `%s`" % names[idx])
        _, kind, opt, variants = fields[idx]
        if kind == 0:
            vals[idx] = "s" + (value_b.hex() or "-")
        elif kind in KIND_MAX:
            e, v = rust_parse_int(value_b, 0, KIND_MAX[kind])
            if e:
                return err(MSG[e])
            vals[idx] = str(v)
        elif kind in KIND_SIGNED:
            lo, hi = KIND_SIGNED[kind]
            e, v = rust_parse_int(value_b, lo, hi)
            if e:
                return err(MSG[e])
            vals[idx] = str(v)
        elif kind == 6:
            b = rust_parse_bool(value_b)
            if b == 2:
                return err(MSG[E_BOOL])
            vals[idx] = str(b)
        else:
            text = value_b.decode("utf-8")
            if text in variants:
                vals[idx] = str(variants.index(text))
            else:
                return err(unknown_variant(text, variants))
    for i, f in enumerate(fields):
        if i not in vals and not f[2]:
            return err("missing field `%s`" % f[0])
    return "D OK" + "".join(" " + vals.get(i, "-") for i in range(len(fields)))


def encode_typed(frame, deny, fields, inp):
    def fld(b):
        return len(b).to_bytes(2, "big") + b
    out = bytes([frame, 1 if deny else 0, len(fields)]) + fld(" ".join(f[0] for f in fields).encode())
    for (name, kind, opt, variants) in fields:
        out += bytes([kind, 1 if opt else 0]) + fld(" ".join(variants).encode())
    return out + inp


# ---------------------------------------------------------------------------------------
# Accept-Language: niue-core/operator-gateway/src/i18n.rs `language`,
# niue-fi-core/backend/src/locale.rs `from_request` / `from_tag`, and the locale kernel's
# spec functions (niue-makoto/locale/src/locale.spec.mkt) that those call.
# ---------------------------------------------------------------------------------------

_spec = importlib.util.spec_from_file_location("lt_ref", LT_REF)
LT = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(LT)


def eq_ci(v, s, e, lit):
    return v[s:e].lower() == lit if all(b < 128 for b in v[s:e]) else False


def kinds_of(v):
    out = []
    for (any_, s, e, pe, q, nxt) in LT.items(v):
        if any_:
            k = 0
        elif eq_ci(v, s, pe, b"en"):
            k = 1
        elif eq_ci(v, s, pe, b"niu"):
            k = 2
        elif eq_ci(v, s, pe, b"ja"):
            k = 3
        else:
            k = 4
        out.append((k, q))
    return out


def model_gateway(v):
    if LT.first_invisible(v) != len(v):
        return 0
    weight, lang = 0, 0
    for (k, q) in kinds_of(v):
        if q <= weight:
            continue
        if k <= 3:
            weight = q
            lang = {0: 0, 1: 0, 2: 1, 3: 2}[k]
        if weight == 1000:
            break
    return lang


def model_fi(selected, v):
    if selected in (1, 2, 3):
        return selected - 1
    if LT.first_invisible(v) != len(v):
        return 0
    best = {0: None, 1: None, 2: None, 3: None}   # kind -> (quality, position)
    for pos, (k, q) in enumerate(kinds_of(v)):
        if k > 3:
            continue
        b = best[k]
        if b is None or q > b[0] or (q == b[0] and pos < b[1]):
            best[k] = (q, pos)

    def rank(k):
        return best[k] if best[k] is not None else best[0]

    def eligible(r):
        return r is not None and r[0] > 0

    def outranks(a, oa, b, ob):
        return a[0] > b[0] or (a[0] == b[0] and a[1] < b[1]) or (a[0] == b[0] and a[1] == b[1] and oa < ob)

    e, n, j = rank(1), rank(2), rank(3)
    if eligible(j) and (not eligible(e) or outranks(j, 2, e, 0)) and (not eligible(n) or outranks(j, 2, n, 1)):
        return 2
    if eligible(n) and (not eligible(e) or outranks(n, 1, e, 0)):
        return 1
    return 0


def model_tag(b):
    try:
        b.decode("utf-8")
    except UnicodeDecodeError:
        return None
    ok, s, e, pe = LT.parse_trimmed(b)
    if not ok:
        return 0
    for code, lit in ((1, b"en"), (2, b"niu"), (3, b"ja")):
        if eq_ci(b, s, pe, lit):
            return code
    return 0


# ---------------------------------------------------------------------------------------
# Reference lines
# ---------------------------------------------------------------------------------------


def ref_line(mode, d):
    if mode == 1:
        if len(d) > MAX_INPUT:
            return "P L"
        parts = ["P"]
        for (ks, ke, vs, ve) in form_pairs(d):
            parts.append(" %d,%d,%d,%d,%s,%s" % (ks, ke, vs, ve, form_decode(d[ks:ke]).hex() or "-",
                                                 form_decode(d[vs:ve]).hex() or "-"))
        return "".join(parts)
    if mode == 2:
        s = form_decode(d)
        parts = ["S"]
        for hi in UNSIGNED:
            e, v = rust_parse_int(s, 0, hi)
            parts.append(" %d:%d" % (e, v))
        for lo, hi in SIGNED:
            e, v = rust_parse_int(s, lo, hi)
            parts.append(" %d:%d" % (e, v))
        parts.append(" %d" % rust_parse_bool(s))
        return "".join(parts)
    if mode == 3:
        frame, deny, fields, inp = d
        return model_typed(frame, deny, fields, inp)
    if mode == 5:
        has_sel, sel, v = d
        selected = model_tag(sel) if has_sel else 0
        return "L %d %d %d" % (model_gateway(v), model_fi(selected, v), model_tag(v))
    raise ValueError(mode)


def wire(mode, d):
    if mode == 3:
        return encode_typed(*d)
    if mode == 5:
        has_sel, sel, v = d
        return bytes([1 if has_sel else 0]) + len(sel).to_bytes(2, "big") + sel + v
    return d


# ---------------------------------------------------------------------------------------
# Known answers (validated against the reference before the run)
# ---------------------------------------------------------------------------------------

S = lambda name, kind=0, opt=True, variants=(): (name, kind, opt, list(variants))

AUDIT_QUERY = [S("dataspace_id"), S("request_id"), S("correlation_id"), S("actor_id"), S("action"),
               S("resource_type"), S("resource_id"), S("from"), S("to"), S("cursor"),
               S("limit", 1), S("format")]
CONTEXT_QUERY = [S("public_key_hex", opt=False), S("signing_key_id", opt=False)]
DEVICE_ENROLLMENT = [S("device_id", opt=False), S("client_app", opt=False)]
APPLE_CALLBACK = [S("code"), S("state"), S("error"), S("error_description")]
ADMIN_TEMPLATE = [S("multisig_account_id")]
LIST_SIGNER_KEYS = [S("multisig_account_id", opt=False)]
SIGNER_KEY_STATUS = [S("multisig_account_id", opt=False), S("public_key", opt=False)]
KYC_STATUS = ["PENDING", "APPROVED", "REJECTED"]
RECOVERY_STATUS = ["PENDING_FI_SIGN", "PENDING_NIUE_COSIGN", "COMPLETED", "REJECTED"]
LIST_SUBMISSIONS = [S("status", 7, variants=KYC_STATUS), S("cursor"), S("limit", 1)]
LIST_RECOVERY = [S("status", 7, variants=RECOVERY_STATUS), S("cursor"), S("limit", 1)]
LIST_AUDIT_EVENTS = [S("cursor"), S("limit", 1)]
DECRYPT_STREAM = [S("doc_id")]
ID_STRUCT = [S("id", opt=False)]   # actix-web query.rs tests

# (schema name, frame, deny, fields)
SCHEMAS = [
    ("AuditQuery (core, FI)", 1, False, AUDIT_QUERY),
    ("ContextQuery", 1, True, CONTEXT_QUERY),
    ("DeviceEnrollmentStatusQuery", 1, True, DEVICE_ENROLLMENT),
    ("AppleOAuthCallbackQuery (query)", 1, False, APPLE_CALLBACK),
    ("AppleOAuthCallbackQuery (form)", 2, False, APPLE_CALLBACK),
    ("AdminActionEvidenceTemplateQuery", 1, False, ADMIN_TEMPLATE),
    ("ListMultisigSignerKeysQuery", 1, False, LIST_SIGNER_KEYS),
    ("MultisigSignerKeyStatusQuery", 1, False, SIGNER_KEY_STATUS),
    ("ListSubmissionsQuery", 1, False, LIST_SUBMISSIONS),
    ("ListRecoveryQuery", 1, False, LIST_RECOVERY),
    ("ListAuditEventsQuery", 1, False, LIST_AUDIT_EVENTS),
    ("DecryptStreamQuery", 1, False, DECRYPT_STREAM),
]

KNOWN = [
    # form_urlencoded doc comment: `%23first=%25try%25` -> [("#first", "%try%")]
    ((1, b"%23first=%25try%25"), "P 0,8,9,18,%s,%s" % (b"#first".hex(), b"%try%".hex())),
    # serde_urlencoded doc test: comt%C3%A9 -> "comté"
    ((1, b"cheese=comt%C3%A9"), "P 0,6,7,17,%s,%s" % (b"cheese".hex(), "comté".encode().hex())),
    # serde_urlencoded tests: deserialize_unit accepts "", "&", "&&" (no pairs)
    ((1, b""), "P"), ((1, b"&"), "P"), ((1, b"&&"), "P"),
    # test_deserialize.rs deserialize_bytes / deserialize_option: first=23&last=42
    ((3, (0, False, [S("first", 1, False), S("last", 1, False)], b"first=23&last=42")), "D OK 23 42"),
    ((3, (0, False, [S("first", 1), S("last", 1)], b"first=23&last=42")), "D OK 23 42"),
    # deserialize_unit_enum: one=A&two=B&three=C with enum X { A, B, C }
    ((3, (0, False, [S("one", 7, False, "ABC"), S("two", 7, False, "ABC"), S("three", 7, False, "ABC")],
          b"one=A&two=B&three=C")), "D OK 0 1 2"),
    # actix-web query.rs test_service_request_extract: Id { id } from "" fails, "id=test" works
    ((3, (1, False, ID_STRUCT, b"")), "D ERR " + "Query deserialize error: missing field `id`".encode().hex()),
    ((3, (1, False, ID_STRUCT, b"id=test")), "D OK s" + b"test".hex()),
    # kyc-vault handlers.rs parse_query_with_decrypt_audit_failure_emits_fail_event:
    # `doc_id=a&doc_id=b` is refused (INVALID_QUERY with the actix text)
    ((3, (1, False, DECRYPT_STREAM, b"doc_id=a&doc_id=b")),
     "D ERR " + "Query deserialize error: duplicate field `doc_id`".encode().hex()),
    # Rust 1.99.1 num tests (library/coretests/tests/num/mod.rs test_from_str style):
    ((2, b""), "S 1:0 1:0 1:0 1:0 1:0 1:0 1:0 1:0 2"),
    ((2, b"%2D"), "S 2:0 2:0 2:0 2:0 2:0 2:0 2:0 2:0 2"),
    ((2, b"%2D128"), "S 2:0 2:0 2:0 2:0 0:-128 0:-128 0:-128 0:-128 2"),
    ((2, b"18446744073709551616"), "S 3:0 3:0 3:0 3:0 3:0 3:0 3:0 3:0 2"),
    ((2, b"true"), "S 2:0 2:0 2:0 2:0 2:0 2:0 2:0 2:0 1"),
    # operator-gateway i18n.rs gateway_preserves_header_order_and_treats_wildcard_as_english
    ((5, (False, b"", b"ja;q=0.9, niu;q=0.9")), "L 2 2 0"),
    ((5, (False, b"", b"de, niu-NU;q=0.001, ja;q=0")), None),
    ((5, (False, b"", b"en;q=0, *;q=0.9, ja;q=0.1")), None),
    ((5, (False, b"", b"de, niu;q=0, ja;q=0")), None),
    ((5, (False, b"", b"niu;q=0.999, JA-jp")), None),
]

# Expected gateway results (i18n.rs) and FI results (locale.rs
# negotiates_supported_languages_for_anonymous_requests): code 0 en, 1 niu, 2 ja.
GATEWAY_EXPECT = [
    (b"ja;q=0.9, niu;q=0.9", 2), (b"de, niu-NU;q=0.001, ja;q=0", 1),
    (b"en;q=0, *;q=0.9, ja;q=0.1", 0), (b"de, niu;q=0, ja;q=0", 0), (b"niu;q=0.999, JA-jp", 2),
]
FI_EXPECT = [
    (b"niu-NU", b"ja", 1), (b"JA-jp", b"en", 2), (b"fr", b"ja;q=0.4, niu-NU;q=0.9", 1),
    (b"niu-", b"ja", 2), (None, b"ja;q=0.8, niu;q=0.8", 2), (None, b"de, niu;q=0, ja;q=0.2", 2),
    (None, b"en;q=0, *;q=0.9, ja;q=0.1", 1), (None, b"zh, *;q=0.1", 0), (None, b"de", 0), (None, b"", 0),
]


def validate_reference():
    bad = 0
    for (mode, d), want in KNOWN:
        got = ref_line(mode, d)
        if want is not None and got != want:
            print("reference disagrees with a known answer:", mode, d, got, want)
            bad += 1
    for v, want in GATEWAY_EXPECT:
        if model_gateway(v) != want:
            print("reference gateway disagrees:", v)
            bad += 1
    for sel, v, want in FI_EXPECT:
        s = model_tag(sel) if sel is not None else 0
        if model_fi(s, v) != want:
            print("reference FI disagrees:", sel, v)
            bad += 1
    # from_utf8_lossy against Python's decoder on fixed byte patterns (both follow the
    # Unicode "maximal subpart" practice).
    for pat in [b"\xff", b"\xe2\x82", b"\xf0\x80\x80", b"\xed\xa0\x80", b"\xf4\x90\x80\x80", b"a\xc3",
                b"\xc0\xaf", b"\xe0\x80\xaf", b"\xf0\x9f\x98", b"\xf0\x9f\x98\x80"]:
        if from_utf8_lossy(pat) != pat.decode("utf-8", "replace").encode():
            print("lossy model disagrees with Python on", pat)
            bad += 1
    return bad


# ---------------------------------------------------------------------------------------
# Corpus
# ---------------------------------------------------------------------------------------

PIECES = [b"a", b"b", b"=", b"&", b"+", b"%", b"%2", b"%41", b"%4", b"%zz", b"%2B", b"%2b", b"%26",
          b"%3D", b"%25", b";", b"#", b"?", b"%C3%A9", b"%E2%82", b"%FF", b"%F0%9F%98%80", b"\xc3\xa9",
          b"\xff", b"\xe2\x82", b" ", b"\t", b"0", b"9", b"limit", b"cursor", b"%00", b"%7F", b"%80"]


def random_query(rng, maxlen=40):
    return b"".join(rng.choice(PIECES) for _ in range(rng.randint(0, maxlen)))[:400]


NUM_PIECES = [b"0", b"1", b"2", b"5", b"9", b"%30", b"%39", b"%2B", b"%2D", b"+", b"-", b"%2b", b"%2d",
              b" ", b"a", b"%", b"%FF", b"\xc3\xa9", b"e", b".", b"_", b"%3", b"0x"]
BOUNDS = ["255", "256", "65535", "65536", "4294967295", "4294967296", "18446744073709551615",
          "18446744073709551616", "127", "128", "32767", "32768", "2147483647", "2147483648",
          "9223372036854775807", "9223372036854775808", "99999999999999999999999"]


def random_number(rng):
    r = rng.random()
    if r < 0.35:
        b = rng.choice(BOUNDS)
        sign = rng.choice(["", "", "%2D", "%2B", "-", "+", "%2d"])
        tail = rng.choice(["", "", "", "0", "x", "%FF", " "])
        lead = rng.choice(["", "", "0", "00"])
        return (sign + lead + b + tail).encode()
    if r < 0.45:
        return rng.choice([b"true", b"false", b"True", b"tru%65", b"%74rue", b"fals", b"false ", b"1", b"",
                           b"t", b"FALSE", b"tr%75e", b"tru+e"])
    return b"".join(rng.choice(NUM_PIECES) for _ in range(rng.randint(0, 25)))


def enc_variant(rng, text):
    """A spelling of `text` that decodes to it (random percent-escapes, `+` for space)."""
    out = bytearray()
    for c in text.encode():
        r = rng.random()
        if c == 0x20 and r < 0.5:
            out += b"+"
        elif r < 0.15 or c in b"&=+%#":
            out += b"%%%02X" % c if rng.random() < 0.5 else b"%%%02x" % c
        else:
            out.append(c)
    return bytes(out)


def random_value(rng, kind, variants):
    r = rng.random()
    if kind == 0:
        if r < 0.1:
            return b""
        return random_query(rng, 6).replace(b"&", b"").replace(b"=", b"%3D")
    if kind in (1, 2, 3, 4, 5, 6):
        return random_number(rng).replace(b"&", b"")
    # enum
    if variants and r < 0.6:
        return enc_variant(rng, rng.choice(variants))
    if variants and r < 0.75:
        v = rng.choice(variants)
        return enc_variant(rng, rng.choice([v.lower(), v + "X", v[:-1], " " + v, v.title()]))
    return random_query(rng, 5).replace(b"&", b"").replace(b"=", b"")


def random_schema(rng):
    n = rng.randint(0, 6)
    pool = ["a", "b", "c", "id", "limit", "cursor", "status", "x_y", "Ab", "from", "to", "q"]
    names = rng.sample(pool, n)
    fields = []
    for name in names:
        kind = rng.choice([0, 0, 1, 2, 3, 4, 5, 6, 7])
        variants = rng.sample(["A", "B", "C", "PENDING", "DONE", "x"], rng.randint(0, 4)) if kind == 7 else []
        fields.append(S(name, kind, rng.random() < 0.6, variants))
    return rng.choice([0, 1, 2]), rng.random() < 0.4, fields


def random_typed_input(rng, fields):
    names = [f[0] for f in fields]
    parts = []
    for _ in range(rng.randint(0, 7)):
        r = rng.random()
        if names and r < 0.7:
            i = rng.randrange(len(names))
            key = enc_variant(rng, names[i]) if rng.random() < 0.85 else enc_variant(rng, rng.choice(
                [names[i].upper(), names[i] + "s", " " + names[i], names[i] + "\u00e9"]))
            val = random_value(rng, fields[i][1], fields[i][3])
        elif r < 0.85:
            key = enc_variant(rng, rng.choice(["unknown", "x", "LIMIT", "", "é", "a b"]))
            val = random_query(rng, 4).replace(b"&", b"")
        else:
            parts.append(rng.choice([b"", b"&", b"=", b"==", b"%FF", b"+"]))
            continue
        if rng.random() < 0.1:
            parts.append(key)
        else:
            parts.append(key + b"=" + val)
    return b"&".join(parts)


LANG_ITEMS = [b"en", b"EN", b"en-US", b"niu", b"niu-NU", b"NIU", b"ja", b"ja-JP", b"JA-jp", b"*", b"de",
              b"fr-CH", b"zh-Hant-TW", b"i-klingon", b"x-private", b"en-", b"n1u", b"", b"ja;", b"*-x",
              b"en-GB-oed", b"ja\xc3\xa9", b"qaa", b"sgn-BE-FR"]
QVALS = [b"", b";q=1", b";q=0", b";q=0.5", b";q=0.9", b";q=0.999", b";q=0.001", b";Q=0.8", b"; q=0.7",
         b";q=0.251", b";q=0.253", b";q=1.0", b";q=1.001", b";q=-0", b";q=.5", b";q=1e-1", b";q=nan",
         b";q=0.1234", b";q=", b";x=1", b"; q = 0.5", b";q=0.5;q=0.4", b";q=+0.3", b";q=5e-1"]


def random_language_value(rng):
    items = []
    for _ in range(rng.randint(0, 6)):
        items.append(rng.choice(LANG_ITEMS) + rng.choice(QVALS))
    sep = rng.choice([b", ", b",", b" , ", b",,", b"\t,"])
    v = sep.join(items)
    if rng.random() < 0.05:
        v += rng.choice([b"\x01", b"\x7f", b"\xc3\xa9", b"\n"])
    return v


def corpus(rng, quick):
    recs = []
    scale = 1 if quick else 10
    # Known answers first.
    for (mode, d), _ in KNOWN:
        recs.append((mode, d))
    # Mode 1: pairs.
    for _ in range(3000 * scale):
        recs.append((1, random_query(rng)))
    for b in range(256):
        recs.append((1, b"k=" + bytes([b]) + b"&" + bytes([b]) + b"=v"))
        recs.append((1, b"%" + b"%02X" % b + b"=%" + b"%02x" % b))
    recs.append((1, b"a=" + b"x" * (MAX_INPUT - 2)))      # exactly MAX_INPUT
    recs.append((1, b"a=" + b"x" * (MAX_INPUT - 1)))      # one over
    recs.append((1, b"&" * MAX_INPUT))
    # Mode 2: scalars.
    for _ in range(3000 * scale):
        recs.append((2, random_number(rng)))
    for b in BOUNDS:
        for sign in ["", "%2D", "%2B", "-", "+"]:
            recs.append((2, (sign + b).encode()))
    # Mode 3: the service structs and random schemas.
    for (_, frame, deny, fields) in SCHEMAS:
        for _ in range(300 * scale):
            recs.append((3, (frame, deny, fields, random_typed_input(rng, fields))))
        for fr in (0, 1, 2):
            recs.append((3, (fr, deny, fields, b"")))
    for _ in range(3000 * scale):
        frame, deny, fields = random_schema(rng)
        recs.append((3, (frame, deny, fields, random_typed_input(rng, fields))))
    recs.append((3, (1, False, AUDIT_QUERY, b"limit=" + b"9" * (MAX_INPUT))))
    # Mode 5: Accept-Language.
    for _ in range(3000 * scale):
        sel = rng.choice([None, None, b"en", b"niu-NU", b" ja ", b"fr", b"niu-", b"JA", "\u3000ja".encode(), b"*", b""])
        recs.append((5, (sel is not None, sel or b"", random_language_value(rng))))
    for v, _ in GATEWAY_EXPECT:
        recs.append((5, (False, b"", v)))
    for sel, v, _ in FI_EXPECT:
        recs.append((5, (sel is not None, sel or b"", v)))
    return recs


def encode_records(recs):
    out = bytearray()
    for mode, d in recs:
        w = wire(mode, d)
        assert len(w) < (1 << 24)
        out += bytes([mode]) + len(w).to_bytes(3, "big") + w
    return bytes(out)


def second_opinion(recs):
    """Python's parse_qsl on ASCII inputs of mode 1 (it follows the same WHATWG rule)."""
    bad = 0
    checked = 0
    for mode, d in recs:
        if mode != 1 or len(d) > MAX_INPUT or any(b >= 128 for b in d):
            continue
        checked += 1
        py = urllib.parse.parse_qsl(d.decode("ascii"), keep_blank_values=True, errors="replace")
        ours = [(form_decode(d[ks:ke]).decode(), form_decode(d[vs:ve]).decode())
                for (ks, ke, vs, ve) in form_pairs(d)]
        if py != ours:
            bad += 1
            if bad <= 5:
                print("parse_qsl differs:", d, py, ours)
    return checked, bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--seed", type=int, default=20261219)
    ap.add_argument("--show", type=int, default=10)
    args = ap.parse_args()
    if not os.path.exists(BINARY):
        sys.exit("build the harness first: $K --package conformance build")
    ref_bad = validate_reference()
    print("reference vs known answers: %d disagreements" % ref_bad)
    rng = random.Random(args.seed)
    recs = corpus(rng, args.quick)
    checked, py_bad = second_opinion(recs)
    print("parse_qsl second opinion: %d ASCII bodies, %d differ" % (checked, py_bad))
    mismatches = 0
    counts = {}
    batch = 20000
    for i in range(0, len(recs), batch):
        part = recs[i:i + batch]
        p = subprocess.run([BINARY], input=encode_records(part), capture_output=True)
        lines = p.stdout.decode("ascii", "replace").split("\n")
        if p.returncode != 0:
            print("harness exit code", p.returncode, p.stderr[:400])
            mismatches += 1
        for k, (mode, d) in enumerate(part):
            got = lines[k] if k < len(lines) else "<missing>"
            want = ref_line(mode, d)
            counts[mode] = counts.get(mode, 0) + 1
            if got != want:
                mismatches += 1
                if mismatches <= args.show:
                    print("MISMATCH mode %d input %r\n  got  %s\n  want %s" % (mode, d if mode != 1 or len(d) < 200 else d[:200], got[:300], want[:300]))
    total = sum(counts.values())
    print("records: %d (%s), mismatches: %d" % (total, ", ".join("mode %d: %d" % kv for kv in sorted(counts.items())), mismatches))
    sys.exit(1 if (mismatches or ref_bad or py_bad) else 0)


if __name__ == "__main__":
    main()
