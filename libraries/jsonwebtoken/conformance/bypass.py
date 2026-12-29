#!/usr/bin/env python3
"""Bypass tests for `decode`'s `Ok` (NOTES.md "Decode's Ok by construction").

Two parts:

1. Compile-fail cases. Each writes a one-module package under
   <package>/target/bypass/<case>/ that links this jsonwebtoken by path and
   tries an obvious way to obtain a `Decoded`, a `jwt_sig::Verified` or a
   `jwt_claims::Passed` without the checks: build one with a struct literal,
   change a private field, call a private constructor. `kamotsu check` must
   refuse each with the expected error, and only that error. A control case
   that uses the public API the honest way must pass, so the refusals are
   due to the bypass alone. Then what a hostile consumer would try next: its
   own decode look-alike that calls the public verifier, skips the claims
   and hands on a struct of the same name and fields (E0500, two types); a
   Verified and a Passed obtained honestly for two different tokens and
   combined (E0332: only jwt_verify's private functions take both); struct
   patterns that read a private field (E0333). Last, how a service states
   "a token that verified" in its own contract (a function taking
   jwt_verify::Decoded, with decode's claim facts as preconditions): it
   passes as a private function and is refused by the example policy as a
   public one (no module but jwt_verify can write a Decoded example).

2. Call-site enumeration over this package's sources: where the three
   records are built, and who calls the functions that build them, must be
   exactly the expected list (a new construction site or caller fails the
   test until it is reviewed and added here).

Usage: python3.12 -B conformance/bypass.py --kamotsu <kamotsu> [--package <dir>]
Exit status 0 when every case behaves as expected.
"""

import argparse
import os
import re
import subprocess
import sys

MANIFEST = """[package]
name = "{name}"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false

[dependencies]
jsonwebtoken = {{ path = "{jwt}" }}
serde_json = {{ path = "{jwt}/../serde_json" }}

[capabilities]
alloc = true

[library]
modules = ["evil"]
"""

# The honest use: every call is public, nothing is forged.
VALIDATION = """Validation {
    require_exp: true, require_nbf: false, require_sub: false, require_iss: false, require_aud: false,
    leeway: 60, reject_tokens_expiring_in_less_than: 0, validate_exp: true, validate_nbf: false,
    validate_aud: true, has_iss: false, has_aud: false, has_sub: false,
}"""

CONTROL_SPEC = """use jwt_claims::Validation;

pub fn control(data: &[u8], v: Validation) -> u8
    ensures result != 0;

example control(b"{\\"exp\\":100}", """ + VALIDATION + """) == 14;
example control(b"{\\"exp\\":100}", """ + VALIDATION + """) != 0;

pub fn read_decoded(token: &[u8], key: &[u8], v: Validation) -> u8
    ensures result == 12 || result == 200;

example read_decoded(b"e30.e30", [0u8; 32], """ + VALIDATION + """) == 200;
example read_decoded(b"e30.e30", [0u8; 32], """ + VALIDATION + """) != 7;
"""

CONTROL_BODY = """pub fn control(data: &[u8], v: Validation) -> u8 {
    let p = jwt_claims::passed(&data, v, b"", b"", b"", 0);
    let s = jwt_sig::refused(14);
    let n = jwt_claims::len_of(p);
    let w = jwt_claims::view_of(p);
    let a = jwt_sig::code_of(s);
    let b = jwt_claims::code_of(p);
    if n > 1048576 || w.exp_state > 2 {
        return 3;
    }
    if b == 0 {
        return a;
    }
    b
}

pub fn read_decoded(token: &[u8], key: &[u8], v: Validation) -> u8 {
    let mut hb = [0u8; 64];
    let mut pb = [0u8; 64];
    let allowed = [12u8];
    let r = jwt_verify::decode(&token, &mut hb, &mut pb, 4, &key, b"", &allowed, v, b"", b"", b"", 0);
    match r {
        Ok(d) => d.alg,
        Err(_) => 200,
    }
}
"""

ALL_FIELDS = ("alg: 12, typ_start: 0, typ_end: 0, kid_start: 0, kid_end: 0, header_len: 0, "
              "payload_len: 0, allowed_index: 0, exp_state: 0, exp: 0, nbf_state: 0, nbf: 0, "
              "sub_state: 0, iss_state: 0, aud_state: 0")

PASSED_FIELDS = ("code: 0, payload_len: 0, exp_state: 2, exp: 18446744073709551615, nbf_state: 0, "
                 "nbf: 0, sub_state: 0, sub_start: 0, sub_end: 0, iss_state: 0, iss_multiple: false, "
                 "iss_start: 0, iss_end: 0, aud_state: 0, aud_multiple: false, aud_start: 0, aud_end: 0")

SERVICE_SESSION = """pub fn session(token: &[u8], key: &[u8], v: Validation, now: u64) -> u8 {
    let mut hb = [0u8; 64];
    let mut pb = [0u8; 64];
    let allowed = [12u8];
    let r = jwt_verify::decode(&token, &mut hb, &mut pb, 4, &key, b"", &allowed, v, b"", b"", b"", now);
    match r {
        Ok(d) => authorize(d, v, now),
        Err(_) => 200,
    }
}
"""

AUTHORIZE_CONTRACT = """/// `d` comes from jwt_verify::decode under `v` at `now` (a Decoded exists only on its Ok path).
PUBfn authorize(d: jwt_verify::Decoded, v: Validation, now: u64) -> u8
    requires jwt_verify::states_ok(d, v) && jwt_verify::times_ok(d, v, now) && jwt_verify::spans_ok(d)
    ensures result == d.alg"""

# Private: contract and body together in the module.
SERVICE_AUTHORIZE = AUTHORIZE_CONTRACT + "\n{\n    d.alg\n}\n"
# Public: the body here, the contract in the spec (EXTRA_SPEC).
SERVICE_AUTHORIZE_PUB = "pub fn authorize(d: jwt_verify::Decoded, v: Validation, now: u64) -> u8 {\n    d.alg\n}\n"

SERVICE_SPEC = """
pub fn session(token: &[u8], key: &[u8], v: Validation, now: u64) -> u8
    ensures result == 12 || result == 200;

example session(b"e30.e30", [0u8; 32], """ + VALIDATION + """, 0) == 200;
example session(b"e30.e30", [0u8; 32], """ + VALIDATION + """, 0) != 7;
"""

# (name, function body added to the control module, expected code, text the
# error must contain); code "PASS": the case must pass check.
CASES = [
    ("forge_verified",
     "pub fn evil() -> u8 {\n    let s = jwt_sig::Verified { code: 0, alg: 12, family: 4, message_len: 0 };\n"
     "    jwt_sig::code_of(s)\n}\n",
     "E0333", "of `jwt_sig::Verified` is private to its module"),
    ("forge_passed",
     "pub fn evil() -> u8 {\n    let p = jwt_claims::Passed { " + PASSED_FIELDS + " };\n"
     "    jwt_claims::code_of(p)\n}\n",
     "E0333", "of `jwt_claims::Passed` is private to its module"),
    ("forge_decoded",
     "pub fn evil() -> u8 {\n    let d = jwt_verify::Decoded { " + ALL_FIELDS + ", sealed: true };\n"
     "    d.alg\n}\n",
     "E0333", "field `sealed` of `jwt_verify::Decoded` is private to its module"),
    ("forge_decoded_unsealed",
     "pub fn evil() -> u8 {\n    let d = jwt_verify::Decoded { " + ALL_FIELDS + " };\n"
     "    d.alg\n}\n",
     "E0506", "missing field `sealed`"),
    ("mutate_verified",
     "pub fn evil() -> u8 {\n    let mut s = jwt_sig::refused(2);\n    s.code = 0;\n"
     "    jwt_sig::code_of(s)\n}\n",
     "E0333", "field `code` of `jwt_sig::Verified` is private to its module"),
    ("mutate_passed",
     "pub fn evil() -> u8 {\n    let mut p = jwt_claims::refused(5);\n    p.code = 0;\n"
     "    jwt_claims::code_of(p)\n}\n",
     "E0333", "field `code` of `jwt_claims::Passed` is private to its module"),
    ("read_private",
     "pub fn evil() -> u8 {\n    let s = jwt_sig::refused(2);\n    s.code\n}\n",
     "E0333", "field `code` of `jwt_sig::Verified` is private to its module"),
    ("call_decoded_result",
     "pub fn evil(v: Validation) -> u8 {\n    let allowed = [12u8];\n"
     "    let r = jwt_verify::decoded_result(&allowed, 4, v, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, "
     "jwt_sig::refused(0), jwt_claims::refused(0));\n"
     "    match r {\n        Ok(d) => d.alg,\n        Err(e) => e,\n    }\n}\n",
     "E0332", "`jwt_verify::decoded_result` is private to module `jwt_verify`"),
    ("call_assemble",
     "pub fn evil(v: Validation) -> u8 {\n    let allowed = [12u8];\n"
     "    let r = jwt_verify::assemble(&allowed, 4, v, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, "
     "jwt_sig::refused(0), jwt_claims::refused(0));\n"
     "    match r {\n        Ok(d) => d.alg,\n        Err(e) => e,\n    }\n}\n",
     "E0332", "`jwt_verify::assemble` is private to module `jwt_verify`"),
    ("call_accept",
     "pub fn evil(data: &[u8], v: Validation) -> u8 {\n"
     "    let parsed = json_scan::parse(&data, json_scan::SERDE_DEPTH, data.len());\n"
     "    match parsed {\n        Ok(root) => {\n"
     "            let viewed = jwt_claims::claims_view(&data, root);\n"
     "            match viewed {\n                Ok(c) => {\n"
     "                    let p = jwt_claims::accept(&data, c, v, b\"\", b\"\", b\"\", 0);\n"
     "                    jwt_claims::code_of(p)\n                }\n"
     "                Err(_) => 15,\n            }\n        }\n        Err(_) => 15,\n    }\n}\n",
     "E0332", "`jwt_claims::accept` is private to module `jwt_claims`"),
    ("call_check_signature",
     "pub fn evil(token: &[u8]) -> u8 {\n"
     "    let s = jwt_verify::check_signature(&token, 0, 12, 4, b\"\", b\"\");\n"
     "    jwt_sig::code_of(s)\n}\n",
     "E0332", "`jwt_verify::check_signature` is private to module `jwt_verify`"),
    # Hostile consumer, case 1: its own decode look-alike. It calls the public
    # verifier (jwt_sig::verified), skips the claim decision, builds its own
    # struct with the same public fields and the same name, and tries to hand
    # it on as jwt_verify::Decoded. Refused by the type checker: two structs
    # of the same shape and name in different modules are different types.
    ("lookalike_decode",
     "pub fn evil(token: &[u8], key: &[u8], signature: &[u8]) -> Result<jwt_verify::Decoded, u8> {\n"
     "    let s = jwt_sig::verified(12, 4, &key, b\"\", &token, &signature);\n"
     "    if jwt_sig::code_of(s) != 0 {\n        return Err(2);\n    }\n"
     "    let d = Decoded { " + ALL_FIELDS + " };\n"
     "    Ok(d)\n}\n",
     "E0500", "mismatched types: expected `Decoded`, found `Decoded`"),
    # The same look-alike handed to a consumer function that takes the
    # library's type (how a route handler would accept "a decoded token").
    ("lookalike_argument",
     "pub fn authorize(d: jwt_verify::Decoded) -> u8 {\n    d.alg\n}\n\n"
     "pub fn evil(token: &[u8], key: &[u8], signature: &[u8]) -> u8 {\n"
     "    let s = jwt_sig::verified(12, 4, &key, b\"\", &token, &signature);\n"
     "    if jwt_sig::code_of(s) != 0 {\n        return 2;\n    }\n"
     "    let d = Decoded { " + ALL_FIELDS + " };\n"
     "    authorize(d)\n}\n",
     "E0500", "mismatched types: expected `Decoded`, found `Decoded`"),
    # Hostile consumer, case 2: a Verified honestly obtained for token A's
    # signing input and a Passed honestly obtained for token B's payload,
    # combined. The only functions that take the two witnesses and give a
    # Decoded are jwt_verify's private decoded_result and assemble, so the
    # combination is refused by visibility (E0332), not by the witnesses'
    # contents: nothing in Verified or Passed names the bytes they were
    # decided on (NOTES.md "For services").
    ("mix_tokens",
     "pub fn evil(input_a: &[u8], signature_a: &[u8], payload_b: &[u8], key: &[u8], v: Validation) -> u8 {\n"
     "    let s = jwt_sig::verified(12, 4, &key, b\"\", &input_a, &signature_a);\n"
     "    let p = jwt_claims::passed(&payload_b, v, b\"\", b\"\", b\"\", 0);\n"
     "    let allowed = [12u8];\n"
     "    let r = jwt_verify::decoded_result(&allowed, 4, v, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, s, p);\n"
     "    match r {\n        Ok(d) => d.alg,\n        Err(e) => e,\n    }\n}\n",
     "E0332", "`jwt_verify::decoded_result` is private to module `jwt_verify`"),
    # Hostile consumer, case 3: a struct pattern that reads the private field
    # of a Decoded obtained honestly from decode.
    ("pattern_private_let",
     "pub fn evil(token: &[u8], key: &[u8], v: Validation) -> u8 {\n"
     "    let mut hb = [0u8; 64];\n    let mut pb = [0u8; 64];\n    let allowed = [12u8];\n"
     "    let r = jwt_verify::decode(&token, &mut hb, &mut pb, 4, &key, b\"\", &allowed, v, b\"\", b\"\", b\"\", 0);\n"
     "    match r {\n"
     "        Ok(jwt_verify::Decoded { sealed: s, .. }) => {\n"
     "            if s {\n                return 1;\n            }\n            0\n        }\n"
     "        Err(e) => e,\n    }\n}\n",
     "E0333", "field `sealed` of `jwt_verify::Decoded` is private to its module"),
    # The same through a pattern on the private witness Verified.
    ("pattern_private_verified",
     "pub fn evil() -> u8 {\n    let s = jwt_sig::refused(2);\n"
     "    match s {\n        jwt_sig::Verified { code: c, .. } => c,\n    }\n}\n",
     "E0333", "field `code` of `jwt_sig::Verified` is private to its module"),
    # How a service states "a token that verified" (NOTES.md "For services"):
    # a function that takes the library's Decoded, with decode's claim facts
    # as preconditions. Kept private: it must pass.
    ("service_contract",
     SERVICE_SESSION + "\n" + SERVICE_AUTHORIZE.replace("PUB", ""),
     "PASS", "check passed"),
    # The same function made public: the policy wants proved examples for a
    # public function, and an example needs a Decoded value, which no module
    # but jwt_verify can write (and an example cannot call decode). Refused
    # by the policy: O0913, then O0914 and K0208 (code None: the count is not
    # checked; the code is part of the text).
    ("service_contract_pub",
     SERVICE_SESSION + "\n" + SERVICE_AUTHORIZE_PUB,
     None, "error[O0913]: policy refusal: `evil::authorize` has 0 proved positive example(s)"),
]

# Declarations a case adds to its module's spec (the look-alike struct).
LOOKALIKE = """
pub struct Decoded {
    pub alg: u8,
    pub typ_start: usize,
    pub typ_end: usize,
    pub kid_start: usize,
    pub kid_end: usize,
    pub header_len: usize,
    pub payload_len: usize,
    pub allowed_index: usize,
    pub exp_state: u8,
    pub exp: u64,
    pub nbf_state: u8,
    pub nbf: u64,
    pub sub_state: u8,
    pub iss_state: u8,
    pub aud_state: u8,
}
"""
EXTRA_SPEC = {
    "lookalike_decode": LOOKALIKE,
    "lookalike_argument": LOOKALIKE + "\npub fn authorize(d: jwt_verify::Decoded) -> u8\n    ensures true;\n",
    "service_contract": SERVICE_SPEC,
    "service_contract_pub": SERVICE_SPEC + "\n" + AUTHORIZE_CONTRACT.replace("PUB", "pub ") + ";\n",
}
# Cases whose EXTRA_SPEC declares every public function itself.
NO_AUTO_SIG = {"service_contract", "service_contract_pub"}

# Where each record may be built (file, enclosing function), and who may
# call the functions that build or hand them on.
LITERALS = {
    "Decoded": [("jwt_verify.mkt", "assemble")],
    "Verified": [("jwt_sig.mkt", "verified"), ("jwt_sig.mkt", "verified_prepared"), ("jwt_sig.mkt", "refused")],
    "Passed": [("jwt_claims.mkt", "accept"), ("jwt_claims.mkt", "refused")],
}
CALLS = {
    r"\bassemble\(": [("jwt_verify.mkt", "decoded_result")],
    r"\bdecoded_result\(": [("jwt_verify.mkt", "decode"), ("jwt_verify.mkt", "decode_prepared")],
    r"\bjwt_sig::verified\(": [("jwt_verify.mkt", "check_signature")],
    r"\bjwt_claims::passed\(": [("jwt_verify.mkt", "check_payload")],
    r"\baccept\(": [("jwt_claims.mkt", "passed")],
    r"\bcheck_signature\(": [("jwt_verify.mkt", "decode")],
    r"\bcheck_payload\(": [("jwt_verify.mkt", "decode"), ("jwt_verify.mkt", "decode_prepared")],
    r"\bcheck_prepared\(": [("jwt_verify.mkt", "decode_prepared")],
    r"\bjwt_sig::verified_prepared\(": [("jwt_verify.mkt", "check_prepared")],
    r"(?<!:)\bverify_prepared\(": [("jwt_sig.mkt", "verified_prepared")],
    r"\bed25519_dalek::verify_prepared\(": [("jwt_sig.mkt", "verify_prepared")],
}
SPEC_OWNER = {"Decoded": "jwt_verify.spec.mkt", "Verified": "jwt_sig.spec.mkt", "Passed": "jwt_claims.spec.mkt"}
FN_RE = re.compile(r"^(?:pub )?fn (\w+)\(")


def strip_comment(line):
    i = line.find("//")
    return line if i < 0 else line[:i]


def enclosing_fn(lines, k):
    for j in range(k, -1, -1):
        m = FN_RE.match(lines[j])
        if m:
            return m.group(1)
    return None


def enumerate_sites(src):
    problems = []
    report = []
    files = sorted(f for f in os.listdir(src) if f.endswith(".mkt"))
    for rec, allowed in LITERALS.items():
        lit = re.compile(r"\b" + rec + r"\s*\{")
        found = []
        for f in files:
            lines = open(os.path.join(src, f)).read().split("\n")
            spec = f.endswith(".spec.mkt") or f.endswith(".proof.mkt")
            for k, line in enumerate(lines):
                code = strip_comment(line)
                if not lit.search(code) or code.startswith("pub struct"):
                    continue
                if FN_RE.match(code) or re.search(r"->\s*" + rec + r"\s*\{", code):
                    continue  # a return type, not a literal
                if spec:
                    # Only inside an example of the owning module's spec.
                    head = next((lines[j] for j in range(k, -1, -1)
                                 if lines[j] and not lines[j][0].isspace() and lines[j][0] not in "})"), "")
                    if f != SPEC_OWNER[rec] or not head.startswith("example"):
                        problems.append("%s literal outside an example of %s: %s:%d" % (rec, SPEC_OWNER[rec], f, k + 1))
                    continue
                found.append((f, enclosing_fn(lines, k)))
        report.append("%s built in: %s" % (rec, ", ".join("%s %s" % x for x in found)))
        if sorted(found) != sorted(allowed):
            problems.append("%s built in %s, expected %s" % (rec, found, allowed))
    for pat, allowed in CALLS.items():
        rx = re.compile(pat)
        found = []
        for f in files:
            if f.endswith(".spec.mkt") or f.endswith(".proof.mkt"):
                continue
            lines = open(os.path.join(src, f)).read().split("\n")
            for k, line in enumerate(lines):
                code = strip_comment(line)
                if rx.search(code) and not FN_RE.match(code):
                    found.append((f, enclosing_fn(lines, k)))
        report.append("%s called in: %s" % (pat, ", ".join("%s %s" % x for x in found)))
        if sorted(found) != sorted(allowed):
            problems.append("%s called in %s, expected %s" % (pat, found, allowed))
    # decode: the signature decision, then the claim decision, each refused
    # unless OK, before decoded_result.
    lines = open(os.path.join(src, "jwt_verify.mkt")).read().split("\n")
    start = next(k for k, l in enumerate(lines) if l.startswith("pub fn decode("))
    end = next(k for k in range(start, len(lines)) if lines[k] == "}")
    body = "\n".join(strip_comment(l) for l in lines[start:end])
    # Both decisions must read the same `token` and the same segment bounds of
    # the header just parsed (a textual tie: the witnesses do not record the
    # bytes, see NOTES.md "For services").
    order = [
        r"let sig = check_signature\(&token, h\.payload_end, h\.alg, family, &key, &exponent\);",
        r"let sc = jwt_sig::code_of\(sig\);\s*if sc != jwt_alg::OK \{\s*return Err\(sc\);\s*\}",
        r"let claims = check_payload\(&token, h\.header_end \+ 1, h\.payload_end, ",
        r"let cc = jwt_claims::code_of\(claims\);\s*if cc != jwt_alg::OK \{\s*return Err\(cc\);\s*\}",
        r"decoded_result\(",
    ]
    pos = 0
    for o in order:
        m = re.compile(o).search(body, pos)
        if not m:
            problems.append("decode: expected, in order: %s" % o)
            break
        pos = m.end()
    report.append("decode order: " + ("as expected" if pos else "NOT as expected"))
    # Compare whole function bodies, including each refusal and its order.
    # Only the explicit EdDSA dispatch and additional table argument differ.
    def function_body(path, name):
        with open(os.path.join(src, path)) as source:
            text = source.read()
        matches = list(re.finditer(r"^(?:pub )?fn " + name + r"\(", text, re.M))
        if len(matches) != 1:
            raise ValueError("expected exactly one " + name)
        start = text.index("{", matches[0].start())
        return text[start:text.index("\n}", start) + 2]

    def compare_body(path, ordinary, prepared, old, new):
        expected = function_body(path, ordinary)
        actual = function_body(path, prepared)
        if expected.count(old) != 1 or expected.replace(old, new) != actual:
            problems.append(prepared + ": unexpected divergence from " + ordinary)
        else:
            report.append(prepared + ": checked against " + ordinary)

    compare_body("jwt_verify.mkt", "decode", "decode_prepared",
                 "check_signature(&token, h.payload_end, h.alg, family, &key, &exponent)",
                 "check_prepared(&p, &token, h.payload_end, h.alg, family, &key)")
    compare_body("jwt_verify.mkt", "check_signature", "check_prepared",
                 "jwt_sig::verified(alg, family, &key, &exponent,",
                 "jwt_sig::verified_prepared(&p, alg, family, &key,")
    compare_body("jwt_sig.mkt", "verify_eddsa", "verify_prepared",
                 "ed25519_dalek::verify_strict(&k, &sg, &message)",
                 "ed25519_dalek::verify_prepared(&p, &k, &sg, &message)")
    compare_body("jwt_sig.mkt", "verified", "verified_prepared",
                 "let ok = verify_signature(alg, family, &key, &exponent, &message, &signature);",
                 """if alg != jwt_alg::EDDSA || jwt_alg::family(alg) != family {
        return refused(jwt_alg::INVALID_SIGNATURE);
    }
    let ok = verify_prepared(&p, &key, &message, &signature);""")
    return report, problems


def run_case(kamotsu, root, jwt, name, body, cache):
    d = os.path.join(root, name)
    os.makedirs(os.path.join(d, "src"), exist_ok=True)
    rel = os.path.relpath(jwt, d)
    open(os.path.join(d, "Kamotsu.toml"), "w").write(MANIFEST.format(name="bypass_" + name, jwt=rel))
    spec = CONTROL_SPEC + EXTRA_SPEC.get(name, "")
    if body and name not in NO_AUTO_SIG:
        # The last `pub fn` of the body is the case's entry point (earlier
        # ones, if any, are declared in EXTRA_SPEC).
        sig = body[body.rfind("pub fn "):].split("{", 1)[0].strip()
        spec += "\n" + sig + "\n    ensures true;\n"
    open(os.path.join(d, "src", "evil.spec.mkt"), "w").write(spec)
    open(os.path.join(d, "src", "evil.mkt"), "w").write(CONTROL_BODY + "\n" + body)
    env = dict(os.environ, XDG_CACHE_HOME=cache)
    p = subprocess.run([kamotsu, "--package", d, "check"], capture_output=True, text=True, env=env, timeout=1800)
    out = p.stdout + p.stderr
    open(os.path.join(d, "check.log"), "w").write(out)
    return p.returncode, out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kamotsu", required=True)
    ap.add_argument("--package", default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    ap.add_argument("--cache", default=None, help="witness store (default <package>/target/xdg-cache)")
    ap.add_argument("--only", default=None, help="comma-separated case names (the control always runs)")
    a = ap.parse_args()
    jwt = os.path.abspath(a.package)
    cache = os.path.abspath(a.cache) if a.cache else os.path.join(jwt, "target", "xdg-cache")
    root = os.path.join(jwt, "target", "bypass")
    failures = 0
    only = set(a.only.split(",")) if a.only else None

    report, problems = enumerate_sites(os.path.join(jwt, "src"))
    for r in report:
        print("sites  " + r)
    for p in problems:
        print("FAIL   " + p)
    failures += len(problems)

    rc, out = run_case(a.kamotsu, root, jwt, "control", "", cache)
    ok = rc == 0 and "check passed" in out
    print("%s control (honest use of the public API) %s" % ("ok    " if ok else "FAIL  ", "passes" if ok else "did not pass"))
    if not ok:
        failures += 1
        print(out[-2000:])
    for name, body, code, text in CASES:
        if only and name not in only:
            continue
        rc, out = run_case(a.kamotsu, root, jwt, name, body, cache)
        errors = [l for l in out.split("\n") if l.startswith("error[")]
        first = errors[0] if errors else ""
        if code == "PASS":
            good = rc == 0 and text in out
            print("%s %s passes: %s" % ("ok    " if good else "FAIL  ", name,
                                        "check passed" if good else (first or "exit %d" % rc)))
            if not good:
                failures += 1
            continue
        good = (rc != 0 and first and (code is None or first.startswith("error[%s]" % code)) and text in first
                and (code is None or len(errors) == 1))
        print("%s %s refused: %s (%d error%s)" % ("ok    " if good else "FAIL  ", name, first or "NOT REFUSED",
                                                 len(errors), "" if len(errors) == 1 else "s"))
        if not good:
            failures += 1
    print("bypass: %d case(s) failed" % failures if failures else "bypass: all cases as expected")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
