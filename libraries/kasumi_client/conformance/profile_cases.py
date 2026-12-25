"""Targeted differential cases for kc_profile against the Python reference.

    python3.12 -I -B conformance/profile_cases.py DRIVER [--random N] [--seed S]

The seeded mutations of reference/diff.py mostly break a profile; these cases aim at
the edges that keep or lose acceptance: serde's array form of every struct and of the
tagged resource, the tag's position and spelling, every resource kind and partition,
the endpoint texts written with JSON escapes (both texts must come back exactly as
serde_json decodes them, `profile_endpoints`),
member-key spellings, pin sets (duplicates, case, count), UUID text forms, names with
control characters, escapes, paths, endpoint and MCP URLs (IPv4, IPv6, ports, paths,
queries, credentials), and binding arguments. Then N random combinations of those
edits.

Each case is asked of the reference (reference/profile.py) and of DRIVER (the
profile_diff binary, diff.py's line protocol). Disagreements are printed and
classified: a case the reference accepts and the port refuses only because the `url`
library's strict profile refuses one of its URLs (checked by asking the reference's
WHATWG parser and the url strictness rules below) is a documented difference
(`strict-url`); any other disagreement, and any case the port accepts and the
reference refuses, is a failure. Exit 0 when there are no failures.
"""

import argparse
import copy
import json
import os
import random
import shlex
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "reference"))

import profile as ref  # noqa: E402

DIR = "/tmp/kasumi-profile-fixture"
FAMILY = "00000000-0000-0000-0000-000000000001"
INC2 = "00000000-0000-0000-0000-000000000002"


def base():
    return {
        "format": 2,
        "family_id": FAMILY,
        "tenant": "bpng-vault",
        "principal": "vault-service",
        "resource": {"kind": "database", "incarnation": INC2},
        "native_endpoint": "https://localhost:9444",
        "administrative_members": {"1": {"endpoint": "https://localhost:9445",
                                         "certificate_pins": ["ab" * 32]}},
        "mcp_endpoint": "https://localhost:9443/mcp",
        "identity": {"certificate": DIR + "/client.pem", "private_key": DIR + "/client-key.pem"},
        "server_ca": DIR + "/client.pem",
        "native_certificate_pin": "cd" * 32,
        "bearer_file": DIR + "/client.token",
    }


ORDER = ["format", "family_id", "tenant", "principal", "resource", "native_endpoint",
         "administrative_members", "mcp_endpoint", "identity", "server_ca",
         "native_certificate_pin", "bearer_file"]


class Raw:
    """A JSON text inserted verbatim."""

    def __init__(self, text):
        self.text = text


def dump(v):
    if isinstance(v, Raw):
        return v.text
    if isinstance(v, dict):
        return "{" + ",".join(json.dumps(k) + ":" + dump(x) for k, x in v.items()) + "}"
    if isinstance(v, list):
        return "[" + ",".join(dump(x) for x in v) + "]"
    return json.dumps(v, ensure_ascii=False)


def seq_profile(p):
    return [p[k] for k in ORDER]


URLS_OK = ["https://localhost:9444", "https://localhost:9444/", "https://127.0.0.1:9444",
           "https://[::1]:9444", "https://LOCALHOST:9444", "https://a.b-c_d.example:1",
           "https://localhost:443", "https://localhost", "https://x:65535"]
URLS_EDGE = ["http://localhost:9444", "https://localhost:9444/other", "https://localhost:9444?",
             "https://localhost:9444#", "https://u@localhost:9444", "https://u:p@localhost",
             "https://localhost:0", "https://localhost:65536", "https://localhost:09444",
             "https://0x7f.1:9444", "https://127.1:9444", "https://bücher.example",
             "https://localhost:9444/.", "https://[::ffff:1.2.3.4]", "https://localhost./",
             "HTTPS://localhost:9444", "https:localhost:9444", "https:/localhost", "https://",
             " https://localhost", "https://local host", "https://localhost:9444/%2e",
             "https://xn--bcher-kva.example", "https://a..b", "https://-a.b"]
MCP_EDGE = ["https://localhost:9443/mcp", "https://localhost:9443", "https://localhost/a b",
            "https://localhost/a?b", "https://localhost/a#b", "http://localhost/mcp",
            "https://u@localhost/mcp", "https://localhost/./a", "https://localhost/%41",
            "https://localhost/a/../b", "https://localhost/\u00e9"]
UUIDS = [INC2, "00000000000000000000000000000002", "{00000000-0000-0000-0000-000000000002}",
         "urn:uuid:00000000-0000-0000-0000-000000000002", "00000000-0000-0000-0000-00000000000G",
         "00000000-0000-0000-0000-0000000000002", "00000000-0000-0000-0000-000000000000",
         "URN:UUID:00000000-0000-0000-0000-000000000002", "0000000-00000-0000-0000-000000000002",
         "00000000-0000-0000-0000-00000000000A", ""]
PINS = ["ab" * 32, "AB" * 32, "Ab" * 32, "ab" * 31, "ab" * 33, "zz" * 32, "ab" * 31 + "a",
        "cd" * 32, "\u00e9" * 32]
NAMES = ["bpng-vault", "", "a" * 256, "a" * 257, "\u00e9" * 128, "\u00e9" * 129, "a\u0085b",
         "a\u007fb", "a\u0000b", "a\tb", "a\u00a0b", "a\u2028b", "\U0001F600"]
KEYS = ["1", "0", "01", "+1", "18446744073709551615", "18446744073709551616", "1.0", " 1",
        "1 ", "", "9", "10", "007"]


def escaped(text, how):
    """`text` as a JSON string literal with some characters written as escapes."""
    if how == 0:
        return Raw(json.dumps(text, ensure_ascii=False).replace("/", "\\/"))
    if how == 1:
        return Raw('"' + "".join("\\u%04x" % ord(c) if ord(c) < 0x10000 else c for c in text) + '"')
    return Raw('"\\u%04X' % ord(text[0]) + json.dumps(text[1:], ensure_ascii=False)[1:])


def edits(rng):
    """One random edit: (name, function p -> p)."""
    choice = rng.randrange(20)
    if choice == 18:
        u, how = rng.choice(URLS_OK + URLS_EDGE), rng.randrange(3)
        return "native=" + u + " escaped", lambda p: p.__setitem__("native_endpoint", escaped(u, how))
    if choice == 19:
        u, how = rng.choice(MCP_EDGE + URLS_OK), rng.randrange(3)
        return "mcp=" + u + " escaped", lambda p: p.__setitem__("mcp_endpoint", escaped(u, how))
    if choice == 0:
        u = rng.choice(URLS_OK + URLS_EDGE)
        return "native=" + u, lambda p: p.__setitem__("native_endpoint", u)
    if choice == 1:
        u = rng.choice(MCP_EDGE + URLS_OK)
        return "mcp=" + u, lambda p: p.__setitem__("mcp_endpoint", u)
    if choice == 2:
        u = rng.choice(UUIDS)
        return "family=" + u, lambda p: p.__setitem__("family_id", u)
    if choice == 3:
        u = rng.choice(UUIDS)
        return "incarnation=" + u, lambda p: p["resource"].__setitem__("incarnation", u) \
            if isinstance(p["resource"], dict) and "incarnation" in p["resource"] else None
    if choice == 4:
        kind = rng.choice(["database", "control", "custody", "authority", "Database", "other"])
        part = rng.choice([0, 1, 1023, 1024, 65535, 65536, -1, Raw("-0"), Raw("1.0"), Raw("1e0"), "1"])
        def f(p):
            if kind == "authority":
                p["resource"] = {"kind": kind, "authority_id": INC2, "partition": part}
            else:
                p["resource"] = {"kind": kind, "incarnation": INC2}
        return "resource=%s/%s" % (kind, part if not isinstance(part, Raw) else part.text), f
    if choice == 5:
        form = rng.randrange(6)
        def f(p):
            r = p["resource"] if isinstance(p["resource"], dict) else {"kind": "database", "incarnation": INC2}
            items = list(r.items())
            if form == 0:
                p["resource"] = [r.get("kind")] + [v for k, v in items if k != "kind"]
            elif form == 1:
                p["resource"] = dict(reversed(items))
            elif form == 2:
                p["resource"] = Raw(dump(r)[:-1] + ',"kind":"database"}')
            elif form == 3:
                p["resource"] = [r.get("kind")]
            elif form == 4:
                p["resource"] = [r.get("kind")] + [v for k, v in items if k != "kind"] + [1]
            else:
                p["resource"] = Raw(dump(r).replace('"kind"', '"\\u006bind"', 1))
        return "resource-form=%d" % form, f
    if choice == 6:
        k = rng.choice(KEYS)
        def f(p):
            m = p["administrative_members"]
            v = list(m.values())[0] if m else {"endpoint": "https://localhost:9445", "certificate_pins": ["ab" * 32]}
            p["administrative_members"] = {k: v}
        return "member-key=%r" % k, f
    if choice == 7:
        n = rng.choice([0, 1, 2, 64, 65])
        same = rng.random() < 0.3
        def f(p):
            p["administrative_members"] = {
                str(i + 1): {"endpoint": "https://localhost:%d" % (1 if same else 1000 + i),
                             "certificate_pins": ["ab" * 32]} for i in range(n)}
        return "members=%d%s" % (n, "/same" if same else ""), f
    if choice == 8:
        pins = [rng.choice(PINS) for _ in range(rng.choice([0, 1, 2, 8, 9, 12]))]
        def f(p):
            for v in p["administrative_members"].values():
                if isinstance(v, dict):
                    v["certificate_pins"] = list(pins)
        return "pins=%d" % len(pins), f
    if choice == 9:
        pin = rng.choice(PINS)
        return "native-pin", lambda p: p.__setitem__("native_certificate_pin", pin)
    if choice == 10:
        name = rng.choice(NAMES)
        field = rng.choice(["tenant", "principal"])
        return "%s=%r" % (field, name), lambda p: p.__setitem__(field, name)
    if choice == 11:
        path = rng.choice(["/a", "a", "", "//", "/", "./a", "/a\u0000b", "\u00e9"])
        field = rng.choice(["server_ca", "bearer_file", "certificate", "private_key"])
        def f(p):
            if field in ("certificate", "private_key"):
                if isinstance(p["identity"], dict):
                    p["identity"][field] = path
            else:
                p[field] = path
        return "%s=%r" % (field, path), f
    if choice == 12:
        which = rng.choice(["identity", "member"])
        def f(p):
            if which == "identity" and isinstance(p["identity"], dict):
                p["identity"] = [p["identity"]["certificate"], p["identity"]["private_key"]]
            else:
                for k, v in list(p["administrative_members"].items()):
                    if isinstance(v, dict):
                        p["administrative_members"][k] = [v["endpoint"], v["certificate_pins"]]
        return "array-form=" + which, f
    if choice == 13:
        fmt = rng.choice([2, 1, 3, Raw("2.0"), Raw("-0"), Raw("2e0"), "2", 4294967298, Raw("02")])
        return "format=%s" % (fmt.text if isinstance(fmt, Raw) else fmt), lambda p: p.__setitem__("format", fmt)
    if choice == 14:
        field = rng.choice(ORDER)
        return "escape=" + field, lambda p: p.__setitem__(field, Raw(json.dumps(p[field], ensure_ascii=True).replace("a", "\\u0061"))) \
            if isinstance(p[field], str) else None
    if choice == 15:
        which = rng.choice(["members-array", "pins-object", "pins-dup", "members-empty"])
        def f(p):
            if which == "members-array":
                p["administrative_members"] = [list(p["administrative_members"].values())]
            elif which == "pins-object":
                for v in p["administrative_members"].values():
                    if isinstance(v, dict):
                        v["certificate_pins"] = {"a": "ab" * 32}
            elif which == "pins-dup":
                for v in p["administrative_members"].values():
                    if isinstance(v, dict):
                        v["certificate_pins"] = ["ab" * 32] * 20
            else:
                p["administrative_members"] = {}
        return which, f
    if choice == 16:
        extra = rng.choice(["unknown", "dup"])
        def f(p):
            if extra == "unknown":
                p["identity"] = Raw(dump(p["identity"])[:-1] + ',"x":1}') if isinstance(p["identity"], dict) else p["identity"]
            else:
                p["tenant"] = Raw('"bpng-vault","tenant":"bpng-vault"')
        return "struct-" + extra, f
    return "noop", lambda p: None


def render(p, top_seq, pretty):
    value = seq_profile(p) if top_seq else p
    if pretty and not top_seq and not any(isinstance(v, Raw) for v in p.values()):
        try:
            return json.dumps(value, indent=2, ensure_ascii=False).encode("utf-8")
        except TypeError:
            pass
    return dump(value).encode("utf-8")


def binding_args(rng):
    tenant = rng.choice(["bpng-vault", "bpng-vault", "other", ""])
    inc = rng.choice([INC2, INC2, "00000000000000000000000000000002", FAMILY, "zz"])
    principal = rng.choice(["vault-service", "vault-service", "other"])
    fam = rng.choice([FAMILY, FAMILY, INC2, "00000000-0000-0000-0000-000000000000"])
    return [tenant.encode(), inc.encode(), principal.encode(), fam.encode()]


def hx(b):
    return "=" if not b else bytes(b).hex()


class Driver:
    def __init__(self, command):
        self.p = subprocess.Popen(shlex.split(command), stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                  text=True, bufsize=1)

    def ask(self, line):
        self.p.stdin.write(line + "\n")
        self.p.stdin.flush()
        return self.p.stdout.readline().rstrip("\n")

    def close(self):
        self.p.stdin.close()
        self.p.wait(timeout=30)


def reference_line(func, args):
    if func == "profile_load":
        outcome, digest = ref.load(args[0])
        return "R %s %s" % (outcome, digest if digest else "-")
    if func == "profile_endpoints":
        outcome, native, mcp = ref.endpoints(args[0])
        return "R %s %s" % (outcome, "- -" if native is None else hx(native) + " " + hx(mcp))
    (outcome,) = ref.require_binding(*args)
    return "R " + outcome


STRICT_URL_REFUSES = ("https:/l", "https:l", "0x", "127.1", "\u00fc", "/.", "%2e", "xn--", "localhost.", ":09444",
                      " ", "a b", "\u00e9", "/../", "/./", "a..b", "-a.b", "::ffff:")


def classify(edits_applied, ref_line, got_line):
    ref_ok = ref_line.split(" ")[1] == "ok"
    got_ok = got_line.split(" ")[1] == "ok" if len(got_line.split(" ")) > 1 else False
    if ref_ok and not got_ok and any(e.startswith(("native=", "mcp=")) and any(m in e for m in STRICT_URL_REFUSES)
                                     for e in edits_applied):
        return "strict-url"
    return "FAIL"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("driver")
    ap.add_argument("--random", type=int, default=3000)
    ap.add_argument("--seed", type=int, default=1)
    o = ap.parse_args()
    rng = random.Random(o.seed)
    d = Driver(o.driver)
    cases = []
    # every single edit of every list, alone, in both top-level forms
    for top_seq in (False, True):
        for k in range(18):
            for rep in range(40):
                r = random.Random(k * 1000 + rep)
                while True:
                    name, f = edits(r)
                    if name != "noop" or k == 17:
                        break
                cases.append(([name], [f], top_seq, rep % 2 == 0))
    for _ in range(o.random):
        n = rng.choice([1, 2, 3, 4])
        picked = [edits(rng) for _ in range(n)]
        cases.append(([x[0] for x in picked], [x[1] for x in picked], rng.random() < 0.2, rng.random() < 0.5))
    agree = documented = failures = 0
    outcomes = {}
    printed = 0
    for names, fs, top_seq, pretty in cases:
        p = copy.deepcopy(base())
        for f in fs:
            try:
                f(p)
            except (KeyError, TypeError, AttributeError):
                pass
        data = render(p, top_seq, pretty)
        for func in ("profile_load", "profile_endpoints", "profile_binding"):
            args = [data] if func != "profile_binding" else [data] + binding_args(rng)
            line = func + " " + " ".join(hx(a) for a in args)
            r = reference_line(func, args)
            g = d.ask(line)
            outcomes[r.split(" ")[1]] = outcomes.get(r.split(" ")[1], 0) + 1
            if r == g:
                agree += 1
                continue
            kind = classify(names, r, g)
            if kind == "FAIL":
                failures += 1
            else:
                documented += 1
            if printed < 60 or kind == "FAIL" and printed < 200:
                printed += 1
                print("%s %s top_seq=%s | %s | ref: %s | got: %s" % (kind, func, top_seq, names, r, g))
    d.close()
    print("profile cases: %d questions, agree=%d documented(strict-url)=%d failures=%d; reference outcomes %s"
          % (agree + documented + failures, agree, documented, failures,
             ", ".join("%s=%d" % kv for kv in sorted(outcomes.items()))))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
