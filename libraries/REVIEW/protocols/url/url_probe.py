#!/opt/homebrew/bin/python3.12
"""Edge cases for libraries/url where a security decision reads the result (origin
comparison, loopback test, host checks). Drives the library's own conformance binary
(mode 1 parse, mode 3 origin pair) and prints each outcome next to what url 2.5.9
(WHATWG) does, as read from ~/.cargo/registry url-2.5.9/src/{parser,host}.rs.

  python3.12 url_probe.py [BINARY]
"""
import subprocess
import sys

BIN = sys.argv[1] if len(sys.argv) > 1 else \
    "/Users/takemiyamakoto/soramitsudev/makoto/libraries/url/conformance/target/debug/url_vectors"

# (input, what url 2.5.9 does, what a safe strict port must do: "refuse" / "accept" / "either")
PARSE = [
    (b"http://a.1/", "refused (ends-in-number, invalid IPv4)", "refuse"),
    (b"http://foo.0x10/", "refused (ends-in-number)", "refuse"),
    (b"http://1.2.3.4.5/", "refused", "refuse"),
    (b"http://example.09/", "refused", "refuse"),
    (b"http://123/", "IPv4 0.0.0.123", "either"),
    (b"http://0.0.0.0/", "IPv4 0.0.0.0, not loopback", "either"),
    (b"http://[::ffff:127.0.0.1]/", "IPv6 ::ffff:7f00:1, Ipv6Addr::is_loopback false", "either"),
    (b"http://[0::1]/", "IPv6 ::1, loopback", "accept"),
    (b"http://[::1%25eth0]/", "refused", "refuse"),
    (b"http://localhost/", "Domain(localhost)", "either"),
    (b"https://example.com:443/", "port None (default removed)", "accept"),
    (b"https://example.com./", "Domain(example.com.)", "either"),
    (b"https://exa%41mple.com/", "Domain(exaample.com) after decoding", "either"),
    (b"HTTPS://EXAMPLE.COM/", "https://example.com/", "accept"),
    (b"https://example.com\\@evil.com/", "host example.com, path /@evil.com", "either"),
    (b"https://example.com:/", "port None", "either"),
    (b"https://[::1]:443/", "https://[::1]/", "accept"),
    (b"http://127.255.255.255/", "loopback", "accept"),
    (b"http://[::]/", "unspecified", "either"),
    (b"http://[::127.0.0.1]/", "::7f00:1 (deprecated IPv4-compatible), not loopback", "either"),
    (b"http://example.com:0/", "port Some(0)", "either"),
    (b"http://-a.com/", "accepted (CheckHyphens off)", "either"),
    (b"http://a..b/", "accepted? empty label", "either"),
    (b"http://0177.0.0.1/", "IPv4 127.0.0.1 (octal)", "either"),
    (b"http://[1:2:3:4:5:6:7:8:9]/", "refused", "refuse"),
    (b"http://[::1]x/", "refused", "refuse"),
    (b"http://example.com:65536/", "refused", "refuse"),
    (b"http://ex\tample.com/", "tab removed: example.com", "either"),
]

ORIGINS = [
    (b"https://a.example", b"https://a.example:443", True),
    (b"https://A.EXAMPLE", b"https://a.example", True),
    (b"http://a.example", b"https://a.example", False),
    (b"https://[::1]", b"https://[0:0:0:0:0:0:0:1]", True),
    (b"https://a.example:8443", b"https://a.example", False),
    (b"https://a.example/x?y#z", b"https://a.example/other", True),
    (b"http://a.example:80", b"http://a.example", True),
]


def rec(mode, data):
    return bytes([mode]) + len(data).to_bytes(2, "big") + data


def field(b):
    return len(b).to_bytes(2, "big") + b


def main():
    payload = b"".join(rec(1, i) for i, _, _ in PARSE)
    payload += b"".join(rec(3, field(a) + field(b)) for a, b, _ in ORIGINS)
    out = subprocess.run([BIN], input=payload, capture_output=True).stdout.decode("latin-1")
    lines = out.split("\n")
    bad = 0
    for k, (inp, rust, want) in enumerate(PARSE):
        line = lines[k]
        ok = line.startswith("U 1")
        verdict = "ok"
        if want == "refuse" and ok:
            verdict = "ACCEPTED"
            bad += 1
        if want == "accept" and not ok:
            verdict = "REFUSED"
            bad += 1
        print(f"{verdict:9} {inp!r:42} lib: {line[:110]}\n{'':9} url 2.5.9: {rust}")
    for k, (a, b, want) in enumerate(ORIGINS):
        line = lines[len(PARSE) + k]
        got = line.strip().endswith("1") and line.count("1") >= 3
        same = line.split()[-1] == "1"
        verdict = "ok" if same == want else "WRONG"
        if verdict != "ok":
            bad += 1
        print(f"{verdict:9} same_origin({a!r}, {b!r}) lib: {line.strip()} want {int(want)}")
    print(f"{bad} contradictions")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
