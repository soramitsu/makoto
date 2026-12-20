"""Exercise the live refusal reader on a synthetic trace with no process addresses.

The key and value are distinct one-byte allocations containing the same byte,
both dropped during the call. B and L7 supply the table and pair locations.
The second fixture checks exact stdio calls, including the copied arguments.
"""
import struct

import local_submission_capture as capture
from local_c_direct_live import refusal_stdio, refusal_transfers
from retry_c import require


EVENTS = [[op, i, 8184 + i*8, 1] for op in ("A", "F") for i in (1, 2)]
KEY, VALUE = [struct.pack("<QQQ", p, 1, 1).hex() for p in (8192, 8200)]
EMPTY = "00"*96
ROWS = f"""B 1 2 64 {EMPTY}
L 1 2 7 4096 48 {KEY}{VALUE}
W 1 2 1 64 0 0
L 1 2 8 4096 48 {KEY}{VALUE}
G 1 2 4 1
L 1 2 39 4096 48 {KEY}{VALUE}
L 1 2 40 4096 24 {KEY}
L 1 2 41 4096 24 {KEY}
D 1 2 41 1 0 1
F 1 2 1 8192 1 1
L 1 3 41 4120 24 {VALUE}
D 1 3 41 1 0 1
F 1 3 1 8200 1 1
G 1 4 5 1
G 1 4 6 1
G 1 4 7 0
G 1 4 8 0
G 1 4 9 0
E 1 4 64 {EMPTY}
G 1 4 10 0
G 1 4 11 0""".splitlines()


def check(rows):
    refusal_transfers(("\n".join(rows) + "\n").encode("ascii"), [0], EVENTS, (1, 2))


def edits():
    for i in range(2, len(ROWS)):
        yield f"missing record {i}", ROWS[:i] + ROWS[i+1:]
        yield f"duplicate record {i}", ROWS[:i+1] + ROWS[i:]
        for j in range(len(ROWS[i].split())):
            words = ROWS[i].split()
            words[j] = ("1" if words[j][0] == "0" else "0") + words[j][1:]
            yield f"record {i} field {j}", ROWS[:i] + [" ".join(words)] + ROWS[i+1:]
        if i > 2:
            yield f"swap {i-1} and {i}", ROWS[:i-1] + [ROWS[i], ROWS[i-1]] + ROWS[i+1:]


GRANTS = [(1, 1), (2, 1)]
ADDRESSES = [8192, 8200]


def stdio_calls():
    """Spelled independently of the recipe reader. Tags precede primitive letters."""
    def guard(site):
        return [(b"Ta", b""), (b"Tp", b"G 1 4 %d 0" % site), (b"Tt", b"\n"), (b"Tc", b"")]

    def empty_buckets(tag):
        return [(tag + b"t", bytes([b])) for b in b"[],[],[],[]"]

    # Empty P and L files stand in for the unrelated lookup writes.
    start = [(b"Ap", b'{"key":1,"value":'), (b"Ap", b"2"),
             (b"Pw", b""), (b"Pc", b""), (b"Lw", b""), (b"Lc", b""),
             (b"Ap", b',"request":48,"grant":0,"error":true,"previous":'), (b"As", b"null"),
             *guard(10), (b"Rp", b'{"attempts":1,"requests":['), (b"Rp", b"48"),
             (b"Rp", b'],"reply":"error","previous":'), *guard(11), (b"Rp", b"null")]
    body = [(b"Rp", b',"buckets":['), *empty_buckets(b"R"), (b"Rp", b'],"capacity":['),
            (b"Rp", b"0"), *[(b"Rp", b",0")]*3, (b"Rp", b"]}\n"),
            (b"As", b',"inside":'), (b"At", b"["), (b"Ap", b"1"), (b"Ap", b",2"), (b"At", b"]"),
            (b"As", b',"caller":'), (b"At", b"["), (b"At", b"]"),
            (b"As", b',"retired":'), (b"At", b"["), (b"At", b"]"),
            (b"As", b',"buckets":['), *empty_buckets(b"A"), (b"As", b'],"storage":['),
            (b"Ap", b"0"), *[(b"Ap", b",0")]*3, (b"As", b"]}\n"),
            (b"Ap", b"A 1 8192 1\n"), (b"Ap", b"A 2 8200 1\n"),
            (b"Ap", b"F 1 8192 1\n"), (b"Ap", b"F 2 8200 1\n")]
    end = [(b"As", b'{"cleanup":'), (b"At", b"["), (b"At", b"]"),
           (b"As", b',"payload_cleanup":'), (b"At", b"["), (b"At", b"]"), (b"As", b"}\n")]
    return start + body + end, range(len(start), len(start) + len(body))


def encode(calls):
    raw = bytearray()
    for (tag, op), data in calls:
        fd = {ord("A"): 2, ord("R"): 1}.get(tag, 3)
        for code in (op, ord("o")) if op in capture.WRITES else (op,):
            raw.extend(capture.HEADER.pack(code, fd, tag, len(data)))
            raw.extend(data)
    return bytes(raw)


def stdio_edits(calls, body):
    # Even consistent alterations to the library and observer copies must fail.
    for i in body:
        key, data = calls[i]
        other = b"s" if key[1:] == b"p" else b"p"
        yield f"primitive {i}", calls[:i] + [(key[:1]+other, data)] + calls[i+1:]
        if len(data) > 1:
            yield f"split {i}", calls[:i] + [(key, data[:1]), (key, data[1:])] + calls[i+1:]
        right, more = calls[i+1]
        if key[:1] == right[:1] and not data.endswith(b"\n"):
            merged = (key[:1]+b"p", data+more)
            yield f"merge {i}", calls[:i] + [merged] + calls[i+2:]
            if key == right and len(data) > 1:
                moved = [(key, data[:-1]), (key, data[-1:]+more)]
                yield f"boundary {i}", calls[:i] + moved + calls[i+2:]
        elif key[:1] != right[:1]:
            yield f"crossing {i}", calls[:i] + [calls[i+1], calls[i]] + calls[i+2:]
    yield "extra call", calls[:body.stop] + [(b"Ap", b"")] + calls[body.stop:]
    for site in (10, 11):
        i = calls.index((b"Tp", b"G 1 4 %d 0" % site))
        yield f"guard {site}", calls[:i-2] + calls[i-1:i+3] + [calls[i-2]] + calls[i+3:]


def stdio_controls():
    calls, body = stdio_calls()
    files = tuple(b"".join(bs for (tag, _), bs in calls if tag == d) for d in capture.FILES)
    arena, _, reply, transfer, _ = files
    journal = (b"".join(b"T"+line for line in transfer.splitlines(keepends=True)) + b"R" + reply
               + b"".join(b"A"+line for line in arena.splitlines(keepends=True)))
    raw = encode(calls)
    require(refusal_stdio(raw, files, journal, GRANTS, ADDRESSES) == len(body) == 51, "stdio fixture")

    def reject(name, changed, addresses):
        # These edits preserve all file bytes, readback pairing, descriptor
        # lifetimes and LF order. Reject at the independent call comparison.
        try:
            refusal_stdio(changed, files, journal, GRANTS, addresses)
        except ValueError as exc:
            if str(exc) != "wrong first-refusal stdio calls":
                raise ValueError(f"invalid stdio control {name}") from exc
        else:
            raise ValueError(f"accepted altered refusal calls at {name}")

    reject("grant address swap", raw, ADDRESSES[::-1])
    count = 1
    for name, changed in stdio_edits(calls, body):
        reject(name, encode(changed), ADDRESSES)
        count += 1
    require(count == 127, "review refusal stdio control coverage")
    print("first-refusal synthetic stdio check", len(body), "snapshot calls,", count, "edits rejected")


if __name__ == "__main__":
    check(ROWS)
    count = 0
    for name, edit in edits():
        require(edit != ROWS, f"ineffective edit {name}")
        try:
            check(edit)
        except ValueError:
            count += 1
        else:
            raise ValueError(f"accepted altered refusal trace at {name}")
    require(count == 171, "review refusal control coverage")
    print("first-refusal synthetic check", len(ROWS)-2, "suffix rows,", count, "edits rejected")
    stdio_controls()
