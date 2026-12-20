"""Token admission (kasumi-client src/snapshot_decode/tokens.rs).

admit / admit_with: tokens.rs:39-72 with the scan of tokens.rs:73-277.
literal:            tokens.rs:279-380 (same scan from a fresh budget, plus a
                    serde String parse of every string, which refuses invalid
                    UTF-8 because literal does not check UTF-8 up front).
TokenBudget.metadata: tokens.rs:13-38.

Every function returns an outcome string; the Refused exception is internal.
Limits are assumed valid (a Call exists only after ClientDecodeLimits passed).
"""

from common import DATA_LOSS, EXHAUSTED, OK, U64_MAX, Refused
import sjson


class TokenBudget:
    """One aggregate preflight budget across every JSON body of one reply."""

    def __init__(self):
        self.nodes = 0
        self.charge = 0
        self.json_bytes = 0

    def metadata_raw(self, nbytes, nodes, limits):
        self.nodes += nodes
        if self.nodes > U64_MAX:
            raise Refused(EXHAUSTED)
        a = nbytes * 8
        b = nodes * 512
        if a > U64_MAX or b > U64_MAX or self.charge + a > U64_MAX or self.charge + a + b > U64_MAX:
            raise Refused(EXHAUSTED)
        self.charge += a + b
        if self.nodes > limits.max_nodes or self.charge > limits.max_decoded_bytes:
            raise Refused(EXHAUSTED)

    def metadata(self, nbytes, nodes, limits):
        return _outcome(self.metadata_raw, nbytes, nodes, limits)


def _invalid():
    raise Refused(DATA_LOSS)


class _Scan:
    def __init__(self, data, nodes, charge, limits, build):
        self.data = data
        self.n = len(data)
        self.i = 0
        self.nodes = nodes
        self.charge_total = charge
        self.L = limits
        self.build = build

    def peek(self):
        return self.data[self.i] if self.i < self.n else None

    def advance(self, count):
        self.i += count
        if self.i > self.n:
            _invalid()  # truncated

    def charge(self, count):
        self.charge_total += count
        if self.charge_total > U64_MAX or self.charge_total > self.L.max_decoded_bytes:
            raise Refused(EXHAUSTED)

    def node(self):
        self.nodes += 1
        if self.nodes > self.L.max_nodes:
            raise Refused(EXHAUSTED)
        self.charge(512)

    def space(self):
        while self.peek() in (0x20, 0x0D, 0x0A, 0x09):
            self.advance(1)

    def byte(self, expected):
        if self.peek() != expected:
            _invalid()
        self.advance(1)

    def literal(self, word):
        if not self.data.startswith(word, self.i):
            _invalid()
        self.advance(len(word))

    def value(self, depth):
        self.node()
        c = self.peek()
        if c == 0x22:
            self.string()
        elif c == 0x6E:
            self.literal(b"null")
        elif c == 0x74:
            self.literal(b"true")
        elif c == 0x66:
            self.literal(b"false")
        elif c is not None and (c == 0x2D or 0x30 <= c <= 0x39):
            self.number()
        elif c in (0x5B, 0x7B):
            if depth >= self.L.max_depth:
                raise Refused(EXHAUSTED)
            obj = c == 0x7B
            close = 0x7D if obj else 0x5D
            self.advance(1)
            self.space()
            if self.peek() == close:
                self.advance(1)
                return
            while True:
                if obj:
                    self.node()
                    self.string()
                    self.space()
                    self.byte(0x3A)
                    self.space()
                self.value(depth + 1)
                self.space()
                if self.peek() == close:
                    self.advance(1)
                    return
                self.byte(0x2C)
                self.space()
        else:
            _invalid()

    def hex4(self):
        result = 0
        for _ in range(4):
            c = self.peek()
            if c is None or c not in b"0123456789abcdefABCDEF":
                _invalid()
            result = (result << 4) | int(chr(c), 16)
            self.advance(1)
        return result

    def string(self):
        start = self.i
        self.byte(0x22)
        decoded = 0
        while True:
            c = self.peek()
            if c == 0x22:
                self.advance(1)
                break
            if c == 0x5C:
                self.advance(1)
                e = self.peek()
                if e is not None and e in b'"\\/bfnrt':
                    self.advance(1)
                    count = 1
                elif e == 0x75:
                    self.advance(1)
                    first = self.hex4()
                    if 0xD800 <= first <= 0xDBFF:
                        self.byte(0x5C)
                        self.byte(0x75)
                        second = self.hex4()
                        if not 0xDC00 <= second <= 0xDFFF:
                            _invalid()
                        count = 4
                    elif 0xDC00 <= first <= 0xDFFF:
                        _invalid()
                    elif first < 0x80:
                        count = 1
                    elif first < 0x800:
                        count = 2
                    else:
                        count = 3
                else:
                    _invalid()
            elif c is None or c <= 31:
                _invalid()
            else:
                self.advance(1)
                count = 1
            decoded += count
            if decoded > self.L.max_string_bytes:
                raise Refused(EXHAUSTED)
            self.charge(count * 8)
        if self.build:
            # Scan::decoded_string: serde_json::from_slice::<String>
            span = self.data[start:self.i]
            if not sjson._Parser(span).string(0).ok:
                raise Refused(DATA_LOSS)

    def numeric_byte(self, start):
        if self.i - start >= self.L.max_number_bytes:
            raise Refused(EXHAUSTED)
        self.advance(1)

    def number(self):
        start = self.i
        digit = lambda: self.peek() is not None and 0x30 <= self.peek() <= 0x39
        if self.peek() == 0x2D:
            self.advance(1)
        c = self.peek()
        if c == 0x30:
            self.advance(1)
        elif c is not None and 0x31 <= c <= 0x39:
            while digit():
                self.numeric_byte(start)
        else:
            _invalid()
        if self.peek() == 0x2E:
            self.numeric_byte(start)
            if not digit():
                _invalid()
            while digit():
                self.numeric_byte(start)
        if self.peek() in (0x65, 0x45):
            self.numeric_byte(start)
            if self.peek() in (0x2B, 0x2D):
                self.numeric_byte(start)
            if not digit():
                _invalid()
            while digit():
                self.numeric_byte(start)
        length = self.i - start
        if length > self.L.max_number_bytes:
            raise Refused(EXHAUSTED)
        self.charge(length * 8)


def _outcome(fn, *args):
    try:
        fn(*args)
    except Refused as refused:
        return refused.outcome
    return OK


def admit_with_raw(data, limits, budget):
    data = bytes(data)
    budget.json_bytes += len(data)
    if budget.json_bytes > U64_MAX or budget.json_bytes > limits.max_json_bytes:
        raise Refused(EXHAUSTED)
    try:
        data.decode("utf-8")
    except UnicodeDecodeError:
        raise Refused(DATA_LOSS)
    scan = _Scan(data, budget.nodes, budget.charge, limits, False)
    scan.space()
    scan.value(0)
    scan.space()
    if scan.i != len(data):
        raise Refused(DATA_LOSS)
    budget.nodes = scan.nodes
    budget.charge = scan.charge_total


def admit_raw(data, limits):
    admit_with_raw(data, limits, TokenBudget())


def literal_raw(data, limits):
    data = bytes(data)
    scan = _Scan(data, 0, 0, limits, True)
    scan.space()
    scan.value(0)
    scan.space()
    if scan.i != len(data):
        raise Refused(DATA_LOSS)


def admit(data, limits):
    return _outcome(admit_raw, data, limits)


def admit_with(data, limits, budget):
    return _outcome(admit_with_raw, data, limits, budget)


def literal(data, limits):
    return _outcome(literal_raw, data, limits)
