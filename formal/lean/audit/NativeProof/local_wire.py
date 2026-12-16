"""Check the two direct-table byte streams before text decoding or projection."""
import re

from retry_c import require


def _split(raw):
    require(raw.endswith(b"\n"), "unterminated observer log")
    for line in raw[:-1].split(b"\n"):
        require(re.fullmatch(rb"[!-~]+(?: [!-~]+)*", line), "bad observer framing")
        yield line


def lines(raw: bytes) -> list[str]:
    """Use the same framing for combined observations and transfer-only variants."""
    return [line.decode("ascii") for line in _split(raw)]


def _word(token):
    require(0 < len(token) <= 20 and token.isdigit() and (len(token) == 1 or not token.startswith(b"0")),
            "noncanonical observer integer")
    value = int(token)
    require(value < 2**64, "observer integer overflow")
    return value


def _image(token, width):
    if not width:
        return token == b"-"
    return len(token) == 2*width and re.fullmatch(rb"[0-9a-f]+", token) is not None


def _records(raw, last):
    row = tick = 0
    for line in _split(raw):
        fields = line.split(b" ")
        require(len(fields) >= 3, "short observer record")
        n, t = map(_word, fields[1:3])
        if n != row:
            require(n == row+1, "skipped observer row")
            row, tick = n, 0
        require(1 <= row <= last and tick <= t <= 80, "bad observer row or clock")
        tick = t
        yield fields[0], row, tick, fields[3:]
    require(row == last, "truncated observer log")


def _transfer(tag, fields):
    match tag, fields:
        case b"S", []:
            return True
        case b"B" | b"E", [address, table]:
            return _word(address) and _image(table, 96)
        case b"L", [site, address, width, data]:
            site, address, width = map(_word, (site, address, width))
            pair = 5 <= site <= 8 or 25 <= site <= 30 or site in (34, 39)
            return 1 <= site <= 41 and address and width == (48 if pair else 24) and _image(data, width)
        case b"T", [kind, src, width, before, dst, after]:
            kind, src, width, dst = map(_word, (kind, src, width, dst))
            # Only the suffix memmove can be empty.
            widths = (range(48, 385, 48), (48,), (24,), (48,), range(0, 385, 48), (24,))
            return (kind < len(widths) and width in widths[kind] and src and dst
                    and _image(before, width) and _image(after, width))
        case b"W", [_, _, _, _]:
            site, address, value, ok = map(_word, fields)
            return address and (ok <= 1 if site == 1 else site <= 3 and value <= 8 and ok == 0)
        case b"F", [_, _, _, _]:
            site, address, extent, align = map(_word, fields)
            return site <= 1 and address and ((1 <= extent <= 8 and align == 1)
                                             or (extent in range(48, 385, 48) and align == 8))
        case b"G", [site, bit]:
            return 1 <= _word(site) <= 11 and _word(bit) <= 1
        case b"D", [_, _, _, _]:
            site, left, right, bit = map(_word, fields)
            return site in (28, 31, 32, 41) and left <= 8 and right <= 8 and bit <= 1
    return False


def _lookup(tag, fields):
    match tag, list(map(_word, fields)):
        case b"Q" | b"B", [address, ptr, size, cap]:
            return address and (ptr or not cap) and size <= cap <= 8 and (tag == b"B" or size == cap)
        case b"H", [offset, ptr, byte, slot]:
            return offset < 8 and ptr and byte < 256 and slot < 4
        case b"K", [index, address, ptr, size, cap, *key]:
            return (index < 8 and address and (ptr or not cap) and len(key) == size == cap <= 8
                    and all(byte < 256 for byte in key))
        case b"C", [left, right, width, code]:
            return left and right and 1 <= width <= 8 and code in (1, 2)
        case b"P", [index, site, stored, query, bit]:
            return index < 8 and 1 <= site <= 3 and stored <= 8 and query <= 8 and bit <= 1
        case b"E", [slot, size, cap, stop, hit, grows, target]:
            return slot < 4 and size <= cap <= 8 and stop <= 8 and hit <= 1 and grows <= 1 and target <= 8
    return False


def read(transfer: bytes, lookup: bytes) -> None:
    """Check framing, field types and the shared clock. Other readers check the values."""
    stream = _records(lookup, 35)
    for tag, row, tick, fields in _records(transfer, 36):
        require(row <= 35 or tag == b"F", "unexpected cleanup record")
        if tag == b"U":
            item = next(stream, None)
            require(item and len(fields) == 1 and item[:3] == (fields[0], row, tick),
                    "unmatched lookup marker")
            require(_lookup(item[0], item[3]), "malformed lookup payload")
        else:
            require(_transfer(tag, fields), "malformed transfer payload")
    require(next(stream, None) is None, "extra lookup record")


def mutations(transfer: bytes, lookup: bytes) -> int:
    """Change the live bytes in memory. Diagnostics never contain process addresses."""
    read(transfer, lookup)
    count = 0

    def reject(index, changed):
        nonlocal count
        try:
            if index:
                read(transfer, changed)
            else:
                read(changed, lookup)
        except ValueError:
            count += 1
        else:
            raise ValueError("accepted altered observer bytes")

    for i, raw in enumerate((transfer, lookup)):
        # Each of these changes disappears under the earlier text split.
        for separator in (b"\r", b"\r\n", b"\v", b"\f", b"\x1c", b"\x1d", b"\x1e"):
            changed = raw.replace(b"\n", separator, 1)
            require(changed.decode("ascii").splitlines() == raw.decode("ascii").splitlines(),
                    "changed splitlines control")
            reject(i, changed)
        reject(i, raw[:-1])
        reject(i, raw+b"\n")
        reject(i, raw.replace(b" ", b"  ", 1))
        reject(i, raw.replace(b" ", b"\t", 1))

    def edit(i, tag, field, value, *, empty=False):
        raw = (transfer, lookup)[i]
        lines = raw.split(b"\n")
        n = next(j for j, line in enumerate(lines)
                 if line.startswith(tag+b" ") and (not empty or line.endswith(b" -")))
        parts = lines[n].split(b" ")
        if value is None:
            parts.pop(field)
        else:
            parts[field] = value
        lines[n] = b" ".join(parts)
        reject(i, b"\n".join(lines))

    edit(0, b"U", 3, b"B")          # still a lookup tag, different from the first Q
    edit(0, b"B", 2, b"01")
    edit(0, b"E", 4, b"A"*192)
    edit(0, b"S", 2, b"0 0")
    edit(0, b"W", 4, str(2**64).encode())
    edit(0, b"T", 6, b"-")
    edit(0, b"T", 8, b"00", empty=True)
    edit(0, b"F", 6, b"4")
    edit(0, b"L", 6, b"0"*47)
    edit(0, b"G", 4, b"2")
    edit(0, b"D", 3, b"0")
    edit(1, b"Q", 2, b"0")          # different clock on the first query
    edit(1, b"B", 4, b"+0")
    edit(1, b"H", 5, b"256")
    edit(1, b"K", 6, b"8")
    edit(1, b"C", 6, b"0")
    edit(1, b"P", 4, b"4")
    edit(1, b"E", 9, None)
    return count
