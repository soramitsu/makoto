"""Read the seven reconciliation functions in the unstripped Linux artifacts."""

import struct


PREFIX = b"makoto_23niue_fee_reconciliation_14reconciliation_"
EXPORTS = {"record_one", "record_batch", "report_period", "close_period",
           "lifetime_valid", "payment_window_ok", "maintenance_window_ok"}
MACHINES = {"x86_64": 62, "aarch64": 183}


def functions(path, *, relocatable=False, target="x86_64"):
    """Return the exact symbol bytes from read-only executable ELF64 sections."""
    data = path.read_bytes()

    def require(ok, message):
        if not ok:
            raise ValueError(f"{path}: {message}")

    require(len(data) >= 64 and data[:6] == b"\x7fELF\x02\x01", "expected little-endian ELF64")
    kind, arch = struct.unpack_from("<HH", data, 16)
    require(arch == MACHINES.get(target) and kind in ((1,) if relocatable else (2, 3)),
            "wrong ELF type or target")
    start, = struct.unpack_from("<Q", data, 40)
    size, count = struct.unpack_from("<HH", data, 58)
    require(size == 64 and start + size * count <= len(data), "invalid section table")
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, start + i * size) for i in range(count)]

    def contents(section):
        offset, length = section[4:6]
        require(offset + length <= len(data), "truncated section")
        return data[offset:offset + length]

    tables = [s for s in sections if s[1] == 2]  # SHT_SYMTAB
    require(len(tables) == 1, "expected one symbol table")
    table = tables[0]
    require(table[9] == 24 and table[5] % 24 == 0, "bad symbol size")
    require(table[6] < count and sections[table[6]][1] == 3, "missing string table")
    names = contents(sections[table[6]])
    result = {}
    for name, info, _, index, address, length in struct.iter_unpack("<IBBHQQ", contents(table)):
        if not names.startswith(PREFIX, name):
            continue
        key = names[name + len(PREFIX):names.index(0, name)].decode("ascii")
        require(info == 0x12 and index < count and length > 0 and key not in result,
                "invalid or duplicate global function")
        section = sections[index]
        require(section[1] == 1 and section[2] & 7 == 6, "expected executable read-only section")
        offset = address - section[3]
        require(0 <= offset and offset + length <= section[5], "function outside its section")
        result[key] = contents(section)[offset:offset + length]
    require(result.keys() == EXPORTS, "unexpected reconciliation exports")
    return result
