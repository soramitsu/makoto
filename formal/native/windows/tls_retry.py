"""Read the TLS trust imports and retry loop in the staged MSVC object.

Unlike a byte search, this requires the defined function, the call sites
and the undefined symbols they relocate to. The Lean audit independently
assembles these two intervals from its block semantics.
"""

if __package__:
    from .pe import MACHINES, require, span, unpack
else:
    from pe import MACHINES, require, span, unpack


# Offsets from the start of mk_tls_handshake to ERR_clear_error. Stop at
# the join immediately before server cleanup and the admission decision.
START = {"x86_64": 0x80, "aarch64": 0x60}
CODE = {
    "x86_64": bytes.fromhex(
        "e800000000 488bcf 4183ff03 7507 e800000000 eb05 e800000000 "
        "83f801 7438 8bd0 488bcf e800000000 8d48fe 83f901 771d "
        "83f803 8bd5 4c8bc6 498bce 0f94c2 e800000000 488bd8 4885c0 74b4 "
        "eb0c 48c7c3b9ffffff eb03 488bdd"),
    "aarch64": bytes.fromhex(
        "00000094 9f0e0071 e00313aa 61000054 00000094 02000014 00000094 "
        "1f040071 20020054 e103002a e00313aa 00000094 08080051 1f050071 28010054 "
        "1f0c0071 e1179f1a e20318aa e00315aa 00000094 80fdffb4 "
        "f80300aa 04000014 d8088092 02000014 180080d2"),
}
IMPORTS = ("ERR_clear_error", "SSL_accept", "SSL_connect", "SSL_get_error", "mk_tls_wait")
REQUIRED = (*IMPORTS, "SSL_CTX_load_verify_store")
# D-211. Reject references to the old environment and default CA loaders
# even when no tested setup path would call them.
FORBIDDEN = {
    "_dupenv_s", "_wdupenv_s", "getenv", "_wgetenv", "getenv_s", "_wgetenv_s",
    "GetEnvironmentVariableA", "GetEnvironmentVariableW",
    "SSL_CTX_set_default_verify_paths", "SSL_CTX_set_default_verify_file",
    "SSL_CTX_set_default_verify_dir", "SSL_CTX_set_default_verify_store",
    "SSL_CTX_load_verify_locations", "SSL_CTX_load_verify_file", "SSL_CTX_load_verify_dir",
}
CALLS = {
    "x86_64": tuple(zip((1, 15, 22, 37, 64), IMPORTS)),
    "aarch64": tuple(zip((0, 16, 24, 44, 76), IMPORTS)),
}


def check(arch, obj):
    machine, count, _, table, entries, optional, _ = unpack("HHIIIHH", obj, 0)
    require(machine == MACHINES[arch] and not optional and table >= 20 + 40 * count,
            "unexpected TLS COFF header")
    strings = table + 18 * entries
    size, = unpack("I", obj, strings)
    require(size >= 4, "truncated TLS symbol strings")
    names = span(obj, strings, size)
    functions = {}
    i = 0
    while i < entries:
        label, value, section, kind, storage, aux = unpack("8sIhHBB", obj, table + i * 18)
        if storage == 2:  # IMAGE_SYM_CLASS_EXTERNAL
            if label[:4] == bytes(4):
                pos, = unpack("I", label, 4)
                end = names.find(b"\0", pos)
                require(4 <= pos < end, "bad TLS symbol offset")
                label = names[pos:end]
            name = label.rstrip(b"\0").decode("ascii")
            require(name.removeprefix("__imp_") not in FORBIDDEN, "unexpected TLS trust source")
            if name in (*REQUIRED, "mk_tls_handshake"):
                require(name not in functions and kind == 0x20 and not value,
                        "ambiguous TLS function")
                functions[name] = (i, section)
        i += 1 + aux
    require(i == entries and len(functions) == len(REQUIRED) + 1, "missing TLS function")
    _, section = functions.pop("mk_tls_handshake")
    require(1 <= section <= count and all(not sec for _, sec in functions.values()),
            "wrong TLS function definition")
    label, _, _, length, data, relocs, _, n, _, flags = unpack(
        "8sIIIIIIHHI", obj, 20 + (section - 1) * 40)
    require(label == b".text$mn" and flags & 0xff0fffff == 0x60001020 and
            20 + 40 * count <= data and data + length <= relocs and relocs + 10 * n <= table,
            "unexpected TLS code section")
    start = START[arch]
    end = start + len(CODE[arch])
    require(end < length and obj[data + start:data + end] == CODE[arch],
            "unrecognized TLS retry instructions")
    reloc_type = 4 if arch == "x86_64" else 3  # REL32 or BRANCH26
    calls = []
    for i in range(n):
        offset, index, kind = unpack("IIH", obj, relocs + i * 10)
        require(kind == reloc_type and offset + 4 <= length, "unexpected TLS relocation")
        if offset < end and start < offset + 4:
            calls.append((offset - start, index))
    require(calls == [(offset, functions[name][0]) for offset, name in CALLS[arch]],
            "TLS retry call targets changed")
