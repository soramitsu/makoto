"""Compare the 0.2 record table with the checked Host.shape definition."""

from pathlib import Path
import re

from inventory import ROOT, HOST, model_name, spelling

# Bind each Rust variant to its source name, even if two operations have
# exactly the same formal types, effect and result range.
ALIASES = {
    "Temporary": "tempfile", "Sleep": "sleep_ms", "MlKem768Public": "mlkem768_public",
    "MlKem768Decap": "mlkem768_decap", "MlDsa65Verify": "mldsa65_verify",
}

# Accept only these declaration forms. Used-prefix expressions and arguments
# of the eight deterministic observations are checked literally, in order.
H4 = {
    "os_x25519_public": "x25519_public_of(sk@)",
    "os_x25519_shared": "x25519_shared_of(sk@,pk@)",
    "os_mlkem768_public": "mlkem768_public_of(seed@)",
    "os_mlkem768_decap": "mlkem768_decap_of(seed@,ct@)",
    "os_bls_sign": "bls_sign_of(sk@,prefix(msg@,n),n,dst@,aug@)",
    "os_argon2id": "argon2id_of(prefix(password@,n),n,salt@,memory,time_cost,lanes)",
    "os_chacha_seal": "chacha_seal_of(key@,nonce@,prefix(aad@,an),an,prefix(data@,n),n)",
    "os_chacha_open": "chacha_open_of(key@,nonce@,prefix(aad@,an),an,prefix(data@,n),n)",
}
# Equal carriers alone cannot detect exchanging two lengths, keys or slices.
# Keep the declaration positions used by H2, H3 and H4.
POSITIONS = {
    "os_read": "h out start n", "os_read_at": "h out start n pos",
    "os_recv": "h out start n deadline_ms", "os_random": "out n",
    "os_write": "h bytes start n", "os_send": "h bytes start n deadline_ms",
    "os_tls_server": "h ca_pem cert_pem key_pem alpn deadline_ms",
    "os_tls_server_no_client_auth": "h cert_pem key_pem alpn deadline_ms",
    "os_x25519_public": "sk out", "os_x25519_shared": "sk pk out",
    "os_mlkem768_public": "seed out", "os_mlkem768_decap": "seed ct out",
    "os_argon2id": "password n salt memory time_cost lanes out",
    "os_bls_sign": "sk msg n dst aug out",
    "os_chacha_seal": "key nonce aad an data n out",
    "os_chacha_open": "key nonce aad an data n out",
    "os_harden_process": "", "os_file_stat": "h out",
    "os_tcp_nodelay": "h on", "os_unix_connect": "path n timeout_ms",
    "os_path_stat": "path n out", "os_signal_wait": "timeout_ms",
}
BUFFER = ["RefMut", {"Slice": {"Int": "U8"}}]
PARAMS = {ty: ["Value", {"Int": ty.capitalize()}] for ty in ("u8", "u16", "u32", "usize", "i64", "u64")}
PARAMS.update({"&[u8]": ["Ref", {"Slice": {"Int": "U8"}}], "&mut[u8]": BUFFER})
RANGE = {
    "(0<=result&&result<=out.len())": ".length",
    "(0<=result&&result<=n)": ".count",
    "(1<=result&&result<=65535)": ".port",
    "(1<=result&&result<=out.len())": ".der",
    "(0<=result&&result<=255&&result<=out.len())": ".alpn",
    "(0<=result)": ".nonnegative", "(result>=0)": ".nonnegative",
    "(result==0)": ".zero", "(result>=1)": ".positive",
    "(result==0||result==1)": ".verify",
    "(result==2||result==3||result==15)": ".signal",
    "(result==64)": ".fixed 64", "result==32": ".fixed 32",
    "result==96": ".fixed 96", "result==1184": ".fixed 1184",
    "resultasint==nasint+16": ".seal", "resultasint==nasint-16": ".decrypt",
}
# File and path metadata are fresh observations, even though the window
# has a constant length. Only the H4 windows imply deterministic bytes.
WINDOW = {"": ".absent", "0..out.len()": ".all", "start..start+n": ".offset",
          "0..n": ".count", "0..n+16": ".seal", "0..n-16": ".decrypt",
          "0..32": ".fixed 32", "0..64": ".stat", "0..96": ".fixed 96", "0..1184": ".fixed 1184"}


def clean(text):
    return re.sub(r"//[^\n]*", "", text)


def decode(name, params, body):
    compact = re.sub(r"\s+", "", body)
    header = re.fullmatch(r"\(([^)]*)\)->i64(?:uses(env|fs|net|time|rand))?ensures(.+)", compact)
    if not header:
        raise ValueError(f"unknown host signature or input condition for {name}")
    args, effect, clauses = header.groups()
    bindings = [a.split(":") for a in args.split(",")] if args else []
    names = [key for key, _ in bindings]
    actual = [PARAMS[carrier] for _, carrier in bindings]
    if (actual != params or len(set(names)) != len(names)
            or name in POSITIONS and names != POSITIONS[name].split()
            or BUFFER in actual and names[actual.index(BUFFER)] != "out"):
        raise ValueError(f"host parameter mismatch for {name}")
    range_clause, writes, output = clauses.partition("writesout[")
    if range_clause == "true":
        status = ".any"
    else:
        error = "(-4095<=result&&result<=-1)||"
        if not range_clause.startswith(error):
            raise ValueError(f"wrong error range for {name}")
        status = RANGE[range_clause[len(error):]]
    window, end, tail = output.partition("]")
    if (bool(writes) != bool(end) or bool(end) != (BUFFER in actual) or actual.count(BUFFER) > 1
            or bool(window) != bool(end)):
        raise ValueError(f"incorrect write window for {name}")
    expected = "ensuresresult>=0==>written(out)==" + H4[name] if name in H4 else ""
    if tail != expected:
        raise ValueError(f"changed observation for {name}")
    return (f"some .{effect}" if effect else "none", status, WINDOW[window])


def records(raw, contracts):
    decls = re.findall(r"^\s*pub\s+fn\s+(os_\w+)([^;]*);", clean(contracts), re.M)
    if ([r["variant"] for r in raw] != HOST.split()
            or sorted(d[0] for d in decls) != sorted(r["name"] for r in raw if r["name"] != "os_wipe")):
        raise ValueError("unexpected host record inventory")
    declarations = dict(decls)
    result = []
    for row in raw:
        variant, name, params = row["variant"], row["name"], row["params"]
        if name != "os_" + ALIASES.get(variant, spelling(variant)):
            raise ValueError(f"incorrect source name for {variant}")
        if variant == "Wipe":
            # H6 is built into the compiler, outside the standard declarations.
            if params != [BUFFER]:
                raise ValueError("incorrect wipe signature")
            shape = ("none", ".zero", ".wipe")
        else:
            shape = decode(name, params, declarations[name])
        effect = "none" if row["effect"] is None else f"some .{row['effect']}"
        if effect != shape[0] or row["result"] != {"Int": "I64"}:
            raise ValueError(f"incorrect host effect or result type for {name}")
        result.append((model_name(variant), shape))
    return result


def changed_inputs(raw, contracts, rows):
    # Mutate just one declaration per control. For a different, well-formed
    # status or window, have the kernel check disagreement with Host.shape.
    edits = [
        ("os_read", "start .. start + n", "0 .. n"),
        ("os_read_at", "start: usize, n: usize", "n: usize, start: usize"),
        ("os_tls_alpn", "result <= 255", "result <= 256"),
        ("os_bls_sign", "prefix(msg@, n)", "msg@"),
        ("os_env_get", "uses env", "uses net"),
        ("os_sleep_ms", "-4095 <= result", "-4096 <= result"),
        ("os_harden_process", "uses env", "uses fs"),
        ("os_file_stat", "0 .. 64", "0 .. out.len()"),
        ("os_tls_server_no_client_auth", "cert_pem: &[u8], key_pem: &[u8]",
         "key_pem: &[u8], cert_pem: &[u8]"),
        ("os_tcp_nodelay", "on: u8", "on: u16"),
        ("os_unix_connect", "result >= 1", "result == 0"),
        ("os_path_stat", "0 .. 64", "0 .. n"),
        ("os_signal_wait", "result == 15", "result == 9"),
    ]
    tests = []
    for name, old, new in edits:
        body, = re.findall(rf"^pub fn {name}\b[^;]*;", contracts, re.M)
        if body.count(old) != 1:
            raise ValueError(f"missing host control in {name}")
        try:
            changed = records(raw, contracts.replace(body, body.replace(old, new), 1))
        except (KeyError, ValueError):
            continue
        differences = [b for a, b in zip(rows, changed, strict=True) if a != b]
        if len(differences) != 1:
            raise ValueError(f"expected a single host shape change for {name}")
        variant, parts = differences[0]
        tests.append(f"example : shape .{variant} ≠ ⟨{', '.join(parts)}⟩ := by decide +kernel")

    # Also change the Rust side independently. Shutdown and TcpNodelay
    # have identical signatures and effects, so swapping names alone
    # must fail even when the set of declarations is unchanged.
    mutations = [
        {"HardenProcess": {"params": [PARAMS["u32"]]}},
        {"FileStat": {"result": {"Int": "U64"}}},
        {"TlsServerNoClientAuth": {"params": next(r["params"] for r in raw if r["variant"] == "TlsServer")}},
        {"TcpNodelay": {"name": "os_shutdown"}, "Shutdown": {"name": "os_tcp_nodelay"}},
        {"UnixConnect": {"effect": "fs"}},
        {"PathStat": {"params": [PARAMS["&[u8]"], PARAMS["usize"], PARAMS["&[u8]"]]}},
        {"SignalWait": {"params": [PARAMS["u64"]]}},
    ]
    for changes in mutations:
        observed = [r | changes.get(r["variant"], {}) for r in raw]
        try:
            records(observed, contracts)
        except ValueError:
            continue
        raise ValueError(f"accepted changed Rust host records {list(changes)}")
    print(f"Checked {len(edits)} declaration and {len(mutations)} Rust host controls, "
          f"including {len(tests)} alternative Lean shapes", flush=True)
    return "\n".join(tests)


def observation(rows):
    """Use the Rust names and types, including records absent from these packages."""
    def ty(raw):
        if raw == {"Slice": {"Int": "U8"}}:
            return ".Slice (.Int .U8)"
        if set(raw) != {"Int"} or raw["Int"] not in {"Usize", "U8", "U16", "U32", "U64", "I64"}:
            raise ValueError(f"unexpected host type {raw}")
        return ".Int ." + raw["Int"]

    cases = []
    for row in rows:
        tag = row["variant"]
        mode_types = ", ".join(f"(.{m}, {ty(t)})" for m, t in row["params"])
        fx = "[]" if row["effect"] is None else "[." + row["effect"].capitalize() + "]"
        cases.append(f'  | .{tag} => (.{model_name(tag)}, "{row["name"]}", '
                     f'[{mode_types}], {ty(row["result"])}, {fx})')
    return """import HostDispatch
import HostTable
namespace Makoto.S1.HostObserved
set_option autoImplicit false

def observed : Schema.HostOp → Host.Record × String × List (Schema.ParamMode × Schema.Ty)
    × Schema.Ty × List Schema.Effect
""" + "\n".join(cases) + """

theorem agrees (op : Schema.HostOp) :
    (HostDispatch.record op, HostSignatures.name op, HostSignatures.params op,
      HostSignatures.result op, HostSignatures.effects op) = observed op := by
  cases op <;> rfl

theorem route (op : Schema.HostOp) :
    HostDispatch.shape op = Host.declared (observed op).1 := by
  cases op <;> rfl
end Makoto.S1.HostObserved
"""


def generate(directory: Path, raw, controls=False):
    contracts = (ROOT / "std/intrinsics.spec.mkt").read_text(encoding="utf-8")
    rows = records(raw, contracts)
    tests = changed_inputs(raw, contracts, rows) if controls else ""
    patterns = "\n".join("  | ." + v + " => ⟨" + ", ".join(parts) + "⟩" for v, parts in rows)
    text = f"""import Host
namespace Makoto.S1.Host

def declared : Record → Shape
{patterns}

theorem agreement (op : Record) : shape op = declared op := by
  cases op <;> rfl

{tests}

end Makoto.S1.Host
"""
    (directory / "HostTable.lean").write_bytes(text.encode("utf-8"))
    (directory / "HostObserved.lean").write_bytes(observation(raw).encode("utf-8"))
    print(f"Observed {len(rows)} host signatures, effects, status bounds and write windows", flush=True)
