"""Compare the 0.2 record table with the checked Host.shape definition."""

from pathlib import Path
import re

from inventory import ROOT, HOST, model_name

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
    range_clause, _, output = clauses.partition("writesout[")
    if range_clause == "true":
        status = ".any"
    else:
        error = "(-4095<=result&&result<=-1)||"
        if not range_clause.startswith(error):
            raise ValueError(f"wrong error range for {name}")
        status = RANGE[range_clause[len(error):]]
    window, end, tail = output.partition("]")
    if (bool(end) != (BUFFER in actual) or actual.count(BUFFER) > 1
            or bool(window) != bool(end)):
        raise ValueError(f"incorrect write window for {name}")
    expected = "ensuresresult>=0==>written(out)==" + H4[name] if name in H4 else ""
    if tail != expected:
        raise ValueError(f"changed observation for {name}")
    return (f"some .{effect}" if effect else "none", status, WINDOW[window])


def records(raw, contracts):
    decls = re.findall(r"^pub fn (os_\w+)([^;]*);", clean(contracts), re.M)
    if ([r["variant"] for r in raw] != HOST.split()
            or sorted(d[0] for d in decls) != sorted(r["name"] for r in raw if r["name"] != "os_wipe")):
        raise ValueError("unexpected host record inventory")
    declarations = dict(decls)
    result = []
    for row in raw:
        variant, name, params = row["variant"], row["name"], row["params"]
        if variant == "Wipe" and name == "os_wipe" and params == [BUFFER]:
            # H6 is built into the compiler, outside the standard declarations.
            shape = ("none", ".zero", ".wipe")
        else:
            shape = decode(name, params, declarations[name])
        effect = "none" if row["effect"] is None else f"some .{row['effect']}"
        if effect != shape[0] or row["result"] != {"Int": "I64"}:
            raise ValueError(f"incorrect host effect or result type for {name}")
        result.append((model_name(variant), shape))
    return result


def generate(directory: Path, raw, controls=False):
    contracts = (ROOT / "std/intrinsics.spec.mkt").read_text(encoding="utf-8")
    rows = records(raw, contracts)
    if controls:
        for old, new in [("start .. start + n", "0 .. n"),
                         ("start: usize, n: usize", "n: usize, start: usize"),
                         ("result <= 255", "result <= 256"),
                         ("prefix(msg@, n)", "msg@"),
                         ("result == 3 || result == 15", "result == 3 || result == 9"),
                         ("writes out[0 .. 64]", "writes out[0 .. out.len()]"),
                         ("cert_pem: &[u8], key_pem: &[u8]", "key_pem: &[u8], cert_pem: &[u8]"),
                         ("uses env", "uses net"),
                         ("-4095 <= result", "-4096 <= result")]:
            try:
                changed = records(raw, contracts.replace(old, new))
            except (KeyError, ValueError):
                continue
            if changed == rows:
                raise ValueError(f"accepted host contract change to {old}")
    patterns = "\n".join("  | ." + v + " => ⟨" + ", ".join(parts) + "⟩" for v, parts in rows)
    text = f"""import Host
namespace Makoto.S1.Host

def declared : Record → Shape
{patterns}

theorem agreement (op : Record) : shape op = declared op := by
  cases op <;> rfl

end Makoto.S1.Host
"""
    (directory / "HostTable.lean").write_bytes(text.encode("utf-8"))
    print(f"Observed {len(rows)} host signatures, effects, status bounds and write windows", flush=True)
