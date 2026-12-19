"""Project the 34 proposed retail checkpoints and 33 exact step counts into Lean.

Regenerate inputs from the measured chain and the seeded fixture. These
projections do not replace the independent execution of every segment.
"""
from hashlib import sha256
from pathlib import Path
from struct import unpack

HERE = Path(__file__).resolve().parent
DATA_DIGEST = "9fc2ce78931ad7923ccb0547744fbd9a32c2e8fb7193d19116cae1b7be875b18"
PRINTS = {
    "SegmentReplay": ("SegmentReplay", "runAdd fault transfer visibleStep progress execute "
                      "checkpoint frame replay reject hiddenState"),
    "SegmentRetailData": ("SegmentRetailData", ""),
    "SegmentRetail": ("SegmentRetail", "layout counts aligned framed position published retail"),
}

X = tuple(f"x{i}" for i in range(31))
Q = tuple(f"q{i}" for i in range(32))
BANK = frozenset((*X, *Q, "sp", "pc", "nzcv"))


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def snapshot(state):
    """Pack low-index registers and low-address bytes in the low bits."""
    r = state.registers
    require(type(r) is dict and r.keys() == BANK, "incomplete retail register file")
    require(type(state.stack) is bytes and len(state.stack) == 4096 and
            type(state.result) is bytes and len(state.result) == 96, "wrong retail memory extent")
    for name, value in r.items():
        require(type(value) is int and 0 <= value < 1 << (128 if name in Q else 64),
                "out-of-range retail register")
    require(not r["nzcv"] & ~0xf0000000, "unexpected NZCV bits")
    values = (r["pc"], r["sp"], r["nzcv"] >> 28,
              sum(r[k] << (64*i) for i, k in enumerate(X)),
              sum(r[k] << (128*i) for i, k in enumerate(Q)),
              int.from_bytes(state.stack, "little"), int.from_bytes(state.result, "little"))
    return "⟨" + ", ".join(map(hex, values)) + "⟩"


def check_records(proof, prefixes):
    """Bind the Lean prefix constants to the independently summed columns."""
    require(len(prefixes) == 17, "wrong number of retail ledgers")
    rows = []
    for value in prefixes:
        raw = bytes.fromhex(value)
        require(len(raw) == 96, "wrong retail ledger length")
        m, sh, s, ch, c, wh, w, p, nh, n, fh, f = unpack("<12Q", raw)
        require(not (sh or ch or wh or nh or fh), "nonzero high word in retail fixture")
        rows.append("⟨"+", ".join(map(str, (m, s, c, w, p, n, f)))+"⟩")
    block = "def records : List BlockedTotals.Totals :=\n  ["+",\n   ".join(rows)+"]\n"
    require(proof.count(b"def records ") == 1 and block.encode() in proof,
            "different retail prefix sums")


def render(schedule, states):
    segments = schedule["segments"]
    require(len(states) == 34 and len(segments) == 33, "wrong retail partition")
    records = [snapshot(s) for s in states]
    costs = []
    for i, segment in enumerate(segments):
        count = segment["steps"]
        require(type(count) is int and 0 < count <= 2_000_000, "wrong segment steps")
        require(segment["name"] == ("batch" if i % 2 else "caller") and
                segment["start"] == states[i].registers["pc"] and
                segment["stop"] == states[i+1].registers["pc"], "wrong retail checkpoint")
        costs.append(count)
    require(sum(costs) == schedule["steps"] == 20_069_979, "wrong total steps")
    lines = [
        "import Std",
        "namespace NiuePay.SegmentRetailData",
        "structure Snapshot where",
        *("  "+field+" : Nat" for field in ("pc", "sp", "flags", "x", "q", "stack", "result")),
        "def costs : List Nat := "+str(costs),
        "def snapshots : List Snapshot :=",
        "  ["+",\n   ".join(records)+"]",
        "end NiuePay.SegmentRetailData",
    ]
    text = ("\n".join(lines)+"\n").encode()
    require(sha256(text).hexdigest() == DATA_DIGEST, "different retail projection")
    return text


def sources(schedule, states):
    return {name: render(schedule, states) if name == "SegmentRetailData" else
            (HERE/(name+".lean")).read_bytes() for name in PRINTS}
