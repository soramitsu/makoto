"""Project the pinned adapter's boot layout and runtime counters to Lean.

Only decoded integers enter the generated module. Runtime instrumentation,
C execution and the interpretation of descriptor bits remain external.
"""
from pathlib import Path
from struct import iter_unpack, unpack

if __package__:
    from . import vector_continuous as continuous
else:
    import vector_continuous as continuous

HERE = Path(__file__).resolve().parent
check, digest = continuous.check, continuous.digest
ADAPTER = {
    "vector_continuous.h": "69c30023f42df30ea2dc4464d68ebbaa06281aef2200915b40776f07cf031dae",
    "vector_sail.c": "c50ff8af5cc1263b7157d8cb05e4157419c914093966e54917d9c92a59619ba8",
    "vector_trace.h": "d62369f2f4740f281a79bece878ebcb6db4e9b9aa2b2ecc2bab92492f5d07ba3",
}
PRINTS = {"RetailBoot": ("RetailBoot", ""),
          "RetailMonitor": ("RetailMonitor", "layout geometry disjoint counter unchanged entries mapping image tableBytes "
                            "storeRegion configuration writes trajectory controls")}


def boot_module(header, controls):
    """Read all thirteen command spans and the entire counter observation."""
    check(len(header) == 1024, "wrong boot header size")
    continuous.check_controls(controls)
    spans = list(iter_unpack("<QQ", header[816:]))
    counts = unpack("<89Q", controls)
    table = bytearray()
    for index in range(4, 16):
        block = (index << 30) | 0x741 | (1 << 53) | (0x80 if index == 4 else 1 << 54)
        table.extend(block.to_bytes(8, "little"))
    text = ["namespace NiuePay.RetailBoot", f"def samples : Nat := {counts[0]}",
            f"def initial : List Nat := {list(counts[1:45])}",
            f"def deviations : List Nat := {list(counts[45:])}",
            f"def descriptors : List Nat := {list(table)}",
            f"def spans : List (Nat × Nat) := {spans}", "end NiuePay.RetailBoot", ""]
    return "\n".join(text).encode()


def proof_inputs(trial, run):
    for name, pin in ADAPTER.items():
        check(digest((HERE/name).read_bytes()) == pin, "changed observation adapter")
    raw = continuous.read(run/"control.bin", 712, "missing runtime control record")
    request, _ = continuous.boot_image(trial.live, trial.columns)
    source = boot_module(request[:1024], raw)
    return {"RetailBoot": source, "RetailMonitor": (HERE/"RetailMonitor.lean").read_bytes()}, {
        "request": digest(request), "controls": digest(raw), "adapter": ADAPTER,
        "scope": "counter arithmetic and boot descriptor layout under the monitor correspondence"
    }

