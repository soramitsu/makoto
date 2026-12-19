"""Bind the complete thin ARM64 chain image to the caller and batch proofs.

The only image input to the decoder is a literal for each little-endian
4 KiB page. The expected caller words below use the unslid, fixed layout.
The batch words come from the same input as the scalar and SIMD proofs.
Lean independently checks the command, symbol, start, fixup and call data.
Use the report only after the modules pass Lean and leanchecker.
"""
from hashlib import sha256
from pathlib import Path
import re
import struct

HERE = Path(__file__).resolve().parent
BASE = 0x100000000
FIRST, ADAPTER, BATCH, PANIC = 0x3080, 0x1098c, 0x449d0, 0x45b78
PRINTS = {
    "LinkedMach": ("Mach", ""),
    "LinkedMachFixups": ("Mach", "contained"),
    "LinkedMachImage": ("Mach", ""),
    "LinkedMachProof": ("Mach", "formatOK mapped names boundaries patches direct "
                         "closureCode adapterCode batchCode batchWord binding"),
    "LinkedMachControls": ("Mach.Controls", "architecture permissions relocations "
                            "symbolValue startDelta rebaseText lazyText callerTarget "
                            "adapterTarget instruction"),
}


def _inputs(image, words):
    if len(words) != 989 or any(type(x) is not int or not 0 <= x < 2**32 for x in words):
        raise ValueError("expected the 989 words passed to the residual proof")
    with Path(image).open("rb") as stream:
        data = stream.read(0x84001)
    if not 533048 <= len(data) <= 0x84000:
        raise ValueError("outside the supported thin Mach-O layout")
    return (data, data[FIRST:FIRST+281*4], data[ADAPTER:ADAPTER+77*4],
            struct.pack("<989I", *words))


def report(image, words):
    data, closure, adapter, kernel = _inputs(image, words)
    if data[BATCH:BATCH+len(kernel)] != kernel:
        raise ValueError("batch differs at the checked text offset")
    return {"image_sha256": sha256(data).hexdigest(), "image_bytes": len(data),
            "closure_sha256": sha256(closure).hexdigest(),
            "adapter_sha256": sha256(adapter).hexdigest(),
            "batch_sha256": sha256(kernel).hexdigest(),
            "first": BASE+FIRST, "adapter": BASE+ADAPTER,
            "batch": BASE+BATCH, "panic": BASE+PANIC}


def _pages(data):
    """A balanced literal lookup keeps kernel reduction shallow."""
    pages = [data[i:i+4096] for i in range(0, len(data), 4096)]

    def split(lo, hi):
        if hi == lo+1:
            return "0x" + pages[lo][::-1].hex()
        mid = (lo+hi)//2
        return f"(if index < {mid} then {split(lo, mid)} else {split(mid, hi)})"

    expr = f"if index < {len(pages)} then {split(0, len(pages))} else 0"
    # Reject lossy serialization, including omitted high zero bytes.
    literals = re.findall(r"0x([0-9a-f]+)", expr)
    if b"".join(bytes.fromhex(s)[::-1] for s in literals) != data:
        raise ValueError("image page round trip")
    return expr


def _literal(data):
    return "[" + ", ".join(hex(w) for (w,) in struct.iter_unpack("<I", data)) + "]"


def modules(image, words):
    data, closure, adapter, kernel = _inputs(image, words)
    source = f"""import Std
namespace NiuePay.Mach
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
def length : Nat := {len(data)}
def pages (index : Nat) : Nat := {_pages(data)}
def closureWords : List Nat := {_literal(closure)}
def adapterWords : List Nat := {_literal(adapter)}
def batchWords : List Nat := {_literal(kernel)}
end NiuePay.Mach
"""
    return {name: source.encode() if name == "LinkedMachImage" else
            (HERE / (name + ".lean")).read_bytes() for name in PRINTS}
