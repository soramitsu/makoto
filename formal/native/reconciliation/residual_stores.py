"""Instrument the four projected scalar cuts with an ordered ledger-store log.

The audit driver checks the complete image and builds the original modules
in the same directory first. Reuse their branches, source blocks and step
functions. Never synthesize store data from the expected result. Lean checks
the log, original cut and final byte model against one another.
"""
from pathlib import Path

if __package__:
    from . import residual_checked
else:
    import residual_checked

HERE = Path(__file__).resolve().parent
NS = "A64.Residual.Stores"
PRINTS = {
    "ResidualStoresTrace": (NS, ""),
    "ResidualStoresCuts": (NS, ""),
    "ResidualStoresProof": (NS, "entryTrace checkedTrace regularTrace"),
    "ResidualStoresMixed": (NS, "mixedTrace"),
    "ResidualStoresMemory": (NS, "writeImage readback unchanged stableColumns stack"),
    "ResidualStores": (NS, "traceBatch batch"),
}


def section(name, start, stop):
    text = (HERE / (name + ".lean")).read_text()
    begin = text.index(start)
    return text[begin:text.index(stop, begin)]


def replace(text, changes):
    for old, new in changes:
        if old not in text:
            raise ValueError("expected projection fragment " + old)
        text = text.replace(old, new)
    return text


def fast(text, head):
    return replace(text, [
        ("Option Stop", "Result"), ("(s : State)", "(s : Trace State)"),
        ("t.zero", "t.cpu.zero"), ("t.carry", "t.cpu.carry"),
        ("t.x", "t.cpu.x"), ("ledger t.out", "ledger t.cpu.out"),
        ("return .done ⟨ledger t.cpu.out, t.cpu.x 8, (t.cpu.x 1).toNat⟩",
         "return (.done ⟨ledger t.cpu.out, t.cpu.x 8, (t.cpu.x 1).toNat⟩, t.writes)"),
        (f"some (.loop .{head} (a.x 8) (live d a.x))",
         f"some (.loop .{head} (a.cpu.x 8) (live d a.cpu.x), a.writes)"),
        ("(start n s d i)", "⟨start n s d i, []⟩"),
    ])


def cuts(words):
    # Replay the exact continuation wiring. Only the state and result
    # types are enlarged. Each scan calls the original arithmetic decoder.
    mixed = fast(section("ResidualMachine", "def fork ", "end NiuePay"), "mixed")
    regular = fast(section("ResidualRegular", "def branch ", "def heldWords"), "regular")
    entry = section("ResidualEntry", "def jump ", "def finish ")
    entry += section("ResidualEntry", "def entry ", "end NiuePay")
    entry = replace(entry, [
        ("Option Stop", "Result"), ("(s : State)", "(s : Trace Entry.State)"),
        ("t.x", "t.cpu.x"), ("t.test", "t.cpu.test"),
        ("(t.write 8 changes)", "{ t with cpu := t.cpu.write 8 changes }"),
        ("shape ⟨fun _ => 0, fun _ => 0, opening s, .unset, 0⟩",
         "shape ⟨⟨fun _ => 0, fun _ => 0, opening s, .unset, 0⟩, []⟩"),
    ])
    jump = section("ResidualCheckedMachine", "def jump ", "def backedge ")
    jump = replace(jump, [
        ("(a : CPU)", "(a : Trace CPU)"), ("Option Adaptive.Stop", "Result"),
        ("a.x", "a.cpu.x"), ("a.z", "a.cpu.z"), ("a.c.value", "a.cpu.c.value"),
    ])
    # The checked generator also authenticates the exact instruction list.
    original = residual_checked.modules(words)["ResidualCheckedCode"].decode()
    checked = original[original.index("private def at970"):original.index("end NiuePay")]
    checked = replace(checked, [
        ("(a : CPU)", "(a : Trace CPU)"), ("Option Adaptive.Stop", "Result"),
        ("(initial n d i)", "⟨initial n d i, []⟩"),
    ])
    return f"""import ResidualStoresTrace
namespace NiuePay.A64.Residual.Stores
open NiuePay.Batch Adaptive
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

namespace Fast
abbrev Cont := Trace State → Result
def block (fr : Bank) (r : Row) := scan State.x (stepWord fr r)
{mixed}
open Regular
def execute (fr : Bank) (r : Row) := scan State.x (Regular.step fr r)
{regular}
end Fast

namespace Begin
open Entry
abbrev Next := Trace Entry.State → Result
def block (n : Lengths) := scan Entry.State.x (Entry.step n)
def finish := stop Entry.finish
def checked := stop Entry.checked
def fast (h : Head) := stop (Entry.fast h)
{entry}
end Begin

namespace Slow
open Checked
abbrev Next := Nat → Trace CPU → Result
def update (r : Row) := follow CPU.x (Checked.update r)
def backedge := stop Checked.backedge
def finish := stop Checked.finish
{jump}
{checked}
end Slow
end NiuePay.A64.Residual.Stores
""".encode()


def modules(words):
    return {name: cuts(words) if name == "ResidualStoresCuts" else (HERE / (name + ".lean")).read_bytes()
            for name in PRINTS}
