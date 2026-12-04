"""Check the per-PC CRC64 termination ranks in independently replayable contiguous modules."""

from concurrent.futures import ThreadPoolExecutor

from norito import sha
from release.acyclic_progress import compile_module


def prove(out, template, ins, rows, pc, mut, left, right, wrapper):
    """Generate, kernel-check, and compose a disjoint cover of the actual routine's instruction words."""

    def compile_checked(name, source):
        compile_module(out, name, source, [out])

    model = (
        template
        + f"""
def raw : Array Nat := #{ins}
def rows : Array Row := #[{",".join(rows)}]
def block (start size : Nat) := (List.range' start size).all (localCheck raw rows)

theorem join {{start a b : Nat}} (l : block start a = true) (r : block (start+a) b = true) : block start (a+b) = true := by
  unfold block at *
  rw [← List.range'_append_1, List.all_append,l,r]; rfl

theorem fromBlocks (h : block 0 {len(ins)} = true) : Returns raw rows 0 := by
  apply checkedReturns _ _ _ (by decide +kernel)
  apply admitted
  have size : rows.size = {len(ins)} := by decide +kernel
  simpa only [size,List.range_eq_range'] using h

def altered := raw.set! {pc} {mut}
private theorem badPC : localCheck altered rows {pc} = false := by decide +kernel
theorem wrongBackedgeRejected : (List.range rows.size).all (localCheck altered rows) = false := by
  cases eq : (List.range rows.size).all (localCheck altered rows) with
  | false => rfl
  | true => have bad := List.all_eq_true.mp eq {pc} (List.mem_range.mpr (by decide +kernel)); rw [badPC] at bad; contradiction
theorem selfEdge : Norito.Native.ReleaseCrc.branchTarget {4 * pc} altered[{pc}]! 5 19 = some {4 * pc} ∧ altered[{pc}]! &&& 0xff00001f = 0x54000001 := by decide +kernel
theorem spins (k : Nat) : followNE altered {left} {right} {4 * pc} k = some {4 * pc} :=
  staysAt altered {left} {right} {4 * pc} {mut} (by decide) (by decide +kernel) (by decide) selfEdge.1 k
end Norito.Release.Crc64Progress
"""
    )
    compile_checked("RankBase", model)
    # No instruction is skipped, including rows with zero node credit inside a counted block.
    block_words = 32
    chunks = [(i, min(block_words, len(ins) - i)) for i in range(0, len(ins), block_words)]

    def chunk(t):
        i, size = t
        n = "RankBlock" + str(i)
        src = f"""import RankBase
namespace Norito.Release.Crc64Progress
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem at{i} : block {i} {size} = true := by decide +kernel
end Norito.Release.Crc64Progress
"""
        compile_checked(n, src)

    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(chunk, chunks))

    def term(parts):
        if len(parts) == 1:
            return "at" + str(parts[0][0])
        split = len(parts) // 2
        l = parts[:split]
        r = parts[split:]
        return f"(join (a := {sum(n for _, n in l)}) (b := {sum(n for _, n in r)}) {term(l)} {term(r)})"

    source = (
        "import Lean\n" + "\n".join(f"import RankBlock{i}" for i, _ in chunks)
        + "\nnamespace Norito.Release.Crc64Progress\nset_option maxRecDepth 32000\n"
        + f"theorem helperReturns : Returns raw rows 0 := fromBlocks {term(chunks)}\n"
    )
    if wrapper:
        source += "\n".join(wrapper) + "\n#print axioms checksumReturns\n"
    source += "#print axioms helperReturns\n#print axioms spins\nend Norito.Release.Crc64Progress\n"
    audited = ["helperReturns", "spins", "wrongBackedgeRejected"]
    if wrapper:
        audited.append("checksumReturns")
    names = ",".join("``Norito.Release.Crc64Progress." + name for name in audited)
    source += (
        "open Lean in\nrun_cmd do\n  for name in [" + names + "] do\n"
        "    for dep in ← collectAxioms name do\n"
        "      unless #[`propext, `Classical.choice, `Quot.sound].contains dep do\n"
        '        throwError "{name} depends on unexpected axiom {dep}"\n'
    )
    compile_checked("Crc64Progress", source)
    return source, {
        "base_sha256": sha(model.encode()),
        "blocks": [
            {"first": i, "words": n, "source_sha256": sha((out / f"RankBlock{i}.lean").read_bytes())}
            for i, n in chunks
        ],
    }
