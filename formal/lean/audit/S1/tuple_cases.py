"""Check lexicographic descent on direct self-calls and three loop edges."""

import extended
import flow_controls


# Changed rows are one-based in the observed order. Each mutation leaves
# exactly one termination goal open. The values follow its binder order.
CASES = (
    ("Pair", 7, "ad4e8382dc97b2b9ed974d2ad31aa9359779bb4e2047af7423586a485d327b46", (
        ("Equal", b"y - 1", b"y - 0", [1, 2, 3],
         2, "main::descend#s3.termination.1", [0, 1, 1, 1]),
        ("Grow", b"descend(x, y - 1)", b"descend(1, y - 1)", [2],
         2, "main::descend#s3.termination.1", [0, 1, 1, 0]),
        ("Reset", b"x - 1, 1", b"x - 0, 1", [4, 5, 6],
         5, "main::descend#s8.termination.1", [1, 0, 0, 1, 1]),
    )),
    ("Chain", 11, "b334cefa6af94c665f22d53449749f64def1b0f3155bd28dbf8b0288156974fc", (
        # The middle component increases from -2 to -1. Mapping both
        # values to zero before the equality check would admit this edge.
        ("Raw", b"(k as int) - 1", b"(k as int) - 1 - (m as int)", [3, 6, 9],
         6, "main::drain#s9.termination.1", [1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0]),
        ("Negative", b"(k as int) - 1", b"(k as int) - 2", [3, 6, 9],
         9, "main::drain#s15.termination.1", [1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1]),
        ("Stopped", b"n = n - 1", b"n = n - 0", [2, 3, 10],
         3, "main::drain#s3.termination.1", [1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1]),
    )),
)
MODULES = [f"Tuple{case}" for case, *_ in CASES]
NAMES = [f"Bridge.EdgeCases.{case}.{thm}" for case, *_ in CASES for thm in
         ("projected", "allowed", "matched", "observed_valid", "accepted", "result")]
CONTROLS = [f"Bridge.EdgeCases.{case}.{edit}.{thm}" for case, _, _, edits in CASES
            for edit, _, _, _, row, *_ in edits for thm in (f"false_row_{row}", "rejected")]


PAIR = """
theorem accepted : ∀ q, CoreBytes.Projected bytes decodeFlow q → Correct (program q) :=
  Extended.released projected allowed matched observed_valid

theorem result {q : Table} (read : CoreBytes.Projected bytes decodeFlow q)
    (x y : Int) (wx : wf x) (wy : wf y) :
    let p := program q
    Terminates p (p.lookup 5).body (initial [x,y]) ∧
    (∃ t g, Run p (p.lookup 5).body (initial [x,y]) t (.ret 0) g ∧ g) ∧
    ∀ v, (∃ t g, Run p (p.lookup 5).body (initial [x,y]) t (.ret v) g) ↔ v = 0 := by
  cases projected.unique read
  have ok := accepted ds projected
  have input : ((program ds).lookup 5).pre = fun s =>
      ∃ xs, s = initial xs ∧ xs.length = 2 ∧ (∀ x ∈ xs, wf x) ∧ clauses s none [] := by
    core_refl
  have output : ((program ds).lookup 5).post = fun s _ v =>
      wf v ∧ clauses s (some v) [.binary .eq .result (.num 0)] := by
    core_refl
  have ready : ((program ds).lookup 5).pre (initial [x,y]) := by
    rw [input]
    exact ⟨[x,y],rfl,rfl,by simp [wx,wy],by simp [clauses]⟩
  have value {t v} (postcond : ((program ds).lookup 5).post (initial [x,y]) t v) : v = 0 := by
    rw [output] at postcond
    simpa [eval,compute] using (postcond.2 _ List.mem_cons_self).2
  obtain ⟨term,t,v,g,run,checked,postcond⟩ := ok.total _ _ ready (total _ _)
  have returned := value postcond
  subst v
  refine ⟨term,⟨t,g,run,checked⟩,fun z => ⟨?_,?_⟩⟩
  · rintro ⟨u,h,exec⟩
    obtain ⟨w,same,spec⟩ := (ok.safe _ _ ready _ _ _ exec).2.resolve_left (by simp)
    cases same
    exact value spec
  · rintro rfl
    exact ⟨t,g,run⟩
"""


def generate(directory, exe, work, controls, kamotsu):
    from production import HERE, observe, verify_release

    spec = (HERE / "flow/main.spec.mkt").read_bytes()
    for case, count, digest, edits in CASES:
        src = (HERE / f"tuple/{case.lower()}.mkt").read_bytes().replace(b"\r\n", b"\n")
        raw, info = observe(exe, work, src, spec, flow=True, flow_count=count)
        if info["core"] != "sha256:" + digest:
            raise ValueError(f"unexpected {case} Core identity")
        if kamotsu is not None:
            verify_release(kamotsu, raw, info, sources=(src, spec))
        print(f"Observed {info['core']} with {len(raw)} bytes and {count} {case} goals", flush=True)
        text = extended.HEADER + f"\nnamespace {case}\n" + extended.evidence(raw, info)
        text += extended.validity(case, info)
        text += PAIR if case == "Pair" else extended.ACCEPT
        if controls:
            for edit, old, new, changes, row, name, values in edits:
                if src.count(old) != 1:
                    raise ValueError(f"missing or repeated mutation site for {edit}")
                candidate = src.replace(old, new)
                altered, goals = observe(exe, work, candidate, spec, flow=True, flow_count=count)
                flow_controls.compare_rows(info, goals, changes)
                if kamotsu is not None:
                    verify_release(kamotsu, altered, goals, sources=(candidate, spec), open_ids=(name,))
                text += f"\nnamespace {edit}\n" + extended.evidence(altered, goals)
                text += extended.rejection(case, goals, row, name, values) + f"\nend {edit}\n"
        text += f"\nend {case}\n\nend Makoto.S1.Bridge.EdgeCases\n"
        (directory / f"Tuple{case}.lean").write_bytes(text.encode("utf-8"))
