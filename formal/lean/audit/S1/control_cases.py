"""Observe whole-root loans through conditional joins, loop cuts and self-calls."""

import extended
import mutable_cases


# Check all changes to statement digests, even on rows that remain valid.
# Counterexamples use the binder order of the one false row in each case.
CASES = (
    ("Branch", 3, "20c7abb0b8cf84cb8b150fa21d7ed545c2a7e09036486fcbd0e78281f2c85e20", (
        ("Positive", b"put(&mut x, y);", b"put(&mut x, 0);", [2, 3],
         2, "main::choose#s4.postcondition.1", [0, 1, 1, 0, 0, 0, 0, 0]),
        ("Zero", b"put(&mut x, 0);", b"put(&mut x, 1);", [2, 3],
         2, "main::choose#s4.postcondition.1", [0, 0, 0, 0, 0, 1, 1, 1]),
    )),
    ("Loop", 13, "2ccf1116196aecf44c88befbcc32b71fc9e0a378e4408271229e38c0e17bb842", (
        # The weakened helper summary permits a lost unit on return.
        ("Weak", b"y as int == (old(y)", b"y as int <= (old(y)", [4, 7, 8],
         7, "main::drain#s1.invariant_preserved.1", [1, 0, 1, 1, 0, 1, 0, 0, 0, 0]),
        ("Growth", b"decreases x as int", b"decreases y as int", [8],
         8, "main::drain#s1.termination.1", [1, 0, 1, 1, 0, 1, 0, 1, 0, 1]),
        ("Guard", b"requires x > 0", b"requires x > 1", [1, 2, 3, 4, 9],
         9, "main::drain#s3.precondition.1", [1, 0, 1, 1, 0, 1]),
    )),
    ("Recursion", 4, "76af40fee7c8d6be443936735251dc8ab04da93d141f76611a5265247d29ebdc", (
        ("Stall", b"x = x - 1;", b"x = x - 0;", [1, 2, 3, 4],
         2, "main::descend#s4.termination.1", [1, 1, 1, 1]),
        ("Exit", b"if x > 0", b"if x > 1", [1, 2, 3, 4],
         3, "main::descend#s6.postcondition.1", [1, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
        ("Underflow", b"x = x - 1;", b"x = x - 2;", [1, 2, 3, 4],
         1, "main::descend#s2.overflow.1", [1, 1]),
    )),
    ("Combined", 11, "c154798d9cd4db9c1435b929839fd56095d5909ce0e91e365e0e5c4f79c22051", (
        ("Stale", b"    before\n", b"    x\n", [11],
         11, "main::reach#s8.postcondition.2", [1, 0, 1, 0, 0]),
        ("Stuck", b"            x = x - 1;", b"            x = x - 0;", [6, 7, 9],
         7, "main::reach#s1.termination.1", [1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1]),
    )),
    ("Early", 6, "990109db306a30c664976688f5ef0cd847b6032a3e481aee73a62b3b09872927", (
        ("Return", b"return rest;", b"return 1;", [4],
         4, "main::clear#s6.postcondition.2", [1, 1, 0, 0, 0, 0, 0, 0, 0]),
        ("Base", b"if x > 0", b"if x > 1", [1, 2, 3, 4, 5, 6],
         5, "main::clear#s7.postcondition.1", [1, 0]),
    )),
    ("Jump", 7, "25560324507f01422776029041312259f8e19225cfdedd4cbe21305491f219a8", (
        ("Continue", b"let next = x - 1;", b"let next = x - 0;", [3, 4, 5],
         5, "main::reset#s7.termination.1", [2, 2, 2, 1, 1, 2, 2, 2]),
        ("Break", b"put(&mut x, 0);", b"put(&mut x, 1);", [6, 7],
         6, "main::reset#s10.postcondition.1", [1, 1, 1, 1, 0, 1, 1, 1, 1]),
    )),
    ("Deep", 10, "a496b1dc0ec890b3ba80526915c6577cb0add507c3c682bea1bffb71847ffeb8", (
        ("Continue", b"let next = x - 1;", b"let next = x - 0;", [6, 7, 8],
         8, "main::reset#s10.termination.1", [2, 2, 2, 1, 2, 2, 1, 1, 2, 2, 2]),
        ("Break", b"put(&mut x, 0);", b"put(&mut x, 1);", [9, 10],
         9, "main::reset#s13.postcondition.1", [1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1]),
    )),
)
MODULES = [f"Mutable{case}" for case, *_ in CASES]
NAMES = [f"Mutable.Cases.{case}.{thm}" for case, *_ in CASES for thm in
         ("projected", "matched", "observed_valid", "accepted", "result")]
CONTROLS = [f"Mutable.Cases.{case}.{edit}.{thm}" for case, _, _, edits in CASES
            for edit, _, _, _, row, *_ in edits for thm in (f"false_row_{row}", "rejected")]


def guarded(count, index, carrier):
    # Use the Boolean carrier once per row so omega need not split on
    # each guarded assignment, summary and version independently.
    return f"""  iterate {count}
    refine valid_cons ?_ ?_
    · intro ρ fit
      have binary : ρ {index} = 0 ∨ ρ {index} = 1 := fit.{carrier}
      rcases binary with flag | flag <;> simp [Holds,Term.holds,Term.val,flag]
      all_goals intros
      all_goals omega
"""


PROOFS = {
    "Recursion": guarded(4, 1, "1") + "  simp [Valid]\n",
    # First check lower. In reach, entry uses no guard, while preservation
    # and descent use the nested if guard after the loop test.
    "Combined": guarded(4, 2, "1") + """  refine valid_cons ?_ ?_
  · simp [Goal.valid,Fits,FitsAt,Holds,Term.holds,Term.val]
    all_goals intros
    all_goals omega
""" + guarded(2, 5, "2.1") + "  flow_valid\n",
}


def proof(case, info):
    if case != "Deep":
        return PROOFS.get(case, "  flow_valid\n")
    # Avoid splitting every guarded equality from the nested exit join.
    selected = ([3], [2], [5, 8, 11], [6, 7, 12, 13], [8], [10, 12, 13],
                [5, 8, 11, 16, 19, 20], [4, 8, 11, 16, 19, 20],
                [4, 6, 7, 8, 19, 20, 21, 22], [])
    return extended.selected_proof(info, selected)


def cleared(index):
    return f"""
theorem result {{q : Mutable.Table}} (read : CoreBytes.Projected bytes Mutable.decode q)
    (x : Int) (wx : wf x) :
    let p := Mutable.program q
    let s := initial [x]
    Terminates p (p.lookup {index}).body s ∧
    (∃ t g, Run p (p.lookup {index}).body s t (.ret 0) g ∧ g ∧ t 0 = some 0) ∧
    ∀ t v g, Run p (p.lookup {index}).body s t (.ret v) g → g ∧ v = 0 ∧ t 0 = some 0 := by
  cases projected.unique read
  have ready : ((Mutable.program ds).lookup {index}).pre (initial [x]) := by
    change ∃ xs, initial [x] = initial xs ∧ xs.length = 1 ∧
      (∀ x ∈ xs, wf x) ∧ clauses (initial [x]) none []
    exact ⟨[x],rfl,rfl,by simpa using wx,by simp [clauses]⟩
  refine answer {index} (frame := fun t => t 0 = some 0) (accepted ds projected) ready (by core_refl) ?_
  intro t v h
  have live : ∀ i, i < 1 → (t i).isSome = true := h.1.live
  have spec : clauses (pair (initial [x]) t) (some v)
      [.binary .eq (.reg 0) (.num 0),.binary .eq .result (.reg 0)] := h.2.2
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (live 0 (by decide))
  simp [clauses,holds,eval,compute,pair,ha] at spec
  exact ⟨spec.2.2.trans spec.1.2,ha.trans (congrArg some spec.1.2)⟩
"""


RESULT = {
    "Branch": """
theorem result {q : Mutable.Table} (read : CoreBytes.Projected bytes Mutable.decode q)
    (x y : Int) (wx : wf x) (wy : wf y) :
    let p := Mutable.program q
    let s := initial [x,y]
    let frame := fun t : State => t 0 = some y ∧ t 1 = some y
    Terminates p (p.lookup 6).body s ∧
    (∃ t g, Run p (p.lookup 6).body s t (.ret y) g ∧ g ∧ frame t) ∧
    ∀ t v g, Run p (p.lookup 6).body s t (.ret v) g → g ∧ v = y ∧ frame t := by
  cases projected.unique read
  have ready : ((Mutable.program ds).lookup 6).pre (initial [x,y]) := by
    change ∃ xs, initial [x,y] = initial xs ∧ xs.length = 2 ∧
      (∀ x ∈ xs, wf x) ∧ clauses (initial [x,y]) none []
    exact ⟨[x,y],rfl,rfl,by simp [wx,wy],by simp [clauses]⟩
  refine answer 6 (accepted ds projected) ready (by core_refl) ?_
  intro t v h
  have live : ∀ i, i < 2 → (t i).isSome = true := h.1.live
  have frozen : t 1 = some y := h.1.frozen 1 (by decide +kernel) (by decide +kernel)
  have spec : clauses (pair (initial [x,y]) t) (some v)
      [.binary .eq (.reg 0) (.reg 3),.binary .eq .result (.reg 0)] := h.2.2
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (live 0 (by decide))
  simp [clauses,holds,eval,compute,pair,initial,ha] at spec
  exact ⟨spec.2.2.trans spec.1.2,ha.trans (congrArg some spec.1.2),frozen⟩
""",
    "Loop": """
theorem result {q : Mutable.Table} (read : CoreBytes.Projected bytes Mutable.decode q)
    (x y : Int) (wx : wf x) (wy : wf y) (bound : x + y ≤ 4294967295) :
    let p := Mutable.program q
    let s := initial [x,y]
    let frame := fun t : State => t 0 = some 0 ∧ t 1 = some (x + y)
    Terminates p (p.lookup 6).body s ∧
    (∃ t g, Run p (p.lookup 6).body s t (.ret (x + y)) g ∧ g ∧ frame t) ∧
    ∀ t v g, Run p (p.lookup 6).body s t (.ret v) g → g ∧ v = x + y ∧ frame t := by
  cases projected.unique read
  have ready : ((Mutable.program ds).lookup 6).pre (initial [x,y]) := by
    change ∃ xs, initial [x,y] = initial xs ∧ xs.length = 2 ∧
      (∀ x ∈ xs, wf x) ∧ clauses (initial [x,y]) none
        [.binary .le (.binary .add (.reg 0) (.reg 1)) (.num 4294967295)]
    exact ⟨[x,y],rfl,rfl,by simp [wx,wy],
      by simp [clauses,holds,defined,eval,compute,initial,wx,wy,bound]⟩
  refine answer 6 (accepted ds projected) ready (by core_refl) ?_
  intro t v h
  have live : ∀ i, i < 2 → (t i).isSome = true := h.1.live
  have spec : clauses (pair (initial [x,y]) t) (some v)
      [.binary .eq (.reg 0) (.num 0),.binary .eq (.reg 2) (.binary .add (.reg 1) (.reg 3)),
       .binary .eq .result (.reg 2)] := h.2.2
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (live 0 (by decide))
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (live 1 (by decide))
  simp [clauses,holds,eval,compute,pair,initial,ha,hb] at spec
  exact ⟨spec.2.2.2.trans spec.2.1.2,ha.trans (congrArg some spec.1.2),
    hb.trans (congrArg some spec.2.1.2)⟩
""",
    "Recursion": cleared(5),
    "Early": cleared(5),
    "Jump": cleared(6),
    "Deep": cleared(6),
    "Combined": """
theorem result {q : Mutable.Table} (read : CoreBytes.Projected bytes Mutable.decode q)
    (x y : Int) (wx : wf x) (wy : wf y) (bound : x ≥ y) :
    let p := Mutable.program q
    let s := initial [x,y]
    let frame := fun t : State => t 0 = some y ∧ t 1 = some y
    Terminates p (p.lookup 6).body s ∧
    (∃ t g, Run p (p.lookup 6).body s t (.ret x) g ∧ g ∧ frame t) ∧
    ∀ t v g, Run p (p.lookup 6).body s t (.ret v) g → g ∧ v = x ∧ frame t := by
  cases projected.unique read
  have ready : ((Mutable.program ds).lookup 6).pre (initial [x,y]) := by
    change ∃ xs, initial [x,y] = initial xs ∧ xs.length = 2 ∧
      (∀ x ∈ xs, wf x) ∧ clauses (initial [x,y]) none [.binary .ge (.reg 0) (.reg 1)]
    exact ⟨[x,y],rfl,rfl,by simp [wx,wy],
      by simp [clauses,holds,defined,eval,compute,initial,wx,wy,bound]⟩
  refine answer 6 (accepted ds projected) ready (by core_refl) ?_
  intro t v h
  have live : ∀ i, i < 2 → (t i).isSome = true := h.1.live
  have frozen : t 1 = some y := h.1.frozen 1 (by decide +kernel) (by decide +kernel)
  have spec : clauses (pair (initial [x,y]) t) (some v)
      [.binary .eq (.reg 0) (.reg 2),.binary .eq .result (.reg 1)] := h.2.2
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (live 0 (by decide))
  simp [clauses,holds,eval,compute,pair,initial,ha,frozen] at spec
  exact ⟨spec.2.2,ha.trans (congrArg some spec.1.2),frozen⟩
""",
}


def generate(directory, exe, work, controls, kamotsu):
    mutable_cases.generate_suite(directory, exe, work, controls, kamotsu,
                                 folder="control", cases=CASES, results=RESULT, proof=proof)
