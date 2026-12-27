"""Direct proofs of released Gate and Echo statements, including their examples.

The proof selectors are specific to the reviewed call sites. Literal arithmetic
chooses a candidate result. Lean checks it against the recursive definition.
"""

import re
import textwrap

import real_goals as real
import released_claims as released


def calls(raw):
    return re.findall(r"\((h\d+) : match (\w+) with .*?sf_valid_port \((\[.*?\]) : List Int", raw)


def patterns(literal):
    return [int(n) for n in re.findall(r"\d+", literal)]


def port_name(literal):
    return "port_bytes_" + "_".join(map(str, patterns(literal)))


def literal_proof(literal):
    b = patterns(literal)
    s = f"({b} : List Int)"
    digits = all(48 <= x <= 57 for x in b)
    value = int(bytes(b)) if digits and 1 <= len(b) <= 5 else None
    accepted = value is not None and 1 <= value <= 65535
    answer = f"some {value}" if accepted else "none"
    header = f"""theorem {port_name(literal)} (o : Option Int) (h : returned {s} o) : o = {answer} := by
"""
    if value is None:
        if not 1 <= len(b) <= 5:
            body = (
                "exact (by decide : ¬ (1 ≤ Makoto.Seq.len " + s + " ∧ Makoto.Seq.len " + s + " ≤ 5)) v.1.1.1"
            )
        else:
            bad = next(i for i, x in enumerate(b) if not 48 <= x <= 57)
            body = f"""have digit := v.1.1.2 {bad} (by decide)
    revert digit
    decide"""
        return (
            header
            + f"""  have invalid : ¬sf_valid_port {s} := by
    intro v
    {body}
  cases o with
  | none => rfl
  | some _ => exact (invalid h.1).elim
"""
        )
    cases = " ∨ ".join(f"i = {i}" for i in range(len(b)))
    prove = f"""have indices : {cases} := by simp [Makoto.Seq.len] at hi; omega
    rcases indices with {" | ".join(["rfl"] * len(b))} <;> decide"""
    result = (
        header
        + f"""  have bytesOk : ∀ i : Int, 0 ≤ i → i < Makoto.Seq.len {s} →
      0 ≤ Makoto.Seq.get {s} i ∧ Makoto.Seq.get {s} i ≤ 255 := by
    intro i lo hi
    {prove}
  have val : sf_decimal {s} (Makoto.Seq.len {s}) = {value} := by
    change sf_decimal {s} {len(b)} = {value}
    rw [sf_decimal, dif_pos bytesOk]
    simp [Makoto.Seq.len]
    repeat' first | rw [sf_decimal, dif_pos bytesOk] <;> simp [Makoto.Seq.len]
    decide
"""
    )
    if not accepted:
        return (
            result
            + """  cases o with
  | none => rfl
  | some _ =>
    have v := h.1
    unfold sf_valid_port at v
    rw [val] at v
    omega
"""
        )
    return (
        result
        + f"""  have valid : sf_valid_port {s} := by
    unfold sf_valid_port
    rw [val]
    refine ⟨⟨⟨by decide, ?_⟩, by decide⟩, by decide⟩
    intro i hi
    {prove}
  cases o with
  | none => exact (h valid).elim
  | some _ => exact congrArg some (h.2.trans val)
"""
    )


def boundaries(raw):
    steps = []
    for h, cr, lit in calls(raw):
        steps.append(f"have r{cr} := {port_name(lit)} {cr} (by cases {cr} <;> exact {h})")
    return "\n".join(steps + ["subst_vars", "decide"])


def parse_port(site, head):
    if site == "s9.postcondition.1":
        return (
            head
            + """subst t5_0
intro valid
have len := valid.1.1.1
rcases h5 with h|h
· rw [h4] at h
  have empty := of_decide_eq_true h
  omega
· rw [h12 h, h10 h, h9 h, h7 h] at h13
  have long := of_decide_eq_true h13
  omega"""
        )
    if site == "s15.invariant_entry.3":
        return head + "rw [h14, h22, h16, sf_decimal, dif_pos h1.2.2]\nsimp"
    if site == "s15.invariant_entry.4":
        return head + "exact fun _ => h14"
    if site in ("s18.overflow.1", "s20.bounds.1"):
        return head + "rw [h35] at h36\nhave step := of_decide_eq_true h36\nomega"
    if site == "s29.assert.1":
        return head + "exact h56.1.1.2 _ (by omega)"
    if site == "s30.assert.1":
        return (
            head
            + """intro valid
have digit := h57 valid
rw [h46, h43] at h48
rcases h49 with h|h
· rw [h48] at h
  have lt := of_decide_eq_true h
  omega
· rw [h54 h, h52 h, h51 h, h46, h43] at h55
  have gt := of_decide_eq_true h55
  omega"""
        )
    if site == "s15.invariant_preserved.3":
        return (
            head
            + """rw [h64, h62, h56, h60, h58, h46, h43, h37, h28, h41, h39]
conv => rhs; rw [sf_decimal, dif_pos h1.2.2, dif_neg (by omega), dif_neg (by omega)]
simp"""
        )
    if site in (
        "s15.invariant_preserved.2",
        "s15.invariant_preserved.5",
        "s15.invariant_preserved.6",
        "s15.invariant_preserved.7",
        "s15.invariant_preserved.8",
        "s15.invariant_preserved.9",
        "s34.overflow.1",
    ):
        head += """have digit : 48 ≤ x0_b ∧ x0_b ≤ 57 := by
  rcases h49 with h|h
  · rw [h53 h, h50 h] at h55
    contradiction
  · rw [h54 h, h52 h, h51 h] at h55
    rw [h48] at h
    have l := of_decide_eq_false h
    have r := of_decide_eq_false h55
    omega
"""
        if site == "s15.invariant_preserved.2":
            return (
                head
                + """intro j hj
by_cases eq : j = x1_i
· rw [h46, h43, h37, ← eq] at digit
  exact digit
· exact h27 _ (by omega)"""
            )
        if site == "s15.invariant_preserved.9":
            head += """have short : Makoto.Seq.len x0_digits ≤ 5 := by
  rcases h5 with h|h
  · rw [h11 h, h6 h] at h13
    contradiction
  · rw [h12 h, h10 h, h9 h, h7 h] at h13
    have len := of_decide_eq_false h13
    omega
"""
        return head + "omega"
    if site == "s45.postcondition.1":
        return (
            head
            + """subst t23_0
intro valid
rw [h35] at h36
have exit := of_decide_eq_false h36
rw [show x1_i = Makoto.Seq.len x0_digits by omega] at h28
have lo := valid.1.2
have hi := valid.2
rcases h38 with h|h
· rw [h37] at h
  have zero := of_decide_eq_true h
  omega
· rw [h43 h, h41 h, h40 h] at h44
  have large := of_decide_eq_true h44
  omega"""
        )
    if site in ("s46.overflow.1", "s48.postcondition.1"):
        head += """have port : 1 ≤ x1_v ∧ x1_v ≤ 65535 := by
  rcases h38 with h|h
  · rw [h42 h, h39 h] at h44
    contradiction
  · rw [h43 h, h41 h, h40 h] at h44
    rw [h37] at h
    have nz := of_decide_eq_false h
    have limit := of_decide_eq_false h44
    omega
"""
        if site == "s46.overflow.1":
            return head + "omega"
        return (
            head
            + """rw [h35] at h36
have exit := of_decide_eq_false h36
have len : x1_i = Makoto.Seq.len x0_digits := by omega
have short : Makoto.Seq.len x0_digits ≤ 5 := by
  rcases h5 with h|h
  · rw [h11 h, h6 h] at h13
    contradiction
  · rw [h12 h, h10 h, h9 h, h7 h] at h13
    have valid := of_decide_eq_false h13
    omega
have pos : 1 ≤ x1_i := by omega
rw [len] at h28 h27 pos
subst t25_0
subst t24_0
exact ⟨⟨⟨⟨⟨pos,short⟩,h27⟩,by omega⟩,by omega⟩,h28⟩"""
        )

    return arithmetic(head)


def shift(item, site, head):
    if site == "s4.invariant_entry.3":
        return head + "intros; rfl"
    if site == "s4.invariant_preserved.2":
        return (
            head
            + """intro j hj
rw [h37, updated _ _ _ _ h28.1 hj.1 h29]
split
· rw [h35, show t7_0 = j + x0_k by omega]
  exact h18 _ (by omega)
· exact h17 _ (by omega)"""
        )
    if site == "s4.invariant_preserved.3":
        return (
            head
            + """intro j hj
rw [h37, updated _ _ _ _ h28.1 (by omega) h29, if_neg (by omega)]
exact h18 _ (by omega)"""
        )
    if site == "s14.postcondition.1":
        return (
            head
            + """intro j hj
rw [h19] at h20
have exit := of_decide_eq_false h20
exact h17 j (by omega)"""
        )
    if item != "main::shift" and site == "s2.assert.1":
        return (
            head
            + """rw [h6, h5 0 (by decide), h5 1 (by decide), h5 2 (by decide), h5 3 (by decide), h1]
decide"""
        )
    if item != "main::shift" and site == "s4.assert.1":
        return (
            head
            + """rw [h11, h10 0 (by decide)]
exact h7.2"""
        )
    if site in ("s4.spec_wf.9", "s4.spec_wf.11"):
        return (
            head
            + """have len : Makoto.Seq.len x2_buf = Makoto.Seq.len x1_buf := by
  simp [h37, Makoto.Seq.len, Makoto.Seq.update, h28.1]
omega"""
        )
    if site in ("s4.invariant_preserved.1", "s7.overflow.1", "s9.bounds.1", "s11.bounds.1"):
        return head + "rw [h19] at h20\nhave lt := of_decide_eq_true h20\nomega"
    return arithmetic(head)


def frame(site, head):
    if site in ("s1.invariant_preserved.2", "s8.bounds.1", "s13.postcondition.1", "s13.postcondition.2"):
        return (
            head
            + """rcases h12 with h|h
· rw [h16 h, h14 h, h13 h] at h18
  rw [h11] at h
  have c := of_decide_eq_true h18
  have d := of_decide_eq_true h
  omega
· rw [h17 h, h15 h] at h18
  contradiction"""
        )
    if site == "s1.invariant_preserved.3":
        return (
            head
            + """intro j hj
by_cases eq : j = x1_i
· rw [h24, h22, h19, ← eq] at h25
  exact of_decide_eq_false h25
· exact h8 _ (by omega)"""
        )
    if site == "s13.postcondition.5":
        return (
            head
            + """intro _
rw [h24, h22, h19] at h25
rw [h26, Int.add_sub_cancel]
exact of_decide_eq_true h25"""
        )
    if site == "s13.postcondition.6":
        return head + "intro j hj h\nexact h8 _ (by omega)"
    if site == "s19.postcondition.1":
        return head + "exact Or.inl rfl"
    if site == "s19.postcondition.2":
        return head + "exact fun _ => rfl"
    if site == "s19.postcondition.6":
        return head + "rw [h19] at h20\nhave eq := of_decide_eq_true h20\nintro j hj h\nexact h8 _ (by omega)"
    if site in ("s20.postcondition.3", "s20.postcondition.6"):
        return (
            head
            + """rw [h19] at h20
have ne := of_decide_eq_false h20
rcases h12 with h|h
· rw [h16 h, h14 h, h13 h] at h18
  have endOfLine := of_decide_eq_false h18
  omega
· rw [h11] at h
  have exhausted := of_decide_eq_false h
  """
            + ("omega" if site == "s20.postcondition.3" else "intro j hj h\n  exact h8 _ (by omega)")
        )
    return arithmetic(head)


def arithmetic(head):
    return (
        head
        + "(try subst_vars) <;> (try simp only [decide_eq_true_eq, decide_eq_false_iff_not] at *) <;> omega"
    )


def proof(package, g):
    raw = g["raw"]
    item = g["item"]
    site = g["id"].split("#")[-1]
    if package == "gate":
        return "intros; subst_vars; simp" if item == "selection::accepts" else "decide"
    if g["kind"] == "example":
        if item in ("echo::@example5", "echo::@example6") and site == "d.example.2":
            return "simp [portValue,portCorrect]"
        if item not in ("echo::@example5", "echo::@example6") and not item.startswith("lines::"):
            return "first | decide | simp [Makoto.Seq.len] <;> omega"
        return """simp [Makoto.Seq.len,usedBytes]
all_goals
  repeat' apply And.intro
  all_goals first
    | decide
    | omega
    | intro w
      intros
      have cases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
      rcases cases with rfl | rfl | rfl | rfl <;> first | omega | decide | simp_all [Makoto.Seq.get]"""
    names = re.findall(r"\((\w+) : ", raw.splitlines()[0]) + re.findall(r"^  \((h\d+) : ", raw, re.MULTILINE)
    head = "intro " + " ".join(names) + "\n"
    if item in ("main::parses_ports", "echo::port_boundaries"):
        return head + boundaries(raw)
    if item == "echo::parse_port":
        return parse_port(site, head)
    if item in ("main::shift", "main::shifting_keeps_the_next_line_and_partial_tail"):
        return shift(item, site, head)
    if item == "lines::frame":
        return frame(site, head)
    return arithmetic(head)


def code(package, rows):
    lines = [
        "import EchoValues\nopen MakotoPkg.m_echo" if package == "echo" else "import MakotoPkg.Defs",
        """namespace Makoto.S1.WindowsValues
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
""",
    ]
    literals = dict.fromkeys(lit for g in rows for _, _, lit in calls(g["raw"]))
    real.require(len(literals) == (20 if package == "echo" else 0), "changed literal port inventory")
    lines.extend(map(literal_proof, literals))
    targets = [port_name(lit) for lit in literals]
    for i, g in enumerate(rows):
        body = textwrap.indent(proof(package, g), "  ")
        lines.append(f"-- {g['id']}\ntheorem claim{i} :\n{g['raw']} := by\n{body}\n")
        targets.append(f"claim{i}")
    return "\n".join(lines) + "\nend Makoto.S1.WindowsValues\n", targets


def check(args, package, prior):
    """Check the complement of the other proof modules, independent of generation."""
    real.require(package in ("echo", "gate"), "unexpected package")
    data = released.packet(args, package)
    prelude = released.package.sources()["Makoto.Prelude"]
    existing = set(prior)
    rows = [r for r in released.bind(package, data, prelude) if r["id"] not in existing]
    ids = [r["id"] for r in rows]
    real.require(len(ids) == (159 if package == "echo" else 6), "changed value proof inventory")
    refused = released.controls(package, data, prelude, ids)
    text, targets = code(package, rows)
    modules = {}
    if package == "echo":
        modules["EchoValues"] = (real.HERE / "EchoValues.lean").read_text(encoding="utf-8")
        targets.extend(["updated", "usedBytes", "portValue", "portCorrect"])
    modules["WindowsValues"] = text
    released.replay(
        args.work.resolve() / "values",
        args.checked,
        modules,
        ["Makoto.S1.WindowsValues." + t for t in targets],
        ["WindowsValues"],
        data[2]["definitions"],
    )
    real.require(data == released.packet(args, package), "changed value proof inputs")
    print(f"Proved {len(ids)} additional {package} questions and refused {refused} changes.", flush=True)
    return ids
