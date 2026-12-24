import BorrowCertLink

/-! Read a single authenticated row by its zero-based position. A row
includes the certificate actually decoded and its successful matrix check.
The two prepared field-slice proofs retain their own decoder. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link
open NativeProof EvidenceReplay

/-- Length is part of the encoding, so even trailing zero octets
are determined by the packed representation. -/
theorem injective {xs ys : Bytes} (h : Identity.pack xs = Identity.pack ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    have len : 0 = ys.length := congrArg Prod.fst h
    exact (List.length_eq_zero_iff.mp len.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil =>
      have len : xs.length + 1 = 0 := congrArg Prod.fst h
      omega
    | cons y ys =>
      have len : xs.length + 1 = ys.length + 1 := congrArg Prod.fst h
      have packed : x.toNat + ((Identity.pack xs).2 <<< 8) =
          y.toNat + ((Identity.pack ys).2 <<< 8) := congrArg Prod.snd h
      rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq] at packed
      have capX := UInt8.toNat_lt x
      have capY := UInt8.toNat_lt y
      have first : x = y := UInt8.toNat_inj.mp (by omega)
      have rest : Identity.pack xs = Identity.pack ys :=
        Prod.ext (Nat.succ.inj len) (by omega)
      rw [first,ih rest]

theorem exactPayloads {k : Nat} {r s : Release} {p q : Packet}
    (left : Bound k r p) (right : Bound k s q) :
    p.input.core = q.input.core ∧ p.input.evidence = q.input.evidence := by
  have same := Option.some.inj (left.archived.symm.trans right.archived)
  subst s
  exact ⟨injective (left.packed.trans right.packed.symm),left.files.trans right.files.symm⟩

def Certified (e : Expected) (raw : Bytes) :=
  ∃ c w rows, EvidenceRead.read raw = some c ∧ c.toExpected = e ∧ raw = EvidenceWire.render c ∧
    MixedReceipt.check kernel 2048 w rows c.weights = true

theorem regular {e : Expected} {raw : Bytes} {leaf : Leaf}
    (ok : replay leaf e raw = some ()) : Certified e raw := by
  obtain ⟨c,read,same,rendered,_,_,_,_,checked⟩ := contents ok
  exact ⟨c,leaf.width,leaf.rows,read,same,rendered,checked⟩

theorem sliced {e : Expected} {raw : Bytes} {second : Bool}
    (ok : FieldSlice.Receipt.replay second kernel e raw = some ()) : Certified e raw := by
  obtain ⟨c,w,rows,seen,same,rendered,_,_,checked⟩ :=
    MixedReceipt.prepared_contents _ _ _ _ _ _ ok
  simp only [FieldSlice.Receipt.prepared,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at seen
  obtain ⟨d,read,_,_,rfl⟩ := seen
  exact ⟨d,w,rows,read,same,rendered,checked⟩

inductive Paired : List Expected → List Bytes → Prop where
  | nil : Paired [] []
  | cons {e b es bs} : Certified e b → Paired es bs → Paired (e :: es) (b :: bs)

theorem paired {k : Nat} {es : Bundle Expected} {bs : Bundle Bytes} (ok : Issued k es bs) :
    Paired (Identity.ordered es) (Identity.ordered bs) :=
  .cons (regular ok.one) (.cons (regular ok.two) (.cons (regular ok.three)
    (.cons (regular ok.four) (.cons (regular ok.five) (.cons (regular ok.six)
    (.cons (regular ok.seven) (.cons (regular ok.eight) (.cons (sliced ok.nine)
    (.cons (sliced ok.ten) (.cons (regular ok.eleven) (.cons (regular ok.twelve)
    (.cons (regular ok.thirteen) (.cons (regular ok.fourteen) (.cons (regular ok.fifteen)
    (.cons (regular ok.sixteen) .nil)))))))))))))))

theorem certificate {es : List Expected} {bs : List Bytes} (ok : Paired es bs)
    {i : Nat} {e : Expected} {raw : Bytes}
    (left : es[i]? = some e) (right : bs[i]? = some raw) : Certified e raw := by
  induction ok generalizing i with
  | nil => contradiction
  | cons head _ ih =>
    cases i with
    | zero => cases left; cases right; exact head
    | succ i => exact ih left right

private theorem pair {α β γ : Type} {xs : List α} {ys : List β} {f : α → γ} {g : β → γ}
    (same : xs.map f = ys.map g) {i : Nat} {x : α} {y : β}
    (left : xs[i]? = some x) (right : ys[i]? = some y) : f x = g y := by
  have both := congrArg (fun zs => zs[i]?) same
  simpa only [List.getElem?_map,left,right,Option.map_some,Option.some.injEq] using both

private theorem item {α : Type} (xs : List α) (i : Nat) (n : i < xs.length) :
    ∃ x, xs[i]? = some x := ⟨xs[i],List.getElem?_eq_getElem n⟩

theorem lengths {k : Nat} {r : Release} {p : Packet} (ok : Bound k r p) :
    p.manifest.rows.length = 16 ∧ p.input.statements.length = 16 ∧
    p.input.evidence.length = 16 := by
  have rows : p.manifest.rows.length = 16 := by
    simpa [Identity.ordered,Identity.listed] using (congrArg List.length ok.claimed).symm
  refine ⟨rows,?_,?_⟩
  · simpa [Identity.computed,Identity.listed,rows] using congrArg List.length ok.goals
  · simp [ok.files,Identity.ordered]

def AtRow (r : Release) (p : Packet) (i : Nat) :=
  ∃ id statement key file raw e,
    p.manifest.rows[i]? = some (id,key,file) ∧
    p.input.statements[i]? = some (id,statement) ∧ p.input.evidence[i]? = some raw ∧
    (Identity.ordered r.identities)[i]? = some e ∧
    Identity.hash "goal" (Identity.goal p.manifest statement) = some key ∧
    Identity.hash "evidence" raw = some file ∧ e.id = id ∧ Identity.spell e.goal = key ∧
    Identity.spell e.base = p.manifest.base ∧ Certified e raw

theorem position {k : Nat} {r : Release} {p : Packet} (ok : Bound k r p)
    {i : Nat} (small : i < 16) : AtRow r p i := by
  obtain ⟨rows,texts,files⟩ := lengths ok
  obtain ⟨⟨id,key,file⟩,rowAt⟩ := item p.manifest.rows i (by rw [rows]; exact small)
  obtain ⟨⟨name,statement⟩,textAt⟩ := item p.input.statements i (by rw [texts]; exact small)
  obtain ⟨raw,rawAt⟩ := item p.input.evidence i (by rw [files]; exact small)
  obtain ⟨e,eAt⟩ := item (Identity.ordered r.identities) i (by simpa [Identity.ordered] using small)
  have goals := ok.goals
  have evidence := ok.evidence
  have claimed := ok.claimed
  unfold Identity.computed Identity.listed at goals
  unfold Identity.fileKeys at evidence
  unfold Identity.listed at claimed
  have g := pair goals textAt rowAt
  have c := pair claimed eAt rowAt
  change (name,Identity.hash "goal" (Identity.goal p.manifest statement)) = (id,some key) at g
  change (e.id,some (Identity.spell e.goal)) = (id,some key) at c
  simp only [Prod.mk.injEq,Option.some.injEq] at g c
  have same := g.1
  subst name
  refine ⟨id,statement,key,file,raw,e,rowAt,textAt,rawAt,eAt,g.2,pair evidence rawAt rowAt,c.1,c.2,?_,?_⟩
  · have ordered := congrArg (fun xs => xs[i]?) ok.ordered
    simpa only [List.getElem?_map,eAt,Option.map_some,List.getElem?_replicate_of_lt small,
      Option.some.injEq] using ordered
  · exact certificate (paired ok.release.replayed) eAt (by rw [← ok.files]; exact rawAt)

end Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link
