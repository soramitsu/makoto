import LoanRecognizeReleaseIndex

/-! At each actual index the statement and the canonical certificate
carry the same obligation ID, goal digest and ordered replay base. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 65536

theorem readList {α β : Type} {xs : List α} {ys : List β} {f : α → Option β} :
    xs.mapM f = some ys ↔ xs.map f = ys.map some := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    rw [List.mapM_cons]
    cases h : f x with
    | none => cases ys <;> simp [h]
    | some y =>
      cases tail : xs.mapM f with
      | none =>
        have bad : ∀ zs : List β, xs.map f ≠ zs.map some := by
          intro zs eq
          have got := ih.mpr eq
          rw [tail] at got
          contradiction
        cases ys <;> simp [h,bad]
      | some zs =>
        rw [List.map_cons,h,ih.mp tail]
        cases ys <;> simp [List.map_inj_right (f := some) (fun _ _ h => Option.some.inj h)]

def Position (x : Stream) (m : Identity.Manifest) (cs : List Cert) (i : Nat) :=
  ∃ id statement key name raw c,
    m.rows[i]? = some (id,key,name) ∧ x.input.statements[i]? = some (id,statement) ∧
    x.input.evidence[i]? = some raw ∧ cs[i]? = some c ∧
    Identity.hash "goal" (Identity.goal m statement) = some key ∧
    Identity.hash "evidence" raw = some name ∧ EvidenceRead.read raw = some c ∧
    EvidenceWire.canonical c = some raw ∧ c.id = id ∧ Identity.spell c.goal = key ∧
    Identity.spell c.base = m.base ∧ allowed (selected c) = true

variable {label : String} {x : Stream} {m : Identity.Manifest} {cs : List Cert}

theorem lengths (passed : Matched label x m cs) :
    x.input.statements.length = m.rows.length ∧ x.input.evidence.length = m.rows.length ∧
    cs.length = m.rows.length := by
  obtain ⟨_,_,_,_,_,goals,files,_,claims,_⟩ := passed
  exact ⟨by simpa only [Identity.computed,Identity.listed,List.length_map] using
            congrArg List.length goals,
         by simpa only [Identity.fileKeys,List.length_map] using congrArg List.length files,
         by simpa only [declared,Identity.listed,List.length_map] using congrArg List.length claims⟩

private theorem pair {α β γ : Type} {xs : List α} {ys : List β} {f : α → γ} {g : β → γ}
    (same : xs.map f = ys.map g) {i : Nat} {x : α} {y : β}
    (left : xs[i]? = some x) (right : ys[i]? = some y) : f x = g y := by
  have both := congrArg (fun zs => zs[i]?) same
  simpa only [List.getElem?_map,left,right,Option.map_some,Option.some.injEq] using both

private theorem item {α : Type} {xs : List α} {i : Nat} (n : i < xs.length) :
    ∃ x, xs[i]? = some x := ⟨xs[i],List.getElem?_eq_getElem n⟩

theorem position (parsed : x.input.evidence.mapM EvidenceRead.read = some cs)
    (passed : Matched label x m cs) (i : Nat) (bound : i < m.rows.length) :
    Position x m cs i := by
  obtain ⟨len₁,len₂,len₃⟩ := lengths passed
  obtain ⟨_,_,_,_,_,goals,digests,rendered,claims,bases,policies,_⟩ := passed
  obtain ⟨⟨id,key,name⟩,r⟩ := item bound
  obtain ⟨⟨ident,statement⟩,s⟩ := item (xs := x.input.statements) (i := i) (len₁.symm ▸ bound)
  obtain ⟨raw,b⟩ := item (xs := x.input.evidence) (i := i) (len₂.symm ▸ bound)
  obtain ⟨c,d⟩ := item (xs := cs) (i := i) (len₃.symm ▸ bound)
  have g := pair goals s r
  have h := pair claims d r
  change (ident,Identity.hash "goal" (Identity.goal m statement)) = (id,some key) at g
  change (c.id,some (Identity.spell c.goal)) = (id,some key) at h
  simp only [Prod.mk.injEq,Option.some.injEq] at g h
  have same := g.1
  subst ident
  refine ⟨id,statement,key,name,raw,c,r,s,b,d,g.2,pair digests b r,pair (readList.mp parsed) b d,
    pair rendered d b,h.1,h.2,?_,?_⟩
  · have all := congrArg (fun xs => xs[i]?) bases
    simpa only [List.getElem?_map,d,Option.map_some,List.getElem?_replicate_of_lt bound,
      Option.some.injEq] using all
  · exact List.all_eq_true.mp policies _ (List.mem_map_of_mem (List.mem_of_getElem? d))

def fileName (raw : Bytes) := (EvidenceRead.read raw).map (fun c => c.id)

theorem ids (parsed : x.input.evidence.mapM EvidenceRead.read = some cs)
    (passed : Matched label x m cs) :
    x.input.statements.map Prod.fst = names m ∧
    x.input.evidence.map fileName = (names m).map some := by
  obtain ⟨_,_,_,_,_,goals,_,_,claims,_⟩ := passed
  have first := congrArg (List.map Prod.fst) goals
  have second := congrArg (List.map (fun p => some p.1)) claims
  simp only [Identity.computed,declared,Identity.listed,List.map_map] at first second
  refine ⟨first,?_⟩
  have rewrite : x.input.evidence.map fileName =
      (x.input.evidence.map EvidenceRead.read).map (Option.map (fun c => c.id)) := by
    rw [List.map_map]
    rfl
  rw [rewrite]
  rw [readList.mp parsed]
  simp only [names,List.map_map]
  exact second

theorem distinct (parsed : x.input.evidence.mapM EvidenceRead.read = some cs)
    (passed : Matched label x m cs) :
    (x.input.statements.map Prod.fst).Nodup ∧ x.input.evidence.Nodup := by
  obtain ⟨first,second⟩ := ids parsed passed
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,unique,_⟩ := passed
  rw [first]
  have mapped : (x.input.evidence.map fileName).Nodup := by
    rw [second,List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun h same => h (Option.some.inj same)) unique
  rw [List.Nodup,List.pairwise_map] at mapped
  exact ⟨unique,List.Pairwise.imp (fun h same => h (congrArg fileName same)) mapped⟩

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize.Issuance
