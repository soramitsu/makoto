import CounterMatrixSource
import CounterGoalPacket

/-! A complete checked package has no externally supplied goals, matrices,
    cuts, numeric conflict oracle, or graph input. -/
namespace Makoto.S1.Counter.Matrices.Packet

open NativeProof CoreVC.Native EvidenceReplay
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private def opposite (n : Nat) (marks : Prefix.Marks) :=
  match (Prefix.materialize Prefix.actual marks).reverse with
  | [] => false
  | r :: rs => rs.any fun q => decide (r 0 + q 0 < 0) &&
    (List.range' 1 n).all (fun j => r j == -q j)

private def edge (n : Nat) (r : Row) : Option (Nat × Nat × Int) := do
  let js := List.range' 1 n
  guard (js.all (fun j => decide (-1 ≤ r j ∧ r j ≤ 1)))
  let pos := js.filter (fun j => r j == 1)
  let neg := js.filter (fun j => r j == -1)
  guard (pos.length ≤ 1 ∧ neg.length ≤ 1)
  return (pos.headD 0,neg.headD 0,r 0)

private def cycle (n : Nat) (marks : Prefix.Marks) : Bool := Id.run do
  let edges := (Prefix.materialize Prefix.actual marks).filterMap (edge n)
  let mut d := Array.replicate (n+1) (0 : Int)
  for _ in [:n+1] do
    let mut changed := false
    for (x,y,c) in edges do
      if d[x]! + c < d[y]! then
        d := d.set! y (d[x]! + c)
        changed := true
    if !changed then return false
  return true

/-- Both early stops preserve a prefix as an evidence obligation. -/
def hints (g : Goals.Goal) : Scheduler.Hints :=
  ⟨opposite g.carriers.length, fun _ => cycle g.carriers.length, fun _ => false⟩

def source (g : Goals.Goal) := Source.project g.carriers g.hyps g.raw g.prepared

def generate (g : Goals.Goal) : Option Goals.Matrix := do
  match g.selector with
  | .direct =>
    let s ← source g
    let (w,rs) ← Source.translated s (hints g)
    let m : Goals.Matrix := ⟨w,rs.map (List.map (encode w))⟩
    guard (MixedReceipt.pack w rs = MixedReceipt.pack w (Goals.attach g m).rows)
    return m
  | .bounds | .congruence =>
    let (i,n,strict) ← Source.boundAt (g.selector == .congruence) g.hyps g.raw
    guard (bound i n strict)
    return ⟨0,[[[-1]]]⟩
  | _ => none

def check (fuel : Nat) (prelude : Bytes) (pkg : Published.Package) :=
  match Goals.read fuel pkg.core with
  | none => false
  | some gs => match gs.mapM generate with
    | none => false
    | some ms => Goals.check fuel prelude pkg ms

def Direct (g : Goals.Goal) : Prop :=
  ∃ s, source g = some s ∧ ∀ {α : Type} (rho : Nat → BinderRead.Source α), Source.Entailed s rho

def Bound (g : Goals.Goal) : Prop :=
  ∃ i n strict, Source.boundAt (g.selector == .congruence) g.hyps g.raw = some (i,n,strict) ∧
    ∀ {α β : Type} (project : α → List β) (a b : α), a = b → (project b).length = n →
      if strict then (i : Int) < (project a).length else (i : Int) ≤ (project a).length

def Conclusion (g : Goals.Goal) :=
  match g.selector with
  | .direct => Direct g
  | .bounds | .congruence => Bound g
  | _ => False

private theorem literal {g : Goals.Goal} {m : Goals.Matrix}
    (ok : (do
      let (i,n,strict) ← Source.boundAt (g.selector == .congruence) g.hyps g.raw
      guard (bound i n strict)
      return (⟨0,[[[-1]]]⟩ : Goals.Matrix)) = some m) : Bound g := by
  cases h : Source.boundAt (g.selector == .congruence) g.hyps g.raw with
  | none => simp [h] at ok
  | some q =>
    obtain ⟨i,n,strict⟩ := q
    have yes : bound i n strict = true := by
      cases b : bound i n strict <;> simp_all [guard] <;> contradiction
    exact ⟨i,n,strict,h,fun project a b eq len => selected project a b i n strict eq len yes⟩

theorem concludes {base : Bytes} {g : Goals.Goal} {m : Goals.Matrix} {r : Receipt}
    (ok : generate g = some m) (seen : Goals.Matched base g m r) : Conclusion g := by
  unfold generate at ok
  unfold Conclusion
  cases sel : g.selector <;> simp only [sel] at ok ⊢ <;> try contradiction
  · cases first : source g with
    | none => simp [first] at ok
    | some s =>
      cases ran : Source.translated s (hints g) with
      | none => simp [first,ran] at ok
      | some pair =>
        obtain ⟨w,rs⟩ := pair
        simp only [first,ran,Option.bind_eq_bind,Option.bind_some,guard] at ok
        split at ok <;> try contradiction
        rename_i packed
        cases ok
        obtain ⟨cert,read,_,pass⟩ := seen.1.2.1
        refine ⟨s,first,fun rho => Source.checked (g := Goals.attach g
            ⟨w,rs.map (List.map (encode w))⟩) (h := hints g) (r := r) ?_ rho⟩
        unfold Source.replay
        rw [ran,read]
        refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨rfl,rfl⟩,?_⟩
        unfold MixedReceipt.check
        rw [packed]
        exact pass
  · apply literal (m := m)
    simpa only [sel] using ok
  · apply literal (m := m)
    simpa only [sel] using ok

private theorem mapped {gs : List Goals.Goal} {ms : List Goals.Matrix}
    (ran : gs.mapM generate = some ms) (i : Nat) {g : Goals.Goal} {m : Goals.Matrix}
    (hg : gs[i]? = some g) (hm : ms[i]? = some m) : generate g = some m := by
  induction gs generalizing ms i with
  | nil => simp at hg
  | cons a gs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ran
    obtain ⟨x,hx,xs,rest,rfl⟩ := ran
    cases i with
    | zero => simp at hg hm; subst a; subst x; exact hx
    | succ i => exact ih rest i hg hm

theorem sound {fuel : Nat} {prelude : Bytes} {pkg : Published.Package}
    (ok : check fuel prelude pkg = true) :
    ∃ p h gs ms, (∀ q, Projected pkg.core q ↔ q = p) ∧ Checked p fuel h ∧
      Goals.read fuel pkg.core = some gs ∧ Goals.Derived p fuel gs ∧
      gs.mapM generate = some ms ∧ Counter.Packet.Ledger prelude pkg (Goals.inputs gs ms) p ∧
      ∀ (i : Nat) g, gs[i]? = some g → Conclusion g := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i gs read
  split at ok <;> try contradiction
  rename_i ms ran
  obtain ⟨p,h,actual,unique,safe,r,der,_,ledger,rows⟩ := Goals.sound ok
  rw [read] at r
  cases r
  refine ⟨p,h,gs,ms,unique,safe,read,der,ran,ledger,?_⟩
  intro i g atIndex
  obtain ⟨_,_,_,_,_,_,_,all⟩ := rows
  obtain ⟨m,rc,hit,_,yes⟩ := all i g atIndex
  exact concludes (mapped ran i atIndex hit) yes

#print axioms Makoto.S1.Counter.Matrices.Packet.sound
end Makoto.S1.Counter.Matrices.Packet

