import audit.NativeProof.MixedGraph
import audit.NativeProof.DirectFormula

namespace NativeProof.MixedLogic
open BinderRead BinderTrace StructuralIntern ScalarConstruction ScalarNodes MixedGraph DirectFormula

/-- Successful visitation can extend the binder layout and intern new nodes.
Existing gate IDs and the order of the already allocated columns survive. -/
structure Advance (s out : State) : Prop where
  used : ∃ more, out.used = s.used ++ more
  nodes : Retains s.arena.nodes out.arena.nodes

theorem Advance.refl (s : State) : Advance s s :=
  ⟨⟨[], by simp⟩, fun _ _ h => h⟩

theorem Advance.trans (first : Advance a b) (second : Advance b c) : Advance a c := by
  obtain ⟨xs,hx⟩ := first.used
  obtain ⟨ys,hy⟩ := second.used
  exact ⟨⟨xs++ys,by rw [hy,hx,List.append_assoc]⟩,first.nodes.trans second.nodes⟩

/-- A value established for every unused suffix stays true after another
visit consumes some slots. Restrict the final valuation to the earlier graph. -/
theorem Advance.restrict (progress : Advance s out) (rho : Nat → Source α)
    (tail : List Int) (m : Nat → Bool) (truth : Truth out rho tail m) :
    ∃ earlier, words s rho earlier = words out rho tail ∧ Truth s rho earlier m := by
  obtain ⟨extra,order⟩ := progress.used
  let earlier := extra.map (encoding ∘ rho) ++ tail
  have same : words s rho earlier = words out rho tail := by simp [words,earlier,order]
  refine ⟨earlier,same,?_⟩
  unfold Truth
  rw [same]
  exact progress.nodes.truth truth

abbrev Atom := List Int
abbrev ValueAt (s : State) (rho : Nat → Source α) (i : Nat) (v : Option Bool) :=
  ∀ tail m, Truth s rho tail m → v = some (m i)

theorem Advance.lift (h : Advance s out) (prior : ValueAt s rho i v) : ValueAt out rho i v :=
  fun tail m final => prior (h.restrict rho tail m final).choose m (h.restrict rho tail m final).choose_spec.2

/-- Outside the graph a valuation may flip freely, so a source value stable
under every valuation always refers to an existing gate. -/
theorem valueAt_bound (s : State) (rho : Nat → Source α) (i : Nat) (v : Option Bool)
    (wf : WellFormed s.arena) (stable : ValueAt s rho i v) : i < s.arena.nodes.length := by
  apply Classical.byContradiction
  intro outside
  let a := fun r => decide (0 ≤ value (Prefix.rowOf r) (words s rho []))
  obtain ⟨m,h⟩ := realizable a s.arena.nodes wf.backwards
  let changed := fun j => if j < s.arena.nodes.length then m j else !(m i)
  have valid : Truth s rho [] changed := by
    intro j q present
    have inside := (List.getElem?_eq_some_iff.mp present).choose
    rw [show changed j = m j from if_pos inside,h j q present]
    apply MixedGraph.children
    intro k child
    exact (if_pos (Nat.lt_trans (wf.backwards j q present k child) inside)).symm
  have impossible := Option.some.inj ((stable [] m h).symm.trans (stable [] changed valid))
  simp [changed,outside] at impossible

structure Result (n cap : Nat) (rho : Nat → Source α) (s out : State) (i : Nat) (v : Option Bool) : Prop where
  invariant : Invariant n cap rho out
  advance : Advance s out
  bound : i < out.arena.nodes.length
  valueAt : ValueAt out rho i v

def pushNode (s : State) (q : Node Atom) : State × Nat :=
  let step := StructuralIntern.insert s.arena q
  ({s with arena := step.1},step.2)

private theorem stored_index {A : Type} {g out : Graph A} {choice : Choice A} {id : Nat}
    (h : Store g choice out id) : id < out.length := by
  cases h with
  | keep ready => exact ready
  | hit found => exact (List.getElem?_eq_some_iff.mp found).choose
  | fresh => simp

theorem push_state (s : State) (inv : Invariant n cap rho s) (q : Node Atom)
    (ready : InRange s.arena.nodes q) :
    Invariant n cap rho (pushNode s q).1 ∧ Advance s (pushNode s q).1 ∧
    (pushNode s q).2 < (pushNode s q).1.arena.nodes.length := by
  have data := insert_add s.arena inv.arena q ready
  exact ⟨after_node _ inv q ready,⟨⟨[],by simp [pushNode]⟩,data.2.2.1⟩, stored_index data.1⟩

theorem push_truth (s : State) (inv : Invariant n cap rho s) (q : Node Atom)
    (ready : InRange s.arena.nodes q) (tail : List Int) (m : Nat → Bool)
    (h : Truth (pushNode s q).1 rho tail m) :
    m (pushNode s q).2 = meaning (fun r => decide (0 ≤ value (Prefix.rowOf r) (words s rho tail))) m q :=
  (insert_value s.arena inv.arena q ready _ m h).2

theorem change_arena (s : State) (inv : Invariant n cap rho s) (a : Arena Atom)
    (wf : WellFormed a) (keep : Retains s.arena.nodes a.nodes) :
    Invariant n cap rho {s with arena := a} := by
  exact { inv with
    arena := wf
    values := fun p v hit tail m truth => inv.values p v hit tail m (keep.truth truth)
    lengths := fun i hi tail m truth => inv.lengths i hi tail m (keep.truth truth) }

private theorem shape [DecidableEq A] (s : Arena A) (q : Node A) (wf : WellFormed s)
    (ready : InRange s.nodes q) :
    let (out,i) := StructuralIntern.insert s q
    WellFormed out ∧ Retains s.nodes out.nodes ∧ i < out.nodes.length := by
  have data := insert_add s wf q ready
  exact ⟨data.2.1, data.2.2.1, stored_index data.1⟩

private theorem binary_shape (op : Operator) (s : Arena Atom) (wf : WellFormed s)
    (i j : Nat) (hi : i < s.nodes.length) (hj : j < s.nodes.length) :
    let (out,k) := DirectFormula.binary op s i j
    WellFormed out ∧ Retains s.nodes out.nodes ∧ k < out.nodes.length := by
  have both := fun (k : ScalarSource.Bin) => shape s (.binary k i j) wf (by simpa [InRange,refs] using And.intro hi hj)
  cases op with
  | conj => exact both .conj
  | disj => exact both .disj
  | eq | iff => exact both .equiv
  | imp =>
    let mid := StructuralIntern.insert s (.neg i)
    have ⟨wf₁,h₁,ok₁⟩ := shape s (.neg i) wf (by simpa [InRange,refs] using hi)
    have ⟨wf₂,h₂,ok₂⟩ := shape mid.1 (.binary .disj mid.2 j) wf₁
      (by simpa [InRange,refs] using And.intro ok₁ (h₁.range j hj))
    exact ⟨wf₂,h₁.trans h₂,ok₂⟩
  | ne =>
    let mid := StructuralIntern.insert s (.binary .equiv i j)
    have ⟨wf₁,h₁,ok₁⟩ := both .equiv
    have ⟨wf₂,h₂,ok₂⟩ := shape mid.1 (.neg mid.2) wf₁ (by simpa [InRange,refs] using ok₁)
    exact ⟨wf₂,h₁.trans h₂,ok₂⟩

def combine (op : Operator) (s : State) (i j : Nat) : State × Nat :=
  let (out,k) := DirectFormula.binary op s.arena i j
  ({s with arena := out},k)

theorem combine_ok (op : Operator) (s : State) (inv : Invariant n cap rho s)
    (i j : Nat) (hi : i < s.arena.nodes.length) (hj : j < s.arena.nodes.length) :
    let (out,k) := combine op s i j
    Invariant n cap rho out ∧ Advance s out ∧ k < out.arena.nodes.length ∧
      ∀ tail m, Truth out rho tail m → m k = interpretation op (m i) (m j) := by
  obtain ⟨wf,keep,bound⟩ := binary_shape op s.arena inv.arena i j hi hj
  refine ⟨change_arena s inv _ wf keep, ⟨⟨[],by simp⟩,keep⟩,bound,?_⟩
  intro tail m h
  let a := fun r => decide (0 ≤ value (Prefix.rowOf r) (words s rho tail))
  have good := masked_good inv.arena.backwards a m (keep.truth h)
  obtain ⟨_,next,final,_,_,root⟩ := binary_correct a _ s.arena inv.arena good op i j hi hj
  exact (unique_values wf.backwards a m next h final.values _ bound).trans (by simpa [mask,hi,hj] using root)

/-- The input visitor and this visitor share one binder cache and graph.
Logical lets carry their tagged IDs in a scoped environment. -/
inductive Expr (Input : SortTag → Type) : SortTag → Type where
  | input (x : Input tag) : Expr Input tag
  | localVar (tag : SortTag) (id : Nat) : Expr Input tag
  | literal (tag : SortTag) (b : Bool) : Expr Input tag
  | neg (x : Expr Input tag) : Expr Input tag
  | toBool (x : Expr Input .prop) : Expr Input .bool
  | decideBool (x : Expr Input .prop) : Expr Input .bool
  | binary (op : Operator) (x y : Expr Input op.input) : Expr Input .prop
  | bind (id : Nat) (rhs : Expr Input btag) (body : Expr Input tag) : Expr Input tag

abbrev Locals (a : Type) := Nat → Option (SortTag × a)

def lookupVar (l : Locals a) (tag : SortTag) (id : Nat) : Option a := do
  let (found,v) ← l id
  if found = tag then return v else none

def put (l : Locals a) (id : Nat) (tag : SortTag) (v : a) : Locals a :=
  fun j => if j = id then some (tag,v) else l j

def visit (read : (t : SortTag) → I t → (Nat → Bool) → State → Option (State × Nat)) (reserved : Nat → Bool)
    (l : Locals Nat) : Expr I tag → State → Option (State × Nat)
  | .input x, s => read _ x (fun j => (l j).isSome) s
  | .localVar tag id,s => (lookupVar l tag id).map (s,·)
  | .literal _ v,s => some (pushNode s (.literal v))
  | .neg p,s => do
    let (mid,i) ← visit read reserved l p s
    return pushNode mid (.neg i)
  | .toBool p,s | .decideBool p,s => visit read reserved l p s
  | .binary op p q,s => do
    let (a,i) ← visit read reserved l p s
    let (b,j) ← visit read reserved l q a
    return combine op b i j
  | .bind (btag := t) id rhs body,s => do
    let (mid,i) ← visit read reserved l rhs s
    if reserved id || (l id).isSome then none else visit read reserved (put l id t i) body mid

def evaluate (eval : (t : SortTag) → I t → (Nat → Bool) → Option Bool) (reserved : Nat → Bool)
    (l : Locals Bool) : Expr I tag → Option Bool
  | .input x => eval _ x (fun j => (l j).isSome)
  | .localVar tag id => lookupVar l tag id
  | .literal _ v => some v
  | .neg p => (evaluate eval reserved l p).map (!·)
  | .toBool p | .decideBool p => evaluate eval reserved l p
  | .binary op p q => do return interpretation op (← evaluate eval reserved l p) (← evaluate eval reserved l q)
  | .bind (btag := t) id rhs body => do
    let v ← evaluate eval reserved l rhs
    if reserved id || (l id).isSome then none else evaluate eval reserved (put l id t v) body

structure LocalsOK (s : State) (rho : Nat → Source α) (l : Locals Nat) (vals : Locals Bool) : Prop where
  domain : ∀ j, (l j).isSome = (vals j).isSome
  agree : ∀ j t i, l j = some (t,i) → i < s.arena.nodes.length ∧
    ∀ tail m, Truth s rho tail m → vals j = some (t,m i)

theorem LocalsOK.lift (loc : LocalsOK s rho l v) (progress : Advance s out) :
    LocalsOK out rho l v := by
  refine ⟨loc.domain,?_⟩
  intro j t i atId
  have ⟨hi,old⟩ := loc.agree j t i atId
  exact ⟨progress.nodes.range i hi, fun tail m h => old _ m (progress.restrict rho tail m h).choose_spec.2⟩

theorem LocalsOK.bind (loc : LocalsOK s rho l vals) (j : Nat) (tag : SortTag)
    (idx : Nat) (b : Bool) (bound : idx < s.arena.nodes.length) (stable : ValueAt s rho idx (some b)) :
    LocalsOK s rho (put l j tag idx) (put vals j tag b) := by
  constructor
  · intro k; by_cases eq : k=j <;> simp [put,eq,loc.domain]
  · intro k t i found
    by_cases eq : k=j
    · subst k; simp [put] at found
      obtain ⟨rfl,rfl⟩ := found
      exact ⟨bound,fun tail m truth => by simp [put,Option.some.inj (stable tail m truth)]⟩
    · simpa [put,eq] using loc.agree k t i (by simpa [put,eq] using found)

/-- The proof recurses on the actual expression. A leaf visitor can allocate
previously unused binders. Its previously visited siblings still denote the
same values when the later visitor allocates columns or appends graph nodes. -/
theorem visit_sound {I : SortTag → Type} (read : (t : SortTag) → I t → (Nat → Bool) → State → Option (State × Nat))
    (eval : (t : SortTag) → I t → (Nat → Bool) → Option Bool) (reserved : Nat → Bool)
    (rho : Nat → Source α)
    (inputOk : ∀ t x occupied s out k, Invariant n cap rho s → read t x occupied s = some (out,k) →
      Result n cap rho s out k (eval t x occupied))
    (l : Locals Nat) (vals : Locals Bool) (e : Expr I tag) (s out : State) (k : Nat)
    (inv : Invariant n cap rho s) (locals : LocalsOK s rho l vals)
    (ok : visit read reserved l e s = some (out,k)) :
    Result n cap rho s out k (evaluate (I := I) eval reserved vals e) := by
  induction e generalizing s out k l vals with
  | input x =>
    have same : (fun j => (l j).isSome) = (fun j => (vals j).isSome) := funext locals.domain
    simpa only [evaluate, ←same] using inputOk _ x (fun j => (l j).isSome) _ _ _ inv ok
  | localVar tag j =>
    cases lookup : l j with
    | none => simp [visit,lookupVar,lookup] at ok
    | some pair =>
      obtain ⟨sort,i⟩ := pair
      by_cases hsort : sort=tag
      · subst sort
        obtain ⟨rfl,rfl⟩ : s=out ∧ i=k := by simpa [visit,lookupVar,lookup] using ok
        obtain ⟨h, atId⟩ := locals.agree _ _ _ lookup
        exact ⟨inv, Advance.refl _,h, fun tail m truth => by
          simp [evaluate,lookupVar,atId tail m truth]⟩
      · simp [visit,lookupVar,lookup,hsort] at ok
  | literal t b =>
    have same : pushNode s (.literal b) = (out,k) := Option.some.inj ok
    have ready : InRange s.arena.nodes (.literal b) := by simp [InRange,refs]
    obtain ⟨valid,grew,bound⟩ := push_state s inv _ ready
    rw [same] at valid grew bound
    refine ⟨valid,grew,bound,?_⟩
    intro tail m h
    have q := push_truth s inv _ ready tail m (by simpa [same] using h)
    simpa only [same,meaning,evaluate,Option.some.injEq] using congrArg some q.symm
  | toBool _ ih | decideBool _ ih => exact ih _ _ _ _ _ inv locals ok
  | neg p ih =>
    cases first : visit read reserved l p s with
    | none => simp [visit,first] at ok
    | some pair =>
      obtain ⟨mid,i⟩ := pair
      obtain ⟨valid,grew,bound,child⟩ := ih l vals s mid i inv locals first
      have ready : InRange mid.arena.nodes (.neg i) := by simpa [InRange,refs] using bound
      have same : pushNode mid (.neg i) = (out,k) := by simpa [visit,first] using ok
      obtain ⟨last,extend,hi⟩ := push_state mid valid _ ready
      rw [same] at last extend hi
      refine ⟨last,grew.trans extend,hi,?_⟩
      intro tail m truth
      have v := extend.lift child tail m truth
      have q := push_truth mid valid _ ready tail m (by simpa [same] using truth)
      simpa [evaluate,v,same,meaning] using congrArg some q.symm
  | binary op p q ihp ihq =>
    cases left : visit read reserved l p s with
    | none => simp [visit,left] at ok
    | some pair =>
      obtain ⟨a,i⟩ := pair
      obtain ⟨wf₁,g₁,hi,pi⟩ := ihp l vals s a i inv locals left
      cases right : visit read reserved l q a with
      | none => simp [visit,left,right] at ok
      | some pair =>
        obtain ⟨b,j⟩ := pair
        obtain ⟨wf₂,g₂,hj,pj⟩ := ihq l vals a b j wf₁ (locals.lift g₁) right
        have comb := combine_ok op b wf₂ i j (g₂.nodes.range i hi) hj
        have same : combine op b i j = (out,k) := by simpa [visit,left,right] using ok
        rw [same] at comb
        obtain ⟨wf₃,g₃,hk,vr⟩ := comb
        refine ⟨wf₃,(g₁.trans g₂).trans g₃,hk,?_⟩
        intro tail m truth
        have vp := (g₂.trans g₃).lift pi tail m truth
        have vq := g₃.lift pj tail m truth
        simp [evaluate,vp,vq,vr tail m truth]
  | @bind bt tag j rhs body ihr ihb =>
    cases first : visit read reserved l rhs s with
    | none => simp [visit,first] at ok
    | some pair =>
      obtain ⟨mid,i⟩ := pair
      obtain ⟨wf₁,g₁,hi,atRhs⟩ := ihr l vals s mid i inv locals first
      by_cases guard : reserved j || (l j).isSome
      · simp [visit,first,guard] at ok
      · have next : visit read reserved (put l j bt i) body mid = some (out,k) := by
          simpa [visit,first,guard] using ok
        obtain ⟨m₀,valid⟩ := BinderTrace.realizable
          (fun r => decide (0 ≤ value (Prefix.rowOf r) (words mid rho []))) _ wf₁.arena.backwards
        have valRhs := atRhs [] m₀ valid
        have stable : ValueAt mid rho i (some (m₀ i)) := valRhs ▸ atRhs
        have result := ihb (put l j bt i) (put vals j bt (m₀ i)) mid out k wf₁
          ((locals.lift g₁).bind j bt i _ hi stable) next
        refine ⟨result.invariant,g₁.trans result.advance,result.bound,?_⟩
        have guard' : ¬(reserved j || (vals j).isSome) := by simpa only [← locals.domain j] using guard
        simpa [evaluate,valRhs,guard'] using result.valueAt

end NativeProof.MixedLogic
