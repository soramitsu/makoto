import audit.NativeProof.PrunedReceipt

namespace NativeProof.PreparedRenaming
open RawGround MixedDeclarations

/-- The map is indexed by the prepared declaration position and points back
to the original declaration position. A bad position or carrier refuses. -/
def columns (src dst : List Decl) (origin : Nat → Nat) : Bool :=
  dst.zipIdx.all fun ((_,k),p) => (src[origin p]?.map Prod.snd) == some k

theorem typed_assignment (src dst : List Decl) (origin : Nat → Nat) (ok : columns src dst origin = true)
    (rho : Nat → BinderRead.Source α) (typed : Typed src rho) : Typed dst (rho ∘ origin) := by
  intro p id k here supported
  have atCol := List.all_eq_true.mp ok ((id,k),p) (List.mk_mem_zipIdx_iff_getElem?.mpr here)
  change ((src[origin p]?.map Prod.snd) == some k) = true at atCol
  cases h : src[origin p]? with
  | none => simp [h] at atCol
  | some pair =>
    obtain ⟨i,t⟩ := pair
    have eq : t=k := by simpa [h] using atCol
    subst t
    exact typed _ _ _ h supported

/-- Both lookups refer to independently initialized, duplicate-checked
declaration tables. The ID map can differ from the column map. -/
def sameVar (a b : Table) (origin : Nat → Nat) (i j : Nat) := Id.run do
  let some (p,t) := a i | return false
  let some (q,k) := b j | return false
  return p == origin q && t == k

inductive Related (a b : Table) (origin : Nat → Nat) : Raw → Raw → Prop where
  | var (h : sameVar a b origin i j = true) : Related a b origin (.var i) (.var j)
  | integer (v : Int) : Related a b origin (.int v) (.int v)
  | prop (v : Bool) : Related a b origin (.prop v) (.prop v)
  | bool (v : Bool) : Related a b origin (.bool v) (.bool v)
  | unary (op : Unary) (x : Related a b origin l r) : Related a b origin (.unary op l) (.unary op r)
  | infixOp (op : Infix) (x : Related a b origin l r) (y : Related a b origin u v) :
      Related a b origin (.infixOp op l u) (.infixOp op r v)

def compare (a b : Table) (origin : Nat → Nat) : (fuel : Nat) → (x y : Raw) → Option (PLift (Related a b origin x y))
  | 0,_,_ => none
  | _+1,.var i,.var j => if h : sameVar a b origin i j then some ⟨.var h⟩ else none
  | _+1,.int x,.int y => if e : x=y then some ⟨e ▸ .integer x⟩ else none
  | _+1,.prop x,.prop y => if e : x=y then some ⟨e ▸ .prop x⟩ else none
  | _+1,.bool x,.bool y => if e : x=y then some ⟨e ▸ .bool x⟩ else none
  | f+1,.unary k x,.unary m y => do
    if e : k=m then return ⟨e ▸ .unary k (← compare a b origin f x y).down⟩ else none
  | f+1,.infixOp k x u,.infixOp m y v => do
    if e : k=m then return ⟨e ▸ .infixOp k (← compare a b origin f x y).down (← compare a b origin f u v).down⟩ else none
  | _+1,_,_ => none

theorem evaluation (link : Related a b origin x y) (rho : Nat → BinderRead.Source α) (fuel : Nat) :
    DirectFormula.original fuel x (MixedScalarRaw.environment a rho) =
    DirectFormula.original fuel y (MixedScalarRaw.environment b (rho ∘ origin)) := by
  induction link generalizing fuel with
  | var h =>
    rename_i i j
    cases p : a i with
    | none => simp [sameVar,p] at h
    | some first =>
      obtain ⟨p,t⟩ := first
      cases q : b j with
      | none => simp [sameVar,p,q] at h
      | some second =>
        obtain ⟨q,k⟩ := second
        simp [sameVar,p,q] at h
        cases fuel with
        | zero => rfl
        | succ f => simp [DirectFormula.original,walk,MixedScalarRaw.environment,p,q,h.1]
  | integer | prop | bool => cases fuel <;> rfl
  | unary op child ih =>
    cases fuel with
    | zero => rfl
    | succ f => change (DirectFormula.original f _ _).bind _ = (DirectFormula.original f _ _).bind _; rw [ih f]
  | infixOp op l r hl hr =>
    cases fuel with
    | zero => rfl
    | succ f =>
      change (DirectFormula.original f _ _).bind (fun u => match early op u with
        | some v => some v | none => (DirectFormula.original f _ _).bind _) =
        (DirectFormula.original f _ _).bind (fun u => match early op u with
        | some v => some v | none => (DirectFormula.original f _ _).bind _)
      rw [hl f,hr f]

/-- Each retained hypothesis names its source index. Any unreferenced
source hypotheses may be dropped. No fresh hypothesis can be inserted. -/
def hypotheses (a b : Table) (origin : Nat → Nat) (depth : Nat) (src : List Raw)
    (ids : List Nat) (dst : List Raw) : Bool :=
  match ids,dst with
  | [],[] => true
  | i::is,y::ys => ((src[i]?).bind (fun x => (compare a b origin depth x y).map (fun _ => ()))).isSome &&
      hypotheses a b origin depth src is ys
  | _,_ => false

private theorem retained (a b : Table) (origin : Nat → Nat) (depth : Nat) (src : List Raw) (ids : List Nat) (dst : List Raw)
    (ok : hypotheses a b origin depth src ids dst = true) (y : Raw) (mem : y ∈ dst) :
    ∃ x ∈ src, Related a b origin x y := by
  induction ids generalizing dst with
  | nil => cases dst <;> simp_all [hypotheses]
  | cons i is ih =>
    cases dst with
    | nil => contradiction
    | cons head rest =>
      simp only [hypotheses,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with rfl | later
      · cases selected : src[i]? with
        | none => simp [selected] at ok
        | some x =>
          cases checked : compare a b origin depth x y with
          | none => simp [selected,checked] at ok
          | some proof => exact ⟨x,List.mem_of_getElem? selected,proof.down⟩
      · exact ih _ ok.2 later

/-- Transfer a pruned receipt to its original raw goal whenever the two
observed goals pass the declaration and structural correspondence checks. -/
theorem checked_source (ds dt : List Decl) (origin : Nat → Nat) (ps qs : List Raw)
    (claim prepared : Raw) (selection : List Nat) (depth : Nat) (a b : Table)
    (sa : MixedDeclarations.initialize ds ps.length = some a) (sb : MixedDeclarations.initialize dt qs.length = some b)
    (layout : columns ds dt origin = true) (goal : (compare a b origin depth claim prepared).isSome)
    (premises : hypotheses a b origin depth ps selection qs = true)
    (hints : Scheduler.Hints) (fuel : Nat) (k : DirectAffineGoal.Kernel) (kf : Nat)
    (read : EvidenceReplay.Bytes → Option EvidenceReplay.Cert) (ex : EvidenceReplay.Expected) (bytes : EvidenceReplay.Bytes)
    (ok : PrunedReceipt.replaySource dt prepared qs depth hints fuel k kf read ex bytes = some ())
    (rho : Nat → BinderRead.Source α) (typed : Typed ds rho)
    (holds : ∀ p ∈ ps, DirectFormula.original depth p (MixedGoal.sourceEnv ds rho) = some (.p true)) :
    DirectFormula.original depth claim (MixedGoal.sourceEnv ds rho) = some (.p true) := by
  have move {x y : Raw} (link : Related a b origin x y) :
      DirectFormula.original depth x (MixedGoal.sourceEnv ds rho) =
        DirectFormula.original depth y (MixedGoal.sourceEnv dt (rho ∘ origin)) := by
    rw [MixedGoal.sourceEnv_initialized _ _ _ sa, MixedGoal.sourceEnv_initialized _ _ _ sb]
    exact evaluation link rho depth
  rw [move ((compare a b origin depth claim prepared).get goal).down]
  apply PrunedReceipt.checked_bytes _ _ _ _ _ _ _ _ _ _ _ ok (rho ∘ origin) (typed_assignment _ _ _ layout rho typed)
  intro y inside
  obtain ⟨x,member,link⟩ := retained _ _ _ _ _ _ _ premises y inside
  exact (move link).symm.trans (holds x member)

end NativeProof.PreparedRenaming
