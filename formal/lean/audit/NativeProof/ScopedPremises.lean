import audit.NativeProof.ScopedEquality

namespace NativeProof.ScopedPremises
open DirectLet BinderRead BinderTrace TranslateRoots

/-- An unsupported term may be omitted only in premise position. Its completed
binder reads still belong to the shared lowering state. -/
def status : Except DirectLet.Error Val → TranslateRoots.Result
  | .ok (.prop i) => .accepted i
  | .error .unsupported => .unsupported
  | _ => .failed

def scan (b : Bound) (cap : Nat) (l : Locals) : List Expr → State → Option (State × List TranslateRoots.Result)
  | [], s => some (s,[])
  | e::es, s => do
    let (mid,result) := DirectLet.run b cap l s e
    let st := status result
    if st = .failed then none else
      let (out,rest) ← scan b cap l es mid
      return (out,st::rest)

private theorem accepted_value (r : Except DirectLet.Error Val) (h : status r = .accepted i) :
    r = .ok (.prop i) := by
  cases r with
  | error why => cases why <;> contradiction
  | ok v => cases v <;> simp_all [status]

/-- Every retained root is true under every extension of the final storage.
No source truth premise is required for an unrecognized term that was omitted. -/
theorem scanned (b : Bound) (cap n : Nat) (rho env : Nat → Source α) (decl : Declarations b n rho)
    (l : Locals) (es : List Expr) (s out : State) (sts : List TranslateRoots.Result)
    (inv : Invariant n cap rho s) (ctx : LocalsOK rho env b s l)
    (hold : ∀ e ∈ es, denote env e ≠ some (.proposition false))
    (done : scan b cap l es s = some (out,sts)) :
    Invariant n cap rho out ∧ Advance s out ∧
      ∀ i, .accepted i ∈ sts → Stable rho out (.prop i) (.proposition true) := by
  induction es generalizing s out sts with
  | nil => cases done; exact ⟨inv,.refl _,by simp⟩
  | cons e es ih =>
    obtain ⟨mid,r,hr⟩ : ∃ mid r, DirectLet.run b cap l s e = (mid,r) := ⟨_,_,rfl⟩
    have first := run_sound e b cap n rho decl l s env inv ctx
    rw [hr] at first
    simp only [scan,hr] at done
    split at done
    · contradiction
    · cases tail : scan b cap l es mid with
      | none => simp [tail] at done
      | some result =>
        obtain ⟨last,more⟩ := result
        obtain ⟨rfl,rfl⟩ : last = out ∧ status r :: more = sts := by simpa [tail] using done
        obtain ⟨finish,later,roots⟩ := ih mid last more first.continued (ctx.advance first.advance)
          (fun q h => hold q (List.mem_cons_of_mem _ h)) tail
        refine ⟨finish,first.advance.trans later,?_⟩
        intro i mem
        rcases List.mem_cons.mp mem with fresh | prior
        · obtain ⟨x,source,rep,tag,_⟩ := first.resultOK _ (accepted_value r fresh.symm)
          cases x <;> simp [carrier,kind] at tag
          case proposition v =>
            cases v
            · exact False.elim (hold e List.mem_cons_self source)
            · exact stable_after later rep
        · exact roots i prior

def asHyps (sts : List TranslateRoots.Result) : List Hyp := sts.map (fun s => (True,s))

/-- From the empty binder table, check the entire claim before visiting the
premises. Kernel acceptance establishes the scoped source claim, including
when a later omitted premise allocated a list-length root or a new column. -/
theorem checked (b : Bound) (cap n : Nat) (rho env : Nat → Source α) (decl : Declarations b n rho)
    (names : ∀ id p t, b id = some (p,t) → env id = rho p)
    (claim : Expr) (es : List Expr) (mid out : State) (root : Nat) (sts : List TranslateRoots.Result)
    (first : DirectLet.run b cap (fun _ => none) (initial n cap) claim = (mid,.ok (.prop root)))
    (rest : scan b cap (fun _ => none) es mid = some (out,sts))
    (hold : ∀ e ∈ es, denote env e ≠ some (.proposition false))
    (cuts : Scheduler.Cuts) (hints : Scheduler.Hints) (fuel : Nat) (rows : Branches)
    (done : Scheduler.lower (DirectEquality.graph out.arena) (.accepted root) (asHyps sts)
      (ScopedEquality.lengths out) cuts hints (out.width-1) fuel (ScopedColumns.columns out.used) = .complete rows)
    (kernel : DirectAffineGoal.Kernel)
    (accepted : DirectAffineGoal.Accepted kernel (ScopedColumns.columns out.used).length rows) :
    denote env claim = some (.proposition true) := by
  have ctx : LocalsOK rho env b (initial n cap) (fun _ => none) :=
    ⟨by simp,by simp,by simp,fun id p t _ h => names id p t h⟩
  have head := run_sound claim b cap n rho decl _ _ env (empty_valid _ _ _) ctx
  rw [first] at head
  obtain ⟨x,source,rep,tag,_⟩ := head.resultOK (.prop root) rfl
  cases x <;> simp [carrier,kind] at tag
  case proposition v =>
    obtain ⟨inv,later,premises⟩ := scanned b cap n rho env decl _ es mid out sts head.continued
      (ctx.advance head.advance) hold rest
    obtain ⟨m,truth,good⟩ := TracedSequenceEquality.graph_valuation out rho [] inv.arena
    have rootValue : m root = v := stable_after later rep [] m truth
    rw [source]
    apply ScopedColumns.checked out.used (words out rho []) (by simp [words]) _ (.accepted root) _
      (asHyps sts) (ScopedEquality.lengths out) cuts hints (out.width-1) fuel m rows good.values
      (by simp [ClaimMeans,rootValue]) _ _ _ done kernel accepted
    · intro h hh
      obtain ⟨st,mem,rfl⟩ := List.mem_map.mp hh
      cases st with
      | accepted i => exact fun _ => premises i mem [] m truth
      | unsupported | failed => trivial
    · intro h hh
      obtain ⟨st,_,rfl⟩ := List.mem_map.mp hh
      trivial
    · intro entry found
      obtain ⟨i,mem,rfl⟩ := List.mem_map.mp found
      exact inv.lengths i mem [] m truth

namespace Cases

private def declared : Bound
  | 30 => some (5,.prop)
  | 10 => some (2,.list 0)
  | _ => none

def opaqueBody (k : Kind) : Expr := .letE 99 k (.var 10) .unsupported

def observe (es : List Expr) : Option (List Nat × List Nat × List (List (List Int))) := do
  let (mid,.ok (.prop root)) := DirectLet.run declared 64 (fun _ => none) (initial 6 64) (.var 30) | none
  let (out,sts) ← scan declared 64 (fun _ => none) es mid
  let cols := ScopedColumns.columns out.used
  let .complete bs := Scheduler.lower (DirectEquality.graph out.arena) (.accepted root) (asHyps sts)
    (ScopedEquality.lengths out) .disabled ⟨fun _ => false, fun _ _ => false, fun _ => false⟩
    (out.width-1) 100 cols | none
  return (out.used,out.lengths,bs.map (List.map (fun r => (List.range (cols.length+1)).map r)))

-- The retained premise proves the claim. The omitted premise still allocates
-- column two and length root one. Both columns appear in the sentinel row.
theorem omitted_then_proved : observe [opaqueBody (.list 0), .var 30] =
    some ([5,2],[1],[[[-1,0,0]]]) := by cbv

-- A wrong let carrier is an invalid term, even when a later premise would
-- otherwise discharge the claim.
theorem invalid_stops : observe [opaqueBody .int, .var 30] = none := by cbv

-- Set the list length to zero and the proposition's coordinate to −1.
-- Both rows then hold, so the remaining length fact alone cannot prove it.
theorem omitted_without_proof : observe [opaqueBody (.list 0)] =
    some ([5,2],[1],[[[-1,0,-1],[0,1,0]]]) := by cbv

end Cases
end NativeProof.ScopedPremises
