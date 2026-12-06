import audit.NativeProof.MixedIntegerRows
namespace NativeProof.MixedInteger
open BinderRead BinderTrace ScalarDag

inductive Expr where
  | lit (z : Int) | var (id : Nat) | neg (a : Expr) | bin (op : Op) (a b : Expr)
  | bind (id : Nat) (rhs body : Expr)

abbrev Locals := Nat → Option (List Int)
abbrev Decls := Nat → Option (Nat × Kind)
abbrev Env := Nat → Option Int
def set (scope : Nat → Option A) (id : Nat) (v : A) := fun j => if j = id then some v else scope j

def evaluate (env : Env) : Expr → Option Int
  | .lit z => some z
  | .var id => env id
  | .neg a => (evaluate env a).map (-·)
  | .bin op a b => do return math op (← evaluate env a) (← evaluate env b)
  | .bind id rhs body => do evaluate (set env id (← evaluate env rhs)) body

def tagged (ls : Locals) (id : Nat) := (ls id).map Val.int

def compile (bound : Decls) (cap : Nat) (locals : Locals) (s : State) : Expr → Option (State × List Int)
  | .lit z => do return (s,literal s.width (← i128 z))
  | .var id => do
    let (out,.int r) ← BinderRead.read (tagged locals) bound cap id s | none
    return (out,r)
  | .neg a => do
    let (out,r) ← compile bound cap locals s a
    return (out,← scale r (-1))
  | .bin op a b => do
    let (mid,r) ← compile bound cap locals s a
    let (out,q) ← compile bound cap locals mid b
    return (out,← binary op r q)
  | .bind id rhs body => do
    let (mid,r) ← compile bound cap locals s rhs
    if (locals id).isSome || (bound id).isSome then none
    else compile bound cap (set locals id r) mid body

structure Growth (s out : State) : Prop where
  usedPrefix : ∃ extra, out.used = s.used ++ extra
  arena : out.arena = s.arena
  width : out.width = s.width

theorem Growth.refl (s : State) : Growth s s := ⟨⟨[],by simp⟩,rfl,rfl⟩
theorem Growth.trans (ab : Growth s mid) (bc : Growth mid out) : Growth s out := by
  obtain ⟨extra,h⟩ := ab.usedPrefix; obtain ⟨more,g⟩ := bc.usedPrefix
  exact ⟨⟨extra++more,by simp [g,h]⟩,bc.arena.trans ab.arena,bc.width.trans ab.width⟩

def At (s : State) (rho : Nat → Source α) (r : List Int) (z : Int) :=
  ∀ tail, value (getRow r) (words s rho tail) = z

theorem At.later (h : At s rho r z) (growth : Growth s out) : At out rho r z := by
  obtain ⟨extra,more⟩ := growth.usedPrefix
  intro tail
  simpa [words,more] using h (extra.map (encoding ∘ rho) ++ tail)

structure Scope (s : State) (rho : Nat → Source α) (bound : Decls) (ls : Locals) (env : Env) : Prop where
  localRows : ∀ id r, ls id = some r → r.length = s.width ∧ ∃ z, env id = some z ∧ At s rho r z
  globals : ∀ id p t z, ls id = none → bound id = some (p,t) → rho p = .num z → env id = some z

theorem Scope.later (h : Scope s rho b l e) (g : Growth s out) : Scope out rho b l e where
  localRows id r hit := by
    obtain ⟨len,z,v,ok⟩ := h.localRows _ _ hit
    exact ⟨len.trans g.width.symm,z,v,ok.later g⟩
  globals := h.globals

theorem Scope.extend (h : Scope s rho b l e) (id : Nat) (r : List Int) (z : Int)
    (len : r.length = s.width) (val : At s rho r z) :
    Scope s rho b (set l id r) (set e id z) where
  localRows j q found := by
    by_cases eq : j=id
    · subst j; simp [set] at found; cases found; exact ⟨len,z,by simp [set],val⟩
    · simp [set,eq] at found
      obtain ⟨len,w,semantic,ok⟩ := h.localRows j q found
      exact ⟨len,w,by simpa [set,eq] using semantic,ok⟩
  globals j p t w none bound value := by
    by_cases eq : j=id
    · subst j; simp [set] at none
    · simp [set,eq] at none ⊢
      exact h.globals j p t w none bound value

structure Correct (n cap : Nat) (s out : State) (rho : Nat → Source α) (e : Option Int) (r : List Int) : Prop where
  inv : Invariant n cap rho out
  growth : Growth s out
  length : r.length = out.width
  denotes : ∃ z, e = some z ∧ At out rho r z

private theorem fresh_int (s out : State) (p : Nat) (t : Kind) (r : List Int)
    (h : fresh s p t = some (out,.int r)) :
    t = .int ∧ out.arena = s.arena ∧ out.width = s.width ∧ r.length = s.width := by
  cases t <;> simp [fresh,BinderReadSource.boolResult] at h
  obtain ⟨rfl,rfl⟩ := h; simp [cells]

private theorem read_correct (ls : Locals) (bound : Decls) (env : Env) (id n cap : Nat)
    (rho : Nat → Source α) (s out : State) (r : List Int)
    (inv : Invariant n cap rho s) (decl : Declarations bound n rho) (scope : Scope s rho bound ls env)
    (h : BinderRead.read (tagged ls) bound cap id s = some (out,.int r)) :
    Correct n cap s out rho (env id) r := by
  have ⟨invOut,ext⟩ := after_read _ _ _ _ rho inv _ _ decl h
  have more : ∃ extra, out.used = s.used ++ extra := by
    rcases ext with eq|⟨p,eq,_⟩
    · exact ⟨[],by simpa using eq⟩
    · exact ⟨[p],eq⟩
  cases loc : ls id with
  | some row =>
    rw [local_read _ _ _ _ _ _ (show tagged ls id = some (.int row) by simp [tagged,loc])] at h
    cases h
    obtain ⟨len,result⟩ := scope.localRows _ _ loc
    exact ⟨inv,Growth.refl _,len,result⟩
  | none =>
    have noLocal : tagged ls id = none := by simp [tagged,loc]
    cases atId : bound id with
    | none => rw [missing_refused _ _ _ _ _ noLocal atId] at h; contradiction
    | some pair =>
      obtain ⟨p,t⟩ := pair
      by_cases bad : t=.other
      · subst t; rw [unsupported_refused _ _ _ _ _ _ noLocal atId] at h; contradiction
      have geometry : out.arena = s.arena ∧ out.width = s.width ∧ r.length = out.width := by
        cases cached : s.cache p with
        | some old =>
          rw [cached_read _ _ _ _ _ _ _ _ noLocal atId bad cached] at h
          cases h; exact ⟨rfl,rfl,inv.cache_width _ _ cached⟩
        | none =>
          by_cases room : s.used.length < cap
          · rw [fresh_read _ _ _ _ _ _ _ noLocal atId bad cached room] at h
            obtain ⟨_,arena,width,len⟩ := fresh_int _ _ _ _ _ h
            exact ⟨arena,width,len.trans width.symm⟩
          · simp [BinderRead.read,noLocal,atId,bad,cached,BinderReadSource.capExclusive,Nat.le_of_not_gt room] at h
            cases h
      refine ⟨invOut,⟨more,geometry.1,geometry.2.1⟩,geometry.2.2,?_⟩
      have sourceAt : ∀ tail, Represents (words out rho tail) (fun _ => false) (.int r) (rho p) := by
        intro tail
        obtain ⟨m,truth⟩ := BinderTrace.realizable (fun row => decide (0 ≤ value (Prefix.rowOf row)
          (words out rho tail))) out.arena.nodes invOut.arena.backwards
        have ok := nonlocal_value _ _ _ id rho inv _ _ decl noLocal atId h tail m truth
        cases value : rho p with
        | num z => simpa only [value,Represents] using ok
        | boolean | proposition | seq => simp [value,Represents] at ok
      cases src : rho p with
      | num z =>
        refine ⟨z,scope.globals _ _ _ _ loc atId src,fun tail => ?_⟩
        simpa only [src,Represents] using sourceAt tail
      | boolean | proposition | seq =>
        have ok := sourceAt []; simp [src,Represents] at ok

theorem compile_sound (e : Expr) (n cap : Nat) (rho : Nat → Source α)
    (bound : Decls) (decl : Declarations bound n rho) (s out : State) (ls : Locals) (env : Env)
    (inv : Invariant n cap rho s) (scope : Scope s rho bound ls env)
    (done : compile bound cap ls s e = some (out,r)) :
    Correct n cap s out rho (evaluate env e) r := by
  induction e generalizing s out ls env r with
  | lit z =>
    simp only [compile,bind,Option.bind_eq_some_iff] at done
    obtain ⟨v,fit,ret⟩ := done; cases ret
    have same := checked_literal _ _ fit
    subst v
    refine ⟨inv,Growth.refl _,?_,z,rfl,fun tail => const_value _ _ _⟩
    simp [literal,inv.width]
  | var id =>
    cases readAt : BinderRead.read (tagged ls) bound cap id s with
    | none => simp [compile,readAt] at done
    | some pair =>
      obtain ⟨next,v⟩ := pair
      cases v with
      | int row =>
        simp [compile,readAt] at done
        obtain ⟨rfl,rfl⟩ := done
        exact read_correct _ _ _ _ _ _ _ _ _ _ inv decl scope readAt
      | bool | prop | list => simp [compile,readAt] at done
  | neg e ih =>
    simp only [compile,bind,Option.bind_eq_some_iff] at done
    obtain ⟨⟨mid,row⟩,child,q,scaled,ret⟩ := done
    cases ret
    obtain ⟨post,grow,len,z,source,val⟩ := ih _ _ _ _ inv scope child
    obtain ⟨size,neg⟩ := scale_ok _ _ _ scaled
    exact ⟨post,grow,size.trans len,-z,by simp [evaluate,source],
      fun more => by simp [neg,val more]⟩
  | bin op a b iha ihb =>
    simp only [compile,bind,Option.bind_eq_some_iff] at done
    obtain ⟨⟨mid,ra⟩,left,⟨last,rb⟩,right,q,combined,ret⟩ := done
    cases ret
    obtain ⟨middle,grow,al,za,ea,va⟩ := iha _ _ _ _ inv scope left
    obtain ⟨finish,further,bl,zb,eb,vb⟩ := ihb _ _ _ _ middle (scope.later grow) right
    have widths : ra.length = rb.length := al.trans (further.width.symm.trans bl.symm)
    obtain ⟨len,result⟩ := binary_ok _ _ _ _ widths combined
    exact ⟨finish,grow.trans further,len.trans (widths.trans bl),math op za zb,by simp [evaluate,ea,eb],
      fun tail => by rw [result,va.later further tail,vb tail]⟩
  | bind id rhs body ihr ihb =>
    simp only [compile,bind,Option.bind_eq_some_iff] at done
    obtain ⟨⟨mid,row⟩,rhsOK,rest⟩ := done
    split at rest
    · contradiction
    · obtain ⟨middle,grow,len,z,value,atMid⟩ := ihr _ _ _ _ inv scope rhsOK
      obtain ⟨finish,further,bodyLen,w,bodyValue,atEnd⟩ :=
        ihb _ _ _ _ middle ((scope.later grow).extend id row z len atMid) rest
      exact ⟨finish,grow.trans further,bodyLen,w,by simpa [evaluate,value] using bodyValue,atEnd⟩

theorem supported {row : List Int} (compiled : Correct n cap s out rho src row) :
    ∀ j, out.used.length < j → Prefix.rowOf row j = 0 := by
  obtain ⟨z,_,all⟩ := compiled.denotes
  simpa only [List.length_map] using unused_zero (Prefix.rowOf row)
    (out.used.map (encoding ∘ rho)) z all

theorem built_of_support (r : Row) (used : Nat) (zero : ∀ j, used < j → r j = 0) :
    StorageColumns.Built used r := StorageColumns.built_of_support r used zero

theorem compiled_row {row : List Int} (compiled : Correct n cap s out rho src row) :
    StorageColumns.Built out.used.length (Prefix.rowOf row) :=
  built_of_support _ _ (supported compiled)

theorem empty_scope (s : State) (rho : Nat → Source α) (bound : Decls) :
    Scope s rho bound (fun _ => none) (fun id => do
      let (p,_) ← bound id
      match rho p with | .num z => some z | _ => none) where
  localRows := by simp
  globals := by intro id p t z _ atId src; simp [atId,src]

end NativeProof.MixedInteger
