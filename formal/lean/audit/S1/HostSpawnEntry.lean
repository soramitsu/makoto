import HostSpawnSupplied

/-! The by-value worker has ordinary arguments for the erased
    question signature. The live scheduler separately retains every
    handle. Erasure here does not implement a shared operation. -/
namespace Makoto.S1.HostSpawn.Decoded
open Raw.Full.Goal Raw.Full.ThreadQuestions SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4800000

def word : Ty → Schema.IntTy
  | .u8 => .U8
  | .u16 => .U16
  | .u32 => .U32
  | .u64 => .U64
  | .u128 => .U128
  | .usize => .Usize
  | .i8 => .I8
  | .i16 => .I16
  | .i32 => .I32
  | .i64 => .I64
  | .i128 => .I128

def project : Value → Raw.Full.Value
  | .scalar (.num t n) => Raw.Full.number n (word t)
  | _ => Raw.Full.unit

theorem wordFits (t : Schema.IntTy) (x : Int) :
    Raw.Data.inRange t x = true ↔ (scalar t).Fits x := by
  rw [Raw.Full.rangeEq]
  cases t <;> simp [scalar,Raw.Full.Fits,Raw.Data.signed,Raw.Data.bits,Ty.Fits,Ty.min,Ty.max,
    Ty.signed,Ty.bits] <;> omega

theorem bare (v : Value) : (project v).live = true ∧ (project v).owners = [] ∧
    (project v).children = [] := by
  unfold project
  split <;> simp [Raw.Full.number,Raw.Full.unit,Raw.Full.Value.live,Raw.Full.Value.every,
    Raw.Full.filled,Raw.Full.Value.owners,Raw.Full.Kind.owns,Raw.Full.Value.children]

variable {p : Schema.Program} {f g : Schema.Func} {q : Snapshot} {a : Request}
    {args : List Schema.Operand} {cs : List Handle} {xs : List Value} {σ : Sym}
    {dst child : Nat} {v : Value} {t : Schema.Ty} {o : Schema.Operand}

theorem numeric (ok : integer t v = true) (p : Schema.Program) :
    Raw.Full.fits p false 64 (carrier p t) (project v) = true := by
  unfold integer at ok
  split at ok <;> try contradiction
  rename_i w k n
  obtain ⟨rfl,fit⟩ := of_decide_eq_true ok
  have eq : word (scalar w) = w := by cases w <;> rfl
  simp [project,carrier,Raw.Full.number,Raw.Full.fits,eq,wordFits,fit]

theorem suit (ok : supplied o t v cs) (p : Schema.Program) :
    Raw.Full.fits p false 64 (carrier p t) (project v) = true := by
  cases o with
  | Move =>
    obtain ⟨h,_,src⟩ := ok
    unfold cell at src
    split at src <;> try contradiction
    all_goals simp [carrier,project,Raw.Full.fits,Raw.Full.unit]
  | _ => exact numeric ok p

theorem Supplied.typed (h : Supplied f g args (worker a))
    (slots : ∀ i, a.entry i = xs[i]?) (size : xs.length = args.length) (p : Schema.Program) :
    Raw.Full.Static.Admissible p (erase p g) (xs.map project) := by
  refine ⟨by simp [erase,h.arity,size],?_,?_,?_⟩
  · intro i val d read atLocal
    simp only [List.getElem?_map,erase,Option.map_eq_some_iff] at read atLocal
    obtain ⟨x,hit,rfl⟩ := read
    obtain ⟨src,decl,rfl⟩ := atLocal
    have inside : i < g.params.length := by
      rw [h.arity,← size]
      exact (List.getElem?_eq_some_iff.mp hit).choose
    obtain ⟨_,_,l,b,u,haveLocal,_,here,_,ok⟩ := h.present i _ (List.getElem?_eq_getElem inside)
    have same : some u = some x := here.symm.trans ((slots i).trans hit)
    cases Option.some.inj same
    cases Option.some.inj (haveLocal.symm.trans decl)
    exact suit ok p
  · intro v mem
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
    exact (bare x).1
  · have nil : (xs.map project).flatMap Raw.Full.Value.owners = [] := by
      refine List.flatMap_eq_nil_iff.mpr ?_
      intro v mem
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
      exact (bare x).2.1
    simp [nil]

variable [Meaning]

theorem entry (h : Prepared f q dst child args a)
    (byVal : byValue p f σ child args = true) :
    ∃ g, ∃ xs : List Value, p.fns[child]? = some g ∧ Supplied f g args (worker a) ∧
      (∀ i, (worker a).slots i = xs[i]?) ∧
      Raw.Full.Static.Admissible p (erase p g) (xs.map project) ∧
      Requires p (erase p g) (xs.map project) := by
  obtain ⟨g,atFn,zero,_,_,_,params⟩ := arguments h byVal
  obtain ⟨_,xs,_,_,slots,valid⟩ := h.arguments
  refine ⟨g,xs,atFn,params,slots,params.typed slots (counts valid).1 p,?_,?_⟩
  · intro i v d ty hit _ _
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hit)
    simp [(bare x).2.2]
  · have nil : g.requires = [] := by
      simp [zeros] at zero
      exact zero.1.1.1.1.2
    simp [erase,nil]

#print axioms entry
end Makoto.S1.HostSpawn.Decoded
