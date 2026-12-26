import GateRaw

/-! Exact local types of draw and its predicate. The checker is executable
    on the decoded declarations. These are additional hypotheses over the
    instruction and signature checks in GateRaw.Shape. -/
namespace Makoto.S1.GateRaw.Typed
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3000000

def drawTypes : List Schema.Ty :=
  [.Array (.Int .U8) 1,.Int .I64,.Int .I64,.Bool,.Bool,.Int .Usize,
   .Int .U8,.Bool,.Int .Usize,.Int .U8]

def predTypes : List Schema.Ty := [.Int .U8,.Bool]

def layout (f g : Func) : Bool :=
  match (f.locals.map (·.ty) : List Schema.Ty),(g.locals.map (·.ty) : List Schema.Ty) with
  | [.Array (.Int .U8) 1,.Int .I64,.Int .I64,.Bool,.Bool,.Int .Usize,
     .Int .U8,.Bool,.Int .Usize,.Int .U8],[.Int .U8,.Bool] =>
      (f.locals ++ g.locals).all (!·.ghost)
  | _,_ => false

variable {p : Schema.Program} {f g : Func} {sp gp : Spans} {s : Store}
  {i : Nat} {v : Raw.Full.Value} {ty : Schema.Ty} {a : Host.State}

structure Decl (p : Schema.Program) (f g : Func) (sp gp : Spans) : Prop
    extends Shape p f g sp gp where
  types : layout f g = true

theorem Decl.localTypes (h : Decl p f g sp gp) :
    f.locals.map (·.ty) = drawTypes ∧ g.locals.map (·.ty) = predTypes := by
  have types := h.types
  unfold layout at types
  split at types <;> try contradiction
  exact ⟨by assumption,by assumption⟩

abbrev Fits (p : Schema.Program) (ty : Schema.Ty) (v : Raw.Full.Value) :=
  fits p true 64 ty v = true

abbrev Typed (p : Schema.Program) (f : Schema.Func) (s : Store) :=
  Raw.Full.typed p f s = true

theorem frameShape (h : Decl p f g sp gp) (ok : Typed p f s) :
    Calls.shape p (frame s) = true := by
  simp [Calls.shape,Calls.State.acts,frame,h.main,ok]

private theorem valid (xs : List Schema.Ty) (decl : f.locals.map (·.ty) = xs) :
    Typed p f s ↔ s.locals.length = xs.length ∧ ∀ (i : Nat) (v : Raw.Full.Value) (ty : Schema.Ty),
      s.locals[i]? = some v → xs[i]? = some ty → Fits p ty v := by
  rw [← decl]
  simp only [Typed,Raw.Full.typed,Bool.and_eq_true,beq_iff_eq,Static.zipAll,
    List.length_map,List.getElem?_map]
  constructor
  · rintro ⟨len,all⟩
    refine ⟨len,fun i v ty slot loc => ?_⟩
    obtain ⟨d,found,rfl⟩ := Option.map_eq_some_iff.mp loc
    exact all i v d slot found
  · rintro ⟨len,all⟩
    exact ⟨len,fun i v d slot loc => all i v d.ty slot (by simp [loc])⟩

theorem Decl.atSlot (h : Decl p f g sp gp) (ok : Typed p f s)
    (slot : s.locals[i]? = some v) (loc : drawTypes[i]? = some ty) : Fits p ty v :=
  ((valid _ h.localTypes.1).mp ok).2 i v ty slot loc

theorem Decl.putAt (h : Decl p f g sp gp) (ok : Typed p f s)
    (loc : drawTypes[i]? = some ty) (value : Fits p ty v) : Typed p f (put s i v) := by
  have before := (valid _ h.localTypes.1).mp ok
  apply (valid _ h.localTypes.1).mpr
  refine ⟨by simp [put,before.1],fun j x u here kind => ?_⟩
  by_cases same : i = j
  · subst j
    rw [loc] at kind
    cases kind
    simp [put,List.getElem?_set] at here
    exact here.2 ▸ value
  exact before.2 j x u ((putNe same).symm.trans here) kind

theorem Decl.markAt (h : Decl p f g sp gp) (ok : Typed p f s)
    (loc : drawTypes[i]? = some (.Int .Usize)) : Typed p f (mark s i) :=
  h.putAt (v := number 0 .Usize) ok loc (by rfl)

theorem Decl.initial (h : Decl p f g sp gp) : Typed p f GateRaw.initial :=
  (initialized h.start).2.2.1

theorem Decl.first (h : Decl p f g sp gp) : Typed p f GateRaw.first :=
  h.putAt (i := 0) (ty := .Array (.Int .U8) 1) h.initial rfl
    (Static.hasFits (by rfl) (Static.widen (HostLive.encodeArray p [0])))

theorem byteFits (p : Schema.Program) (one : GateLoop.One a) :
    Fits p (.Int .U8) (number (GateLoop.byte a.buf) .U8) := by
  have len : a.buf.length = 1 := by
    simp [GateLoop.One,Seq.len,HostBuffers.integers] at one
    omega
  obtain ⟨x,eq⟩ := List.length_eq_one_iff.mp len
  rw [eq]
  change Fits p (.Int .U8) (number x.val .U8)
  have := x.isLt
  simp [Fits,fits,number,Raw.Data.inRange,Raw.Data.bits,Raw.Data.signed]
  omega

theorem childShape (h : Decl p f g sp gp) (ok : Typed p f s)
    {x : Int} (arg : Fits p (.Int .U8) (number x .U8)) (dest : Fits p .Bool v) :
    Calls.shape p (child s x v) = true := by
  have sub : Typed p g ⟨[number x .U8,v],[],[]⟩ := by
    apply (valid _ h.localTypes.2).mpr
    refine ⟨rfl,fun k y u here kind => ?_⟩
    cases k with
    | zero =>
      simp [predTypes] at kind
      simp at here
      subst y u
      exact arg
    | succ k =>
      cases k with
      | zero =>
        simp [predTypes] at kind
        simp at here
        subst y u
        exact dest
      | succ k => simp at here
  simp [Calls.shape,Calls.State.acts,child,frame,h.main,h.pred,ok,sub]

end Makoto.S1.GateRaw.Typed
