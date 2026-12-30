import HostProjectedEdgeLoan

/-! The v2 slice limit follows from the fresh store shape. Under
    the narrower profile retain a source slice of the same element
    type and transport the original length limit through the loan. -/
namespace Makoto.S1.HostReserve.Projected.Edge
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t u : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {q : Schema.Place} {c : Config Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {site used : Nat} {loc : Schema.Span} {x y : Window} {inputs : List Arg}
    {ghosts : List Spec} {dst : Option Nat} {vs : List Full.Value} {st : Callee.Stack}
    {bytes : List UInt8} {code : Block} {paths : List Post.Path} {tgt : Config Window}
    {v w : Full.Value} {env nextEnv : Lengths.Origin} {stack : Spine Window}

def limits (p : Schema.Program) (root g : Func) (env : Lengths.Origin) :=
  Goal.wide p || g.locals.zipIdx.all fun (decl,i) =>
    decide (g.params.length ≤ i) || match decl.ty with
    | .Slice ty => (env i).any fun j => (root.locals[j]?).any fun d => decide (d.ty = .Slice ty)
    | _ => true

theorem typedEntry (ok : StaticVec.arguments p root args = some s) : Typed p root args := by
  obtain ⟨rfl,_,_,_,_,shape⟩ := Calls.prepared (StaticVec.unpack ok).1
  simp only [Full.typed,Bool.and_eq_true,Static.zipAll] at shape
  intro i v decl read atSlot
  apply shape.2 i v decl _ atSlot
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose,read]

theorem observed {ty : Schema.Ty} (ok : Full.fits p true 64 (.Slice ty) v = true) :
    v.children.length < 2^64 ∧ (Goal.image v).children.length = v.children.length := by
  obtain ⟨k,xs⟩ := v
  cases k <;> try (simp only [Full.fits] at ok; contradiction)
  case hole => cases xs <;> simp [Full.fits,Full.Value.children,Goal.image] at *
  case array =>
    simp only [Full.fits,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1,by simp [Goal.image,Full.Value.children]⟩

theorem sizes (source : Typed p root args) (small : Goal.Within p root args)
    (fit : Typed p g vs) (count : vs.length = g.params.length) (held : Linked args vs env)
    (ok : limits p root g env = true) : Goal.Within p g vs := by
  intro i v decl ty read slot typ
  obtain ⟨less,seen⟩ := observed (ty := ty) (p := p) (v := v)
    (by rw [← typ]; exact fit i _ _ read slot)
  rcases Bool.or_eq_true_iff.mp ok with wide|checked
  · unfold Goal.most
    rw [if_pos wide]
    omega
  have check := List.all_eq_true.mp checked (decl,i) (List.mk_mem_zipIdx_iff_getElem?.mpr slot)
  have lt : i < g.params.length := count ▸ (List.getElem?_eq_some_iff.mp read).choose
  simp only [typ,decide_eq_true_eq,Bool.or_eq_true,Option.any_eq_true] at check
  obtain ⟨j,loc,d,here,shape⟩ := check.resolve_left (Nat.not_le.mpr lt)
  have same := held i j loc
  simp only [Goal.inputs,read,Option.map_some,Option.getD_some] at same
  rw [← seen,same]
  cases old : args[j]? with
  | none => exact Nat.zero_le _
  | some w =>
    have view := observed (ty := ty) (p := p) (v := w)
      (by rw [← shape]; exact source j _ _ old here)
    rw [Option.map_some,Option.getD_some,view.2]
    exact small j w d ty old here shape

#print axioms typedEntry
#print axioms observed
#print axioms sizes
end Makoto.S1.HostReserve.Projected.Edge
