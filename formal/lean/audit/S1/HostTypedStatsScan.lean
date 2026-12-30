import HostTypedStatsValues

/-! Separate clauses requiring a checked outward coercion from the
    ordinary contract language. Do not fall back to the old expression
    interpretation for unrecognized uses of coercion. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Refinements
open Schema HostLive EchoLock
open Goal.Package
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {a : HostBox.Request obs}
    {out : Answer Raw.Window (HostBox.Memory obs) Value} {m : Meaning}

variable {i : Nat} {ids : List Nat} {code : Raw.Block} {vs : List Value}
    {v : Value} {t : Store} {bs : List UInt8}

mutual
def ordinary : Spec → Bool
  | ⟨.Local _,_,_⟩ | ⟨.Bound _,_,_⟩ | ⟨.Result,_,_⟩ | ⟨.Int _,_,_⟩
  | ⟨.IntMax _,_,_⟩ | ⟨.IntMin _,_,_⟩ | ⟨.Bool _,_,_⟩ | ⟨.Unit,_,_⟩ => true
  | ⟨.Old a,_,_⟩ | ⟨.Lift a,_,_⟩ | ⟨.Not a,_,_⟩ | ⟨.Field a _,_,_⟩
  | ⟨.View a,_,_⟩ | ⟨.SeqLen a,_,_⟩ | ⟨.Machine _ _ [a],_,_⟩ => ordinary a
  | ⟨.Binary _ a b,_,_⟩ | ⟨.SeqIndex a b,_,_⟩ | ⟨.Machine _ _ [a,b],_,_⟩
  | ⟨.Let ⟨_,_,_,none⟩ a b,_,_⟩ => ordinary a && ordinary b
  | ⟨.If a b c,_,_⟩ => ordinary a && ordinary b && ordinary c
  | ⟨.Forall [⟨_,_,_,some (lo,hi)⟩] a,_,_⟩ => ordinary lo && ordinary hi && ordinary a
  | ⟨.Call _ args,_,_⟩ => arguments args
  | ⟨.Match a cases,_,_⟩ => ordinary a && branches cases
  | _ => false
def arguments : List Spec → Bool
  | [] => true
  | e::es => ordinary e && arguments es
def branches : List SpecArm → Bool
  | [] => true
  | ⟨.Some (some ⟨_,_,_,none⟩),e⟩::es | ⟨.Some none,e⟩::es | ⟨.None,e⟩::es =>
    ordinary e && branches es
  | _ => false
end

def exclusiveCase (p : Schema.Program) (i : Nat) (f : Func) : Bool :=
  (i == 13 && Record.RequestRun.accepted p) || (i == 16 && Record.accept p f)

def body (p : Schema.Program) (ids : List Nat) (i : Nat) (f : Func) : Bool :=
  f.requires.all (fun c => ordinary c.prop ||
    (exclusiveCase p i f && Counter.invariant layout 2 c.prop)) &&
  f.ensures.all (fun c => ordinary c.prop || (decide (i ∉ ids) &&
    ((exclusiveCase p i f && Counter.invariant layout 2 c.prop) ||
     (i == 15 && initialized p f && StatsConstructor.resultOrder layout 2 c.prop))))

def scan (p : Schema.Program) (ids : List Nat) : Bool :=
  p.fns.zipIdx.all fun (f,i) => f.body.isNone || body p ids i f

def check (bs : List UInt8) (ids : List Nat) : Option Schema.Program := do
  let p ← Raw.decodeAll bs
  guard (scan p ids)
  return p

theorem atBody (ok : scan p ids = true) (idx : p.fns[i]? = some f)
    (has : f.body = some code) : body p ids i f = true := by
  have hit := List.all_eq_true.mp ok (f,i) (List.mem_zipIdx_iff_getElem?.mpr idx)
  simpa only [has,Option.isNone_some,Bool.false_or] using hit

theorem inspected (ok : check bs ids = some p) :
    Raw.decodeAll bs = some p ∧ scan p ids = true := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,read,_,pass,rfl⟩ := ok
  exact ⟨read,pass⟩

theorem exclusive (ok : exclusiveCase p i f = true) (idx : p.fns[i]? = some f) :
    Record.known p ∧ Goal.exclusive f 0 = true ∧
    (f.locals[0]?).map (·.ty) = some (.Refined 2) := by
  simp only [exclusiveCase,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with ⟨rfl,closure⟩ | ⟨rfl,record⟩
  · obtain ⟨g,_,_,_,shape,_⟩ := Record.RequestRun.shapeOf closure
    rw [shape.root] at idx
    cases idx
    exact ⟨shape.stats,by rw [Goal.exclusive,shape.rootParams]; rfl,
      by rw [← List.getElem?_map,shape.rootTypes]; rfl⟩
  obtain ⟨shape,_,_⟩ := Record.check record
  exact ⟨shape.stats,by rw [Goal.exclusive,shape.params]; rfl,
    by rw [← List.getElem?_map,shape.locals]; rfl⟩

#print axioms atBody
#print axioms inspected
#print axioms exclusive
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Refinements
