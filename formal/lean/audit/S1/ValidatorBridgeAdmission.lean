import ValidatorBridgeJoinSafe

/-! Additional admission checks for the single-frame data fragment.
    A Let requires a destination free on all incoming edges. Assign still
    uses the ordinary mutation rule. Total loops must state a measure.
    These checks do not prove descent or decide source-name shadowing. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Admission
open Schema Raw Raw.Full Static
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

/- Check all syntactic loop sites, including loops in a header whose
    normal successor is absent. -/
mutual
def loops : Block → List (List Spec)
  | [] => []
  | x::xs => atStmt x ++ loops xs
def atStmt : Stmt → List (List Spec)
  | ⟨.If _ yes no,_,_⟩ => loops yes ++ loops no
  | ⟨.While head _ _ measures body _,_,_⟩ => measures :: (loops head ++ loops body)
  | ⟨.Switch _ arms,_,_⟩ => alternatives arms
  | _ => []
def alternatives : List SwitchArm → List (List Spec)
  | [] => []
  | ⟨_,body⟩::rest => loops body ++ alternatives rest
end

def measured (f : Func) (code : Block) : Bool :=
  f.mayDiverge || (loops code).all fun ms => !ms.isEmpty

def fresh (s : St) : StmtKind → Bool
  | .Let dst _ => !s.may dst
  | _ => true

def visit (p : Schema.Program) (f : Func) (check : Check) (k : StmtKind) (s : St) :=
  if fresh s k then inspect p f check k s else none

abbrev walk (p : Schema.Program) (f : Func) := scanWith (visit p f)

variable {p : Schema.Program} {f : Func} {fuel fid n : Nat} {code : Block}
    {s u : St} {b : Budget} {args : List Value} {out : Out} {i : Nat}

theorem measure {ms : List Spec} (ok : measured f code = true) (total : f.mayDiverge = false)
    (site : ms ∈ loops code) : ms ≠ [] := by
  simp only [measured,total,Bool.false_or,List.all_eq_true] at ok
  simpa using ok ms site

theorem free {check : Check} {rv : Rvalue}
    (ok : visit p f check (.Let i rv) s = some out) : s.may i = false := by
  cases h : s.may i
  · rfl
  simp [visit,fresh,h] at ok

theorem walked : Checked p f (walk p f fuel) := by
  induction fuel with
  | zero => intro _ _ _ ok; cases ok
  | succ n ih =>
    intro code st result ok
    cases code with
    | nil => exact ok
    | cons x xs =>
      obtain ⟨k,site,span⟩ := x
      simp only [walk,scanWith,Static.block,Static.stmt,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok ⊢
      obtain ⟨a,first,tail⟩ := ok
      unfold visit at first
      split at first
      · refine ⟨a,inspected ih k first,?_⟩
        cases h : a.next with
        | none => simpa only [h] using tail
        | some u =>
          simp only [h,Option.bind_eq_some_iff] at tail
          obtain ⟨b,rest,endAt⟩ := tail
          simp only [Option.bind_eq_some_iff]
          exact ⟨b,ih xs rest,endAt⟩
      contradiction

/-- The added check does not disturb bounds on declaration types or
    the requirement for a closed return at every complete exit. -/
def function (p : Schema.Program) (f : Func) (fuel : Nat) : Bool :=
  decide (f.params.length ≤ f.locals.length) &&
  (f.params.zipIdx.all fun (param,i) => param.localId == i && decide (param.mode = .Value)) &&
  (f.locals.all fun l => !l.ghost && bounded p 64 l.ty && flat p 64 l.ty) &&
  bounded p 64 f.ret && flat p 64 f.ret &&
  match f.body with
  | none => false
  | some body => measured f body &&
    match walk p f fuel body (Static.begin f) with
    | some ⟨none,[]⟩ => true
    | _ => false

def accepts (p : Schema.Program) (fuel : Nat) :=
  p.fns.all fun f => f.body.isNone || function p f fuel

theorem checked (ok : function p f fuel = true) :
    Static.function p f = true ∧ ∃ body, f.body = some body ∧ measured f body = true ∧
      walk p f fuel body (Static.begin f) = some ⟨none,[]⟩ := by
  simp only [function,Static.function,Bool.and_eq_true] at ok ⊢
  obtain ⟨decl,done⟩ := ok
  cases body : f.body with
  | none => simp only [body] at done; contradiction
  | some xs =>
    simp only [body,Bool.and_eq_true] at done
    obtain ⟨measures,done⟩ := done
    split at done
    · rename_i hit
      exact ⟨⟨decl,by simp only [walked xs hit]⟩,xs,rfl,measures,hit⟩
    contradiction

theorem accepted (ok : accepts p fuel = true) : Static.accepts p = true := by
  apply List.all_eq_true.mpr
  intro fn mem
  exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok fn mem)).imp
    id (fun yes => (checked yes).1))

theorem conditions (ok : accepts p fuel = true) (slot : p.fns[fid]? = some f)
    (body : f.body = some code) : walk p f fuel code (Static.begin f) = some ⟨none,[]⟩ ∧
    (f.mayDiverge = false → ∀ ms ∈ loops code, ms ≠ []) := by
  have pass := List.all_eq_true.mp ok f (List.mem_of_getElem? slot)
  simp only [body,Option.isNone_some,Bool.false_or] at pass
  obtain ⟨_,xs,r,ms,scan⟩ := checked pass
  cases Option.some.inj (r.symm.trans body)
  exact ⟨scan,fun total _ hit => measure ms total hit⟩

theorem fromBytes {bytes : List UInt8} (read : decode bytes = some p)
    (ok : accepts p fuel = true) (index : p.fns[fid]? = some f) (body : f.body = some code)
    (good : Admissible p f args) :
    (∃ result, entry bytes fid args b n = .success result ∧ Ensures p fid args b n result ∧
      result.memory.ids = [] ∧
      (result.value.owners ++ result.memory.retired).Perm (args.flatMap Value.owners) ∧
      (result.value.owners ++ result.memory.retired).Nodup) ∨
    ∃ why i ticks, entry bytes fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] :=
  Static.fromBytes read (accepted ok) index body good

#print axioms measure
#print axioms free
#print axioms walked
#print axioms checked
#print axioms accepted
#print axioms conditions
#print axioms fromBytes
end Makoto.S1.ValidatorBridge.Flow.Joins.Admission
