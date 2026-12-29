import EchoWriteback
import EchoReceiveCode
import EchoWorkerCode

/-! Bind the writeback trace to the worker's original loop, retaining
    both embedded spans in the short-write branch. -/
namespace Makoto.S1.Raw.Full.Goal.EchoWriteback
open Schema HostLive StaticFlow
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6144

private def first : Block → Option Block
  | ⟨.Let 28 (.Use (.Copy 27)),36,_⟩ :: ⟨.Let 29 (.Cast (.Copy 28) .U64 false),37,_⟩ ::
    ⟨.Let 30 (.Binary .Add (.Copy 17) (.Copy 29)),38,_⟩ :: rest => some rest
  | _ => none

private def middle : Block → Option (Span × Span × Block)
  | ⟨.Assign ⟨17,[]⟩ (.Copy 30),39,_⟩ ::
    ⟨.Let 31 (.Binary .Lt (.Copy 28) (.Copy 23)),40,_⟩ ::
    ⟨.If (.Copy 31) [⟨.Assign ⟨18,[]⟩ (.Const (.Bool true)),42,a⟩,⟨.Break 0,43,b⟩] [],41,_⟩ ::
    rest => some (a,b,rest)
  | _ => none

private def last : Block → Bool
  | [⟨.Call none (.Fn 6) [.Mut ⟨4,[]⟩,.Value (.Copy 23),.Value (.Copy 5)] [],44,_⟩,
     ⟨.Let 32 (.Binary .Sub (.Copy 5) (.Copy 23)),45,_⟩,
     ⟨.Assign ⟨5,[]⟩ (.Copy 32),46,_⟩] => true
  | _ => false

def recognize (body : Block) : Option (Span × Span) := do
  let rest ← first (body.drop 9)
  let (a,b,tail) ← middle rest
  guard (last tail)
  return (a,b)

def kinds (body : Block) := body.map fun x => (x.site,x.kind)

theorem exactCode {body : Block} {a b : Span} (ok : recognize body = some (a,b)) :
    kinds (body.drop 9) = countOps a b ++ [(44,shiftKind)] ++ usedOps := by
  have h1 {c r : Block} (yes : first c = some r) :
      kinds c = [(36,.Let 28 (.Use (.Copy 27))), (37,.Let 29 (.Cast (.Copy 28) .U64 false)),
        (38,.Let 30 addition)] ++ kinds r := by
    unfold first at yes; split at yes <;> cases yes; rfl
  have h2 {c r : Block} (yes : middle c = some (a,b,r)) :
      kinds c = [(39,.Assign ⟨17,[]⟩ (.Copy 30)), (40,.Let 31 short),
        (41,.If (.Copy 31) (failure a b) [])] ++ kinds r := by
    unfold middle at yes; split at yes <;> cases yes; rfl
  have h3 {c : Block} (yes : last c = true) :
      kinds c = [(44,shiftKind)] ++ usedOps := by
    unfold last at yes; split at yes <;> cases yes; rfl
  simp only [recognize,Option.bind_eq_bind,Option.bind_eq_some_iff,guard,Option.pure_def] at ok
  obtain ⟨c,one,⟨u,v,r⟩,two,check⟩ := ok
  by_cases yes : last r = true
  · simp [yes] at check
    obtain ⟨rfl,rfl⟩ := check
    rw [h1 one,h2 two,h3 yes]
    rfl
  · simp [yes] at check

private def formals : List Param → Bool
  | [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩] => true
  | _ => false

def verify (p : Schema.Program) : Bool :=
  (p.fns[7]?.any fun f => EchoReceive.declared p f && Calls.writable f 17 &&
    Calls.writable f 18 && Calls.writable f 5 && ((Worker.instructions f).bind recognize).isSome) &&
  (p.fns[6]?.any fun g => formals g.params && Calls.elems p g 0)

structure Site (p : Schema.Program) (f g : Func) (a b : Span) : Prop where
  worker : p.fns[7]? = some f
  types : EchoReceive.declared p f = true
  access : Access f
  target : Target p g
  instructions : ∃ body, Worker.instructions f = some body ∧
    kinds (body.drop 9) = countOps a b ++ [(44,shiftKind)] ++ usedOps

variable {p : Schema.Program} {f g : Func} {a b : Span}

theorem verified (ok : verify p = true) : ∃ f g a b, Site p f g a b := by
  simp only [verify,Bool.and_eq_true,Option.any_eq_true,Option.isSome_iff_exists,
    Option.bind_eq_some_iff] at ok
  obtain ⟨⟨f,caller,⟨⟨⟨decl,count⟩,stop⟩,size⟩,⟨a,b⟩,body,read,code⟩,g,callee,params,slice⟩ := ok
  refine ⟨f,g,a,b,caller,decl,⟨count,stop,size⟩,⟨callee,?_,slice⟩,body,read,exactCode code⟩
  unfold formals at params; split at params <;> try contradiction
  assumption

def verifyBytes (bs : List UInt8) : Bool := (EchoReceive.decode bs).any verify

theorem fromBytes {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧ ∃ f g a b, Site p f g a b := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have exact : decodeAll bs = some p := by
    simpa only [EchoReceive.decode,decodeAll,decodeAt,packQuickEq] using read
  exact ⟨p,exact,uniqueAt exact,verified yes⟩

theorem Site.trace {m : Calls.State} {s : Store} {xs : List Int} {u k sent acc : Nat}
    {obs : Machine.Obs} (site : Site p f g a b) (active : m.live.fid = 7) (views : m.live.views = [])
    (release : EchoProgram.Release p) (ready : EchoBuffer.Ready xs u)
    (h : Entry s xs u k sent acc) (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ t, EchoReceive.Trace p (countPath a b (decide (sent < k))) ⟨Machine.put m s,w,rs⟩
      ⟨Machine.put m t,w,rs⟩ ∧ Counted s t xs u k sent acc ∧
      ((sent < k ∧ t.locals[18]? = some (bit true)) ∨
       (sent = k ∧ ∃ ys, Moved p g m.live m.input t xs ys u k ∧
        ∃ out, EchoReceive.Trace p usedPath ⟨Machine.put m (finish t ys),w,rs⟩ ⟨Machine.put m out,w,rs⟩ ∧
          Done s out ys u k acc)) :=
  execute (f := f) ⟨site.worker,active,views,site.types⟩ site.access site.target
    release.program.evidence.shift ready h a b w rs

#print axioms fromBytes
#print axioms Site.trace
end Makoto.S1.Raw.Full.Goal.EchoWriteback
