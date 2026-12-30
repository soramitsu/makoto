import DataFuelTraceEntry

/-! Recognize a straight-line reader directly in decoded Core. Slots
    may occur in any order. The return may copy any one of the
    responses. Each call must target a genuine read_byte declaration. -/
namespace Makoto.S1.Raw.Full.Calls.Series
open Schema Goal
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

def optionalByte : Schema.Ty → Bool
  | .Option (.Int .U8) => true
  | _ => false

theorem optional {t : Schema.Ty} (ok : optionalByte t = true) : t = byteType := by
  unfold optionalByte at ok
  split at ok <;> first | rfl | contradiction

def decodeReads (p : Schema.Program) (f : Func) : Block → Option (List Nat × Nat)
  | [⟨.Return (some (.Copy k)),_,_⟩] => some ([],k)
  | ⟨.Call (some j) (.Fn i) [] [],_,_⟩ :: rest => do
    guard (readSite p (some j) i [] [])
    let d ← f.locals[j]?
    guard (optionalByte d.ty && !d.ghost)
    let (slots,k) ← decodeReads p f rest
    return (j::slots,k)
  | _ => none

structure Plan where
  fid : Nat
  slots : List Nat
  result : Nat
  deriving DecidableEq

def planOf (p : Schema.Program) : Option Plan := do
  let fid ← p.entry
  let f ← p.fns[fid]?
  guard (f.params.isEmpty && f.requires.isEmpty && optionalByte f.ret &&
    f.effects.contains .Io && !f.mayDiverge)
  let code ← f.body
  let (slots,result) ← decodeReads p f code
  guard (decide slots.Nodup && slots.contains result)
  guard (Calls.accepts handed p && HostLive.Machine.VC.NoHostBodies p &&
    HostReserve.Bridge.declarations p)
  return ⟨fid,slots,result⟩

def verify (bytes : List UInt8) : Option (Schema.Program × Plan) := do
  let p ← Subset.readCore bytes
  return (p,← planOf p)

inductive Sequence (p : Schema.Program) (f : Func) : Block → List Nat → Nat → Prop where
  | last {k site span} : Sequence p f [⟨.Return (some (.Copy k)),site,span⟩] [] k
  | next {i j site span tail js k d} :
      readSite p (some j) i [] [] = true →
      f.locals[j]? = some d → d.ty = byteType →
      Sequence p f tail js k →
      Sequence p f (⟨.Call (some j) (.Fn i) [] [],site,span⟩ :: tail) (j::js) k

variable {p : Schema.Program} {f : Func} {code : Block} {js : List Nat} {k : Nat}
  {bytes : List UInt8} {q : Plan}

theorem scanned (ok : decodeReads p f code = some (js,k)) : Sequence p f code js k := by
  fun_induction decodeReads p f code generalizing js k
  case case1 =>
    cases ok
    exact .last
  case case2 ih =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
      Prod.exists,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true] at ok
    obtain ⟨_,read,d,slot,_,⟨ty,_⟩,more,z,tail,rfl,rfl⟩ := ok
    exact .next read slot (optional ty) (ih tail)
  all_goals contradiction

structure Checked (bytes : List UInt8) (p : Schema.Program) (q : Plan) : Prop where
  read : Subset.readCore bytes = some p
  unique : ∀ t, Represents bytes t ↔ t = p
  entry : p.entry = some q.fid
  present : q.result ∈ q.slots
  distinct : q.slots.Nodup
  calls : Calls.accepts handed p = true
  host : HostLive.Machine.VC.NoHostBodies p = true
  alloc : HostReserve.Bridge.declarations p = true
  body : ∃ f code, p.fns[q.fid]? = some f ∧ f.body = some code ∧
    f.params = [] ∧ f.requires = [] ∧ f.ret = byteType ∧
    f.mayDiverge = false ∧ Schema.Effect.Io ∈ f.effects ∧ Sequence p f code q.slots q.result

theorem checked (ok : verify bytes = some (p,q)) : Checked bytes p q := by
  simp only [verify,planOf,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,
    Option.pure_def,Prod.exists,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,
    List.isEmpty_iff,Bool.not_eq_true',List.contains_iff_mem,decide_eq_true_eq] at ok
  obtain ⟨source,read,_,⟨i,entry,f,index,_,⟨⟨⟨⟨params,pre⟩,ret⟩,io⟩,finite⟩,
    body,atBody,slots,r,scan,_,⟨nodup,mem⟩,_,⟨⟨static,host⟩,alloc⟩,rfl⟩,rfl,rfl⟩ := ok
  have decoded : decodeAll bytes = some source := by rwa [← Subset.readExact]
  exact ⟨read,uniqueAt decoded,entry,mem,nodup,static,host,alloc,
    f,body,index,atBody,params,pre,optional ret,finite,io,scanned scan⟩

#print axioms scanned
#print axioms checked
end Makoto.S1.Raw.Full.Calls.Series
