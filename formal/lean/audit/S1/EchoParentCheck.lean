import EchoParentCode

/-! Check one decoded entry and pair it with the existing service
    evidence on the very same canonical program. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoParent
open Schema Raw Raw.Full Raw.Full.Goal
open EchoReceive (put putOther copy numberLive bitLive)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {m : Calls.State} {s t : Store}
    {obs : Machine.Obs} {w : Effects.World} {rs : Machine.Tape obs} {v : Full.Value}
    {i j : Nat} {x y : Int}

def blank (f : Func) : Store := ⟨List.replicate f.locals.length empty,[],[]⟩

def active (f : Func) (b : Budget) (input : Calls.Oracle) := Calls.boot f 10 (blank f) b input

def supports (p : Schema.Program) (f : Func) :=
  f.params.isEmpty && decide (30 < f.locals.length) && (Calls.prepare p f []).isSome &&
    listenOK p f && acceptOK p f && EchoCounter.Accepted.accepts f
def calls (p : Schema.Program) :=
  nullary p 8 && nullary p 9 && nullary p 15 &&
  console p 3 textArgs diagnostic && console p 4 [] [10]

def current (p : Schema.Program) :=
  p.fns[35]?.any fun g => g.body.isNone && (match g.intrinsic with
    | some (.Sync .TaskCurrent) => true
    | _ => false) && ThreadQuestions.signature g (.Sync .TaskCurrent)

def bodyOf (code : Block) : Option Block := do
  let ⟨.While [] (.Const (.Bool true)) [] [] body _,32,_⟩ ← code[21]? | none
  return body

def syntaxOK (code : Block) :=
  (opening (code.take 9)).isSome && (setup ((code.drop 17).take 4)).isSome &&
    (bodyOf code).any fun body => (loop (body.take 7)).isSome

def verify (p : Schema.Program) :=
  decide (p.entry = some 10) && calls p && current p && EchoShared.check p &&
    p.fns[10]?.any fun f => supports p f && f.body.any syntaxOK

def verifyBytes (bs : List UInt8) := (EchoReceive.decode bs).any verify

structure Site (p : Schema.Program) (f : Func) (a : FailureSpans) (d : SetupSpans)
    (z : Spans) : Prop where
  entry : p.entry = some 10
  fn : p.fns[10]? = some f
  code : ∃ code body, f.body = some code ∧ kinds (code.take 9) = before a ∧
    kinds ((code.drop 17).take 4) = setupOps d ∧ bodyOf code = some body ∧
    kinds (body.take 7) = loopOps z
  shared : EchoShared.check p = true
  operations : EchoShared.extract p = some (EchoShared.setup,EchoShared.launch)
  task : current p = true
  params : f.params = []
  size : 30 < f.locals.length
  prep : Calls.prepare p f [] = some (blank f)
  listen : listenOK p f = true
  accept : acceptOK p f = true
  count : EchoCounter.Accepted.accepts f = true
  port : nullary p 8 = true
  limit : nullary p 9 = true
  stats : nullary p 15 = true
  print : console p 3 textArgs diagnostic = true
  line : console p 4 [] [10] = true

theorem initial (ok : (Calls.prepare p f []).isSome = true) :
    Calls.prepare p f [] = some (blank f) := by
  obtain ⟨s,h⟩ := Option.isSome_iff_exists.mp ok
  rw [h]
  simp only [Calls.prepare,Full.init,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := h
  rfl

theorem verified (ok : verify p = true) : ∃ f a d z, Site p f a d z := by
  simp only [verify,calls,supports,syntaxOK,Bool.and_eq_true,Option.any_eq_true,
    Option.isSome_iff_exists,List.isEmpty_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨entry,⟨⟨⟨⟨port,limit⟩,stats⟩,txt⟩,line⟩⟩,task⟩,shared⟩,f,fn,
    ⟨⟨⟨⟨⟨params,size⟩,prep⟩,lst⟩,acc⟩,counter⟩,code,got,⟨⟨a,start⟩,d,seed⟩,body,found,z,poll⟩ := ok
  exact ⟨f,a,d,z,entry,fn,⟨code,body,got,openingExact start,setupExact seed,found,loopExact poll⟩,
    shared,of_decide_eq_true (Bool.and_eq_true_iff.mp shared).2,task,params,size,
    initial (Option.isSome_iff_exists.mpr prep),lst,acc,counter,port,limit,stats,txt,line⟩

variable {a : FailureSpans} {d : SetupSpans} {z : Spans}

theorem Site.start (site : Site p f a d z) (b : Budget) (input : Calls.Oracle) :
    (∃ c, Raw.beginAt machine p 10 = some c) ∧
    Caller p f (active f b input) ∧ Clean (blank f) ∧
    available (blank f) 4 = true ∧ available (blank f) 26 = true := by
  obtain ⟨code,_,got,_⟩ := site.code
  have bound := site.size
  refine ⟨⟨⟨Raw.start machine 10 code,[],0⟩,by simp [Raw.beginAt,site.fn,got]⟩,
    ⟨site.fn,rfl,by simp [active,Calls.boot,Calls.viewsOf,site.params,Calls.params]⟩,
    ⟨⟨by simp [blank]; omega,?_⟩,by simpa [blank] using bound,rfl⟩,?_,?_⟩
  · intro i v found
    simp [blank,List.getElem?_replicate] at found
    cases found.2
    simp [Full.empty,Full.Value.owners,Full.Kind.owns]
  · simp [available,blank,show 4 < f.locals.length by omega,Full.empty]
  · simp [available,blank,show 26 < f.locals.length by omega,Full.empty]

theorem fromBytes {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧ ∃ f a d z, Site p f a d z := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have exact : decodeAll bs = some p := by
    simpa only [EchoReceive.decode,decodeAll,decodeAt,packQuickEq] using read
  exact ⟨p,exact,uniqueAt exact,verified yes⟩

#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.EchoParent
