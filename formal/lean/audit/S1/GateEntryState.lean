import GateEntryShape

/-! Establish the saved caller, transfer the byte and type each local
    store reached by the continuation. -/
namespace Makoto.S1.GateRaw.Entry
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def state (s : Store) : Calls.State := ⟨⟨6,s,[],[],none⟩,Calls.noInput,[],2⟩
def parent : Calls.Nest.Parent := ⟨(state blank).live,[],some 0⟩
def received (x : Int) : Store := ⟨[number x .U8,empty,empty,empty],[],[]⟩
def copied (x : Int) : Store := ⟨[number x .U8,number x .U8,empty,empty],[],[]⟩
def tested (x : Int) : Store := ⟨[number x .U8,number x .U8,bit true,empty],[],[]⟩
def finished (x : Int) : Store := ⟨[number x .U8,number x .U8,bit true,number 0 .U8],[],[]⟩

variable {p : Schema.Program} {f g h : Func} {sp gp mp : Spans} {x : Int}
  {obs : Obs} {w : World} {tape : Machine.Tape obs}

theorem opening (m : Main p f h mp) (steps : Nat) :
    Raw.beginAt Raw.source p 6 = some ⟨Raw.start Raw.source 6 (code mp),[],0⟩ ∧
    Calls.boot h 6 blank ⟨steps,3⟩ = state blank ∧ Calls.Nest.Valid p parent := by
  refine ⟨?_,?_,?_⟩
  · simp [Raw.beginAt,m.main,m.body]
  · simp only [Calls.boot,Calls.viewsOf,Calls.loansOf,Calls.mutsOf,m.params]
    rfl
  · have ty : typed p h blank = true := (initialized m.start).2.2.1
    simp [Calls.Nest.Valid,parent,state,m.main,ty]

theorem enterCall (d : Typed.Decl p f g sp gp) (m : Main p f h mp) :
    Calls.perform p (state blank) invoke = .ok {data := Calls.Nest.join parent (frame initial)} := by
  have len : f.locals.length = 10 := by
    rw [← List.length_map (f := fun (l : Schema.LocalDecl) => l.ty),d.localTypes.1]
    rfl
  have lent : Calls.lend p (Calls.elems p f) blank 0 f.params [] = some ([],[],[],blank) := by
    rw [d.args]; rfl
  unfold Calls.perform
  simp only [state,invoke,m.main,must,bind,Except.bind]
  change Calls.reach p (state blank) (some 0) 5 [] [] = _
  simp only [Calls.reach,Calls.opOf,Calls.output,Calls.readTarget,d.main,d.draw,
    Option.isSome_some,Bool.true_or,ite_true,Bool.false_eq_true,ite_false,must,bind,Except.bind]
  simp only [Calls.call,state,d.main,m.sig,len,lent,must,bind,Except.bind]
  rfl

theorem byte (p : Schema.Program) (lo : 1 ≤ x) (hi : x ≤ 255) (holes : Bool) :
    fits p holes 64 (.Int .U8) (number x .U8) = true := by
  simp [fits,number,Raw.Data.inRange,Raw.Data.bits,Raw.Data.signed]
  omega

theorem shapes (m : Main p f h mp) (lo : 1 ≤ x) (hi : x ≤ 255) :
    Calls.shape p (state (received x)) = true ∧ Calls.shape p (state (copied x)) = true ∧
    Calls.shape p (state (tested x)) = true ∧ Calls.shape p (state (finished x)) = true := by
  have decl := m.locals
  simp only [types,List.map_eq_cons_iff,List.map_eq_nil_iff] at decl
  obtain ⟨a,_,ls,ta,b,_,rfl,tb,c,_,rfl,tc,e,_,rfl,te,rfl⟩ := decl
  simp [Calls.shape,Calls.State.acts,state,m.main,typed,received,copied,tested,finished,
    ls,ta,tb,tc,te,byte p lo hi]
  repeat' first | rfl | constructor

theorem deliver {t : Store} (d : Typed.Decl p f g sp gp) (ok : Good t)
    (lo : 1 ≤ x) (hi : x ≤ 255) :
    Calls.answer p (Calls.Nest.join parent (frame t)) t (number x .U8) =
      .ok {data := state (received x)} := by
  have ret : Calls.resume parent.caller (some 0) [] (number x .U8) = some (received x) := by
    change Raw.Full.assign blank ⟨0,[]⟩ (number x .U8) = _
    simp [Raw.Full.assign,blank,received,locate,resolve,Raw.Full.get,Raw.Full.patch,
      Store.replace,guard,empty,Raw.Full.Value.owners,Kind.owns]
  have fit : fits p false 64 f.ret (number x .U8) = true := by rw [d.result]; exact byte p lo hi _
  simp only [Calls.answer,Calls.Nest.join,Calls.Nest.bindAct,Calls.Nest.extend,frame,d.main,
    must,bind,Except.bind,Calls.collect,ok.nothing,numberLive,fit,ok.retired]
  simp only [List.isEmpty_nil,ite_true,show parent.dst = some 0 from rfl,ret]
  rfl

end Makoto.S1.GateRaw.Entry
