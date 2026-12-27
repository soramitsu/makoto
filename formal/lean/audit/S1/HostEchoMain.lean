import HostEchoMainRows
import EchoTransfer

/-! Match the counter path and projected obligations to the program used
    for launch, detach, and worker entry. The transfer semantics takes a
    sequence of visits, abstracting the socket and scheduler responses. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoMainRows
open Schema HostSpawn EchoSpawn EchoTransfer Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def counterPath (f : Func) : Bool :=
  (f.body.bind (·[21]?)).any fun loop =>
  match loop with
  | ⟨.While [] (.Const (.Bool true)) [] [] body _,32,_⟩ =>
    match body.drop 7 with
    | ⟨.Let 29 (.Binary .Lt (.Copy 22) (.Const (.Int "18446744073709551615" .U64))),45,_⟩ ::
      ⟨.If (.Copy 29) [⟨.Let 30 (.Binary .Add (.Copy 22) (.Const (.Int "1" .U64))),47,_⟩]
        [⟨.Let 30 (.Use (.Copy 22)),48,_⟩],46,_⟩ ::
      ⟨.Assign ⟨22,[]⟩ (.Copy 30),49,_⟩ :: _ => true
    | _ => false
  | _ => false

def check (p : Schema.Program) : Bool :=
  verify p && (p.fns[10]?).any counterPath && EchoTransfer.check p

def verifyBytes (bs : List UInt8) := (WindowRows.decode bs).any check

/-- The same closure with no generated obligations relays the values
    and takes the raw machine call step into the service. -/
def Worker (p : Schema.Program) (a : Args) (s : Snapshot) : Prop :=
  serves p a s ∧
  ∀ b : Raw.Budget, 1 ≤ b.steps → 1 < b.depth →
    ∃ f g args x y body socket,
      p.fns[14]? = some f ∧ HostQuestions.goals p f = some [] ∧
      p.fns[7]? = some g ∧ f.body = some (EchoClosure.callBody args x y) ∧ g.body = some body ∧
      Closure.relay s.slots args = some (EchoShared.child a.mu a.count socket a.limit,
        EchoClosure.residue socket a.limit) ∧
      Raw.beginAt Raw.machine p 14 = some ⟨EchoClosure.caller args x y 0,[],0⟩ ∧
      Raw.step Raw.machine p b {} ⟨EchoClosure.caller args x y 0,[],0⟩ =
        ⟨.call,.running,⟨Raw.start Raw.machine 7 body,[EchoClosure.caller args x y 1],1⟩⟩ ∧
      FixedSlots.Active p g (EchoClosure.handles a.mu a.count) (Raw.start Raw.machine 7 body).stack

variable {p : Schema.Program} {a : Args} {q : Snapshot} {vs : List Visit}

theorem workerStart (ok : check p = true) (s : Snapshot) (mem : s ∈ vs.filterMap (projects a)) :
    Worker p a s := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨yes,_⟩,transfer⟩ := ok
  refine ⟨service transfer s mem,?_⟩
  intro b step depth
  obtain ⟨v,_,project⟩ := List.mem_filterMap.mp mem
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp project
  have code := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp transfer).1).2
  obtain ⟨f,g,args,x,y,body,src,dst,call,decl,relay,beginning,fired,active,_⟩ :=
    EchoClosure.start (m := a.mu) (a := a.count) code rfl rfl v.socket a.limit b step depth
  obtain ⟨c,slot,_,questions⟩ := (verified yes).closure
  cases Option.some.inj (slot.symm.trans src)
  exact ⟨f,g,args,x,y,body,v.socket,src,questions,dst,call,decl,relay,beginning,fired,active⟩

theorem visitsChecked (ok : check p = true) (ready : EchoTransfer.Ready p q a)
    (correct : ∀ v ∈ vs, Valid q v) (o : Heap.Oracle) (n : Nat) :
    ∃ t children, repeatVisits p o n a.counterTag q vs = some (t,children) ∧
      children = vs.filterMap (projects a) ∧ (∀ s ∈ children, Worker p a s) ∧
      t.grants = q.grants ∧ (∀ i, i ≠ 27 → i ≠ 38 → t.slots i = q.slots i) ∧
      endSlots t.slots = some (setSlot (setSlot t.slots 17 none) 12 none) := by
  obtain ⟨t,z,run,last,rights,same⟩ := visits (Bool.and_eq_true_iff.mp ok).2 ready correct o n
  exact ⟨t,_,run,rfl,workerStart ok,rights,same,cleanup last⟩

theorem checked {bs : List UInt8} (yes : verifyBytes bs = true) :
    ∃ p, (∀ r, Raw.Represents bs r ↔ r = p) ∧ Rows p ∧
      (∃ f, p.fns[10]? = some f ∧ counterPath f = true) ∧ check p = true := by
  obtain ⟨p,read,ok⟩ := (Option.any_eq_true ..).mp yes
  have dec : WindowRows.decode bs = Raw.decodeAll bs := by
    simp only [WindowRows.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq]
  rw [dec] at read
  have data := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
  exact ⟨p,Raw.uniqueAt read,verified data.1,(Option.any_eq_true ..).mp data.2,ok⟩

#print axioms workerStart
#print axioms visitsChecked
#print axioms checked
end Makoto.S1.HostLive.StaticFlow.EchoMainRows
