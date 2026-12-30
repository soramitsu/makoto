import HostMixedCounterSite

/-! The original mutex handle is now in slot twelve. Both counter
    slots are empty in the shared frame and the ordinary store. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

namespace Limit
variable {bs : List UInt8} {req : HostBox.Request obs} {r : Sample obs}

namespace Decision
open EchoParent (FailureSpans listenSite status)
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {x : Second obs} {s₀ : Store} {fd : Int} {i : Nat} {t : Schema.Ty}
    {v : Raw.Full.Value}
variable {q : Plan} {addr : Int} {cap : Nat}
variable {y : Trial obs}

namespace FirstWrap.Counter
open Offset.Alone
variable {j : Constructor.Request} {d₀ : Driver obs} {w : Schema.Func} {v₀ : Node obs}

def start (p : Schema.Program) (req : HostBox.Request obs) (r : Sample obs) (x : Second obs)
    (q : Plan) (addr : Int) (y : Trial obs) (j : Constructor.Request) :=
  yes (code r x q) ((position r x q y).ticks+2)
    (publishedAt p req (node req r x q addr y) j)

def before (p : Schema.Program) (req : HostBox.Request obs) (r : Sample obs) (x : Second obs)
    (q : Plan) (addr : Int) (y : Trial obs) (j : Constructor.Request) :=
  (FirstWrap.resume p req (node req r x q addr y) j).resume 1 10 (start p req r x q addr y j)

def instruction : Constructor.Site := ⟨23,18,13,.Const (.Int "0" .U64)⟩
def request (a : Node obs) : Constructor.Request :=
  ⟨instruction,⟨.atomic,3,EchoCounter.word 0⟩,store a⟩

theorem clear (h : Context p req r x q addr cap)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (i : Nat) (lo : 12 ≤ i) (hi : i ≤ 17) : j.rest.locals[i]? = some empty := by
  have width : 30 < r.parent.locals.length :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (layout h.first
      (Bool.and_eq_true_iff.mp h.ready).1).2.1).1
  apply (Constructor.prepared mk).clean
  change (payload r x addr y).locals[i]? = some empty
  simp [payload,tested,stored,got,pair,result,port,Limit.before,Reader.receive,Reader.put,
    EchoReceive.put,prepared h.first.shape.ready,fresh,show i < r.parent.locals.length by omega,
    show 7 ≠ i by omega,show 6 ≠ i by omega,show 5 ≠ i by omega,show 4 ≠ i by omega,
    show 3 ≠ i by omega,show 2 ≠ i by omega,show 1 ≠ i by omega,show 0 ≠ i by omega]

theorem slots (h : Context p req r x q addr cap)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (which : j.atSite = Decision.instruction) :
    let a := start p req r x q addr y j
    Separate a ∧ hole a 13 = true ∧ hole a 14 = true ∧ a.aux 12 = some (.shared (.mutex 1)) ∧
      a.data.next = req.next+1 ∧ a.data.stock = (node req r x q addr y).data.stock := by
  let a := start p req r x q addr y j
  have only (i : Nat) (ne : i ≠ 12) : a.aux i = none := by
    simp only [a,start,yes,CellStep.installed,CellStep.optionSlot,publishedAt,Constructor.result,published,
      registered,which,Decision.instruction,Constructor.Echo.mu,Makoto.S1.setSlot,node]
    by_cases x : i = 9
    · simp [x]
    by_cases y : i = 8
    · simp [y]
    simp [ne,x,y]
  have separate : Separate a := by
    intro i has
    by_cases hit : i = 12
    · subst i
      exact clear h mk 12 (by decide) (by decide)
    rw [only i hit] at has
    contradiction
  have blank (i : Nat) (lo : 13 ≤ i) (hi : i ≤ 14) : hole a i = true := by
    change (j.rest.locals[i]? == some empty && (a.aux i).isNone) = true
    rw [clear h mk i (by omega) (by omega),only i (by omega)]
    simp
  exact ⟨separate,blank 13 (by decide) (by decide),blank 14 (by decide) (by decide),rfl,rfl,rfl⟩

theorem here (shape : Layout p r x q g w) :
    current (start p req r x q addr y j) = some instruction := by
  obtain ⟨sp,pc⟩ := shape.zero
  change (do
    let (stmt,_) ← Raw.machine.fetch ⟨code r x q,13⟩
    Constructor.instruction stmt) = some instruction
  simp only [Raw.machine,Raw.advance,pc]
  rfl

#print axioms clear
#print axioms slots
#print axioms here
end FirstWrap.Counter
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
