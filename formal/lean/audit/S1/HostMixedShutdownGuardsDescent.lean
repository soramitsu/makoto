import HostMixedShutdownGuardsCallee

/-! The saved worker has paid for the first drain guard and
    the scanner call. Extract the remaining work from the decoded
    suffix, including every later drain and receive iteration. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Budget} {a : Advice}
    {i n k h j : Nat} {t : Tokens} {s : Watch} {op : Op}
    {c : Config Window} {cs : List Advice}
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
open Raw.Full Raw.Full.Goal

variable {m u v : Mem} {d : Config Window} {r : Watch}
variable {q z w : Mutex.Start} {g frame sender : Func} {decl : Out}
    {x y : Int} {body : EchoStart.Body} {sp : Span}
    {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {store : Full.Store}
variable {code : Block} {saved : EchoStart.Saved}

def inParser : Tokens := ⟨[],[[4095,999999],[]]⟩
def parser (used : Nat) : Watch := ⟨[],[[.seen (.drain used),.seen (.receive 0)],[]]⟩

theorem parserBound (cap : n ≤ bytes) : Bound (parser n) inParser := by
  have rem : (Previous.seen (.drain n)).remaining ≤ 4095 := by
    unfold bytes at cap
    change n - 1 ≤ 4095
    omega
  exact ⟨.nil,.cons (.cons rem (.cons (Nat.le_refl _) .nil)) (.cons .nil .nil)⟩

theorem descend (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (fn : frame.body = some code)
    (paid : Paid p b afterFirst (erase machine (EchoStart.cursor saved 22 (body.inside 15)))) :
    Paid p b inParser (erase machine (Positive.called saved body inner code)) := by
  obtain ⟨depth,size,carry,stack,prev,costs,space⟩ := paid
  obtain ⟨span,here⟩ := point.loop
  have hit : body.loop.body[15]? = some ⟨inner.kind,22,span⟩ := here
  change Stack p 7 depth (.block (body.loop.body.drop 15)::
    (body.inside 16).tail.map (eraseCont machine)) [999999] size at stack
  rw [atPC hit] at stack
  change 22 + size + carry ≤ b.steps at costs
  change (saved.map (eraseFrame machine)).length + depth < b.depth at space
  cases stack with
  | @block _ _ _ _ outside part remaining =>
    cases part with
    | @cons _ _ _ _ _ tail action rest =>
      have loop := action {}
      change Fits p 7 (.loop (Continuous.Duration.SharedEntry.Walk.Scan.scanLoop inner)) _ _ at loop
      cases loop with
      | @loop _ _ head total k _ test first inside =>
        have eq : k = 4096 := (Option.some.inj (show some 4096 = some k from test)).symm
        subst k
        have high : 1 ≤ head := by
          change Code p 7 [_] head depth at first
          cases first
          omega
        obtain ⟨e,n,m,rfl,calleeCode,suffix,le⟩ := callee point fn inside
        have charge : cost 4096 head total = cost 4095 head total + (1+head+total) := oneMore
        refine ⟨e,n+0,m + (cost 4095 head total + (tail + outside)) + carry,
          .block calleeCode .empty,
          .push (.block suffix (.loop first inside (.block rest remaining))) prev,?_,?_⟩
        · change 27 + (n+0) + _ ≤ b.steps
          omega
        change (saved.map (eraseFrame machine)).length + 1 + e < b.depth
        omega

#print axioms parserBound
#print axioms descend
end Makoto.S1.Raw.EchoBudget.Guards
