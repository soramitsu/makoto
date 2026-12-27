import EchoInnerCheck
import EchoWorkerPublish
import EchoHandoffRun

/-! The lock capture is determined by the two counts in the final
    store. Neither readiness of the callback arguments nor a typing
    premise for all other worker locals is needed here. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Posting
open Schema Raw Full Goal EchoLockStep
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {x : Point} {stmt : Stmt} {next : Window}
    {s t mid : Store} {i j tag : Nat} {c : EchoLock.Cursor}
    {b : Raw.Budget} {n : Nat} {pool : EchoLock.Pool} {old : EchoLock.V}
    {r : Record} {fd : Int} {obs : Machine.Obs} {xs : List Int} {u : Nat}
    {w : IOState obs} {out : EchoBuffer.Result (IOState obs)} {input : Calls.Oracle}
    {send : EchoBuffer.Send (IOState obs)}

structure Counts (s : Store) (r : Record) : Prop where
  received : s.locals[16]? = some (number r.received.length .U64)
  sent : s.locals[17]? = some (number r.acknowledged.length .U64)
  legal : r.fits

theorem counted (h : EchoHandoff.Opened s t fd (EchoReceive.bytes xs) u n (reply w fd xs u))
    (run : Batch p fd w xs u input send out)
    (done : Inner.Ends t mid out.buffer out.used (0 + out.sent.length) out.stop) :
    Counts mid (record w fd xs u out) := by
  have len := (run.read.positive run.positive).2.2
  refine ⟨?_,?_,run.fits⟩
  · simp only [record,accepted,len]
    exact (done.before 16 (by decide) (by decide) (by decide)).trans h.got
  · simpa only [record,Nat.zero_add] using done.counter

theorem loaded {l k : Nat} (atSlot : s.locals[l]? = some (number k .U64)) :
    load s ⟨l,[]⟩ = some (EchoLock.Record.word k) := by
  simp [load,locate,resolve,Full.get,atSlot,guard]

theorem typedWord {k : Nat} (le : k ≤ 4096) :
    fits p false 64 (.Int .U64) (EchoLock.Record.word k) = true := by
  change (decide (IntTy.U64 = .U64) && Raw.Data.inRange .U64 k) = true
  simp [show Raw.Data.inRange .U64 k = true from small le]

theorem Counts.capture (h : Counts s r) (site : EchoLockStep.Site p f x stmt next)
    (pos : 0 < i) (j tag : Nat) :
    EchoLock.capture p stmt (worker i j tag s) = some (report i r) ∧
    Calls.lend p (fun _ => false) s 1 [⟨1,.Ref⟩,⟨2,.Ref⟩]
      [.Shared ⟨16,[]⟩,.Shared ⟨17,[]⟩] =
      some ([(report i r).got,(report i r).put],[(1,some ⟨16,[]⟩),(2,some ⟨17,[]⟩)],[],s) := by
  obtain ⟨_,got,put,_⟩ := h.legal
  have ok := EchoShared.locked site.shared site.exactSite pos (loaded h.received) (loaded h.sent)
    (Bool.and_eq_true_iff.mpr ⟨typedWord got,typedWord put⟩) j tag
  exact ⟨ok,EchoLock.borrowed ok⟩

#print axioms counted
#print axioms Counts.capture
end Makoto.S1.HostLive.StaticFlow.Worker.Posting
