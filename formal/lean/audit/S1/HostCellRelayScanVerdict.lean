import HostCellRelayScanReplay

/-! Recheck the actual scan on each matching tape. Starting with
    the published program, classify every scan refusal and preserve
    the complete route for every matching stream and oracle. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor.Entry.Transcript (agrees later unused)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

open Constructor.Entry EchoParent
variable {p : Schema.Program} {s : Mutex.Chain} {f : Func} {q u v : Start}
    {xs : List Nat} {n : Nat} {o : Heap.Oracle} {rs : Race.Tape}

variable {reply : Reply} {log : Transcript.Log}

theorem shifted (ok : classify p u log = some reply) (rs : Race.Tape) :
    classify p (later u rs) log = some (Changed rs reply) := by
  cases reply with
  | grant x z =>
    obtain ⟨⟨a,r,rfl,op,rfl,_⟩,ac,path⟩ := first ok
    have happy : accepted (later u rs) r.status = true := ac
    have moved := Suffix.copied path rs
    simp [classify,op,happy,moved,Changed,guard]
  | retry e y =>
    obtain ⟨⟨a,r,b,v,rfl,oa,ob,rfl,rfl,neg,other⟩,stop⟩ := again ok
    have cut : cutoff p (later u rs) v.status = true := stop
    simp [classify,oa,ob,neg,other,cut,Changed,guard]

theorem replaceHit (ok : scan p f n q = some (xs,u,reply))
    (same : agrees rs (Suffix.seen root.budget p f xs q)) :
    let log := Suffix.seen root.budget p f xs q
    let tail := unused rs log
    let result := (xs,later u tail,Changed tail reply)
    decidePath p f (later q rs) = some result ∧
      ∀ k, scan p f k (later q rs) = if xs.length < k then some result else none := by
  intro log tail result
  obtain ⟨free,_,answer⟩ := scanned ok
  obtain ⟨steps,stop,_⟩ := discovered ok
  obtain ⟨moved,logs⟩ := steps.shift same
  have endHere : endpoint (later u tail) = true := stop
  have hit : decidePath p f (later q rs) = some result := by
    apply scanAt.mpr
    refine ⟨free,?_,?_⟩
    · rw [moved.stop endHere,if_pos moved.room]
    · rw [logs]
      exact shifted answer _
  exact ⟨hit,(discovered hit).2.2⟩

theorem boundedFromBytes {bs : List UInt8} {report : Transcript.Report emptyObs}
    (inspected : Transcript.inspected bs = some (p,s,report)) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧ EchoProgram.Release p ∧
    (∃ model, Follows p model) ∧
    ∀ model, Follows p model → @Joined.Ordinary model p ∧
      ∃ f c t out g body sp, @Joined.Execution model p s f c t ∧
        Launch.inspect p = some (f,out) ∧ EchoStart.Worker p g body sp ∧
        ∀ rs, let q := later (s.success grant) rs
          (decidePath p f q = none ↔ Trouble p f q) ∧
          ∀ xs u reply, decidePath p f q = some (xs,u,reply) →
            let log := Suffix.seen root.budget p f xs q
            (∀ tail, ∃ replies, Suffix.matching report log replies ∧
              Suffix.left report log replies = tail) ∧
            ∀ replies, Suffix.matching report log replies →
              let next := later (s.success grant) (unused replies report.log)
              let tail := Suffix.left report log replies
              let answer := (xs,later u tail,Changed tail reply)
              decidePath p f next = some answer ∧
              (∀ k, scan p f k next = if xs.length < k then some answer else none) ∧
              ∀ o, @Reached model p s report f c t out g body rs xs u reply replies o := by
  obtain ⟨unique,release,model,all⟩ := fromBytes inspected
  refine ⟨unique,release,model,?_⟩
  intro meaning law
  obtain ⟨ordinary,f,c,t,out,g,body,sp,execution,checked,point,run⟩ := all meaning law
  refine ⟨ordinary,f,c,t,out,g,body,sp,execution,checked,point,?_⟩
  intro rs q
  refine ⟨rejected,?_⟩
  intro xs u reply ok log
  obtain ⟨supply,seen⟩ := run rs (fuel q) xs u reply ok
  refine ⟨supply,?_⟩
  intro replies matching next tail answer
  have both := replaceHit ok matching.2
  exact ⟨both.1,both.2,seen replies matching⟩

#print axioms shifted
#print axioms replaceHit
#print axioms boundedFromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
