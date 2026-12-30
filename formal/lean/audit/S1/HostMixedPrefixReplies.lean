import HostMixedPrefixCases

/-! Record only the host queries consumed before an ordinary limit.
    The resulting guard applies to every tape with those answers and
    leaves the suffix entirely free. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Ceiling
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Front
open Entry.Transcript (Log ask agrees unused output adjust Allowed)
variable {p : Schema.Program} {obs : Machine.Obs} {f : Schema.Func}
    {b : Raw.Budget} {c : Raw.Config Raw.Window} {s : HostBox.Memory obs}
    {o : Heap.Oracle} {cap n : Nat} {mode : Scope} {ys : Log}
    {req : HostBox.Request obs} {rs : Machine.Tape obs}

def observe (p : Schema.Program) (f : Schema.Func) (b : Raw.Budget) (o : Heap.Oracle) :
    Nat → Raw.Config Raw.Window → HostBox.Memory obs → Option (Scope × Log)
  | 0,_,_ => some (.bounded,[])
  | k+1,c,s =>
    if Mutex.independent p c.live.stack && !spent Raw.machine b c then
      let head := Entry.Transcript.record s (ask p s c.live.stack)
      match effectAt Raw.machine (engine obs o) p f s c.live.stack with
      | .error .limit => some (.terminal,head)
      | .ok d =>
        if (engine obs o).shape p f d.data then
          let e := Raw.step Raw.machine p b d.advice c
          match e.status,d.result with
          | .running,none =>
            (observe p f b o k e.state d.data).map fun z => (z.1,head ++ z.2)
          | _,_ => none
        else none
      | _ => none
    else none

theorem replay (ok : observe p f b o cap c s = some (mode,ys)) :
    agrees s.host.tape ys ∧
    ∀ rs, agrees rs ys → ∀ i stock,
      scan p f b o cap c (Entry.Transcript.replace s rs i stock) = mode := by
  induction cap generalizing c s mode ys with
  | zero =>
    rw [observe] at ok
    cases ok
    exact ⟨trivial,fun _ _ _ _ => rfl⟩
  | succ cap ih =>
    rw [observe] at ok
    split at ok <;> try contradiction
    rename_i ready
    have plain := (Bool.and_eq_true _ _).mp ready |>.1
    have first : agrees s.host.tape (Entry.Transcript.record s (ask p s c.live.stack)) := by
      cases ask p s c.live.stack
      · trivial
      · exact ⟨rfl,trivial⟩
    dsimp only at ok
    split at ok <;> try contradiction
    · rename_i fail
      cases ok
      refine ⟨first,?_⟩
      intro rs same i stock
      have run := Entry.Transcript.effect (s := s) (f := f) plain same i stock o o
      rw [fail] at run
      simp only [scan,ready,ite_true,run,output]
    · rename_i d ran
      split at ok <;> try contradiction
      rename_i shape
      split at ok <;> try contradiction
      rename_i running result
      simp only [Option.map_eq_some_iff] at ok
      obtain ⟨⟨tag,zs⟩,seen,eq⟩ := ok
      cases eq
      obtain ⟨tail,again⟩ := ih seen
      constructor
      · apply Entry.Transcript.joinLog first
        have h := Entry.Transcript.effect (s := s) (f := f) plain first s.next s.stock o o
        rw [show Entry.Transcript.replace s s.host.tape s.next s.stock = s by rfl,ran] at h
        have tape := congrArg (fun z : HostBox.Change obs => z.data.host.tape) (Except.ok.inj h)
        change d.data.host.tape =
          unused s.host.tape (Entry.Transcript.record s (ask p s c.live.stack)) at tape
        rw [← tape]
        exact tail
      intro rs same i stock
      obtain ⟨head,rest,_⟩ := Entry.Transcript.pieces
        (xs := Entry.Transcript.record s (ask p s c.live.stack)) (ys := zs) same
      have run := Entry.Transcript.effect (s := s) (f := f) plain head i stock o o
      rw [ran] at run
      have typed (tape : Machine.Tape obs) :
          (engine obs o).shape p f (Entry.Transcript.replace d.data tape i stock) = true := shape
      rw [scan]
      simp only [ready,ite_true,run,output,typed,running,result]
      exact again _ rest i stock

def read (p : Schema.Program) (req : HostBox.Request obs) : Option (Scope × Log) :=
  if req.budget.depth = 0 then some (.terminal,[]) else
  match p.fns[req.fid]?,Raw.beginAt Raw.machine p req.fid with
  | some f,some c =>
    match Calls.prepare p f req.args with
    | some t => observe p f req.budget req.oracle req.fuel c (HostBox.start req f t)
    | _ => none
  | _,_ => none

theorem recognized (ok : read p req = some (mode,ys)) :
    agrees req.tape ys ∧ ∀ rs : Machine.Tape obs, agrees rs ys → inspect p {req with tape := rs} = mode := by
  unfold read at ok
  split at ok
  · rename_i zero
    cases ok
    exact ⟨trivial,fun _ _ => by simp [inspect,zero]⟩
  rename_i deep
  split at ok <;> try contradiction
  rename_i f c slot start
  split at ok <;> try contradiction
  rename_i t frame
  obtain ⟨first,again⟩ := replay ok
  refine ⟨first,?_⟩
  intro tape same
  simp only [inspect,deep,ite_false,slot,start,frame]
  exact again tape same req.next (HostBox.start req f t).stock

theorem admitted (same : agrees rs ys) : Allowed obs ys := by
  induction ys generalizing rs with
  | nil => exact fun _ h => nomatch h
  | cons entry rest ih =>
    obtain ⟨site,r⟩ := entry
    intro a member
    rcases List.mem_cons.mp member with rfl|later
    · change Host.Admitted obs site.call site.initial r
      rw [← same.1]
      exact (rs 0 site).property
    exact ih same.2 a later

theorem allSuffixes (ok : read p req = some (mode,ys)) :
    (∀ tail, ∃ rs : Machine.Tape obs, agrees rs ys ∧ unused rs ys = tail) ∧
    ∀ rs, agrees rs ys → ∀ n, mode.covers req.fuel n → ∀ o next steps,
      let z := recap (adjust req rs o next n) steps
      ∃ site ticks, Dispatch.start p z = .ordinary (.rejected .limit site ticks) := by
  obtain ⟨same,again⟩ := recognized ok
  refine ⟨Entry.Transcript.suffix (admitted same),?_⟩
  intro tape matchTape fuel covered oracle cursor steps
  have h : (inspect p {req with tape := tape}).covers req.fuel fuel := by
    rw [again tape matchTape]
    exact covered
  exact entry h oracle cursor steps

open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Answers.Prefix (tapeAt matchedTape)

theorem parentGuard {bs : List UInt8} {a : HostBox.Request emptyObs}
    {tape : Machine.Tape emptyObs} (source : echo bs = some p)
    (hit : read p a = some (.terminal,ys)) (same : tapeAt tape ys = true)
    (o : Heap.Oracle) (next fuel steps : Nat) (d : Driver emptyObs) :
    let z := recap (adjust a tape o next fuel) steps
    Runtime p z d (Dispatch.read bs z) := by
  obtain ⟨site,ticks,run⟩ := (allSuffixes hit).2 tape (matchedTape same)
    fuel trivial o next steps
  simp only [Dispatch.read,EchoLock.decodeExact,(Transcript.checked source).1,run]
  rfl

#print axioms replay
#print axioms recognized
#print axioms admitted
#print axioms allSuffixes
#print axioms parentGuard
end Front
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Ceiling
