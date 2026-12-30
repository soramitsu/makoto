import HostReaderChecks
import HostUpgradeRows
import HostServeRows
import HostTlsCover
import HostCredentialRun

/-! Upgrade and serve can run as separate entry points. Both use the
    same credential path, including the comparison and the loan return. -/
namespace Makoto.S1.HostLive.StaticFlow.TlsCalls
open Schema Raw Full Goal Machine.VC Sequence
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {i : Nat} {f g : Func} {code body : Block}
  {rows : List Obligation} {slots : List Nat}

def schedule (p : Schema.Program) :=
  (p.fns[6]?.any fun f => Credential.declared f && f.body.any (Reader.accepts p)) &&
  (p.fns[7]?.any fun f => f.body.any fun code => chain p (byCredential 6) code && ticks max code == 36) &&
  (p.fns[8]?.any fun f => f.body.any fun code => chain p (byCredential 6) code && ticks max code == 94)

def verify (p : Schema.Program) :=
  TlsCover.verify p && Credential.verify p && UpgradeRows.caller p && ServeRows.caller p && schedule p

structure Bundle (p : Schema.Program) : Prop where
  cover : TlsCover.Cover p
  tls : TlsRows.Bundle p
  upgrade : ∃ f code rows, UpgradeRows.Caller p f code rows
  serve : ∃ f code rows, ServeRows.Caller p f code rows
  schedule : schedule p = true

theorem verified (ok : verify p = true) : Bundle p := by
  simp only [verify,Credential.verify,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨cover,read,_⟩,upgrade⟩,serve⟩,time⟩ := ok
  exact ⟨TlsCover.verified cover,TlsRows.verified read,UpgradeRows.called upgrade,
    ServeRows.called serve,time⟩

variable [base : Meaning]

theorem credential (bundle : Bundle p) : TlsCover.Result p 6 := by
  obtain ⟨g,code,rows,six⟩ := bundle.tls.caller
  intro f _ idx _ args good pre
  rw [six.fn] at idx
  cases idx
  have direct := bundle.cover.direct six.fn six.body
  let cost := allowance 12 code
  refine ⟨2,cost,10*cost+4,by decide,?_⟩
  intro input obs w b depth limit n enough
  have sat := TlsRows.runs bundle.tls six base obs args good (SignRows.requires direct pre)
    input w b depth limit n enough
  apply Wrapper.consequence six.fn sat
  exact fun _ _ _ _ post => SignRows.post direct post

theorem caller (bundle : Bundle p) (reader : TlsRows.Caller p g body rows)
    (selected : selection p slots = true) (inside : i ∈ slots) (six : 6 ∈ slots)
    (idx : p.fns[i]? = some f) (block : f.body = some code)
    (plan : chain p (byCredential 6) code = true)
    (scan : Ceiling.scan p 96 2 code = true)
    (initial : ∀ [m : Meaning] {args : List Full.Value} {s : Store},
      Static.Admissible p f args → @Goal.Requires m p f args → Calls.prepare p f args = some s →
      @Wrapper.Pending m p f args code s (fun _ => False)) : TlsCover.Result p i := by
  have test := bundle.schedule
  simp only [schedule,reader.fn,reader.body,Option.any_some,Bool.and_eq_true] at test
  obtain ⟨⟨⟨decl,ready⟩,_⟩,_⟩ := test
  intro h _ atSlot _ args good pre
  rw [idx] at atSlot
  cases atSlot
  have direct := bundle.cover.direct idx block
  let cost := allowance 17 code
  refine ⟨3,cost,10*cost+4,by decide,?_⟩
  intro input obs w b depth limit n enough
  letI := HostQuestions.Fixed.extend p obs base
  have sat : satisfies p i args input obs w b n limit (Sequence.promises args) := by
    apply functionIff.mp
    apply condition (bound := cost) selected inside idx block good depth
    · obtain ⟨helper,checked⟩ := Reader.fromTls bundle.tls reader decl ready
      exact Reader.checks selected six idx (HostQuestions.Fixed.extendAgrees p obs base) plan
        (fun _ => initial good (SignRows.requires direct pre)) helper checked depth
    · intro total
      obtain ⟨room,steps,time⟩ := enough total
      exact ⟨⟨96,larger (by omega) scan⟩,steps,time⟩
  apply Wrapper.consequence idx sat
  exact fun _ _ _ _ post => SignRows.post direct post

theorem upgrade (bundle : Bundle p) : TlsCover.Result p 7 := by
  obtain ⟨_,_,_,six⟩ := bundle.tls.caller
  obtain ⟨_,_,_,seven⟩ := bundle.upgrade
  have plan := bundle.schedule
  simp only [schedule,seven.fn,seven.body,Option.any_some,Bool.and_eq_true] at plan
  exact caller bundle six seven.selected (by simp) (by simp) seven.fn seven.body plan.1.2.1
    seven.scan (fun {_} => seven.initial)

theorem serve (bundle : Bundle p) : TlsCover.Result p 8 := by
  obtain ⟨_,_,_,six⟩ := bundle.tls.caller
  obtain ⟨_,_,_,eight⟩ := bundle.serve
  have plan := bundle.schedule
  simp only [schedule,eight.fn,eight.body,Option.any_some,Bool.and_eq_true] at plan
  exact caller bundle six eight.selected (by simp) (by simp) eight.fn eight.body plan.2.1
    eight.scan (fun {_} => eight.initial)

#print axioms credential
#print axioms caller
#print axioms upgrade
#print axioms serve
end Makoto.S1.HostLive.StaticFlow.TlsCalls
