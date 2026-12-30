import HostSharedRoot
import HostTlsRelease

/-! Every decoded TLS body satisfies its source contract on the
    admitted host machine. The entry can call either serve or upgrade. -/
namespace Makoto.S1.HostLive.StaticFlow.TlsWhole
open Schema Raw Full Goal Machine.VC Sequence
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f : Func} {code : Block} {rows : List Obligation}

def schedule (p : Schema.Program) :=
  (p.fns[7]?.any fun f => f.body.any (Shared.plan p (byCredential 6) [2])) &&
  (p.fns[8]?.any fun f => f.body.any (Shared.plan p (byCredential 6) [])) &&
  (p.fns[9]?.any fun f => f.body.any fun code => chain p (byTls 7 8) code && ticks max code == 144)

def verify (bs : List UInt8) :=
  (WindowRows.decode bs).any fun p => TlsCalls.release p && schedule p

theorem checks [Meaning] {b : Raw.Budget} {obs : Machine.Obs} {input : Calls.Oracle}
    {w : Effects.World} {limit : Bool}
    (bundle : TlsCalls.Release p) (main : TlsMainRows.Caller p f code rows)
    (test : schedule p = true) (agree : HostQuestions.Fixed.Agrees p obs) (depth : 0 < b.depth) :
    Checks [9,8,7,6,5] p 9 f code [] input obs w b limit 243792 (Sequence.promises []) := by
  obtain ⟨reader,body,_,six⟩ := bundle.tls.caller
  obtain ⟨u,a,_,seven⟩ := bundle.upgrade
  obtain ⟨v,z,_,eight⟩ := bundle.serve
  have timing := bundle.schedule
  simp only [TlsCalls.schedule,six.fn,six.body,seven.fn,seven.body,eight.fn,eight.body,
    Option.any_some,Bool.and_eq_true,beq_iff_eq] at timing
  obtain ⟨⟨⟨decl,ready⟩,_,short⟩,_,long⟩ := timing
  simp only [schedule,seven.fn,seven.body,eight.fn,eight.body,main.fn,main.body,
    Option.any_some,Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨⟨upgrade,serve⟩,chain,time⟩ := test
  have cost : allowance 1692 code = 243792 := by rw [allowance,time]
  rw [← cost]
  obtain ⟨helper,checked⟩ := Reader.fromTls bundle.tls six decl ready
  apply Shared.rootChecks (a := a) (z := z) (g := u) (h := v) main.selected main.fn agree chain
    (fun _ => main.initial main.entry.1 main.entry.2)
    ⟨seven.fn,seven.ordinary,seven.body,seven.params,seven.socket,seven.mode,seven.slice⟩
    ⟨eight.fn,eight.ordinary,eight.body,eight.params,eight.mode⟩
  · rw [allowance,short]; decide
  · rw [allowance,long]; decide
  intro H I
  obtain ⟨U,first,start⟩ := Shared.build (H := H) (I := I) (entry := f) (root := ⟨f,[]⟩)
    (Q := Sequence.promises [] p f) main.selected (by simp) (by simp) seven.fn
    (by simp [seven.params]) agree upgrade seven.initial helper checked depth
  obtain ⟨V,second,begin⟩ := Shared.build (H := H) (I := I) (entry := f) (root := ⟨f,[]⟩)
    (Q := Sequence.promises [] p f) main.selected (by simp) (by simp) eight.fn
    (by simp [eight.params]) agree serve eight.initial helper checked depth
  exact ⟨U,V,first,second,start,begin⟩

theorem entry [base : Meaning] (bundle : TlsCalls.Release p)
    (test : schedule p = true) : TlsCover.Result p 9 := by
  obtain ⟨f,code,rows,main⟩ := bundle.main
  intro h _ atSlot _ args good _
  rw [main.fn] at atSlot
  cases atSlot
  have empty : args = [] := List.length_eq_zero_iff.mp (by rw [good.count,main.params]; rfl)
  subst args
  refine ⟨4,243792,2437924,by decide,?_⟩
  intro input obs w b depth limit fuel enough
  letI := HostQuestions.Fixed.extend p obs base
  have sat : satisfies p 9 [] input obs w b fuel limit (Sequence.promises []) := by
    apply functionIff.mp
    apply condition main.selected (by simp) main.fn main.body good depth
      (checks bundle main test (HostQuestions.Fixed.extendAgrees p obs base) depth)
    intro total
    obtain ⟨room,steps,time⟩ := enough total
    exact ⟨⟨96,larger (by omega) main.scan⟩,steps,time⟩
  apply Wrapper.consequence main.fn sat
  exact fun _ _ _ _ post => SignRows.post (bundle.cover.direct main.fn main.body) post

theorem valid [Meaning] (bundle : TlsCalls.Release p)
    (test : schedule p = true) : TlsCover.Uniform p := by
  obtain ⟨five,six,seven,eight⟩ := TlsCalls.helpers bundle
  exact TlsCover.certified bundle.cover five six seven eight (entry bundle test)

theorem certified {bs : List UInt8} (ok : verify bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ TlsCalls.Release p ∧
      ∀ [m : Meaning], @TlsCover.Uniform m p ∧
        Machine.VC.whole Machine.VC.satisfies p (@TlsCover.spec m) := by
  obtain ⟨p,read,pass⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  obtain ⟨rows,test⟩ := Bool.and_eq_true_iff.mp pass
  have bundle := TlsCalls.released rows
  refine ⟨p,uniqueAt decoded,bundle,?_⟩
  intro m
  exact ⟨valid bundle test,TlsCover.Uniform.whole (valid bundle test)⟩

#print axioms checks
#print axioms entry
#print axioms valid
#print axioms certified
end Makoto.S1.HostLive.StaticFlow.TlsWhole
