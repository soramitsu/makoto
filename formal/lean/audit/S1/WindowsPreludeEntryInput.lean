import WindowsPreludeTypedBody
import WindowsPreludeWalkInput

/-! Both branches resume at the same input position, with the same
    typed state. The allowance after that point is the larger of the
    two path bounds. The prefix is charged only once. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Prefix (Agree grantReads closeInput deniedReads declinedInput)
open Invocation (Request Denial)

def width (q : Request) := q.sizes.prefixSteps + Prefix.limitFor q

variable {p : Schema.Program} {k entry : Nat} {q : Request} {early : Tape}
    {r : JoinResults} {no : Denial} {i : Calls.Oracle}

theorem entryInput (ok : atEntry k p entry q = some (early,r,no))
    (same : Agree (width q) q.input i) :
    ∃ (u a c d : Calls.Oracle) (h j l : List Calls.State),
      atEntry k p entry {q with input := i} =
        some (early,⟨Prefix.replace r.worker a h,Prefix.replace r.parent c j⟩,
          {no with
            before := {no.before with input := u}
            capture := Stdin.transferInput no.capture u
            out := Prefix.replace no.out d l}) := by
  simp only [atEntry,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨_,limits,f,atFn,start,init,store,prep,xs,cfg,s,first,_,ids,
    _,room,tr,read,h,choice,_,fits,last,steps,dst,join,_,space,result,done,_,agree,
    refusal,bad,rfl,rfl,rfl⟩ := ok
  obtain ⟨n,_,_,rest,next⟩ := walkInput (m := Prefix.limitFor q) (i := i) first same
  let u := Prefix.drop n i
  have original : tr.parent.input = s.input := by
    rw [(Spawn.checked read).parent.update]
    rfl
  obtain ⟨worker,parent⟩ := closed done
  have one : grantReads p q.budget tr last result ≤ Prefix.limitFor q :=
    Nat.le_trans (Nat.add_le_add (Prefix.enterBound worker) (Prefix.driveBound parent))
      (Nat.le_max_left _ _)
  have two : deniedReads p q.budget refusal ≤ Prefix.limitFor q :=
    Nat.le_trans (Prefix.driveBound (Declined.verified bad).2.2) (Nat.le_max_right _ _)
  obtain ⟨a,c,hw,hp,closedAt⟩ := closeInput (i := u) done (by rw [original]; exact rest.mono one)
  obtain ⟨d,l,failed⟩ := declinedInput bad (rest.mono two)
  refine ⟨u,a,c,d,hw,hp,l,?_⟩
  simp only [atEntry,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq]
  exact ⟨(),limits,f,atFn,start,init,store,prep,xs,cfg,{s with input := u},next,(),ids,(),room,
    Stdin.transferInput tr u,Stdin.siteInput read u,h,choice,(),fits,last,steps,dst,join,(),space,
    ⟨Prefix.replace result.worker a hw,Prefix.replace result.parent c hp⟩,closedAt,(),agree,
    _,failed,rfl,rfl,rfl⟩

#print axioms entryInput
end Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
