import HostHeapRecurEntry
import HostHeapRecurLayout

/-! A decoded recursion covers every usize argument and every
    grant stream. The final inventory accounts for allocations in all
    callers, including when no request succeeds. -/
namespace Makoto.S1.HostReserve.VC.Recur
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

open Count (num ty resultTy Pool site readNum readBit writeSlot fitsNum numberLive free grantValue)

open Count (Context)

variable {p : Schema.Program} {f : Func} {h : Header} {e : Context}
  {obs : Obs} {n i next : Nat} {bytes : List UInt8}

theorem admissible (ok : Layout p f h) (bound : n < 2^64) :
    Static.Admissible p f [num n] := by
  refine ⟨by rw [ok.params]; rfl,?_,?_,by simp [free]⟩
  · intro k v d atV atD
    cases k with
    | succ => simp at atV
    | zero =>
      change some (num n) = some v at atV
      cases atV
      have declared := congrArg (fun xs => xs[0]?) ok.types
      simp only [List.getElem?_map,atD,Option.map_some] at declared
      change some d.ty = some ty at declared
      rw [Option.some.inj declared]
      simp [ty,fits,num,number,Data.inRange,Data.bits,Data.signed]
      omega
  · intro v mem
    rw [List.mem_singleton.mp mem]
    exact numberLive n

theorem run (read : Raw.decodeAll bytes = some p)
    (idx : p.fns[e.fid]? = some f) (accept : check p e.fid f = some h)
    (bound : e.value < 2^64) (enough : fuel e.value ≤ n)
    (oracle : Oracle) (tape : Machine.Tape obs) (next : Nat) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    ∃ out, HostReserve.entry bytes (actual (input e n next) oracle tape) = .success out ∧
      out.value = num 0 ∧ out.state.ticks = 7*e.value+3 ∧ out.memory.next = next+e.value ∧
      (Calls.engine.books out.memory.host.calls).Nodup ∧
      (Calls.engine.books out.memory.host.calls).length + BoxOracle.grants oracle next =
        BoxOracle.grants oracle (next+e.value) := by
  obtain ⟨aligned,layout⟩ := checked idx accept
  obtain ⟨unique,_,g,c,store,index,_,_,all⟩ :=
    fromBytes (obs := obs) (e := e) (next := next) read ⟨layout,aligned,bound⟩
      (admissible layout bound) enough
  specialize all oracle tape
  dsimp only at all
  refine ⟨unique,?_⟩
  cases exec : HostReserve.enter p (actual (input e n next) oracle tape) with
  | rejected =>
    rw [exec] at all
    exact False.elim (Bool.false_ne_true all.2)
  | success out =>
    rw [exec] at all
    obtain ⟨_,⟨val,ticks,draws⟩,_,distinct,ids,_,count,owners⟩ := all
    change out.memory.next = next + e.value at draws
    change BoxOracle.grants oracle out.memory.next = BoxOracle.grants oracle next + ids.length at count
    have empty : Calls.seen (Calls.viewsOf g) 0 (input e n next).args = [] := by
      simp [input,Calls.seen,free]
    rw [empty,List.nil_append,val,free,List.nil_append] at owners
    rw [val,free,List.nil_append] at distinct
    rw [draws] at count
    exact ⟨out,by simp only [HostReserve.entry,read,exec],val,ticks,draws,distinct,by
      rw [owners.length_eq,Nat.add_comm,count]⟩

#print axioms admissible
#print axioms run

end Makoto.S1.HostReserve.VC.Recur
