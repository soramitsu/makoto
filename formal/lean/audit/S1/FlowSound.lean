import FlowShape

namespace Makoto.S1.Bridge
open Sites

private theorem valid_split {g : Goal} {gs : List Goal} :
    Valid (g :: gs) ↔ g.valid ∧ Valid gs :=
  ⟨fun h => ⟨h _ List.mem_cons_self,fun _ m => h _ (List.mem_cons_of_mem _ m)⟩,
   fun h => valid_cons h.1 h.2⟩

private theorem arg_val (c : Config) (ρ : Env) : (input c).val ρ = c.arg (ρ 2) := by
  cases a : c.argument <;> simp [input,Config.arg,a,Term.val]

private def valuation (xs : List Int) : Env := fun i => xs[i]?.getD 0

set_option maxHeartbeats 3000000 in
theorem sufficient {c : Config} (safe : c.safe) (h : Valid (emitted c)) : Obligations c := by
  simp only [emitted,valid_split] at h
  obtain ⟨over,ret,enter,preserve,descend,call,exit,_⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x wx pos
    have ok := over (valuation [x])
    simp [Fits,FitsAt,Holds,start,Emit.word,minus,Term.holds,Term.val,valuation] at ok
    have bounds := ok wx.1 wx.2 pos
    unfold wf
    omega
  · intro x wx pos sub
    have ok := ret (valuation [x,x-c.step])
    simp [Fits,FitsAt,Holds,start,Emit.word,minus,Term.holds,Term.val,valuation] at ok
    have equal := ok wx.1 wx.2 pos (by have := sub.1; omega) sub.2
    rw [equal]
  · intro x wx le
    have ok := enter (valuation [x,x])
    simp [Fits,FitsAt,Holds,params,seed,Emit.word,Term.holds,Term.val,valuation] at ok
    exact ok wx.1 wx.2 le wx.1 wx.2
  -- The initial seed 0 always meets its contract. The cut version n
  -- quantifies independently of both the seed and the old counter.
  · intro n wn bound gt taken
    have ok := call (valuation [0,0,n,1,1])
    simp [Fits,FitsAt,Holds,inside,atHead,params,loopBody,headFacts,seed,yes,Emit.word,
      Term.holds,Term.val,arg_val,valuation,gt,taken] at ok
    exact ok wn.1 wn.2 bound
  -- Instantiate the reply, its destination, and the selected incoming
  -- and joined versions with v. The inactive edge is unconstrained.
  · intro n v wn bound gt taken wv eq
    let values := valuation [0,0,n,1,1,v,v,v,0,v]
    have inv := preserve values
    have lt := descend values
    simp [Fits,FitsAt,Holds,joined,inside,atHead,params,merged,loopBody,headFacts,seed,yes,no,kept,
      Emit.word,Term.holds,Term.val,arg_val,values,valuation,gt,taken] at inv lt
    have kept := inv wn.1 wn.2 bound wv.1 wv.2 eq wv.1 wv.2
    exact ⟨kept,(lt wn.1 wn.2 bound wv.1 wv.2 eq wv.1 wv.2 kept).2⟩
  · intro n wn bound gt other
    let values := valuation [0,0,n,1,0,0,0,0,c.reset,c.reset]
    have inv := preserve values
    have lt := descend values
    simp [Fits,FitsAt,Holds,joined,inside,atHead,params,merged,loopBody,headFacts,seed,yes,no,kept,
      Emit.word,Term.holds,Term.val,arg_val,values,valuation,gt,other] at inv lt
    have kept := inv wn.1 wn.2 bound safe.2.2.2.1.2
    exact ⟨by omega,(lt wn.1 wn.2 bound safe.2.2.2.1.2 kept).2⟩
  · intro n wn bound done
    have ok := exit (valuation [0,0,n,0])
    simp [Fits,FitsAt,Holds,atHead,params,headFacts,seed,Emit.word,
      Term.holds,Term.val,valuation,done] at ok
    exact ok wn.1 wn.2 bound

end Makoto.S1.Bridge
