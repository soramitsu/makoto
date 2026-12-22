import CoreVCCallReturn

/-! Complete a call instruction using only previously justified targets.
Preconditions are obligations over the old path. Postconditions become
available only on a real return. -/
namespace Makoto.S1.CoreVC.Calls
open Bridge Bridge.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {ds : Schema.Program} {r : Rank} {i n site : Nat} {run : Runner}
  {f : Schema.Func} {p : Cursor} {c : Site} {q : Report}

theorem invoke_sound (lower : Available ds r i run)
    (done : invoke ds r i f p site c = some q) :
    Refines f n (fun _ => call run f c) p q := by
  rw [invoke] at done
  obtain ⟨⟨less,index,nonentry⟩,done⟩ := guard_ok done
  obtain ⟨g,atFn,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨b,read,done⟩ := Option.bind_eq_some_iff.mp done
  cases ret : b.ret with
  | flag => rw [ret] at done; contradiction
  | num ty =>
    rw [ret] at done
    obtain ⟨⟨len,dst,_,dest⟩,done⟩ := guard_ok done
    obtain ⟨d,_,done⟩ := Option.bind_eq_some_iff.mp done
    cases orig : d.origin with
    | Source => rw [orig] at done; contradiction
    | Temp temp =>
      rw [orig] at done
      obtain ⟨es,ok,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨xs,args,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨pre,req,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨post,ens,done⟩ := Option.bind_eq_some_iff.mp done
      cases done
      refine ⟨List.prefix_append _ _,?_,?_⟩
      · intro sc
        apply after_scope sc
        refine (contract (out := none) (subst_scope sc args (by simp)) ?_ ens).1
        intro t eq
        cases eq
        change p.path.decls.length < (p.path.decls ++ [resultDecl site]).length
        simp
      · intro s ρ sc valid frame live
        obtain ⟨vs,values,arity,fit,actual⟩ := admitted_args ok args sc frame live
        have count := arity.trans len
        have sub := subst_scope sc args (Nat.le_refl _)
        have hold := requires_hold valid live
        have pos := (contract (r := none) (out := none) sub (fun _ h => nomatch h) req).2
          actual (fun _ h => nomatch h)
        obtain ⟨t,x,returned,answer⟩ :=
          lower less index nonentry atFn read ⟨count,fit,pos.mpr hold⟩
        have range : (Scalar.num ty).fits x := ret ▸ answer.2.1
        obtain ⟨σ,real,same⟩ :=
          after_return (dst := c.dst)
            (name := spelling (p.supply.version c.dst) (sourceOrigin d))
            ret count ens sc live sub actual answer
        refine ⟨_,σ,?_,frame_set frame dest range,?_,real,same⟩
        · intro m _
          simp [call,values,returned,dest,guard,range]
        · intro j hj
          exact if_neg (by omega : j ≠ c.dst)

end Makoto.S1.CoreVC.Calls
