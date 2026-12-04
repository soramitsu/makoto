import ShaSlot

namespace Norito.Release.ShaSlot

def segment (prog : Array Op) (len : Nat) : Nat → State → Option State
  | 0, s => some s
  | n+1, s =>
    match prog[s.pc]? with
    | none => none
    | some o =>
      if o.store.all (fits len s.regs) && o.control != .ret then
        (next o s).bind (segment prog len n)
      else none

theorem afterSegment {prog len a s t} (pass : segment prog len a s = some t) (b : Nat) :
    check prog len (a+b) s = check prog len b t := by
  induction a generalizing s with
  | zero => simp [segment] at pass; subst t; simp
  | succ a ih =>
    cases f : prog[s.pc]? with
    | none => simp [segment,f] at pass
    | some o =>
      by_cases v : o.store.all (fits len s.regs) = true
      · by_cases ret : o.control = .ret
        · simp [segment,f,v,ret] at pass
        · cases n : next o s with
          | none => simp [segment,f,v,ret,n] at pass
          | some u =>
            simp [segment,f,v,ret,n] at pass
            simpa [Nat.succ_add,check,f,v,ret,n] using ih pass
      · simp [segment,f,v] at pass

theorem segmentThen {prog len a b s t} (h : segment prog len a s = some t)
    (k : check prog len b t = true) : check prog len (a+b) s = true := (afterSegment h b).trans k

theorem segmentThenReject {prog len a b s t} (h : segment prog len a s = some t)
    (k : check prog len b t = false) : check prog len (a+b) s = false := (afterSegment h b).trans k
end Norito.Release.ShaSlot
