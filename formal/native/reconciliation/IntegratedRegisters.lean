import IntegratedOutcome

/-! The abstract register slots stand for distinct decoded X registers.
    Signed transfer stages only commit N per iteration. A prior prologue
    has already prepared their final D and S. -/
namespace NiuePay.IntegratedRegisters
open IntegratedMemory IntegratedCursor IntegratedStage IntegratedStart IntegratedStore
     IntegratedStream IntegratedAddresses IntegratedFootprint
set_option autoImplicit false
set_option maxHeartbeats 8000000

def agree (w : World) (h : Head) :=
  w.regs .n = h.total ∧ w.regs .d = h.dst ∧ w.regs .s = h.src

theorem localStep (p : Plan) (c : Config) (main : c.prologue = false) (h : Head)
    (b : Nat) (w : World) (a : agree w h) :
    let t := (update p c (advance p h b)).foldl execute w
    agree t (advance p h b) ∧ t.flags = w.flags := by
  obtain ⟨hn,hd,hs⟩ := a
  by_cases sig : signed p = true
  · simp [agree,update,main,sig,advance,execute,hd,hs]
  · by_cases cp : copy p.kind = true
    · simp [agree,update,main,sig,save,cp,execute]
    · simp [agree,update,main,sig,save,cp,advance,execute,hs]

theorem kept (p : Plan) (c : Config) (s : Span) (n : Nat) (w : World) :
    let t := (block p c s n).foldl execute w
    t.regs = w.regs ∧ t.flags = w.flags := by
  cases k : p.kind <;> simp [block,k,execute]

theorem stage (p : Plan) (c : Config) (main : c.prologue = false)
    (s : Span) (n : Nat) (w : World) (a : agree w (encode p s n)) (ok : Good p s n) :
    let r := logical p c n s
    let t := r.1.foldl execute w
    agree t r.2 ∧ t.flags = w.flags := by
  induction n generalizing s w with
  | zero => simp [logical,finish,main,a]
  | succ n ih =>
    let u := (block p c s n).foldl execute w
    have ⟨regs,flags⟩ := kept p c s n w
    have aur : agree u (encode p s (n+1)) := by
      unfold u agree
      rw [regs]
      exact a
    have v := localStep p c main _ (stride p) u aur
    rw [step p s n ok] at v
    have tail := ih (after p s) _ v.1 (continued p s n ok)
    simp only [logical,List.foldl_append]
    exact ⟨tail.1,tail.2.trans (v.2.trans flags)⟩

def moved (a : Addr) (n : Nat) (back : Bool) := if back then a else plus a n

theorem endPointer (p : Plan) (c : Config) (s : Span) (n : Nat) (z : s.residual = 0) :
    let h := (logical p c n s).2
    h.dst = moved s.dst (n*stride p) (backwards p) ∧
    h.src = moved s.src (n*stride p) (backwards p || !copy p.kind) := by
  induction n generalizing s with
  | zero =>
    have zero : word 0 = 0 := rfl
    simp [logical,encode,size,z,moved,plus0,zero]
  | succ n ih =>
    obtain ⟨d,r⟩ := ih (after p s) (zero_after _ _ z)
    simp only [logical,d,r]
    cases b : backwards p <;> cases cp : copy p.kind <;>
      simp [after,moved,b,cp,Nat.succ_mul,Nat.add_comm (n*stride p),plus,word,
        BitVec.ofNat_add,BitVec.add_assoc]

theorem finalState (i : Input) (ok : Valid i) (data : Byte) (flags : Tag)
    (err : Test) (fuel : Nat) (enough : rounds i ≤ fuel)
    (w u : World) (a : agree w (issued i (prepare i).total))
    (completed : IntegratedOutcome.main i data flags err fuel w = .returned u) :
    u.regs .n = 0 ∧ u.regs .d = moved i.dst (extent i) (backwards (plan i)) ∧
    u.regs .s = moved i.src (extent i) (backwards (plan i) || !copy i.kind) ∧
    u.flags = w.flags := by
  rw [IntegratedOutcome.main,prepared _ ok _ _ _ _ enough] at completed
  rw [← mainHead i ok] at a
  let c : Config := ⟨false,data,flags⟩
  obtain ⟨⟨cnt,d,s⟩,f⟩ := stage (plan i) c rfl _ _ w a (good i ok)
  have ⟨pd,ps⟩ := endPointer (plan i) c (start i) (rounds i) rfl
  rw [← successful _ _ _ _ completed,← total_size i ok]
  exact ⟨cnt.trans (exhausted i data flags).2,d.trans pd,s.trans ps,f⟩

#print axioms localStep
#print axioms kept
#print axioms stage
#print axioms endPointer
#print axioms finalState
end NiuePay.IntegratedRegisters
