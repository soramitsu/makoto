import LoanCounterIterations

/-! Exact direct execution including all seven final locals. The initial
array is arbitrary. The loop can call the helper zero times, in which
case the final dispatch still runs and both body temporaries stay empty. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Loop
open Fixture (Row)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def terminal (s : Frame) (left total : Nat) (array : Value) : Answer :=
  ⟨.num .u16 total,fun k => match k with
    | 1 => some array
    | 2 => some (.num .u8 0)
    | 3 => some (.num .u16 total)
    | 4 => some (.scalar (.flag false))
    | 5 => if left = 0 then s 5 else some (.num .u8 0)
    | 6 => if left = 0 then s 6 else some (.num .u16 total)
    | _ => s k, total⟩

variable {n i : Nat} {s : Frame} {x y u v : Row} {o : Schedule}

theorem done (h : Live s 0 i (rows x y u v)) :
    bindArray (head s false) (written x y u v) =
      (terminal s 0 i (written x y u v)).frame := by
  funext k
  match k with
  | 0 | 1 | 4 | 5 | 6 => rfl
  | 2 => exact h.2.1
  | 3 => exact h.2.2
  | _+7 => rfl

theorem last (n i : Nat) (a : Value) (s : Frame) :
    terminal (advanced (head s true) n (i+1) a) n (n+(i+1)) a =
      terminal s (n+1) (n+1+i) a := by
  rw [Nat.add_right_comm n 1 i,Nat.add_assoc]
  unfold terminal
  congr 1
  funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | 5 => cases n <;> rfl
  | 6 => cases n <;> simp [advanced,setSlot]
  | _+7 => rfl

theorem stop (live : Live s 0 i (rows x y u v)) (legal : Legal o) (fuel : Nat) :
    cycle merged code o (fuel+1) i s = some (terminal s 0 i (written x y u v)) := by
  rw [cycle,test _ _ live]
  have h := finish (keep live false) (legal i)
  have e : head s false 4 = some (.scalar (.flag false)) := rfl
  simp only [bind,Option.bind_some,show decide (0 < (0:Nat)) = false by rfl,
    show code.cond = 4 by rfl, e, Bool.false_eq_true,if_false,h]
  have v3 : (bindArray (head s false) (written x y u v)) code.result =
      some (.num .u16 i) := live.2.2
  rw [v3]
  simp only [Option.bind_some,pure,done live]
  rfl

theorem advance (live : Live s (n+1) i (rows x y u v)) (bound : n+1+i ≤ 255)
    (legal : Legal o) (fuel : Nat) :
    cycle merged code o (fuel+1) i s =
    cycle merged code o fuel (i+1) (advanced (head s true) n (i+1) (written x y u v)) := by
  rw [cycle,test _ _ live]
  have e : head s true 4 = some (.scalar (.flag true)) := rfl
  simp only [bind,Option.bind_some,Nat.zero_lt_succ,decide_true,show code.cond = 4 by rfl,
    e,if_true,iterate (keep live true) bound (legal i)]

theorem exact_cycle (live : Live s n i (rows x y u v)) (bound : n+i ≤ 255)
    (legal : Legal o) (fuel : Nat) :
    cycle merged code o fuel i s =
      if n < fuel then some (terminal s n (n+i) (written x y u v)) else none := by
  induction n generalizing i s u v fuel with
  | zero =>
    cases fuel
    · rfl
    · simpa using stop live legal _
  | succ n ih =>
    cases fuel with
    | zero => rfl
    | succ f =>
      rw [advance live bound legal]
      have next : Live (advanced (head s true) n (i+1) (written x y u v)) n (i+1)
          (rows x y (Dispatch.postLeft y u) (Dispatch.postRight y v)) := (stable ..).1
      rw [ih next (by omega),repeat_writes,last]
      simp only [Nat.succ_lt_succ_iff]

def answer (n : Nat) (x y u v : Row) :=
  terminal (argument n (rows x y u v)) n n (written x y u v)

theorem direct (dom : n ≤ 255) (legal : Legal o) (fuel : Nat) (x y u v : Row) :
    run merged o fuel n (rows x y u v) =
      if n < fuel then some (answer n x y u v) else none := by
  obtain ⟨s,hs,live⟩ := setup merged (o 0) n (rows x y u v)
  have ex := exact_cycle live (by omega) legal fuel
  have same : terminal s n (n+0) (written x y u v) = answer n x y u v := by
    have hs' : s = setSlot (setSlot (argument n (rows x y u v)) 2 (some (.num .u8 n))) 3
        (some (.num .u16 0)) := (Option.some.inj hs.symm)
    rw [hs']
    unfold answer terminal
    congr 1
    funext k
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => rfl
  rw [same] at ex
  have h : n < 256 := by omega
  simp only [run,actual_code,guard,h,if_true,pure,bind,Option.bind_some,hs,ex]

#print axioms stop
#print axioms advance
#print axioms exact_cycle
#print axioms direct
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Loop
