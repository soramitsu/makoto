import BridgeFill
import BridgeReturn

/-!
Carry the post-call memory into the next batch. Neither compiler
output nor checking code gets an oracle for the balances or the row
list. The logical rows and opening balance occur in the theorem only.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Bridge
open NiuePay.Batch ColumnMemory
open DeltaStream (Report shape)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option format.width 200
attribute [local irreducible] fill submit Retail.generate Refill.endSeed Linked.call
  RecordMemory.readTotals

structure Environment where
  slide : Word
  scratch : Nat → Nat → Pusher.Clobber
  unknown : Nat → Nat → Nat → Word

def finish (sp : Word) (m : Memory) (k code : Nat) : Option (Report × Memory) := do
  let ledger ← RecordMemory.readTotals m (record sp)
  return (⟨ledger,k,code⟩,m)

def drive (sp : Word) (e : Environment) :
    Nat → Nat → Nat → Machine → Option (Report × Memory)
  | _, 0, k, u => finish sp u.mem k 0
  | 0, _+1, _, _ => none
  | fuel+1, n+1, k, u => do
    let span := min 65535 (n+1)
    let w ← fill sp (e.scratch k) span u
    let a ← submit sp e.slide w.regs w.mem (e.unknown k)
    let next := k + a.count.toNat
    if a.status = 0 then drive sp e fuel (n+1-span) next ⟨a.regs,w.slot,a.mem⟩
    else finish sp a.mem next a.status

private theorem cut (n : Nat) (x : Word) :
    let k := min 65535 n
    let rows := (Retail.generate n x).map project
    let part := (Retail.generate k x).map project
    rows.take 65535 = part ∧ part.length = k ∧
      rows.drop 65535 = (Retail.generate (n-k) (Refill.endSeed k x)).map project := by
  let k := min 65535 n
  have le : k ≤ n := Nat.min_le_right _ _
  have eq := (Refill.splitAt k (n-k) x).1
  rw [Nat.add_sub_of_le le] at eq
  have len : ((Retail.generate k x).map project).length = k := by
    rw [List.length_map,Retail.count]
  have rest : ((Retail.generate (n-k) (Refill.endSeed k x)).map project).length = n-k := by
    rw [List.length_map,Retail.count]
  dsimp only
  rw [eq,List.map_append]
  refine ⟨?_,len,?_⟩
  · by_cases h : 65535 ≤ n
    · have width : k = 65535 := Nat.min_eq_left h
      have split := List.take_left (l₁ := (Retail.generate k x).map project)
        (l₂ := (Retail.generate (n-k) (Refill.endSeed k x)).map project)
      rw [len.trans width] at split
      exact split
    · have full : k = n := Nat.min_eq_right (by omega)
      rw [List.eq_nil_of_length_eq_zero (rest.trans (by omega)),List.append_nil,
        List.take_of_length_le (by omega)]
  · by_cases h : 65535 ≤ n
    · have width : k = 65535 := Nat.min_eq_left h
      have split := List.drop_left (l₁ := (Retail.generate k x).map project)
        (l₂ := (Retail.generate (n-k) (Refill.endSeed k x)).map project)
      rw [len.trans width] at split
      exact split
    · have full : k = n := Nat.min_eq_right (by omega)
      rw [List.eq_nil_of_length_eq_zero (rest.trans (by omega)),List.append_nil,
        List.drop_eq_nil_of_le (by omega)]

theorem unfoldBatch (fuel n k : Nat) (x : Word) (s : Totals) :
    let span := min 65535 (n+1)
    let part := (Retail.generate span x).map project
    loop 65535 (fuel+1) s k ((Retail.generate (n+1) x).map project) =
      (Linked.call (shape span) s part).bind (fun out =>
        let next := k + out.accepted.toNat
        if out.code = 0 then
          loop 65535 fuel out.totals next
            ((Retail.generate (n+1-span) (Refill.endSeed span x)).map project)
        else some ⟨out.totals,next,out.code⟩) := by
  obtain ⟨front,len,rest⟩ := cut (n+1) x
  have nonempty : ((Retail.generate (n+1) x).map project).length = n+1 := by
    rw [List.length_map,Retail.count]
  generalize (Retail.generate (n+1) x).map project = rows at nonempty front rest ⊢
  cases rows with
  | nil => rw [List.length_nil] at nonempty; omega
  | cons r rs =>
    rw [loop,front,len,rest]
    rfl

variable {sp : Word} {v : Vectors} {b : Bases} {u : Machine} {s : Totals}

theorem completed {m : Memory} (rep : RecordMemory.Represents m (record sp) s) (k code : Nat) :
    finish sp m k code = some (⟨s,k,code⟩,m) := by
  rw [finish,rep.read]
  rfl

theorem follows (h : State sp v b u.mem s) (inv : Refill.Live u.regs)
    (e : Environment) (fuel n k : Nat)
    (fits : ∀ c, c < 8 → min 65535 n ≤ (v c).cap) (o : Report)
    (ok : loop 65535 fuel s k ((Retail.generate n (u.regs.x 21)).map project) = some o) :
    ∃ m w, drive sp e fuel n k u = some (o,m) ∧ State sp w b m o.totals ∧ Keep sp u.mem m ∧
      ∀ c, c < 8 → (w c).cap = (v c).cap := by
  induction fuel generalizing n k s u v with
  | zero =>
    cases n with
    | zero =>
      rw [Retail.generate,List.map_nil,loop] at ok
      cases Option.some.inj ok
      exact ⟨u.mem,v,completed h.ledger _ _,h,(fun _ _ _ => rfl),fun _ _ => rfl⟩
    | succ n => rw [Retail.generate,List.map_cons,loop] at ok; cases ok
  | succ fuel ih =>
    cases n with
    | zero =>
      rw [Retail.generate,List.map_nil,loop] at ok
      cases Option.some.inj ok
      exact ⟨u.mem,v,completed h.ledger _ _,h,(fun _ _ _ => rfl),fun _ _ => rfl⟩
    | succ n =>
      let span := min 65535 (n+1)
      obtain ⟨w,out,ran,reuse,state,last,seed,before⟩ := filled h inv (e.scratch k) span fits
      obtain ⟨a,m,called,post,spec,_,kept,_⟩ :=
        issued state h.space reuse (by rw [Retail.count]; exact fits)
          (by rw [Retail.count]; exact Nat.min_le_left _ _) e.slide w.regs (e.unknown k)
      have during : Keep sp w.mem m := fun i hi part => kept i hi (by omega)
      have stable := before.trans during
      rw [Retail.count] at spec
      rw [unfoldBatch] at ok
      dsimp only [span] at ran spec seed
      rw [spec,Option.bind_some] at ok
      rw [drive]
      simp only [ran,called,Option.bind_eq_bind,Option.bind_some]
      by_cases good : a.code = 0
      · rw [if_pos good] at ok ⊢
        have room (c : Nat) (hc : c < 8) :
            min 65535 (n+1-span) ≤ (out c).cap := by
          rw [reuse.capacity c hc]
          have := fits c hc
          omega
        rw [← seed] at ok
        obtain ⟨z,vs,done,hz,rest,cap⟩ := ih (u := ⟨w.regs,w.slot,m⟩) post last
          (n+1-span) (k+a.accepted.toNat) room ok
        exact ⟨z,vs,done,hz,stable.trans rest,fun c hc => (cap c hc).trans (reuse.capacity c hc)⟩
      · rw [if_neg good] at ok ⊢
        cases Option.some.inj ok
        exact ⟨m,out,completed post.ledger _ _,post,stable,reuse.capacity⟩

#print axioms unfoldBatch
#print axioms completed
#print axioms follows
end NiuePay.A64.Deferred.Capture.Projection.Bridge
