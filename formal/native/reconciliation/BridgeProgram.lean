import BridgeNormal

/-!
For a given input, require the destructor contract only on the
actual reachable state. On success check the output bytes, return
address, stack pointer and nonvolatile registers. On refusal the
timed caller does not publish a normal tuple.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Bridge
open NiuePay.Batch ColumnMemory DescriptorMemory
open DeltaStream (Report)
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option format.width 200
attribute [local irreducible] execute normal Generator.totals Retail.generate
  Boundary.evaluate Boundary.timed

variable {x : Regs} {initial m : Memory} {v : Vectors} {b : Bases}
  {drop : Release} {o : Report} {post : Memory} {e : Environment}
  {g : Generator.State} {slot : Refill.Slot}

theorem path (h : Opening x initial m v b) (e : Environment) (g : Generator.State)
    (slot : Refill.Slot) (noise : Boundary.Noise) :
    let rows := (Retail.generate (x 1).toNat (x 0)).map project
    ∃ o post w, execute (Init.sp x) e g slot (x 0) (x 1).toNat m = some (o,post) ∧
      State (Init.sp x) w b post o.totals ∧ Keep (Init.sp x) m post ∧
      Summary Plan.blank rows o ∧
      Boundary.evaluate Boundary.Image.caller noise Plan.blank rows =
        some (o,List.range (readEnd 65535 (x 1).toNat o)) ∧
      (Boundary.timed (x 1).toNat o = some o.totals ↔ o.code = 0) := by
  obtain ⟨ready,ledger,_⟩ := opened h
  obtain ⟨r,z,w,ran,state,held,_,_,spec,control,timed,_⟩ :=
    joined ready ledger e noise g slot (x 0) (x 1).toNat (x 1).isLt h.capacity
  exact ⟨r,z,w,ran,state,held,spec,control,timed⟩

theorem success (h : Opening x initial m v b) (ok : Released x drop o post)
    (out : RecordMemory.Valid (x 8))
    (apart : (Region.mk (Init.sp x) 768).separate (totalsArea (x 8)))
    (ran : execute (Init.sp x) e g slot (x 0) (x 1).toNat m = some (o,post))
    (good : o.code = 0) :
    ∃ z, normal x m e g slot drop = some z ∧ Delivered x z o.totals := by
  obtain ⟨r,y,w,done,state,held,spec,_,timed⟩ := path h e g slot (fun _ => 0)
  cases Option.some.inj (done.symm.trans ran)
  have bound := spec.bound
  rw [List.length_map,Retail.count] at bound
  rw [observed h drop e g slot ran]
  exact returnOK h ok out apart state held (Nat.lt_of_le_of_lt bound (x 1).isLt)
    (Nat.lt_of_le_of_lt spec.codes (by decide)) (timed.mpr good)

theorem reject (h : Opening x initial m v b) (ok : Released x drop o post)
    (ran : execute (Init.sp x) e g slot (x 0) (x 1).toNat m = some (o,post))
    (bad : o.code ≠ 0) :
    normal x m e g slot drop = none ∧
    RecordMemory.Represents post (record (Init.sp x)) o.totals := by
  obtain ⟨r,y,w,done,state,_,spec,_,timed⟩ := path h e g slot (fun _ => 0)
  cases Option.some.inj (done.symm.trans ran)
  have bound := spec.bound
  rw [List.length_map,Retail.count] at bound
  have edge := check ok (Nat.lt_of_le_of_lt bound (x 1).isLt)
    (Nat.lt_of_le_of_lt spec.codes (by decide))
  refine ⟨?_,state.ledger⟩
  rw [observed h drop e g slot ran]
  unfold returnTo
  exact if_neg (fun yes => bad (timed.mp (edge.mp yes)))

theorem million (h : Opening x initial m v b) (e : Environment) (g : Generator.State)
    (slot : Refill.Slot) (seed : x 0 = Retail.seed) (length : (x 1).toNat = 1000000)
    (out : RecordMemory.Valid (x 8))
    (apart : (Region.mk (Init.sp x) 768).separate (totalsArea (x 8)))
    (safe : ∀ r z, execute (Init.sp x) e g slot (x 0) (x 1).toNat m = some (r,z) →
      Released x drop r z) (i : Generator.Inputs) :
    ∃ t z, Generator.totals i = some t ∧ normal x m e g slot drop = some z ∧
      Delivered x z t := by
  obtain ⟨ready,ledger,_⟩ := opened h
  have cap := h.capacity
  rw [length] at cap
  obtain ⟨t,post,_,spec,actual,_⟩ := retail ready ledger e g slot cap i
  have ran : execute (Init.sp x) e g slot (x 0) (x 1).toNat m =
      some (⟨t,1000000,0⟩,post) := by rw [seed,length]; exact actual
  obtain ⟨z,ret,value⟩ := success h (safe _ _ ran) out apart ran rfl
  exact ⟨t,z,spec,ret,value⟩

#print axioms path
#print axioms success
#print axioms reject
#print axioms million
end NiuePay.A64.Deferred.Capture.Projection.Bridge
