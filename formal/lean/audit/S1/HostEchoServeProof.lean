import HostEchoServeTerms

/-! The status interval and branch guards bound the receiver. The
    short shared loan to frame bounds the number consumed, and the
    sender's reported count cannot exceed that number. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoServeRows
open Schema Raw Full Goal WindowRows
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

variable {p : Schema.Program} [Meaning] {ρ : Valuation}

private def Facts (p : Schema.Program) (ρ : Valuation) (xs : List Term) :=
  ∀ x ∈ xs, x.holds p ρ

private theorem more {a b : List Term} : Facts p ρ (a ++ b) ↔ Facts p ρ a ∧ Facts p ρ b := by
  simp only [Facts,List.forall_mem_append]

private theorem one {a : Term} {xs : List Term} :
    Facts p ρ (a::xs) ↔ a.holds p ρ ∧ Facts p ρ xs := by
  simp only [Facts,List.forall_mem_cons]

private theorem nil : Facts p ρ [] := by simp [Facts]

private theorem truth {t b : Term} (set : (b.eq (.test false t)).holds p ρ)
    (ok : (b.eq .yes).holds p ρ) : t.holds p ρ := by
  rw [Term.eq,Term.holdsEq,Term.valTest] at set
  rw [Term.eq,Term.holdsEq,set] at ok
  exact judgedYes.mp ok

private theorem falsity {t b : Term} (set : (b.eq (.test false t)).holds p ρ)
    (ok : (b.eq .no).holds p ρ) : ¬ t.holds p ρ := by
  rw [Term.eq,Term.holdsEq,Term.valTest] at set
  rw [Term.eq,Term.holdsEq,set] at ok
  intro h
  simp [Term.no,judged,h,Image.bool] at ok

omit [Meaning] in
private theorem validFirst : Valid first := by
  intro p _ ρ given
  have eq := given _ (List.mem_cons_self ..)
  simp [Term.eq] at eq
  simp [first,Term.le,cap,eq]

omit [Meaning] in
private theorem validBump : Valid bump := by
  intro p _ ρ given
  change Facts p ρ (unsigned (count 10) :: bounded) at given
  simp only [bounded,one,nil,and_true] at given
  obtain ⟨bounds,y,z⟩ := given
  have lt := truth y z
  simp only [bump,unsigned,sentinel,plus,Term.and,Term.le,Term.lt,Term.holdsLe,Term.holdsLt,
    Term.holdsAnd,Term.valInt,Term.valBin,numeric,Image.numInt] at bounds lt ⊢
  omega

omit [Meaning] in
private theorem validOuterRank : Valid outerRank := by
  intro p _ ρ given
  change Facts p ρ outerRank.premises at given
  simp only [outerRank,bounded,more,one,nil,and_true] at given
  obtain ⟨⟨y,z⟩,firstEq,secondEq⟩ := given
  have lt := truth y z
  simp only [outerRank,plus,minus,Term.and,Term.le,Term.lt,Term.eq,Term.holdsLe,Term.holdsLt,
    Term.holdsAnd,Term.holdsEq,Term.valInt,Term.valBin,numeric,Image.numInt] at firstEq secondEq lt ⊢
  rw [secondEq,firstEq,Image.numInt]
  omega

omit [Meaning] in
private theorem validCapacity : Valid capacity := by
  intro p _ ρ given
  simp only [capacity,List.forall_mem_cons,List.not_mem_nil,false_implies,
    unsigned,cap,sentinel,minus,Term.and,Term.le,Term.holdsLe,Term.holdsAnd,
    Term.valInt,Term.valBin,numeric,Image.numInt] at given ⊢
  omega

private theorem recv (h : Facts p ρ received) :
    0 ≤ ((size 9).val p ρ).num ∧ 0 < ((signed 21).val p ρ).num ∧
    ((size 9).val p ρ).num + ((signed 21).val p ρ).num ≤ 4096 := by
  simp only [received,one,nil,and_true] at h
  obtain ⟨bounds,delta,status,copied,source,set,no⟩ := h
  have pos := falsity set no
  simp only [unsigned,cap,sentinel,minus,Term.and,Term.le,Term.eq,Term.holdsLe,Term.holdsAnd,
    Term.holdsOr,Term.holdsEq,Term.valInt,Term.valBin,numeric,Image.numInt] at bounds delta status copied source pos
  rw [source,copied] at pos ⊢
  rw [delta,Image.numInt] at status
  omega

omit [Meaning] in
private theorem validConvert : Valid convert := by
  intro p _ ρ given
  have h := recv (p := p) (ρ := ρ) given
  simp only [convert,unsigned,sentinel,Term.and,Term.le,Term.holdsAnd,Term.holdsLe,
    Term.valInt,Image.numInt]
  omega

private theorem recvSum (given : Facts p ρ sum.premises) :
    0 ≤ ((size 9).val p ρ).num + ((size 23).val p ρ).num ∧
    ((size 9).val p ρ).num + ((size 23).val p ρ).num ≤ 4096 := by
  simp only [sum,one,Term.eq,Term.holdsEq] at given
  rw [given.1]
  have h := recv given.2
  omega

omit [Meaning] in
private theorem validSum : Valid sum := by
  intro p _ ρ given
  have h := recvSum (p := p) (ρ := ρ) given
  simp only [sum,unsigned,sentinel,plus,Term.and,Term.le,Term.holdsAnd,Term.holdsLe,Term.valInt,
    Term.valBin,numeric,Image.numInt]
  omega

omit [Meaning] in
private theorem validInnerStart : Valid innerStart := by
  intro p _ ρ given
  change Facts p ρ innerStart.premises at given
  simp only [innerStart,more,one,nil,and_true,Term.eq,Term.holdsEq] at given
  obtain ⟨⟨a,b,c⟩,rest⟩ := given
  have h := recvSum rest
  simp only [innerStart,plus,cap,Term.le,Term.holdsLe,Term.valBin,numeric,c,b,a,Term.valInt,Image.numInt]
  omega

private theorem roomBound (given : Facts p ρ room) :
    0 ≤ ((count 31).val p ρ).num ∧
    ((count 31).val p ρ).num + ((size 30).val p ρ).num ≤ 4096 := by
  simp only [room,one,nil,and_true,unsigned,plus,cap,Term.and,Term.le,Term.holdsLe,Term.holdsAnd,
    Term.valInt,Term.valBin,numeric,Image.numInt] at given
  exact ⟨given.1.1,given.2⟩

omit [Meaning] in
private theorem validOuterPreserved : Valid outerPreserved := by
  intro p _ ρ given
  have h := roomBound (p := p) (ρ := ρ) given
  change ((size 30).val p ρ).num ≤ 4096
  omega

omit [Meaning] in
private theorem validLower : Valid lower := by
  intro p _ ρ given
  have bound := given _ (List.mem_cons_self ..)
  rw [unsigned,Term.and,Term.holdsAnd] at bound
  exact bound.1

omit [Meaning] in
private theorem validUpper : Valid upper := by
  intro p _ ρ given
  change Facts p ρ upper.premises at given
  simp only [upper,one,Term.and,Term.holdsAnd,Term.eq,Term.holdsEq] at given
  obtain ⟨⟨len,_⟩,rest⟩ := given
  rw [upper,Term.le,Term.holdsLe,len]
  exact validOuterPreserved p ρ rest

/-- The amount reported by frame cannot exceed the input length.
    The sentinel arm is impossible on this path. The remaining bound
    uses the length of the actual range loan, not the full buffer. -/
private theorem frameBound (given : Facts p ρ frame) :
    0 ≤ ((size 38).val p ρ).num ∧ ((size 38).val p ρ).num ≤ ((size 30).val p ρ).num ∧
    ((size 30).val p ρ).num ≤ (array.len.val p ρ).num := by
  simp only [frame,one,nil,and_true] at given
  obtain ⟨lo,hi,range,room,contract,copy,copy',bounds,set,no⟩ := given
  have valid := falsity set no
  simp only [unsigned,Term.and,Term.le,Term.eq,Term.holdsOr,Term.holdsAnd,
    Term.holdsLe,Term.holdsEq,Term.valInt,Image.numInt] at lo hi range room contract copy copy' bounds valid
  rw [hi] at room range
  rw [copy',copy] at bounds valid ⊢
  rcases contract with bad | ⟨cap,_⟩
  · contradiction
  rw [Term.valLen,Term.valLoan,lo,hi,Image.childrenNode,List.length_take,Image.numInt,
    Image.numInt,Int.sub_zero] at cap
  omega

omit [Meaning] in
private theorem validSend : Valid send := by
  intro p _ ρ given
  have h := frameBound (p := p) (ρ := ρ) given
  exact Int.le_trans h.2.1 h.2.2

omit [Meaning] in
private theorem validShift : Valid shift := by
  intro p _ ρ given
  exact (frameBound (p := p) (ρ := ρ) given).2

omit [Meaning] in
private theorem validRemaining : Valid remaining := by
  intro p _ ρ given
  change Facts p ρ remaining.premises at given
  obtain ⟨n,rest⟩ := one.mp given
  have h := frameBound rest
  simp only [remaining,unsigned,sentinel,minus,Term.and,Term.le,Term.holdsLe,Term.holdsAnd,
    Term.valInt,Term.valBin,numeric,Image.numInt] at n ⊢
  omega

omit [Meaning] in
private theorem validReport : Valid report := by
  intro p _ ρ given
  have h := given _ (List.mem_cons_self ..)
  rw [Term.eq,Term.holdsEq] at h
  simp only [report,Term.and,Term.holdsAnd,Term.eq,Term.holdsEq,Term.valField,h]
  exact ⟨⟨rfl,rfl⟩,rfl⟩

omit [Meaning] in
private theorem validWiden : Valid widen := by
  intro p _ ρ given
  exact given _ (List.mem_cons_self ..)

private theorem sentBound (given : Facts p ρ sent) :
    ((count 48).val p ρ).num ≤ ((size 38).val p ρ).num := by
  simp only [sent,one,nil,and_true,Term.and,Term.le,Term.eq,Term.holdsAnd,Term.holdsLe,Term.holdsEq] at given
  obtain ⟨⟨bound,_⟩,x,y,z⟩ := given
  rw [z,y,x]
  exact bound

omit [Meaning] in
private theorem validAdvance : Valid advance := by
  intro p _ ρ given
  change Facts p ρ advance.premises at given
  simp only [advance,more,one] at given
  obtain ⟨⟨⟨positive,available⟩,wrote⟩,framed⟩ := given
  have a := roomBound available
  have b := sentBound wrote
  have c := frameBound framed
  simp only [advance,unsigned,sentinel,plus,Term.and,Term.le,Term.holdsLe,Term.holdsAnd,
    Term.valInt,Term.valBin,numeric,Image.numInt] at positive ⊢
  omega

private theorem tailLength (given : Facts p ρ moved) :
    ((size 56).val p ρ).num = ((size 30).val p ρ).num - ((size 38).val p ρ).num := by
  simp only [moved,one,nil,and_true,Term.eq,Term.holdsEq] at given
  rw [given.2,given.1]
  rfl

omit [Meaning] in
private theorem validInnerPreserved : Valid innerPreserved := by
  intro p _ ρ given
  change Facts p ρ innerPreserved.premises at given
  simp only [innerPreserved,more,one,nil,and_true,Term.eq,Term.holdsEq] at given
  obtain ⟨⟨⟨⟨x,y⟩,rest⟩,available⟩,wrote⟩ := given
  have a := roomBound available
  have b := sentBound wrote
  have c := tailLength rest
  simp only [innerPreserved,cap,plus,Term.le,Term.holdsLe,y,x,Term.valInt,Term.valBin,numeric,Image.numInt]
  omega

omit [Meaning] in
private theorem validLock : Valid lock := by
  intro p _ ρ given
  have h := given _ (List.mem_cons_self ..)
  rw [Term.and,Term.holdsAnd] at h
  exact h.2

theorem decrease (carrier : ∃ z, (size 38).val p ρ = .int z)
    (given : ∀ t ∈ innerRank.premises, t.holds p ρ) : innerRank.conclusion.holds p ρ := by
  change Facts p ρ innerRank.premises at given
  simp only [innerRank,more,one,nil,and_true] at given
  obtain ⟨⟨n,k,set,no⟩,rest⟩ := given
  have nonzero := falsity set no
  have eq := tailLength rest
  obtain ⟨z,repr⟩ := carrier
  simp only [innerRank,unsigned,Term.and,Term.le,Term.lt,Term.eq,Term.holdsAnd,Term.holdsLe,
    Term.holdsLt,Term.holdsEq,Term.valInt,repr,Image.numInt] at n k nonzero eq ⊢
  have nz : z ≠ 0 := fun e => nonzero (congrArg Image.int e)
  omega

omit [Meaning] in
theorem justified {r : Rule} (member : r ∈ rules) : Valid r := by
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact validFirst
  · exact validOuterPreserved
  · exact validOuterRank
  · exact validBump
  · exact validCapacity
  · exact validConvert
  · exact validSum
  · exact validInnerStart
  · exact validInnerPreserved
  · exact validLower
  · exact validUpper
  · exact validSend
  · exact validReport
  · exact validWiden
  · exact validAdvance
  · exact validShift
  · exact validRemaining
  · exact validLock

theorem valid {g : Obligation} (ok : accepts g = true) : g.Valid p := by
  intro ρ fit hyps
  rcases accepts_iff.mp ok with ⟨r,mem,applied⟩ | ⟨applied,typed⟩
  · simp only [applies,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at applied
    rw [← applied.1]
    exact justified mem p ρ (fun t inside => hyps t (applied.2 t inside))
  · simp only [applies,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at applied
    rw [← applied.1]
    refine decrease ?_ (fun t inside => hyps t (applied.2 t inside))
    obtain ⟨v,mem,eq⟩ := List.mem_map.mp typed
    change ∃ z, ρ (.free 38 (.Int .Usize)) = .int z
    have seen := fit v mem
    rw [eq] at seen
    have ty := (Name.free.inj eq).2
    rw [ty] at seen
    generalize h : ρ (.free 38 (.Int .Usize)) = w at seen ⊢
    cases seen
    exact ⟨_,rfl⟩

#print axioms decrease
#print axioms justified
#print axioms valid
end Makoto.S1.HostLive.StaticFlow.EchoServeRows
