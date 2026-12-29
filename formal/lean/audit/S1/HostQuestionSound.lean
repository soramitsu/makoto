import HostQuestions

/-! Link the facts admitted by the host adapter to the expansion
    returned by the generator. For a complete buffer window the upper
    endpoint uses the final length. The reply preserves this length. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {X : Type} {c : Host.Call X}
  {obs : Host.Observe X} {xs ys fresh : List Int} {z : Int} {ts : List Term}
  {old current lo hi result : Term}

def arguments (p : Schema.Program) (ρ : Valuation) (ts : List Term) (c : Host.Call X) :=
  match (Host.shape c.op).window with
  | .count => ∀ n : Term, ts[1]? = some n → (n.val p ρ).num = c.n
  | .offset => (∀ i : Term, ts[2]? = some i → (i.val p ρ).num = c.start) ∧
               (∀ n : Term, ts[3]? = some n → (n.val p ρ).num = c.n)
  | _ => True

theorem limits (facts : HostBuffers.Facts obs c xs ys fresh z)
    (args : arguments p ρ ts c) (buf : current.val p ρ = bytes ys)
    (read : endpoints ts current (Host.shape c.op).window = some (lo,hi)) :
    ((lo.val p ρ).num,(hi.val p ρ).num) = HostBuffers.span c xs := by
  unfold arguments at args
  unfold HostBuffers.span
  generalize (Host.shape c.op).window = shape at args read ⊢
  cases shape <;> simp only [endpoints,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at read
  · contradiction
  all_goals try contradiction
  all_goals first
    | (obtain ⟨rfl,rfl⟩ := read; rfl)
    | (obtain ⟨rfl,rfl⟩ := read; simp [buf,bytes,Host.endpoints,
         show ys.length = xs.length from Int.ofNat_inj.mp facts.sameLength])
    | (obtain ⟨v,idx,rfl,rfl⟩ := read; simp [args _ idx,Host.endpoints])
    | (obtain ⟨a,l,b,h,rfl,rfl⟩ := read
       simp [args.1 _ l,args.2 _ h,numeric,Host.endpoints])

theorem generated {op : HostOp} {site first : Nat}
    {after : List (Option Term)} {targets : Calls.Targets}
    {clauses hypotheses : List Term} {binders : List Var} {i l : Nat}
    (accepted : expand op site first ts after result targets clauses = some (binders,hypotheses))
    (which : c.op = HostDispatch.record op)
    (facts : HostBuffers.Facts obs c xs ys fresh z)
    (args : arguments p ρ ts c)
    (slot : targets = [(i,some ⟨l,[]⟩)]) (input : ts[i]? = some old)
    (output : after[i]? = some (some current))
    (before : old.val p ρ = bytes xs) (now : current.val p ρ = bytes ys)
    (status : result.val p ρ = .int z) (read : ρ (.free first byteSlice) = bytes fresh) :
    ∀ t ∈ hypotheses, t.holds p ρ := by
  obtain ⟨j,k,range,a,b,left,right,loc,oldAt,newAt,bounds,checked,_,_,rfl⟩ := expanded accepted
  rw [slot] at loc
  cases loc
  rw [input] at oldAt
  rw [output] at newAt
  cases oldAt
  cases newAt
  have shape : (Host.shape c.op).window = (HostDispatch.response op).2 := by
    rw [which,HostDispatch.shapeRecord]
    rfl
  rw [← shape] at bounds
  have eq := limits facts args now bounds
  intro t ht
  rcases List.mem_cons.mp ht with rfl | mem
  · apply Status.sound checked which facts status (fun _ => now)
    intro counted
    have off : (Host.shape c.op).window = .offset := by
      rw [shape]
      rw [shape] at bounds
      rw [which,HostDispatch.shapeRecord] at counted
      cases op <;> first | rfl | contradiction
    unfold arguments at args
    rw [off] at args
    exact args.2
  · exact windowSound facts (congrArg Prod.fst eq) (congrArg Prod.snd eq) before now
      (by simp [status]) read t mem

theorem scalarSound {op : HostOp} {g : Func} {range : Term}
    (accepted : scalarClause p op g ts result = some range)
    (which : c.op = HostDispatch.record op)
    (facts : HostBuffers.Facts obs c xs ys fresh z)
    (status : result.val p ρ = .int z)
    (count : (Host.shape c.op).status = .count →
      ∀ v : Term, ts[3]? = some v → (v.val p ρ).num = c.n) :
    range.holds p ρ := by
  unfold scalarClause at accepted
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at accepted
  obtain ⟨_,shape,rest⟩ := accepted
  split at rest <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Static.guarded] at rest
  obtain ⟨_,_,_,checked,rfl⟩ := rest
  apply Status.sound checked which facts status _ count
  rw [which,HostDispatch.shapeRecord]
  intro use
  cases op <;> contradiction

#print axioms scalarSound

#print axioms generated
end Makoto.S1.Raw.Full.HostQuestions
