import LoanAdapter

/-!
Construct all patch witnesses from a successful entry and callee-local
response conditions. The callee never needs to know the caller's roots
or the temporary slots containing the bounds.
-/

namespace Makoto.S1.Loans.Regions

/-- Supported exclusive formals are direct element loans without a
    slice coercion, and terminal ranges. Require an accessible value
    on return, preserving a slice formal's entry length. -/
def Reply (entry out : Frame) (l : Loan) : Prop :=
  ∃ x, out l.formal = some x ∧ x.allowed .read = true ∧
    match l.place.path with
    | [.index _] => l.asSlice = false
    | [.range _ _] => ∃ before after, entry l.formal = some (.array before) ∧
        x = .array after ∧ after.length = before.length
    | _ => False

def Replies (ls : List Loan) (entry out : Frame) : Prop :=
  ∀ l ∈ ls, l.exclusive = true → Reply entry out l

variable {s seed entry out : Frame} {f r a b : Nat} {flag : Bool} {v : View}
  {x : Value} {ls : List Loan} {l : Loan}

private theorem seen_index (seen : view s ⟨r,[.index a]⟩ = some v) :
    ∃ i, index s a = some i := by
  obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp seen
  simp only [descend] at step
  obtain ⟨_,eq,_⟩ := Option.bind_eq_some_iff.mp step
  exact ⟨_,eq⟩

private theorem seen_slice (seen : view s ⟨r,[.range a b]⟩ = some v) :
    ∃ lo hi xs, index s a = some lo ∧ index s b = some hi ∧
      v.value = .array xs ∧ xs.length = hi - lo := by
  obtain ⟨src,_,step⟩ := Option.bind_eq_some_iff.mp seen
  simp only [descend] at step
  obtain ⟨lo,left,step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨hi,right,step⟩ := Option.bind_eq_some_iff.mp step
  cases src <;> try contradiction
  all_goals
    simp [window,guard] at step
    obtain ⟨_,test,eq⟩ := Option.bind_eq_some_iff.mp step
    split at test <;> try contradiction
    rename_i bounds
    cases eq
    refine ⟨lo,hi,_,left,right,rfl,?_⟩
    simp only [List.length_take,List.length_drop]
    omega

theorem Reply.materialize (ok : Reply entry out l) (exclusive : l.exclusive = true)
    (seen : read s l = some x) (initial : entry l.formal = some x) :
    ∃ w : Patch, l = w.loan ∧ w.Matches s out ∧ w.part.result.allowed .read = true := by
  obtain ⟨v,viewOK,access⟩ := Option.bind_eq_some_iff.mp seen
  have reached := (readView_allowed viewOK).1
  obtain ⟨result,value,live,shape⟩ := ok
  rcases l with ⟨f,⟨r,path⟩,ex,flag⟩
  change ex = true at exclusive
  subst ex
  change entry f = some x at initial
  change out f = some result at value
  cases path with
  | nil => contradiction
  | cons p ps =>
    cases ps with
    | cons => cases p <;> contradiction
    | nil =>
      cases p with
      | index a =>
        change flag = false at shape
        subst flag
        obtain ⟨i,idx⟩ := seen_index reached
        exact ⟨⟨r,f,.element a i result,false⟩,rfl,⟨idx,value,trivial⟩,live⟩
      | range a b =>
        obtain ⟨before,after,input,rfl,size⟩ := shape
        obtain ⟨lo,hi,xs,left,right,contents,width⟩ := seen_slice reached
        change entry f = some (.array before) at input
        cases initial.symm.trans input
        have same : xs = before := by
          obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp access
          cases flag <;> simpa [contents,Value.elems] using rest
        subst xs
        exact ⟨⟨r,f,.window a b lo hi after,flag⟩,rfl,
          ⟨⟨left,right⟩,value,size.trans width⟩,live⟩
      | _ => contradiction

private theorem collect (seen : ∀ l ∈ ls, ∃ x, read s l = some x ∧ entry l.formal = some x)
    (replies : Replies ls entry out) :
    ∃ ws, Recorded ls ws s out ∧ ∀ w ∈ ws, w.part.result.allowed .read = true := by
  induction ls with
  | nil => exact ⟨[],⟨rfl,by simp⟩,by simp⟩
  | cons l ls ih =>
    obtain ⟨ws,⟨bindings,items⟩,live⟩ := ih
      (fun a mem => seen a (List.mem_cons_of_mem _ mem))
      (fun a mem => replies a (List.mem_cons_of_mem _ mem))
    cases ex : l.exclusive with
    | false => exact ⟨ws,⟨by simp [ex,bindings],items⟩,live⟩
    | true =>
      obtain ⟨_,visible,initial⟩ := seen l List.mem_cons_self
      obtain ⟨w,eq,good,allowed⟩ :=
        (replies l List.mem_cons_self ex).materialize ex visible initial
      refine ⟨w :: ws,⟨by simp [ex,bindings,← eq],?_⟩,?_⟩
      · exact List.forall_mem_cons.mpr ⟨good,items⟩
      · exact List.forall_mem_cons.mpr ⟨allowed,live⟩

theorem Replies.recorded (replies : Replies ls entry out)
    (ok : snapshot s seed ls = some entry) :
    ∃ ws, Recorded ls ws s out ∧ ∀ w ∈ ws, w.part.result.allowed .read = true :=
  collect (snapshot_reads ok).2.2 replies

/-- A local condition on callee replies suffices. No patches, endpoints,
    disjointness facts or successful write-backs are assumed. -/
theorem Replies.finish {p : Mixed.Plan} {saved : Frame} (replies : Replies p.loans entry out)
    (ok : Mixed.prepare s p = some (saved,entry)) (result : Value) :
    ∃ t, Shape saved t ∧
      (∀ l ∈ p.loans, l.exclusive = true → read t l = out l.formal) ∧
      ∀ gs, p.loans.Perm gs → Mixed.finish {p with loans := gs} saved out result =
        some (Mixed.result p t result) := by
  obtain ⟨_,_,_,snap⟩ := Mixed.prepared ok
  obtain ⟨ws,record,live⟩ := replies.recorded snap
  obtain ⟨t,done,reads,fin⟩ := record.finish ok live result
  refine ⟨t,done.shape,?_,fin⟩
  intro l mem ex
  have chosen : l ∈ p.loans.filter Loan.exclusive := List.mem_filter.mpr ⟨mem,ex⟩
  rw [record.bindings] at chosen
  obtain ⟨w,member,rfl⟩ := List.mem_map.mp chosen
  exact reads w member

end Makoto.S1.Loans.Regions
