import DataStreamDriver

/-! The checker gives exact success conditions and a concrete answer.
    It is unnecessary to assume either termination or a particular
    execution of the checked program. -/
namespace Makoto.S1.Raw.Full.Calls.Series
open Schema Goal
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4600000

def Plan.cost (q : Plan) : Nat := q.slots.length+1

def Plan.paid (q : Plan) (b : Budget) (n : Nat) : Prop :=
  0 < b.depth ∧ q.cost ≤ b.steps ∧ q.cost ≤ n

def Plan.expected (q : Plan) (input : Oracle) : Value :=
  byteValue (input (q.slots.idxOf q.result))

structure Answered (p : Schema.Program) (q : Plan) (b : Budget)
    (n : Nat) (input : Oracle) (out : Good) : Prop where
  ensured : Calls.Ensures p q.fid [] b n out input
  value : out.value = q.expected input
  ticks : out.state.ticks = q.cost
  suffix : out.memory.input = after input q.slots.length
  slots : ∀ k ∈ q.slots, out.memory.live.store.locals[k]? =
    some (byteValue (input (q.slots.idxOf k)))
  other : ∀ i, i ∉ q.slots → i < out.memory.live.store.locals.length →
    out.memory.live.store.locals[i]? = some empty
  frames : out.history.length = q.cost
  choices : out.choices = List.replicate q.cost {}
  saved : out.memory.saved = []
  room : out.memory.room = b.depth-1
  retired : out.memory.live.store.retired = []

variable {p : Schema.Program} {bytes : List UInt8} {q : Plan} {f : Func}
  {b : Budget} {n : Nat} {input : Oracle} {out : Good}

theorem size (xs : List Value) (input : Oracle) (slots : List Nat) :
    (fill xs input slots).length = xs.length := by
  induction slots generalizing xs input with
  | nil => rfl
  | cons j js ih => rw [fill,ih,List.length_set]

theorem execution (ok : Checked bytes p q) (b : Budget) (n : Nat) (input : Oracle) :
    (q.paid b n ∧ ∃ out, streamedEntry bytes q.fid [] b n input = .success out ∧
      Answered p q b n input out) ∨
    (¬ q.paid b n ∧ ∃ site ticks,
      streamedEntry bytes q.fid [] b n input = .rejected .limit site ticks) := by
  obtain ⟨fn,code,idx,body,args,_,ret,_,_,seq⟩ := ok.body
  rw [streamedEntry,ok.read]
  dsimp only
  by_cases depth : 0 < b.depth
  · have admitted : Static.Admissible p fn [] := by constructor <;> simp [args]
    have init : prepare p fn [] = some ⟨vacant fn,[],[]⟩ := by
      simpa [vacant] using ready (checkedAll ok.calls q.fid fn idx (by simp [body])) admitted
    have pos : machine.rest (machine.start code) = code := machine.init code
    have bounds : ∀ i ∈ q.slots, i < (vacant fn).length := by
      simpa [vacant] using seq.bounded
    have value : (fill (vacant fn) input q.slots)[q.result]? =
        some (byteValue (input (q.slots.idxOf q.result))) :=
      installed ok.distinct bounds ok.present
    have run := executes (tick := 0) (n := n) seq idx ret depth (fresh p fn) pos value
    have frame : boot fn q.fid ⟨vacant fn,[],[]⟩ b input =
        state q.fid (vacant fn) input b := by
      simp [boot,state,args,viewsOf,loansOf,mutsOf,params]
    have start : enter p q.fid [] b n input = drive machine Calls.engine p fn b n
        (cursor q.fid (machine.start code) 0) (state q.fid (vacant fn) input b) := by
      simp [enter,Nat.ne_of_gt depth,idx,beginAt,body,init,frame,cursor,Raw.start]
    rw [← start] at run
    have cost : enough b 0 n q.slots.length ↔ q.paid b n := by
      simp [enough,Plan.paid,Plan.cost]
    cases ran : enter p q.fid [] b n input with
    | rejected why site ticks =>
      rw [ran,report] at run
      obtain ⟨short,rfl⟩ := run
      exact .inr ⟨fun paid => short (cost.mpr paid),site,ticks,rfl⟩
    | success out =>
      rw [ran,report] at run
      obtain ⟨paid,result,ticks,final,frames,choices⟩ := run
      refine .inl ⟨cost.mp paid,out,rfl,ensured ran,result,by simpa [Plan.cost] using ticks,
        ?_,?_,?_,frames,choices,?_,?_,?_⟩
      · rw [final]
        rfl
      · intro k mem
        rw [final]
        exact installed ok.distinct bounds mem
      · intro i away short
        simp only [final,state,size,vacant,List.length_replicate] at short
        rw [final]
        change (fill _ _ _)[i]? = _
        rw [unchanged away,vacant,List.getElem?_replicate,if_pos short]
      all_goals rw [final]; rfl
  · exact .inr ⟨fun paid => depth paid.1,0,0,by rw [enter,if_pos (by omega)]⟩

theorem complete (ok : verify bytes = some (p,q)) (paid : q.paid b n) (input : Oracle) :
    ∃ out, streamedEntry bytes q.fid [] b n input = .success out ∧
      Answered p q b n input out :=
  ((execution (checked ok) b n input).resolve_right fun bad => bad.1 paid).2

theorem cutoff (ok : verify bytes = some (p,q)) (short : ¬ q.paid b n) (input : Oracle) :
    ∃ site ticks, streamedEntry bytes q.fid [] b n input = .rejected .limit site ticks :=
  ((execution (checked ok) b n input).resolve_left fun good => short good.1).2

#print axioms execution
#print axioms complete
#print axioms cutoff
end Makoto.S1.Raw.Full.Calls.Series
