import HostHeapRecurRise

/-! At the outer return there is no saved caller. The actual entry
    value is zero and the store holds no outstanding owners. All charged
    steps and allocation draws are counted before publishing the answer. -/
namespace Makoto.S1.HostReserve.VC.Recur
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

open Count (num ty resultTy Pool site readNum readBit writeSlot fitsNum numberLive free grantValue)


variable {j : Job} {h : Header} {s : Scope} {r u : Pool} {i id t cost : Nat}
    {finish : Point → Prop} {ids : List Nat}

def answer (ticks last : Nat) : VC.Goal Window :=
  fun c s v => v = num 0 ∧ c.ticks = ticks ∧ s.next = last

theorem rootReply (ok : Layout j.p j.f h) (root : s.saved = [])
    (grant : Bool) (x : Machine.Choice j.obs) :
    site j.p (completed s h r i) (retOp i) grant x =
      .ok {data := completed s h r i,result := some (num 0)} := by
  apply Count.plain _ _ _ _ rfl
  · cases i <;> rfl
  · cases i <;> rfl
  · cases i <;> rfl
  · rw [readResult ok]
    cases i <;> simp [Calls.answer,completed,tested,Scope.state,root]

theorem finished (ok : Layout j.p j.f h) (root : s.saved = []) :
    Calls.finish j.p (completed s h r i).calls (num 0) = true := by
  cases i <;>
    simp [Calls.finish,completed,tested,Scope.state,root,ok.index,ok.ret,
      num,number,bit,Calls.seen,Full.Value.live,Full.Value.every,filled,
      Full.empty,Full.Value.owners,Full.Kind.owns,ty,fits] <;> rfl

theorem finishAt (ok : Layout j.p j.f h) (bound : i < 2^64)
    (root : s.saved = []) (first : s.frames = []) (room : t < j.b.steps)
    (post : j.post = answer (t+1) r.cursor) :
    j.runs (cost+1) (stop h s t r i) := by
  obtain ⟨w,k,y,pos,loc,stack,found⟩ := ending h i
  let c := s.cfg h t (h.atEnd i)
  have available : spent machine j.b c = false := by simp [spent,c,Scope.cfg,stack,found,room]
  have control : Raw.step machine j.p j.b {} c =
      ⟨.ret,.returned,s.cfg h (t+1) (.block y::k)⟩ := by
    have ret : Raw.plan j.p {} ⟨retOp i,pos,loc⟩ = .ret := by cases i <;> rfl
    have enough : ¬t+1 > j.b.steps := Nat.not_lt.mpr room
    simp only [Raw.step,Raw.dispatch,c,Scope.cfg,stack,found,Raw.fetch,
      Bool.and_false,Bool.false_eq_true,ite_false,enough,ret,Raw.act,first]
  change VC.generate machine j.p j.f j.obs j.b false j.post (cost+1) c (completed s h r i)
  rw [VC.generate,VC.step,if_neg (by rw [available];decide)]
  intro grant x
  change VC.follow machine j.p j.b false j.post _ c
    (select (operation machine j.p j.f (completed s h r i) (h.atEnd i)) grant x)
  rw [stack]
  simp only [select,operation,effectAt,found]
  have reply := rootReply (r := r) (i := i) ok root grant x
  change VC.follow machine j.p j.b false j.post _ c
    (site j.p (completed s h r i) (retOp i) grant x)
  rw [reply]
  have valid : s.Valid j.p := by simp [Scope.Valid,root]
  simp only [VC.follow,control]
  refine ⟨endShape ok valid bound,finished ok root,?_⟩
  rw [post]
  exact ⟨rfl,rfl,by cases i <;> rfl⟩

theorem execute (ok : Layout j.p j.f h) (bound : i < 2^64)
    (root : s.saved = []) (first : s.frames = [])
    (stock : i ≤ r.stock.length) (space : i ≤ s.room)
    (enough : 7*i+4 ≤ cost) (time : 7*i+3 ≤ j.b.steps) (depth : i < j.b.depth)
    (post : j.post = answer (7*i+3) (r.cursor+i)) :
    j.runs cost (start h s 0 r i) := by
  let a : Work j := ⟨s,r,0,i,by simp [Scope.Valid,root],bound,space,stock,by omega,
    by simpa [first] using depth⟩
  rw [show cost = (cost-(7*i+4)+1) + a.cost by change cost = _ + (7*i+3);omega]
  apply countdown ok a
  rintro _ ⟨u,draws,rfl⟩
  change u.cursor = r.cursor+i at draws
  apply finishAt ok bound root first
  · change 0+7*i+2 < _
    omega
  · rw [draws,post]
    simp [a]

#print axioms rootReply
#print axioms finished
#print axioms finishAt
#print axioms execute

end Makoto.S1.HostReserve.VC.Recur
