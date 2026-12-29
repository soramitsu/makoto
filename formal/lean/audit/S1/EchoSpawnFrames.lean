import HostSpawnProgress
import EchoParentSpawn

/-! The site's two clones populate precisely the frame consumed by
    the generic dispatcher. Recover the same request as the service
    proof for every well-formed pair of cells, socket and parent id. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoParent
open EchoShared HostSpawn HostSpawn.Decoded Raw.Full.Goal SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def Cells.cloned (c : Cells) (x y : Int) : Snapshot :=
  let q := c.parent x y
  ⟨setSlot (setSlot q.slots 32 (some (wrapped c.mu))) 34 (some (wrapped c.atom)),q.grants⟩

def captures : List Schema.Operand := [.Copy 27,.Move 32,.Move 34,.Copy 21]

variable {c : Cells} {x y : Int} {p : Schema.Program} {f : Schema.Func} {s : Raw.Full.Store}

theorem Fork.clonedArgs (ok : Fork p c x y s) (o : Heap.Oracle) (n : Nat) :
    ∃ u, putCopy o n 12 31 32 (c.parent x y).slots = some (n,u) ∧
    putCopy o n 17 33 34 u = some (n,(c.cloned x y).slots) ∧
    S1.operands (c.cloned x y).slots [.copy 27,.move 32,.move 34,.copy 21] =
      some (values c.mu c.atom x y,(c.parent x y).slots) := by
  let q := c.parent x y
  let u := setSlot q.slots 32 (some (wrapped c.mu))
  have one : putCopy o n 12 31 32 q.slots = some (n,u) := putCopyOk (h := c.mu) rfl rfl rfl o n
  have two : putCopy o n 17 33 34 u = some (n,(c.cloned x y).slots) :=
    putCopyOk (h := c.atom) rfl rfl rfl o n
  refine ⟨u,one,two,?_⟩
  have read : cloneArgs q.slots o n = some (n,values c.mu c.atom x y,q.slots) :=
    (EchoSpawn.window ok.ready.1 o n).2.2.1
  simp only [cloneArgs,one,two,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at read
  obtain ⟨⟨xs,t⟩,h,_,rfl,rfl⟩ := read
  exact h

theorem Fork.kinds (ok : Fork p c x y s) (atFn : p.fns[10]? = some f) :
    tyOf f (.Copy 27) = some (.Int .I64) ∧ tyOf f (.Move 32) = some (.Shared mutex) ∧
    tyOf f (.Move 34) = some (.Shared atomic) ∧ tyOf f (.Copy 21) = some (.Int .U64) := by
  have sel := of_decide_eq_true (Bool.and_eq_true_iff.mp (EchoSpawn.checked.mp ok.ready.1).1).2
  simp only [extract,atFn,Option.bind_eq_bind,Option.bind_eq_some_iff,Raw.Full.Static.guarded,
    Option.some.injEq] at sel
  obtain ⟨_,_,_,rfl,_,types,_⟩ := sel
  have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp types).2
  have entry (i : Nat) (t : Schema.Ty) (h : (f.locals[i]?).any
      (fun d => !d.ghost && decide (d.ty = t)) = true) : (f.locals[i]?).map (·.ty) = some t := by
    cases e : f.locals[i]? <;> simp [e] at h ⊢
    exact h.2
  exact ⟨entry 27 _ (all (27,.Int .I64) (by simp)),
    entry 32 _ (all (32,.Shared mutex) (by simp)),entry 34 _ (all (34,.Shared atomic) (by simp)),
    entry 21 _ (all (21,.Int .U64) (by simp))⟩

theorem Fork.granted (ok : Fork p c x y s) (atFn : p.fns[10]? = some f) :
    grants f (c.cloned x y).grants.cells captures (values c.mu c.atom x y) =
      some [c.mu,c.atom] := by
  obtain ⟨conn,left,right,wake⟩ := ok.kinds atFn
  have signed := signedSocket ok.signed
  have fits := (EchoSpawn.checked.mp ok.ready.1).2.2.2.2.1.2
  change Ty.u64.Fits y at fits
  have mu : [c.mu,c.atom].find? (cell (wrapped c.mu) (.Shared mutex)) = some c.mu := by
    simp [Cells.mu,mutexHandle,SharedCells.wrapped,SharedCells.raw,cell,mutex]
  have atom : [c.mu,c.atom].find? (cell (wrapped c.atom) (.Shared atomic)) = some c.atom := by
    simp [Cells.mu,Cells.atom,mutexHandle,counter,SharedCells.wrapped,SharedCells.raw,cell,atomic]
  change grants f [c.mu,c.atom] _ _ = _
  have i : integer (.Int .I64) (Value.num .i64 x) = true := by
    simp [integer,Value.num,Decoded.scalar,signed]
  have u : integer (.Int .U64) (Value.num .u64 y) = true := by
    simp [integer,Value.num,Decoded.scalar,fits]
  simp [captures,values,grants,conn,left,right,wake,mu,atom,i,u,guard]

theorem Fork.dispatch (ok : Fork p c x y s) (atFn : p.fns[10]? = some f) :
    Decoded.request f (c.cloned x y) 35 14 captures =
      some (EchoSpawn.request (c.parent x y) (c.args x y)) := by
  obtain ⟨_,_,_,read⟩ := ok.clonedArgs (fun _ => false) 0
  have get : translateAll captures = some [.copy 27,.move 32,.move 34,.copy 21] := rfl
  have slots : (fun i : Nat => (values c.mu c.atom x y)[i]?) =
      EchoShared.child c.mu c.atom x y := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | k+4 => simp [EchoShared.child,List.getElem?_eq_none (show (values c.mu c.atom x y).length ≤ k+4 from
        by simp [values])]
  have yes := (EchoSpawn.checked.mp ok.ready.1).2.2.2.2.2
  have accepted : HostSpawn.accepts (c.cloned x y) (EchoSpawn.request (c.parent x y) (c.args x y)) = true := yes
  simp only [Decoded.request,get,Option.bind_eq_bind,Option.bind_some,read,ok.granted atFn,slots]
  change (do guard (HostSpawn.accepts (c.cloned x y) (EchoSpawn.request (c.parent x y) (c.args x y)))
             pure (EchoSpawn.request (c.parent x y) (c.args x y)) : Option HostSpawn.Request) = _
  simp [accepted,guard]

theorem Fork.agrees {n : Nat} {vers : List Nat} {σ : Sym} {out : Out}
    (ok : Fork p c x y s) (atFn : p.fns[10]? = some f)
    (generated : Raw.Full.ThreadQuestions.spawn p f n vers σ 35 14 captures = some out) :
    ∃ code loop h cond inv dec body flag stmt,
      f.body = some code ∧ code[21]? = some loop ∧
      loop.kind = .While h cond inv dec body flag ∧ body[14]? = some stmt ∧ stmt.site = 54 ∧
      stmt.kind = .Spawn 35 14 captures ∧
      Decoded.check p f n vers σ (c.cloned x y) stmt.kind =
        some (EchoSpawn.request (c.parent x y) (c.args x y),out) := by
  obtain ⟨body,g,code,loop,h,cond,inv,dec,flag,sp,hit,entry,off,shape,site⟩ :=
    EchoSpawn.located ok.ready.1
  cases Option.some.inj (hit.symm.trans atFn)
  refine ⟨code,loop,h,cond,inv,dec,body,flag,EchoSpawn.command sp,entry,off,shape,site,rfl,rfl,?_⟩
  change Decoded.check _ _ _ _ _ _ (.Spawn 35 14 captures) = _
  simp [Decoded.check,generated,ok.dispatch atFn]

#print axioms Fork.agrees

end Makoto.S1.HostLive.StaticFlow.EchoParent
