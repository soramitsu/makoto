import HostHeapNestedScan
import HostHeapLapSafety

/-! A checked function has an arbitrary accepted block followed by
    one return. Replay the block to a live horizon or that return.
    The horizon is a count of transitions, including uncharged ones. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def check (p : Schema.Program) (f : Func) (direct patience depth : Nat) :
    Option Bound := do
  guard (Calls.declared p f)
  let code ← f.body
  let last ← code.getLast?
  let (u,a) ← scan p f direct patience depth (Static.begin f) code.dropLast
  guard (Across.exit p f u last.kind)
  return a

variable {obs : Obs} {p : Schema.Program} {f : Func} {req : HostBox.Request obs}
    {direct patience depth n : Nat} {a : Bound} {u : Static.St} {c : Config Window}
    {s : Memory obs} {store : Store}

theorem checked (ok : check p f direct patience depth = some a) :
    Calls.declared p f = true ∧
    ∃ code arg site loc u,
      f.body = some (code ++ [⟨.Return arg,site,loc⟩]) ∧
      scan p f direct patience depth (Static.begin f) code = some (u,a) ∧
      Across.exit p f u (.Return arg) = true := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,decl,full,body,⟨op,i,sp⟩,last,u,_,pass,_,exit,rfl⟩ := ok
  obtain ⟨code,rfl⟩ := List.getLast?_eq_some_iff.mp last
  rw [List.dropLast_concat] at pass
  change Across.exit p f u op = true at exit
  cases op <;> try contradiction
  exact ⟨decl,code,_,i,sp,u,body,pass,exit⟩

theorem cutoff {m : Nat} {z : Config Window} {t : Memory obs}
    (ran : path p f req.budget req.oracle m c s z t) (long : n ≤ m) :
    ∃ site ticks, drive machine (HostReserve.engine obs req.oracle) p f req.budget n c s =
      .rejected .limit site ticks := by
  induction ran generalizing n with
  | here =>
    cases Nat.eq_zero_of_le_zero long
    exact ⟨_,_,rfl⟩
  | @more m c z s t d go _ ih =>
    cases n with
    | zero => exact ⟨_,_,rfl⟩
    | succ n =>
      obtain ⟨i,k,cut⟩ := ih (Nat.le_of_succ_le_succ long)
      obtain ⟨effect,valid,running,none⟩ := go
      refine ⟨i,k,?_⟩
      rw [drive]
      simp only [unspent (.inl running),effect,valid,if_true,running,Bool.false_eq_true,if_false,none,cut]
      rfl

theorem returned {xs : Block} {arg : Option Schema.Operand} {site : Nat} {loc : Span}
    (route : Runs (job p f req) (Static.begin f) xs u a)
    (ready : Ready (job p f req) (Static.begin f) s)
    (exit : Across.exit p f u (.Return arg) = true)
    (time : a.work n + 1 ≤ req.budget.steps)
    (capacity : 1 + a.depth ≤ req.budget.depth)
    (stock : a.work n + 1 ≤ s.stock.length) :
    VC.accept true (post p f) (drive machine (HostReserve.engine obs req.oracle) p f
      req.budget n ((job p f req).cfg 0 [.block (machine.start
        (xs ++ [⟨.Return arg,site,loc⟩]))]) s) := by
  let last : Stmt := ⟨.Return arg,site,loc⟩
  obtain ⟨m,tick,k,t,ran,out⟩ := route (k := []) (tick := 0) (rest := [last])
    (n := n) (extra := 1) ready (machine.init (xs ++ [last]))
    capacity ⟨by rw [Nat.zero_add];exact time,stock⟩
  by_cases lo : m < n
  · obtain ⟨x,rfl,place,live,room⟩ := out lo
    -- Lap.finish depends only on the exit state of the scanner.
    let summary : Plan := ⟨u,u,u,u,⟨0,0,0⟩,⟨0,0,0⟩⟩
    obtain ⟨ans,done,_,_,_,value⟩ :=
      Lap.finish (a := summary) (tick := tick) live exit place room.1 (n-(m+1))
    obtain ⟨hist,choices,_,run⟩ := Fork.finish ran done
    rw [show m+(n-(m+1)+1) = n by omega] at run
    change drive machine (HostReserve.engine obs req.oracle) p f req.budget n _ s = _ at run
    rw [run]
    exact value
  obtain ⟨_,_,hit⟩ := cutoff (p := p) (f := f) (n := n) (req := req) ran (Nat.le_of_not_lt lo)
  rw [hit]
  exact ⟨rfl,rfl⟩

#print axioms checked
#print axioms cutoff
#print axioms returned
end Makoto.S1.HostReserve.StaticBox.Lap.Nested
