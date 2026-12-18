import LifetimeField
import LifetimeFrame

/-!
For columns zero through six the BL site supplies a new link. The
deallocator may clobber X0 through X18 and LR. After a call, later
loads use the returned memory and the returned X19. Collect actual
pointer arguments, in transfer order, from the calling register.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Lifetime
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1600000
set_option format.width 200

attribute [local irreducible] inspect Image.invoke Image.stubAddress Stack.prologue

private def gate (target dest address : Word) (f : Primitive) (u : CPU)
    (lookup : Option Word) : Option (Return × Word) := do
  let slot ← lookup
  if target = dest ∧ slot = address then
    let z := f u
    if z.pc = u.x 30 then some (z,u.x 0) else none
  else none

def transfer (slide target : Word) (f : Primitive) (u : CPU) :=
  gate target (slide + 0x10003e4ec) (slide + 0x100054100) f u (Image.stubAddress slide)

private def route (slide nextPC : Word) (f : Primitive) (t : CPU)
    (site : Option (Word × Word)) : Option (CPU × List Word) := do
  let (target,lr) ← site
  let (z,p) ← transfer slide target f (link t lr)
  if z.pc = nextPC then some (z.cpu,[p]) else none

private theorem routed {slide target lr nextPC p : Word} {f : Primitive}
    {t : CPU} {site : Option (Word × Word)} {z : Return}
    (dest : site = some (target,lr))
    (ok : transfer slide target f (link t lr) = some (z,p)) (back : z.pc = nextPC) :
    route slide nextPC f t site = some (z.cpu,[p]) := by
  rw [route,dest]
  simp only [Option.bind_eq_bind,Option.bind_some,ok,back,if_true]

attribute [local irreducible] route

def visit (slide : Word) (f : Primitive) (c : Nat) (u : CPU) : Option (CPU × List Word) := do
  let (t,active) ← inspect c u
  if active then
    route slide (slide + Image.pc (8+4*c)) f t (Image.invoke slide c)
  else some (t,[])

def walk (slide : Word) (f : Primitive) (x : Regs) (m : Memory) :
    Nat → Option (CPU × List Word)
  | 0 => do
    let (y,mem) ← Stack.prologue (Image.words.take 4) x m
    return (⟨y,mem⟩,[])
  | c+1 => do
    let (u,ps) ← walk slide f x m c
    let (z,qs) ← visit slide f c u
    return (z,ps ++ qs)

variable {x : Regs} {m : Memory} {v : Vectors} {b : Bases} {c : Nat}
  {u : CPU} {slide : Word} {f : Primitive}

theorem transferred (aligned : slide.toNat % 4096 = 0)
    {sp : Word} (ok : Effect sp u (f u)) :
    transfer slide (slide + 0x10003e4ec) f u = some (f u,u.x 0) := by
  have pass (dest address : Word) :
      gate dest dest address f u (some address) = some (f u,u.x 0) := by
    simp only [gate,Option.bind_eq_bind,Option.bind_some,ok.ret,and_self,if_true]
  exact (congrArg (gate _ _ _ f u) (Image.imported slide aligned)).trans (pass _ _)

theorem visited (h : Input x m v b) (inv : Live x m c u) (hc : c < 7)
    (free : External f (x 31) (owned v b)) (aligned : slide.toNat % 4096 = 0) :
    ∃ z, visit slide f c u = some (z,owners v b [c]) ∧ Live x m (c+1) z := by
  obtain ⟨t,read,field⟩ := checked h inv (by omega)
  rw [visit,read,step]
  by_cases eq : (v c).cap = 0
  · refine ⟨t,?_,field.skip inv⟩
    simp [eq,owners]
  · let lr := slide + Image.pc (8+4*c)
    let a := link t lr
    obtain ⟨bank,mem,ret,ptr⟩ := field.linked lr
    have valid : a.x 0 ∈ owned v b := ptr.symm ▸ field.member (by omega) eq
    have stack : a.x 31 = x 31 - 32 := (bank 31 (.inr rfl)).trans inv.sp
    have ok := free.returns a valid (free.nonnull _ valid) (.inl stack)
    have post := next h inv a (f a) bank mem ok
    have pc : (f a).pc = lr := ok.ret.trans ret
    have arg : a.x 0 = b c := ptr.trans (field.ptr eq)
    refine ⟨(f a).cpu,?_,post⟩
    simp only [Option.bind_eq_bind,Option.bind_some,decide_eq_true eq,if_true,if_neg eq]
    have ran := routed (Image.calls slide hc) (transferred aligned ok) pc
    rw [arg] at ran
    exact ran

theorem walked (h : Input x m v b) (free : External f (x 31) (owned v b))
    (aligned : slide.toNat % 4096 = 0) (bound : c ≤ 7) :
    ∃ z, walk slide f x m c = some (z,owners v b (List.range c)) ∧ Live x m c z := by
  induction c with
  | zero =>
    refine ⟨_,?_,started h⟩
    rw [walk,Stack.setup]
    rfl
  | succ c ih =>
    obtain ⟨u,ran,inv⟩ := ih (by omega)
    obtain ⟨z,called,post⟩ := visited h inv (by omega) free aligned
    refine ⟨z,?_,post⟩
    rw [walk,ran,List.range_succ]
    simp only [Option.bind_eq_bind,Option.bind_some,called,owners,List.filter_append,List.map_append]
    rfl

#print axioms transferred
#print axioms visited
#print axioms walked
end NiuePay.A64.Deferred.Capture.Projection.Lifetime
