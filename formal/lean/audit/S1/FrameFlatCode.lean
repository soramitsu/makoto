import FrameCursor

/-! The linear code that toolchain/interp/int_body.mkt makes of a function
    body. A statement takes one cell. A branch adds the target of its other
    side and the jump over it. A loop adds its top with the cell of its
    slot, the test with the exit and the jump back. Targets count from the
    start of the function. -/

namespace NativeProof.Frames.Flat
open TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000

inductive Word where
  | run (a : TStmt)
  | target (t : Nat)
  | top
  | slot
  | test (o : TOp)
  | jump (t : Nat)
  | fin

mutual
  def width : TStmt → Nat
    | .branch _ yes no => 3 + widths yes + widths no
    | .loop h _ b => 6 + widths h + widths b
    | .letv _ _ => 1
    | .assign _ _ => 1
    | .bounds _ _ _ => 1
    | .call _ _ _ => 1
    | .ret _ => 1
  def widths : List TStmt → Nat
    | [] => 0
    | a :: tail => width a + widths tail
end

mutual
  def layout (i : Nat) : TStmt → List Word
    | .branch o yes no =>
      .run (.branch o yes no) :: .target (i+3+widths yes) ::
        (block (i+2) yes ++ .jump (i+3+widths yes+widths no) :: block (i+3+widths yes) no)
    | .loop h o b =>
      .run (.loop h o b) :: .top :: .slot ::
        (block (i+3) h ++ .test o :: .target (i+6+widths h+widths b) ::
          (block (i+5+widths h) b ++ [.jump (i+1)]))
    | .letv d e => [.run (.letv d e)]
    | .assign p o => [.run (.assign p o)]
    | .bounds d o p => [.run (.bounds d o p)]
    | .call d f args => [.run (.call d f args)]
    | .ret o => [.run (.ret o)]
  def block (i : Nat) : List TStmt → List Word
    | [] => []
    | a :: tail => layout i a ++ block (i + width a) tail
end

/-- The interpreter ends every function with a cell that stops it. -/
def code (f : TypedFn) : List Word := block 0 f.body ++ [.fin]

mutual
  theorem size (i : Nat) : (a : TStmt) → (layout i a).length = width a
    | .branch _ yes no => by
      simp only [layout,width,List.length_cons,List.length_append,
        sizes (i+2) yes,sizes (i+3+widths yes) no]
      omega
    | .loop h _ b => by
      simp only [layout,width,List.length_cons,List.length_append,List.length_nil,
        sizes (i+3) h,sizes (i+5+widths h) b]
      omega
    | .letv _ _ => by simp [layout,width]
    | .assign _ _ => by simp [layout,width]
    | .bounds _ _ _ => by simp [layout,width]
    | .call _ _ _ => by simp [layout,width]
    | .ret _ => by simp [layout,width]
  theorem sizes (i : Nat) : (as : List TStmt) → (block i as).length = widths as
    | [] => by simp [block,widths]
    | a :: tail => by
      simp only [block,widths,List.length_append,size i a,sizes (i + width a) tail]
end

/-- The cells `cs` stand at position `i`. -/
def At (c : List Word) (i : Nat) (cs : List Word) : Prop := cs <+: c.drop i

variable {c cs ds : List Word} {i j : Nat} {w : Word}

theorem At.first (h : At c i (w::cs)) : c[i]? = some w := by
  obtain ⟨t,eq⟩ := h
  have := congrArg (fun l : List Word => l[0]?) eq
  simpa [List.getElem?_drop] using this.symm

theorem At.rest (h : At c i (w::cs)) : At c (i+1) cs := by
  obtain ⟨t,eq⟩ := h
  refine ⟨t,?_⟩
  rw [← List.drop_drop,← eq]
  rfl

theorem At.left (h : At c i (cs++ds)) : At c i cs := by
  obtain ⟨t,eq⟩ := h
  exact ⟨ds++t,by rw [← eq,List.append_assoc]⟩

theorem At.right (h : At c i (cs++ds)) : At c (i+cs.length) ds := by
  obtain ⟨t,eq⟩ := h
  refine ⟨t,?_⟩
  rw [← List.drop_drop,← eq,List.append_assoc,List.drop_left]

theorem At.move (h : At c i cs) (same : i = j) : At c j cs := same ▸ h

theorem starts (i : Nat) (a : TStmt) : ∃ tail, layout i a = .run a :: tail := by
  cases a <;> exact ⟨_,by rw [layout]⟩

/-- What a loop leaves at a position. -/
structure Round (c : List Word) (i : Nat) (h : List TStmt) (o : TOp) (b : List TStmt) : Prop where
  top : c[i+1]? = some .top
  head : At c (i+3) (block (i+3) h)
  test : c[i+3+widths h]? = some (.test o)
  leave : c[i+3+widths h+1]? = some (.target (i+6+widths h+widths b))
  body : At c (i+5+widths h) (block (i+5+widths h) b)
  again : c[i+5+widths h+widths b]? = some (.jump (i+1))

theorem round {h b : List TStmt} {o : TOp} (here : At c i (layout i (.loop h o b))) :
    Round c i h o b := by
  rw [layout] at here
  have start := here.rest
  have inner := start.rest.rest
  have after := inner.right
  rw [sizes] at after
  have last := after.rest.rest
  have back := last.right
  rw [sizes] at back
  exact {
    top := start.first
    head := inner.left
    test := after.first
    leave := after.rest.first
    body := last.left.move (by omega)
    again := by
      have eq : i+1+1+1+widths h+1+1+widths b = i+5+widths h+widths b := by omega
      exact eq ▸ back.first }

/-- The two sides of a branch. The first ends in a jump. -/
structure Fork (c : List Word) (i : Nat) (yes no : List TStmt) : Prop where
  other : c[i+1]? = some (.target (i+3+widths yes))
  first : At c (i+2) (block (i+2) yes)
  over : c[i+2+widths yes]? = some (.jump (i+3+widths yes+widths no))
  second : At c (i+3+widths yes) (block (i+3+widths yes) no)

theorem fork {yes no : List TStmt} {o : TOp} (here : At c i (layout i (.branch o yes no))) :
    Fork c i yes no := by
  rw [layout] at here
  have inner := here.rest.rest
  have after := inner.right
  rw [sizes] at after
  exact {
    other := here.rest.first
    first := inner.left
    over := after.first
    second := by
      have eq : i+1+1+widths yes+1 = i+3+widths yes := by omega
      exact eq ▸ after.rest }

/-- The cursors of a frame that stands at a position. A block either runs
    into what follows it or ends in a jump there. -/
inductive Sits (c : List Word) : List Cursor.Cursor → Nat → Prop where
  | done {pc : Nat} (last : c[pc]? = some .fin) : Sits c [] pc
  | fall {stmts : List TStmt} {n pc : Nat} {k : List Cursor.Cursor} (fit : n ≤ stmts.length)
      (here : At c pc (block pc (stmts.drop n)))
      (next : Sits c k (pc + widths (stmts.drop n))) : Sits c (.block stmts n :: k) pc
  | hop {stmts : List TStmt} {n pc t : Nat} {k : List Cursor.Cursor} (fit : n ≤ stmts.length)
      (here : At c pc (block pc (stmts.drop n)))
      (over : c[pc + widths (stmts.drop n)]? = some (.jump t))
      (next : Sits c k t) : Sits c (.block stmts n :: k) pc
  | top {i pc : Nat} {h b : List TStmt} {o : TOp} {k : List Cursor.Cursor}
      (loop : Round c i h o b) (next : Sits c k (i+6+widths h+widths b))
      (pos : pc = i+1) : Sits c (.loop h o b .top :: k) pc
  | head {i pc : Nat} {h b : List TStmt} {o : TOp} {k : List Cursor.Cursor}
      (loop : Round c i h o b) (next : Sits c k (i+6+widths h+widths b))
      (pos : pc = i+3+widths h) : Sits c (.loop h o b .head :: k) pc
  | body {i pc : Nat} {h b : List TStmt} {o : TOp} {k : List Cursor.Cursor}
      (loop : Round c i h o b) (next : Sits c k (i+6+widths h+widths b))
      (pos : pc = i+5+widths h+widths b) : Sits c (.loop h o b .body :: k) pc

theorem entry (f : TypedFn) : Sits (code f) [.block f.body 0] 0 := by
  have whole : At (code f) 0 (block 0 f.body ++ [.fin]) := ⟨[],by simp [code]⟩
  refine .fall (Nat.zero_le _) whole.left (.done ?_)
  have last := whole.right.first
  rw [sizes] at last
  exact last

/-- What stands at the next statement of a block and after it. -/
theorem Sits.next {stmts : List TStmt} {n pc : Nat} {k : List Cursor.Cursor} {a : TStmt}
    (sits : Sits c (.block stmts n :: k) pc) (found : stmts[n]? = some a) :
    At c pc (layout pc a) ∧ Sits c (.block stmts (n+1) :: k) (pc + width a) := by
  have fit : n+1 ≤ stmts.length := (List.getElem?_eq_some_iff.mp found).choose
  have cut := Cursor.suffix found
  cases sits with
  | fall _ here next =>
    rw [cut,block] at here
    rw [cut,widths,← Nat.add_assoc] at next
    have tail := here.right
    rw [size] at tail
    exact ⟨here.left,.fall fit tail next⟩
  | hop _ here over next =>
    rw [cut,block] at here
    rw [cut,widths,← Nat.add_assoc] at over
    have tail := here.right
    rw [size] at tail
    exact ⟨here.left,.hop fit tail over next⟩

run_cmd do
  checkNativeProofAxioms ``size
  checkNativeProofAxioms ``round
  checkNativeProofAxioms ``fork
  checkNativeProofAxioms ``entry
  checkNativeProofAxioms ``Sits.next

end NativeProof.Frames.Flat
