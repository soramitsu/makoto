import ProjectionTerms

/-! Recover the original binder order, carriers, quantified element facts,
field updates and splice equations from the typed syntax. These families
have distinct source names and no shadowing, so no fallback names are admitted. -/
namespace Makoto.S1.Projection

private def wrap (atom : Bool) (s : String) := if atom then "(" ++ s ++ ")" else s
private def label (right : Bool) := if right then "f_right" else "f_left"

def E.render (bs : List Decl) (atom : Bool) : {k : Kind} → E k → String
  | _,.num n => "(" ++ toString n ++ " : Int)"
  | _,.negSucc n => "(" ++ toString (Int.negSucc n) ++ " : Int)"
  | _,.iv n | _,.pv n | _,.bv n | _,.fv n | _,.ov n => (bs[n]?.map Prod.fst).getD "?"
  | _,.present a => wrap atom ("some " ++ a.render bs true)
  | _,.isSome a => wrap atom ("Option.isSome " ++ a.render bs true)
  | _,.payload a b => wrap atom ("match " ++ a.render bs true ++
      " with | some b0_b => (b0_b = " ++ b.render bs true ++ ") | none => True")
  | _,.flag b => toString b
  | _,.flagLt a b => wrap atom ("decide (" ++ a.render bs true ++ " < " ++ b.render bs true ++ ")")
  | _,.flagGt a b => wrap atom ("decide (" ++ a.render bs true ++ " > " ++ b.render bs true ++ ")")
  | _,.flagLe a b => wrap atom ("decide (" ++ a.render bs true ++ " ≤ " ++ b.render bs true ++ ")")
  | _,.flagGe a b => wrap atom ("decide (" ++ a.render bs true ++ " ≥ " ++ b.render bs true ++ ")")
  | _,.flagIntEq a b => wrap atom ("decide (" ++ a.render bs true ++ " = " ++ b.render bs true ++ ")")
  | _,.flagIntNe a b => wrap atom ("decide (" ++ a.render bs true ++ " ≠ " ++ b.render bs true ++ ")")
  | _,.bnot a => wrap atom ("!" ++ a.render bs true)
  | _,.mul a b => wrap atom (a.render bs true ++ " * " ++ b.render bs true)
  | _,.bound => "w0"
  | _,.field a r => a.render bs true ++ "." ++ label r
  | _,.put a r v => "({ " ++ a.render bs true ++ " with " ++ label r ++ " := " ++ v.render bs false ++ " })"
  | _,.len a => wrap atom ("Makoto.Seq.len " ++ a.render bs true)
  | _,.get a i => wrap atom ("Makoto.Seq.get " ++ a.render bs true ++ " " ++ i.render bs true)
  | _,.update a i v => wrap atom ("Makoto.Seq.update " ++ a.render bs true ++
      " " ++ i.render bs true ++ " " ++ v.render bs true)
  | _,.listSet a i v => wrap atom ("Makoto.V2.list_set " ++ a.render bs true ++
      " " ++ i.render bs true ++ " " ++ v.render bs true)
  | _,.slice a i j => wrap atom ("Makoto.V2.list_slice " ++ a.render bs true ++
      " " ++ i.render bs true ++ " " ++ j.render bs true)
  | _,.splice a i j v => wrap atom ("Makoto.V2.list_splice " ++ a.render bs true ++
      " " ++ i.render bs true ++ " " ++ j.render bs true ++ " " ++ v.render bs true)
  | _,.sub a b => wrap atom (a.render bs true ++ " - " ++ b.render bs true)
  | _,.add a b => wrap atom (a.render bs true ++ " + " ++ b.render bs true)
  | _,.ne a b => wrap atom (a.render bs true ++ " ≠ " ++ b.render bs true)
  | _,.eq a b | _,.bytesEq a b | _,.pairEq a b | _,.flagEq a b | _,.optEq a b =>
      wrap atom (a.render bs true ++ " = " ++ b.render bs true)
  | _,.lt a b => wrap atom (a.render bs true ++ " < " ++ b.render bs true)
  | _,.le a b => wrap atom (a.render bs true ++ " ≤ " ++ b.render bs true)
  | _,.gt a b => wrap atom (a.render bs true ++ " > " ++ b.render bs true)
  | _,.and a b => wrap atom (a.render bs true ++ " ∧ " ++ b.render bs true)
  | _,.or a b => wrap atom (a.render bs true ++ " ∨ " ++ b.render bs true)
  | _,.imp a b => wrap atom (a.render bs true ++ " → " ++ b.render bs true)
  | _,.every x => wrap atom ("∀ w0 : Int, " ++ x.render bs false)
  | _,.tdiv a b => wrap atom ("Int.tdiv " ++ a.render bs true ++ " " ++ b.render bs true)
  | _,.tmod a b => wrap atom ("Int.tmod " ++ a.render bs true ++ " " ++ b.render bs true)
  | _,.pnot a => wrap atom ("¬" ++ a.render bs true)

def Kind.render : Kind → String
  | .int => "Int"
  | .pair => "MakotoPkg.m_main.T_Pair"
  | .flag => "Bool"
  | .opt => "Option Int"
  | .bytes => "List Int"
  | .prop => "Prop"

def Row.lines (r : Row) : List String :=
  let args := r.vars.map fun (n,k) => " (" ++ n ++ " : " ++ k.render ++ ")"
  let hs := r.hyps.zipIdx.map fun (t,j) =>
    "  (h" ++ toString (j+1) ++ " : " ++ t.render r.vars false ++ ") →\n"
  ("∀" ++ String.join args ++ ",\n") :: hs ++ ["  " ++ r.claim.render r.vars false]

def Row.checked (r : Row) (signed : Bool := false) : Bool :=
  let ns := r.vars.map Prod.fst
  decide ns.Nodup && !ns.contains "w0" && !ns.contains "b0_b" &&
  r.hyps.all (fun t => t.scoped r.vars false signed) && r.claim.scoped r.vars false signed

structure Inventory where
  rules : Nat
  rows : List Row
  statements : List (List String)

def Inventory.checked (v : Inventory) (signed : Bool := false) : Bool :=
  v.rules == 2 && decide (v.rows.map Row.id).Nodup && v.rows.all (fun r => r.checked signed) &&
  v.statements == v.rows.map Row.lines

theorem Inventory.printed {v : Inventory} {signed : Bool} (ok : v.checked signed = true) :
    v.statements = v.rows.map Row.lines := by
  simp only [checked,Bool.and_eq_true,beq_iff_eq] at ok
  exact ok.2

theorem bad_binders :
    E.scoped [("a",.pair)] false false (.iv 0) = false ∧
    E.scoped [("a",.bytes)] false false (.bv 1) = false ∧
    E.scoped [] false false .bound = false ∧
    E.scoped [] false false (.every (.every (.lt .bound (.num 1)))) = false := by decide

end Makoto.S1.Projection
