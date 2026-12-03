import Saniwa.Admission
import Lean.PrivateName
import Lean.Util.Path

namespace Saniwa
open Lean

/-- All three directories are selected by the Rust toolchain. Never consult
    LEAN_PATH, the working directory, a Lake configuration or package plugins. -/
def importBase (kernel support generated : System.FilePath) : IO Environment := do
  searchPathRef.set [kernel, support, generated]
  importModules #[{ module := `MakotoPkg.Goals }] {} (trustLevel := 0)
    (plugins := #[]) (loadExts := false) (level := .private)

def checkImports (env : Environment) : Except String Unit := do
  for n in [`Makoto.Prelude, `Makoto.Proof.Termination, `MakotoPkg.Defs, `MakotoPkg.Goals] do
    unless (env.getModuleIdx? n).isSome do throw "incomplete replay base"
  for n in env.allImportedModuleNames do
    if [`Init, `Std, `Lean].any (·.isPrefixOf n) then continue
    unless [`Makoto.Prelude, `Makoto.Proof.Termination, `MakotoPkg.Defs, `MakotoPkg.Goals].contains n do
      throw "unapproved module in replay base"
  if env.constants.fold (fun found n _ => found || (`_saniwa).isPrefixOf n) false then
    throw "base contains a name in the reserved evidence namespace"

private abbrev Expected := NameMap String

private def expectedRoots (j : Json) : Except String Expected := do
  let mut roots := {}
  for item in ← j.getArr? do
    let #[.str n, .str k] := (← item.getArr?) | throw "invalid definitions manifest"
    let name := n.toName
    unless (`MakotoPkg).isPrefixOf name && (k == "induct" || k == "def") do
      throw "invalid expected generated declaration"
    if roots.contains name then throw "duplicate expected declaration"
    roots := roots.insert name k
  return roots

private def checkRoot (env : Environment) (moduleName n : Name) (kind : String) : Except String Unit := do
  let some c := env.toKernelEnv.find? n | throw "expected generated declaration is missing"
  unless env.getModuleIdx? moduleName == env.getModuleIdxFor? n do throw "declaration in wrong module"
  match c, kind with
  | .defnInfo v, "def" => unless v.safety == .safe do throw "generated definition must be safe"
  | .inductInfo v, "induct" => if v.isUnsafe then throw "generated type must be safe"
  | _, _ => throw "unexpected generated declaration kind"

/-- The compiler invents the name of an unnamed instance. Check its type head
    and the exact local inductive it implements before treating it as a root. -/
private def generatedInstance (c : ConstantInfo) (roots : Expected) : Bool := Id.run do
  let .defnInfo v := c | return false
  let .str scope last := v.name | return false
  let (cls, args) := v.type.getAppFnArgs
  let #[arg] := args | return false
  let some carrier := arg.constName? | return false
  let .str _ typeName := carrier | return false
  if roots.find? carrier != some "induct" then return false
  unless scope == carrier.getPrefix || (cls == `Inhabited && scope == `MakotoPkg) do return false
  let instanceStem := if cls == `Inhabited then "instInhabited" else
    if cls == `DecidableEq then "instDecidableEq" else ""
  if instanceStem.isEmpty then return false
  let stem := instanceStem ++ typeName
  return last == stem || (last.startsWith (stem ++ "_") && (last.drop (stem.length+1)).toString.toNat?.isSome)

private def numbered (s prefix' : String) : Bool :=
  s.startsWith prefix' && (s.drop prefix'.length).toString.toNat?.isSome

private def helperName (n : Name) : Bool := Id.run do
  let .str _ last := n | return false
  if ["_proof_", "match_", "eq_", "_sizeOf_"].any (numbered last ·) then return true
  return ["_f", "_sunfold", "_unsafe_rec", "_unary", "_arg_pusher", "splitter", "decEq", "eq_def",
          "eq_unfold", "rec", "recOn", "casesOn", "below", "brecOn", "noConfusion", "noConfusionType",
          "ctorIdx", "toCtorIdx", "ctorElim", "ctorElimType", "ofNat", "ofNat_ctorIdx",
          "_sizeOf_inst", "_flat_ctor", "sizeOf_spec", "elim", "inj", "injEq"].contains last

private def generatedFamily (env : Environment) (roots : Expected) : Name → Bool
  | .anonymous => false
  | .num _ _ => false
  | n@(.str parent last) =>
    if roots.contains n then true
    else if (env.toKernelEnv.find? n).any (fun c => c matches .ctorInfo _) then
      roots.find? parent == some "induct" && (last == "mk" || last.startsWith "v_")
    else if last.startsWith "f_" then roots.find? parent == some "induct"
    else helperName n && generatedFamily env roots parent

/-- Lean.Elab.WF.mkMatchArgPusher realizes this theorem in the *current*
    module, under the imported PSigma matcher. A packed recursive function's
    unfolding equation references it. Match the actual private internal name,
    declaration kind, and originating equation; a general PSigma namespace
    exception would also admit unrelated declarations. -/
private def packedMatcherHelper : Name :=
  mkPrivateNameCore `MakotoPkg.Defs `PSigma.casesOn._arg_pusher

private def equationUsesPackedHelper (env : Environment) (expected : Expected) (n : Name) : Bool :=
  match n with
  | .str (.str primary "_unary") "eq_def" =>
    expected.find? primary == some "def" &&
      match env.toKernelEnv.find? n with
      | some (.thmInfo eqn) => eqn.value.foldConsts false (fun c seen => seen || c == packedMatcherHelper)
      | _ => false
  | _ => false

private def checkAuxiliaryKind (env : Environment) (info : ConstantInfo) (roots : Expected) :
    Except String Unit := do
  -- The source inventory supplies primary names. Check the pinned compiler's
  -- generated families too: a primary declaration cannot shelter arbitrary
  -- new names under its prefix.
  let n := privateToUserName info.name
  unless generatedFamily env roots n do throw "unexpected generated declaration name"
  match info with
  | .defnInfo _ | .thmInfo _ => pure ()
  | .inductInfo _ => unless roots.find? n == some "induct" do throw "unexpected inductive type"
  | .ctorInfo v => unless roots.find? v.induct == some "induct" do throw "unexpected constructor"
  | .recInfo v =>
    let named := n == ((v.all.head?.getD .anonymous) ++ `rec)
    unless named && v.all.all (fun parent => roots.find? parent == some "induct") do
      throw "unexpected recursor"
  | _ => throw "unexpected generated declaration kind"

private def generatedNames (env : Environment) (moduleName : Name) : Except String (Array Name) := do
  let some idx := env.getModuleIdx? moduleName | throw "generated module missing"
  -- Query the final private kernel environment, which holds the full values.
  return (env.constants.fold (fun a n _ =>
    if env.getModuleIdxFor? n == some idx then a.push n else a) #[]).qsort Name.lt

def auditBase (env : Environment) (count : Nat) (manifest : Json) : IO Verdict := do
  let .ok expected := expectedRoots manifest | return .rejected "invalid definitions manifest"
  let mut checkedRoots := #[]
  let mut compilerRecs := #[]
  for mod in [`MakotoPkg.Defs, `MakotoPkg.Goals] do
    let .ok names := generatedNames env mod | return .rejected "generated module missing"
    let mut roots := if mod == `MakotoPkg.Defs then expected else {}
    if mod == `MakotoPkg.Goals then
      if count > names.size then return .rejected "missing generated goal"
      for i in [0:count] do
        let g := goalName (i+1)
        unless goalShape env g do return .rejected "goal must be a closed definition of Prop"
        roots := roots.insert g "def"
    for (n, kind) in roots do
      if let .error why := checkRoot env mod n kind then return .rejected why
    for n in names do
      let some c := env.toKernelEnv.find? n | return .rejected "missing generated declaration"
      if generatedInstance c expected && mod == `MakotoPkg.Defs then roots := roots.insert n "def"
    let permitsPackedHelper := mod == `MakotoPkg.Defs && (env.toKernelEnv.find? packedMatcherHelper).isSome &&
      names.any (equationUsesPackedHelper env expected)
    for n in names do
      let some c := env.toKernelEnv.find? n | return .rejected "missing generated declaration"
      if !(permitsPackedHelper && n == packedMatcherHelper && (c matches .thmInfo _)) then
        if let .error why := checkAuxiliaryKind env c roots then return .rejected why
      let closed := fun (e : Expr) => !e.hasMVar && !e.hasFVar && !e.hasLooseBVars
      unless closed c.type && (c.value? (allowOpaque := true)).all closed do
        return .rejected "open generated declaration"
      -- The 4.30 compiler emits a non-total companion for recursive definitions.
      -- It must be a compiler-generated companion of a safe definition.
      -- It is never admitted as a replay dependency: screen rejects it.
      if let .str parent "_unsafe_rec" := n then
        if c.isPartial && env.isSafeDefinition parent then
          compilerRecs := compilerRecs.push n
          continue
      checkedRoots := checkedRoots.push n
  if let .error why := screen env checkedRoots then return .rejected why
  for n in compilerRecs do
    let axs ← (collectAxioms (m := CoreM) n).toIO'
      { fileName := "<generated>", fileMap := default } { env := env }
    unless axs.all admittedAxiom do return .rejected "unadmitted logical assumption in compiler companion"
  return .accepted #[]

end Saniwa
