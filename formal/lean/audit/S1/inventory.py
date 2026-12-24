"""Check Core constructor names and the heap contract inventory for drift.

The reviewed inventories include families outside the executable Lean models.
Constructors in EXCLUDED have no counterpart in the Lean syntax either. The
reader refuses a Core program that uses one.
Name agreement does not check field types, lowering, or contract meanings.
"""

import argparse
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / "crates/makoto-core/src"

# The targets name model primitives. For Ghost this only checks the assertion
# form. Switch and While are derived operations in Control.
STATEMENTS = {
    "Let": "Local.bind", "BoundsCheck": "Local.bounds", "Assign": "Local.assign",
    "Call": "Code.call", "If": "Code.branch", "Switch": "Code.switch",
    "While": "Code.whileDo", "Return": "Code.ret", "Unreachable": "Code.abort",
    "Ghost": "Code.check", "Break": "Code.brk", "Continue": "Code.cont",
    "VariantCheck": "Local.variant", "RangeCheck": "Local.range", "Drop": "Local.drop",
    "Spawn": "Action.spawn", "WithLock": "Action.withLock",
}
ENUMS = {
    "ParamMode": "Value Ref RefMut Ghost",
    "Effect": "Io Alloc Fs Net Time Rand Env Thread",
    "Intrinsic": ("PrintInt PrintUint PrintBool PrintStr Println ReadByte PrintBytes EprintBytes Host Heap Sync "
                 "PrintBigInt PrintBigUint"),
    "StmtKind": " ".join(STATEMENTS),
    "Pattern": "Some None Variant Int Bool Wildcard Bind",
    "Callee": "Fn",
    "Rvalue": "Use Coerce Unary Binary Cast Load Len Struct Array Repeat Some None Variant Tag Unbox Unpack",
    "UnOp": "Neg Not BitNot",
    "BinOp": "Add Sub Mul AddWrap SubWrap MulWrap Div Rem Shl ShlWrap Shr BitAnd BitOr BitXor Eq Ne Lt Le Gt Ge",
    "Operand": "Copy Move Const",
    "ConstVal": "Unit Bool Int Bytes BigInt",
    "Proj": "Field Index Deref Variant Range",
    "Arg": "Value Shared Mut Scratch Const",
    "GhostKind": "Assert AssertBy AssertForall Assume Let LemmaCall If Match",
    "Hint": "Auto Arith Bits Compute Unfold",
    "IntTy": "U8 U16 U32 U64 Usize I8 I16 I32 I64 U128 I128",
    "Ty": ("Unit Bool Int Array Slice Option Struct Enum Refined MathInt MathNat Seq "
           "Box Vec Shared Mutex Atomic Task MathMap MathSet BigInt BigUint"),
    "SpecKind": ("Local Bound SelfValue Result Old Int Bool Unit IntMin IntMax Lift Coerce Not Neg "
                 "Binary Machine BigBits Field View SeqLen SeqIndex SeqUpdate SeqSubrange SeqPush SeqConcat "
                 "SeqEmpty SeqLit Call If Match Let Forall Exists Struct Array Repeat Some None "
                 "Variant MapEmpty MapInsert MapRemove MapGet MapDom SetEmpty SetInsert SetRemove "
                 "SetContains SetLen Tag Capacity"),
    "SpecBinOp": "Add Sub Mul Div Mod Eq Ne Lt Le Gt Ge And Or Implies Iff",
    "MachineOp": "Cast CastWrap BitAnd BitOr BitXor BitNot Shl ShlWrap Shr AddWrap SubWrap MulWrap",
    "SpecPattern": "Some None Variant Int Bool Wildcard Bind",
    "HostParam": "Byte Port U32 Word Handle Bytes Buffer U64",
}
# S1 models machine words. Its word types are exactly IntTy, so nothing here
# describes the values, literals, operators or output of BigInt and BigUint.
# The Controls of Schema.lean check that each encoding is refused.
EXCLUDED = {
    "Intrinsic": "PrintBigInt PrintBigUint",
    "Ty": "BigInt BigUint",
    "ConstVal": "BigInt",
    "SpecKind": "BigBits",
}
HOST = """Arg Open Read ReadAt Write Sync Close Temporary Mkdir Link Unlink DirNext Sleep SteadyMs
UnixSeconds Wipe Random Connect TlsVerified TlsConnect TlsPeerDer X25519Public X25519Shared
MlKem768Public MlKem768Decap MlDsa65Verify ChachaSeal ChachaOpen Argon2id BlsSign FileSnapshot
EnvGet UnixMs SleepUntil Listen LocalPort Accept Recv Send Shutdown NetClose TlsClient TlsAlpn TlsServer
HardenProcess FileStat TlsServerNoClientAuth TcpNodelay UnixConnect PathStat SignalWait"""
HEAP = """VecNew VecTryReserve VecPush VecPop VecInsert VecRemove VecSwapRemove VecTruncate
VecExtendFromSlice VecReverse VecCapacity SliceSwap BoxTryNew SharedTryNew SharedClone MemReplace MemSwap"""
ENV = "VecEnvCopy EnvLookup"
ATOMIC = "Load Store Swap CompareExchange FetchAddWrap"
SYNC = ("TaskJoin TaskDetach TaskCancel TaskYield TaskPark TaskUnpark TaskCurrent TaskId "
        "RuntimeWorkers MutexNew MutexIntoInner AtomicNew "
        + " ".join("Atomic" + op for op in ATOMIC.split()) + " AtomicIntoInner")
DECLARED = """vec_new vec_try_reserve vec_push vec_extend_from_slice vec_remove mem_replace
vec_capacity slice_swap box_try_new shared_try_new shared_clone"""


def same(label, got, expected):
    if got != expected:
        raise ValueError(f"{label} inventory changed, expected {expected!r}, got {got!r}")


def only(source, pattern, label):
    matches = re.findall(pattern, source, re.M | re.S)
    same(label + " block count", len(matches), 1)
    return matches[0]


def operator_families(src):
    # Interpret the two invocations only with the reviewed expansion. A
    # change to the generated enum or ALL must trigger another review.
    template = only(src, r"^macro_rules! operator_family \{(.*?)^\}", "operator_family")
    expected = """
        ($(#[$doc:meta])* $ty:ident { $( $(#[$m:meta])* $id:ident, )+ }) => {
            $(#[$doc])*
            #[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
            pub enum $ty { $( $(#[$m])* $id, )+ }
            impl $ty {
                pub const ALL: &'static [Self] = &[ $( Self::$id, )+ ];
            }
        };
    """
    same("operator_family expansion", template.split(), expected.split())
    calls = re.findall(r"\boperator_family!\s*\{(.*?)^\}", src, re.M | re.S)
    same("operator_family count", len(calls), 2)
    for call in calls:
        match = re.fullmatch(r"\s*(\w+)\s*\{((?:\s*\w+\s*,)+)\s*\}\s*", call)
        if match is None:
            raise ValueError("operator_family invocation changed")
        yield match.groups()


def rust_enums(src):
    # Strip payloads before splitting on commas, retaining every top-level name.
    blocks = re.findall(r"^pub enum (\w+) \{(.*?)^\}", src, re.M | re.S)
    blocks.extend(operator_families(src))
    same("Core enum families", sorted(n for n, _ in blocks), sorted(ENUMS))
    for name, body in blocks:
        flat = re.sub(r"#\[serde\([^\]]*\)\]|\{[^{}]*\}|\([^()]*\)", "", body)
        variants = [x.strip() for x in flat.strip().removesuffix(",").split(",")]
        same(name, variants, ENUMS[name].split())
    host = only(src, r"^host_calls! \{(.*?)^\}", "HostOp")
    same("HostOp", re.findall(r"(\w+)\s*=>", host), HOST.split())


def spelling(name):
    return re.sub(r"(?<!^)[A-Z]", lambda m: "_" + m[0], name).lower()


def intrinsics(src, spec):
    names = {}
    for family, variants in (("HeapOp", HEAP + " " + ENV), ("SyncOp", SYNC)):
        body = only(src, rf"^    {family} \{{(.*?)^    \}}", family)
        pairs = re.findall(r'(\w+)\s*=>\s*"(\w+)"', body)
        same(family, pairs, [(v, spelling(v)) for v in variants.split()])
        names.update(pairs)
    public = re.findall(r"^\s*pub\s+fn\s+(\w+)", re.sub(r"//[^\n]*", "", spec), re.M)
    expected = DECLARED.split() + [names[x] for x in (ENV + " " + SYNC).split() if x != "RuntimeWorkers"]
    same("standard intrinsic contracts", sorted(x for x in public if x in names.values()), sorted(expected))
    return {v for v in HEAP.split() if names[v] in public}


def constructors(text, name):
    # A declaration ends before the first line indented no deeper than it.
    _, body = only(text, rf"^( *)inductive {name}\b[^\n]* where\n(.*?)(?=^(?!\1 ) *\S|\Z)", name)
    return re.findall(r"\|\s*(\w+)", re.sub(r"--[^\n]*", "", body))


def model_name(name):
    aliases = {"Struct": "record", "Repeat": "repeatVal", "Open": "openFile"}
    return aliases.get(name, name[0].lower() + name[1:])


def syntax(text):
    """The Lean syntax has every reviewed constructor except the excluded ones."""
    for family, names in EXCLUDED.items():
        same("excluded " + family, [v for v in ENUMS[family].split() if v in names.split()], names.split())
    for family, names in ENUMS.items():
        if family == "HostParam":  # A signature shape, never serialized.
            continue
        out = EXCLUDED.get(family, "").split()
        same("SchemaSyntax." + family, constructors(text, family), [v for v in names.split() if v not in out])
    same("SchemaSyntax.HostOp", constructors(text, "HostOp"), HOST.split())


def models(files, declared):
    syntax(files["SchemaSyntax"])
    for file, family, names in (
        ("Instructions", "Rvalue", ENUMS["Rvalue"]), ("Instructions", "Unary", ENUMS["UnOp"]),
        ("Words", "Ty", ENUMS["IntTy"]), ("Words", "Binary", ENUMS["BinOp"]),
        ("Values", "Operand", ENUMS["Operand"]), ("Values", "Proj", ENUMS["Proj"]),
        ("Switch", "Pattern", ENUMS["Pattern"]),
        ("Effects", "Effect", ENUMS["Effect"]), ("Host", "Record", HOST),
        ("Sync", "Call", " ".join(SYNC.split()[1:9])),
        ("Heap", "Call", HEAP), ("Environment", "Call", ENV), ("Tasks", "Atomic", ATOMIC),
    ):
        same(file + "." + family, constructors(files[file], family), [model_name(v) for v in names.split()])

    targets = set()
    for file, family in (("Instructions", "Local"), ("Control", "Code"), ("Tasks", "Action")):
        targets.update(family + "." + v for v in constructors(files[file], family))
    targets.update(re.findall(r"^def (Code\.\w+)", files["Control"], re.M))
    same("missing statement primitives", sorted(set(STATEMENTS.values()) - targets), [])

    block = only(files["Heap"], r"^def declared\b(.*?)^def Pre\b", "Heap.declared")
    groups = re.findall(r"(.*?)=>\s*(true|false)", block, re.S)
    rows = [(v, flag) for group, flag in groups for v in re.findall(r"\|\s*\.(\w+)", group)]
    expected = [(model_name(v), "true" if v in declared else "false") for v in HEAP.split()]
    same("Heap.declared", sorted(rows), sorted(expected))


def verify(files):
    source = "\n".join(files[f] for f in ("exec", "ty", "spec", "host", "intrinsics"))
    source = re.sub(r"//[^\n]*", "", source)
    rust_enums(source)
    models(files, intrinsics(source, files["contracts"]))


def check(controls: bool = False):
    paths = {f: CORE / (f + ".rs") for f in ("exec", "ty", "spec", "host", "intrinsics")}
    models_used = ("Instructions", "Control", "Values", "Words", "Heap", "Tasks", "Switch",
                   "Effects", "Host", "Sync", "Environment", "SchemaSyntax")
    paths.update({f: HERE / (f + ".lean") for f in models_used})
    paths["contracts"] = ROOT / "std/intrinsics.spec.mkt"
    files = {k: p.read_text(encoding="utf-8") for k, p in paths.items()}
    verify(files)
    mutations = [
        ("exec", "pub enum StmtKind {", "pub enum StmtKind { Extra,", "StmtKind"),
        ("host", 'SignalWait => "os_signal_wait"', 'Extra => "os_signal_wait"', "HostOp"),
        ("Host", "| tlsServerNoClientAuth", "| extraTls", "Host.Record"),
        ("exec", "BitNot,", "", "UnOp"),
        ("exec", "ShlWrap,", "ShlOther,", "BinOp"),
        ("exec", "pub enum $ty {", "pub enum $ty { Extra,", "operator_family"),
        ("exec", "Self::$id,", "Self::Neg,", "operator_family"),
        ("intrinsics", 'VecPush => "vec_push"', 'VecPush => "vec_append"', "HeapOp"),
        ("contracts", "pub fn vec_new<", "pub fn vec_other<", "standard intrinsic contracts"),
        ("Words", "| shlWrap", "", "Words.Binary"),
        ("Instructions", "| repeatVal", "| repeatOther", "Instructions.Rvalue"),
        ("Switch", "| wildcard", "| catchAll", "Switch.Pattern"),
        ("Control", "def Code.switch ", "def Code.switchOther ", "missing statement primitives"),
        ("SchemaSyntax", "| PathStat", "| PathSize", "SchemaSyntax.HostOp"),
        # An excluded constructor must not enter the syntax unreviewed, and
        # Core must still declare each one.
        ("SchemaSyntax", "  | MathInt\n", "  | MathInt\n  | BigInt\n", "SchemaSyntax.Ty"),
        ("SchemaSyntax", "  | PrintInt\n", "  | PrintInt\n  | PrintBigInt\n", "SchemaSyntax.Intrinsic"),
        ("SchemaSyntax", "    | View (x0 : Spec)\n", "    | View (x0 : Spec)\n    | BigBits (x0 : MachineOp) (x1 : List Spec)\n",
         "SchemaSyntax.SpecKind"),
        ("SchemaSyntax", "  | Bytes (x0 : List Nat)\n", "  | Bytes (x0 : List Nat)\n  | BigInt (value : String) (unsigned : Bool)\n",
         "SchemaSyntax.ConstVal"),
        ("ty", "    BigUint,\n", "", "Ty"),
        ("spec", "    BigBits(MachineOp, Vec<Spec>),\n", "", "SpecKind"),
        ("exec", "    PrintBigUint,\n", "", "Intrinsic"),
        ("exec", "    BigInt { value: String, unsigned: bool },\n", "", "ConstVal"),
        ("Host", "| signalWait", "| signalSend", "Host.Record"),
        ("Heap", "| .sharedClone _ => true", "| .sharedClone _ => false", "Heap.declared"),
    ]
    if controls:
        for key, old, new, label in mutations:
            changed = files[key].replace(old, new, 1)
            try:
                verify({**files, key: changed})
            except ValueError as err:
                if not str(err).startswith(label + " "):
                    raise
            else:
                raise ValueError(f"inventory accepted {label} control")
    print(f"S1 inventory checked {len(ENUMS)} Core enums, HostOp, HeapOp and SyncOp, "
          f"{len(DECLARED.split())}/{len(HEAP.split())} modeled heap contracts, "
          f"{len(' '.join(EXCLUDED.values()).split())} arbitrary-precision constructors outside the model"
          + (f", rejected {len(mutations)} changes" if controls else ""))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", action="store_true")
    check(parser.parse_args().controls)
