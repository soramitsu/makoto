"""Extract the native certificate schema and replay body and exercise the real serde decoder."""
import argparse
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

from host_matrix import TOKEN
import receipt_identity as identity_rules
from runtime_arithmetic import block

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
MODULE = ROOT / "crates/kamotsu/src/native_proof/mod.rs"
DERIVATION = MODULE.with_name("derivation.rs")
CERT = """#[derive(Serialize, Deserialize)] #[serde(deny_unknown_fields)] struct Certificate {
profile:String,base:Digest,id:String,goal:Digest,translation:Translation,
#[serde(default,skip_serializing_if="Vec::is_empty")] components:Vec<Translation>,
#[serde(default,skip_serializing_if="Vec::is_empty")] cuts:Vec<u32>,
#[serde(default,skip_serializing_if="Vec::is_empty")] steps:Vec<derivation::Step>,
#[serde(default,skip_serializing_if="std::ops::Not::not")] prepared:bool,
weights:Vec<Vec<u64>>,}"""
ENCODE = """impl Certificate {fn encode(&self)->Result<Vec<u8>,String> {
let value=serde_json::to_value(self).map_err(|e|e.to_string())?;
let bytes=to_canonical(&value).map_err(|e|e.to_string())?.into_bytes();
if bytes.len()>MAX_EVIDENCE_BYTES {return Err("native proof exceeds the evidence byte limit".into());}
Ok(bytes)}}"""
# In these templates FAIL captures only the diagnostic text. Each failure
# must still return an error and cannot fall through or fabricate a result.
FLOW = """
if bytes.len()>MAX_EVIDENCE_BYTES {return Err(FAIL.into());}
let cert:Certificate=serde_json::from_slice(bytes).map_err(|e|format!(FAIL))?;
let obligation=&g.obligations.list[i];
let version=Version::of(g);
let halves=cert.profile==CONTIGUOUS && version==Version::V4 && cert.prepared;
let vector_slice=cert.profile==VECTOR_SLICE && version==Version::V4 && cert.prepared;
let field_slice=cert.profile==FIELD_SLICE && version==Version::V4 && cert.prepared;
let push=cert.profile==GUARDED_PUSH && version==Version::V4 && cert.prepared;
let host=cert.profile==HOST_EQUALITY && version==Version::V4 && cert.prepared;
let crypto=cert.profile==CRYPTO_EQUALITY && version==Version::V4 && cert.prepared;
let constructor=cert.profile==CLOSED_CONSTRUCTOR && version==Version::V4 && cert.prepared;
let data=cert.profile==GUARDED_DATA && version==Version::V4 && cert.prepared;
let records=cert.profile==RECORD_CASES && version==Version::V4 && cert.prepared;
let finite=cert.profile==FINITE_COLLECTIONS && version==Version::V4 && cert.prepared;
let equality=cert.profile==CONSTRUCTOR_EQUALITY && version==Version::V4 && cert.prepared;
let sequences=cert.profile==RECORD_SEQUENCES && version==Version::V4 && cert.prepared;
let contracts=cert.profile==FINITE_CONTRACTS && version==Version::V4 && cert.prepared;
let models=cert.profile==CONTRACT_MODELS && version==Version::V4 && cert.prepared;
let symbolic=cert.profile==SYMBOLIC_MODELS && version==Version::V4 && cert.prepared;
let closed_store=cert.profile==CLOSED_STORE && version==Version::V4 && cert.prepared;
let record_paths=cert.profile==RECORD_PATHS && version==Version::V4 && cert.prepared;
let structural_wf=cert.profile==STRUCTURAL_WF && version==Version::V4 && cert.prepared;
let fold_step=cert.profile==FOLD_STEP && version==Version::V4 && cert.prepared;
let map_cancel=cert.profile==MAP_CANCEL && version==Version::V4 && cert.prepared;
let map_updates=cert.profile==MAP_UPDATES && version==Version::V4 && cert.prepared;
let record_concat=cert.profile==RECORD_CONCAT && version==Version::V4 && cert.prepared;
let joined_reads=cert.profile==JOINED_READS && version==Version::V4 && cert.prepared;
let branch_reads=cert.profile==BRANCH_READS && version==Version::V4 && cert.prepared;
let frame_reads=cert.profile==FRAME_READS && version==Version::V4 && cert.prepared;
let big_integers=cert.profile==BIG_INTEGERS && version==Version::V4 && cert.prepared;
let signed_ranges=cert.profile==SIGNED_RANGES && version==Version::V4 && cert.prepared;
let offset_frames=cert.profile==OFFSET_FRAMES && version==Version::V4 && cert.prepared;
if IDENTITY {return Err(FAIL.into(),);}
if cert.encode()?!=bytes {return Err(FAIL.into());}
if cert.prepared && version!=Version::V4 {return Err(FAIL.into());}
let lifted=|t:&Translation|matches!(t,Translation::LiftedProducts);
if !big_integers && (lifted(&cert.translation) || cert.components.iter().any(lifted)
 || cert.steps.iter().any(|s|matches!(s,derivation::Step::By(t) if lifted(t)))) {return Err(FAIL.into());}
let selected=obligation.for_model_proof(symbolic);
let obligation=selected.as_ref();
single_scope(&obligation.goal)?;
let prepared_goal;
let goal=if contracts {
 prepared_goal=linear4::prepare_contract_cases(&obligation.goal,definitions)?;
 &prepared_goal
} else if models {
 prepared_goal=linear4::prepare_contract_models(&obligation.goal,definitions)?;
 &prepared_goal
} else if symbolic {
 prepared_goal=linear4::prepare_symbolic_models(obligation,definitions)?;
 &prepared_goal
} else if joined_reads {
 prepared_goal=linear4::prepare_joined_reads(&obligation.goal,definitions)?;
 &prepared_goal
} else if branch_reads {
 prepared_goal=linear4::prepare_branch_reads(&obligation.goal,definitions)?;
 &prepared_goal
} else if frame_reads {
 prepared_goal=linear4::prepare_frame_reads(&obligation.goal,definitions)?;
 &prepared_goal
} else if signed_ranges {
 prepared_goal=linear4::prepare_signed_ranges(&obligation.goal,definitions)?;
 &prepared_goal
} else if offset_frames {
 prepared_goal=linear4::prepare_offset_frames(&obligation.goal,definitions)?;
 &prepared_goal
} else if halves {
 prepared_goal=linear4::prepare_contiguous(&obligation.goal,definitions)?;
 &prepared_goal
} else if push {
 prepared_goal=linear4::prepare_push(&obligation.goal,definitions)?;
 &prepared_goal
} else if host {
 prepared_goal=linear4::prepare_host(&obligation.goal,definitions)?;
 &prepared_goal
} else if crypto {
 prepared_goal=linear4::prepare_crypto(&obligation.goal,definitions)?;
 &prepared_goal
} else if constructor {
 prepared_goal=linear4::prepare_constructor(&obligation.goal,definitions)?;
 &prepared_goal
} else if data {
 prepared_goal=linear4::prepare_guarded_data(&obligation.goal,definitions)?;
 &prepared_goal
} else if records {
 prepared_goal=linear4::prepare_records(&obligation.goal,definitions)?;
 &prepared_goal
} else if finite {
 prepared_goal=linear4::prepare_collections(&obligation.goal,definitions)?;
 &prepared_goal
} else if equality {
 prepared_goal=linear4::prepare_equality(&obligation.goal,definitions)?;
 &prepared_goal
} else if sequences {
 prepared_goal=linear4::prepare_sequences(&obligation.goal,definitions)?;
 &prepared_goal
} else if closed_store {
 prepared_goal=linear4::prepare_closed_store(&obligation.goal,definitions)?;
 &prepared_goal
} else if record_paths {
 prepared_goal=linear4::prepare_record_paths(&obligation.goal,definitions)?;
 &prepared_goal
} else if structural_wf {
 prepared_goal=linear4::prepare_structural_wf(&obligation.goal,definitions)?;
 &prepared_goal
} else if fold_step {
 prepared_goal=linear4::prepare_fold_step(&obligation.goal,definitions)?;
 &prepared_goal
} else if map_cancel {
 prepared_goal=linear4::prepare_map_cancel(&obligation.goal,definitions)?;
 &prepared_goal
} else if map_updates {
 prepared_goal=linear4::prepare_map_updates(&obligation.goal,definitions)?;
 &prepared_goal
} else if record_concat {
 prepared_goal=linear4::prepare_record_concat(&obligation.goal,definitions)?;
 &prepared_goal
} else if vector_slice {
 prepared_goal=linear4::prepare_vector_slice(&obligation.goal)?;
 &prepared_goal
} else if field_slice {
 prepared_goal=linear4::prepare_field_slice(&obligation.goal,definitions)?;
 &prepared_goal
} else if big_integers {
 prepared_goal=linear4::prepare_big_integers(&obligation.goal,definitions)?;
 &prepared_goal
} else if cert.prepared {
 prepared_goal=linear4::prepare(&obligation.goal,definitions)?;
 &prepared_goal
} else {&obligation.goal};
single_scope(goal)?;
if !matches!(cert.translation,Translation::Pruned)&&!cert.cuts.is_empty(){return Err(FAIL.into());}
if !matches!(cert.translation,Translation::Tree)&&!cert.steps.is_empty(){return Err(FAIL.into());}
let branches=if matches!(cert.translation,Translation::Tree){
 if !cert.components.is_empty(){return Err(FAIL.into());}
 derivation::replay(goal,definitions,&cert.steps,cert.weights.len())?
} else if matches!(cert.translation,Translation::Pruned){
 if !cert.components.is_empty() || cert.cuts.is_empty(){return Err(FAIL.into());}
 lower::replay_cuts(&abstraction::prepare(goal,definitions)?,&cert.cuts)?
} else if matches!(cert.translation,COMPOSITES){
 let goals=component_goals(cert.translation,goal,definitions)?;
 if goals.len()!=cert.components.len(){return Err(FAIL.into());}
 let mut branches=Vec::new();
 for(goal,&translation)in goals.iter().zip(&cert.components){
 let(part,_)=matrices(translation,definitions,goal)?;
 branches.extend(part);
 if branches.len()>cert.weights.len(){return Err(FAIL.into());}}
 branches
} else {if !cert.components.is_empty(){return Err(FAIL.into());}
 matrices(cert.translation,definitions,goal)?.0};
if branches.is_empty() || branches.len()!=cert.weights.len(){return Err(FAIL.into());}
#[cfg(test)] audit::matrices(&branches);
for(branch,weights) in branches.iter().zip(&cert.weights){
 if !kernel::check(branch,weights).map_err(ReplayError::Inconclusive)?{return Err(FAIL.into());}}
Ok(())"""
RETURN = """
match check(definitions,g,base,i,bytes){
 Ok(())=>Outcome::Accepted{evidence:bytes.to_vec(),digest:digest(DigestKind::Evidence,bytes),
 axioms:Default::default(),cached:false,},
 Err(ReplayError::Rejected(msg))=>open(OpenReason::Rejected,msg),
 Err(ReplayError::Inconclusive(msg))=>open(OpenReason::Inconclusive,msg),}"""


def item(source, name):
    signature = re.search(r"(?:pub(?:\([^)]*\))? )?fn " + name + r"\([^{}]+?\)\s*->[^{}]+?\{", source)
    if not signature:
        raise ValueError(f"missing Rust function {name}")
    return block(source, signature[0])


def declaration(source, kind, name):
    found = re.search(r"#\[derive\([^()]*\)\]\s*(?:#\[serde\([^()]*\)\]\s*)?(?:pub\(super\) )?"
                      + kind + " " + name + r"\s*\{", source)
    if not found:
        raise ValueError(f"missing schema for {name}")
    return block(source, found[0])


# Treat Rust character literals as single tokens, including the quote
# character in the canonical string writer and Unicode control escapes.
LEXER = re.compile(r"'(?:[^'\\]|\\(?:u\{[0-9a-fA-F]+\}|.))'|" + TOKEN.pattern)


def tokens(source):
    return [t for t in LEXER.findall(source) if not t.isspace() and not t.startswith("//")]


def require(actual, expected):
    if tokens(actual) != tokens(expected):
        raise ValueError("unrecognized Rust path: " + actual[:100])


def inner(fn):
    return fn.split("{", 1)[1][:-1]


def ident(s):
    return s[0].lower() + s[1:]


def snake(word):
    return re.sub(r"(?<!^)(?=[A-Z])", "_", word).lower()


def extract(source, derivation):
    cert = declaration(source, "struct", "Certificate")
    require(cert, CERT)
    encode = block(source, "impl Certificate {")
    require(encode, ENCODE)
    selectors = declaration(source, "enum", "Translation")
    step = declaration(derivation, "enum", "Step")
    attrs = '#[derive(Clone, Copy, Serialize, Deserialize)] #[serde(rename_all = "snake_case")]'
    require(selectors.split("{")[0], attrs + "enum Translation")
    require(step.split("{")[0], attrs + "pub(super) enum Step")
    names = [x.strip() for x in inner(selectors).split(",") if x.strip()]
    if not all(re.fullmatch("[A-Z][A-Za-z0-9]*", x) for x in names):
        raise ValueError("unknown selector payload")
    step_types = {"Translation": "Selector", "u16": "BitVec 16", "i16": "BitVec 16"}
    steps = []
    step_encoding = []
    for line in inner(step).strip().splitlines():
        m = re.fullmatch(r"\s*([A-Z][A-Za-z0-9]*)(?:\(([^()]*)\))?,", line)
        if not m:
            raise ValueError("unknown step payload")
        ty = [x.strip() for x in m[2].split(",")] if m[2] else []
        args = [step_types[x] for x in ty]
        variant = ident(m[1])
        if ty == ["Translation"]:
            payload = "some (.text (selectorName p0))"
        elif ty == ["u16", "u16"]:
            payload = "some (.pair p0.toNat p1.toNat)"
        elif ty == ["i16"]:
            payload = "some (.num p0.toInt)"
        elif ty == ["u16"]:
            payload = "some (.num p0.toNat)"
        elif not ty:
            payload = "none"
        else:
            raise ValueError(f"unknown externally tagged variant {ty}")
        arguments = "".join(f" p{i}" for i in range(len(ty)))
        step_encoding.append(f'  | .{variant}{arguments} => ("{snake(m[1])}", {payload})')
        steps.append("  | " + ident(m[1]) + "".join(f" (p{i} : {t})" for i,t in enumerate(args)))
    check = item(source, "check")
    flow = inner(check)
    binding = re.search(r"if \(!contracts[^{}]*\{", flow)
    if not binding:
        raise ValueError("unrecognized certificate profile dispatch")
    identity = binding[0][3:-1].strip()
    known = {"(!halves&&!push&&!host&&!crypto&&!constructor&&!data&&!records&&!finite&&!equality&&!sequences&&!contracts&&!models&&!symbolic&&!closed_store&&!record_paths&&!structural_wf&&!fold_step&&!map_cancel&&!map_updates&&!record_concat&&!joined_reads&&!branch_reads&&!vector_slice&&!field_slice&&!frame_reads&&!signed_ranges&&!offset_frames&&!big_integers&&cert.profile!=version.profile())":"profile", "cert.base!=base":"base",
             "cert.id!=obligation.id":"id", "cert.goal!=g.bundle.goal_names[i].digest":"goal"}
    # The first two disjuncts are refusals tied to the regenerated goal,
    # independent of the four fields carried by the certificate.
    guard, models, *terms = identity.split("||")
    require(guard, "(!contracts && version == Version::V4 && definitions.contract_cases(&obligation.goal))")
    require(models, "(!models && version == Version::V4 && definitions.contract_models(&obligation.goal))")
    keys = [known["".join(tokens(term))] for term in terms]
    if keys != ["profile", "base", "id", "goal"]:
        raise ValueError("incomplete or reordered native identity checks")
    # The first candidate can be the singleton Pruned. Select the enum union.
    choices = re.findall(r"else if matches!\(\s*cert\.translation,\s*([\w:\s|]+?)\s*\)\s*\{", flow)
    groups = [text.strip() for text in choices if "|" in text]
    if len(groups) != 1:
        raise ValueError("missing composite routing")
    composite = groups[0]
    tags = [t.strip().removeprefix("Translation::") for t in composite.split("|")]
    normalized = re.sub(r'"[^"\\]*"', "FAIL", flow)
    require(normalized, FLOW.replace("IDENTITY", identity).replace("COMPOSITES", composite))
    replay = item(source, "replay")
    require(inner(replay), RETURN)
    limit = re.search(r"const MAX_EVIDENCE_BYTES: usize = 1 << (\d+);", source)
    profile = re.search(r'const PROFILE: &str = ("[^"]+");', source)
    if not limit or not profile or profile[1] != json.dumps(identity_rules.PROFILE):
        raise ValueError("unknown evidence cap or profile")
    extra = []
    for key, text in (("PROFILE_4", identity_rules.PROFILE_4), ("CONTIGUOUS", identity_rules.CONTIGUOUS),
                      ("GUARDED_PUSH", identity_rules.GUARDED_PUSH), ("HOST_EQUALITY", identity_rules.HOST_EQUALITY),
                      ("CRYPTO_EQUALITY", identity_rules.CRYPTO_EQUALITY),
                      ("CLOSED_CONSTRUCTOR", identity_rules.CLOSED_CONSTRUCTOR), ("GUARDED_DATA", identity_rules.GUARDED_DATA),
                      ("RECORD_CASES", identity_rules.RECORD_CASES), ("FINITE_COLLECTIONS", identity_rules.FINITE_COLLECTIONS),
                      ("CONSTRUCTOR_EQUALITY", identity_rules.CONSTRUCTOR_EQUALITY),
                      ("RECORD_SEQUENCES", identity_rules.RECORD_SEQUENCES),
                      ("FINITE_CONTRACTS", identity_rules.FINITE_CONTRACTS),
                      ("CONTRACT_MODELS", identity_rules.CONTRACT_MODELS),
                      ("SYMBOLIC_MODELS", identity_rules.SYMBOLIC_MODELS),
                      ("CLOSED_STORE", identity_rules.CLOSED_STORE),
                      ("RECORD_PATHS", identity_rules.RECORD_PATHS),
                      ("STRUCTURAL_WF", identity_rules.STRUCTURAL_WF),
                      ("FOLD_STEP", identity_rules.FOLD_STEP),
                      ("MAP_CANCEL", identity_rules.MAP_CANCEL),
                      ("MAP_UPDATES", identity_rules.MAP_UPDATES),
                      ("RECORD_CONCAT", identity_rules.RECORD_CONCAT),
                      ("JOINED_READS", identity_rules.JOINED_READS),
                      ("BRANCH_READS", identity_rules.BRANCH_READS),
                      ("VECTOR_SLICE", identity_rules.VECTOR_SLICE),
                      ("FIELD_SLICE", identity_rules.FIELD_SLICE),
                      ("FRAME_READS", identity_rules.FRAME_READS),
                      ("BIG_INTEGERS", identity_rules.BIG_INTEGERS),
                      ("SIGNED_RANGES", identity_rules.SIGNED_RANGES),
                      ("OFFSET_FRAMES", identity_rules.OFFSET_FRAMES)):
        line = f'const {key}: &str = "{text}";'
        if source.count(line) != 1:
            raise ValueError(f"unexpected {key} profile")
        extra.append(line)
    version = source[source.index("#[derive(Clone, Copy, Debug, PartialEq, Eq)]\npub(crate) enum Version"):
                     source.index("    pub(crate) fn portfolio(self)")] + "}"
    require(version, """#[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub(crate) enum Version { V3, V4, }
        impl Version {
          pub(crate) fn of_rules(rules:ukehi::Rules)->Self {
            match rules { ukehi::Rules::V1=>Self::V3,ukehi::Rules::V2=>Self::V4, } }
          pub(crate) fn of(g:&Generated)->Self {Self::of_rules(g.obligations.rules)}
          pub(crate) fn profile(self)->&'static str {
            match self {Self::V3=>PROFILE,Self::V4=>PROFILE_4,} }
        }""")
    lean = """-- Generated from the Rust certificate schema and dispatch by evidence_decoder.py.
namespace NativeProof.EvidenceSource
inductive Selector where
""" + "".join("  | " + ident(name) + "\n" for name in names)
    lean += "  deriving DecidableEq\n\ninductive Step where\n" + "\n".join(steps) + "\n  deriving DecidableEq\n"
    lean += "\ndef selectorName : Selector → String\n" + "\n".join(
        f'  | .{ident(name)} => "{snake(name)}"' for name in names
    ) + "\n"
    lean += """
inductive Payload where
  | text (s : String) | num (z : Int) | pair (a b : Nat)

def stepEncoding : Step → String × Option Payload
""" + "\n".join(step_encoding) + "\n"
    lean += """
inductive Kind where
  | tree | pruned | components | leaf
  deriving DecidableEq

def kind : Selector → Kind
  | .tree => .tree
  | .pruned => .pruned
  | """ + " | ".join("." + ident(t) for t in tags) + """ => .components
  | _ => .leaf

inductive Field where
  | profile | base | id | goal

def identityFields : List Field := [""" + ", ".join("."+x for x in keys) + "]\n"
    lean += f"def byteLimit : Nat := 2^{limit[1]}\ndef profile : String := {profile[1]}\n"
    lean += f'def profile4 : String := "{identity_rules.PROFILE_4}"\n'
    lean += f'def contiguous : String := "{identity_rules.CONTIGUOUS}"\n'
    lean += f'def guardedPush : String := "{identity_rules.GUARDED_PUSH}"\n'
    lean += f'def hostEquality : String := "{identity_rules.HOST_EQUALITY}"\n'
    lean += f'def cryptoEquality : String := "{identity_rules.CRYPTO_EQUALITY}"\n'
    lean += f'def recordCases : String := "{identity_rules.RECORD_CASES}"\n'
    lean += f'def finiteCollections : String := "{identity_rules.FINITE_COLLECTIONS}"\n'
    lean += f'def constructorEquality : String := "{identity_rules.CONSTRUCTOR_EQUALITY}"\n'
    lean += f'def recordSequences : String := "{identity_rules.RECORD_SEQUENCES}"\n'
    lean += f'def finiteContracts : String := "{identity_rules.FINITE_CONTRACTS}"\n'
    lean += f'def contractModels : String := "{identity_rules.CONTRACT_MODELS}"\n'
    lean += f'def symbolicModels : String := "{identity_rules.SYMBOLIC_MODELS}"\n'
    lean += f'def closedStore : String := "{identity_rules.CLOSED_STORE}"\n'
    lean += f'def recordPaths : String := "{identity_rules.RECORD_PATHS}"\n'
    lean += f'def structuralWf : String := "{identity_rules.STRUCTURAL_WF}"\n'
    lean += f'def foldStep : String := "{identity_rules.FOLD_STEP}"\n'
    lean += f'def mapCancel : String := "{identity_rules.MAP_CANCEL}"\n'
    lean += f'def mapUpdates : String := "{identity_rules.MAP_UPDATES}"\n'
    lean += f'def recordConcat : String := "{identity_rules.RECORD_CONCAT}"\n'
    lean += f'def joinedReads : String := "{identity_rules.JOINED_READS}"\n'
    lean += f'def branchReads : String := "{identity_rules.BRANCH_READS}"\n'
    lean += f'def vectorSlice : String := "{identity_rules.VECTOR_SLICE}"\n'
    lean += f'def fieldSlice : String := "{identity_rules.FIELD_SLICE}"\n'
    lean += f'def frameReads : String := "{identity_rules.FRAME_READS}"\n'
    lean += f'def bigIntegers : String := "{identity_rules.BIG_INTEGERS}"\n'
    lean += f'def signedRanges : String := "{identity_rules.SIGNED_RANGES}"\n'
    lean += f'def offsetFrames : String := "{identity_rules.OFFSET_FRAMES}"\n'
    lean += f'def guardedData : String := "{identity_rules.GUARDED_DATA}"\n'
    lean += f'def closedConstructor : String := "{identity_rules.CLOSED_CONSTRUCTOR}"\n'

    lean += "\nend NativeProof.EvidenceSource\n"
    return lean, (selectors, step, cert, encode, check, replay, limit[0], "\n".join([profile[0], *extra, version])), names, tags


def first(body, statement):
    want = tokens(statement)
    if tokens(body)[:len(want)] != want:
        raise ValueError("a rule reads a goal before its scope check: " + body[:100])


def scope_check():
    # Each rule reads a variable by its identity, so every goal that reaches a rule must
    # give an identity to one variable at a place. The decision itself is Ukehi's.
    module, derivation = MODULE.read_text(), DERIVATION.read_text()
    check = block(module, "fn single_scope(goal: &ukehi::Goal) -> Result<(), String> {")
    require(inner(check), """
        if goal.repeats_identity() {
            return Err("a bound variable repeats the identity of a variable in scope".into());
        }
        Ok(())
    """)
    # These two and `expand` receive each subgoal before any rule reads it.
    for name in ("matrices", "component_goals"):
        first(inner(item(module, name)), "single_scope(goal)?;")
    first(inner(item(derivation, "expand")), "super::single_scope(g)?;")
    return check.replace("goal.repeats_identity()", "ukehi::repeats_identity(goal)")


def symbolic_projection():
    # Keep the erasure boundary in sync with Ukehi and exercise it in the
    # compiled dispatcher harness. The provenance of each marker and the
    # freshness of private binders remain assumptions about regeneration.
    src = (ROOT / "crates/ukehi/src/model.rs").read_text()
    marker = 'pub(crate) const SYMBOLIC_MODEL: &str = "symbolic application of a checked contract model";'
    if src.count(marker) != 1:
        raise ValueError("unexpected symbolic contract marker")
    methods = [item(src, name) for name in ("has_symbolic_models", "for_model_proof")]
    require(inner(methods[0]), "self.goal.hyps.iter().any(|h| h.origin == SYMBOLIC_MODEL)")
    require(inner(methods[1]), """
        if symbolic || !self.has_symbolic_models() {
            return std::borrow::Cow::Borrowed(self);
        }
        let mut ordinary = self.clone();
        ordinary.goal.hyps.retain(|h| h.origin != SYMBOLIC_MODEL);
        ordinary.goal.binders.retain(|b| b.source != SYMBOLIC_MODEL);
        std::borrow::Cow::Owned(ordinary)
    """)
    return marker + "\nimpl Obligation {\n" + "\n".join(methods) + "\n}"


def contract_projections():
    symbolic_projection()
    # The dispatcher can select the empty-context True goal only after
    # Ukehi accepts the original goal. The meaning of that predicate remains
    # an explicit input to EvidencePreparation, outside this routing audit.
    source = MODULE.with_name("linear4.rs").read_text()
    require(inner(item(source, "prepare_contract_cases")), """
        if !definitions.contract_cases(goal) {
            return Err("finite contract cases do not establish the assertion".into());
        }
        Ok(Goal { binders: vec![], hyps: vec![], claim: Term::True })
    """)
    require(inner(item(source, "prepare_contract_models")), """
        if !definitions.contract_models(goal) {
            return Err("contract models do not establish the assertion".into());
        }
        Ok(Goal { binders: vec![], hyps: vec![], claim: Term::True })
    """)

    # A symbolic route passes the actual goal to standard preparation.
    # No empty-context True projection is permitted at this boundary.
    require(inner(item(source, "prepare_symbolic_models")), """
        if !obligation.has_symbolic_models() {
            return Err("no symbolic contract application".into());
        }
        prepare(&obligation.goal, definitions)
    """)


def source_writer():
    src= (ROOT/"crates/makoto-base/src/canon.rs").read_text()
    require(inner(item(src,"to_canonical")), "let mut out=String::new();write_value(&mut out,value)?;Ok(out)")
    actual=block(src,"fn write_value(out: &mut String, value: &Value) -> Result<(), CanonError> {")
    require(inner(actual),r"""
    match value {
      Value::Null=>out.push_str("null"),Value::Bool(true)=>out.push_str("true"),Value::Bool(false)=>out.push_str("false"),
      Value::Number(n)=>match n.as_i64(){Some(i)=>out.push_str(&i.to_string()),None=>return Err(CanonError::Number(n.to_string())),},
      Value::String(s)=>write_string(out,s),
      Value::Array(items)=>{out.push('[');for(i,item) in items.iter().enumerate(){
        if i>0{out.push(',');}write_value(out,item)?;}out.push(']');}
      Value::Object(map)=>{out.push('{');if map.keys().is_sorted(){write_members(out,map)?;}
        else{let mut entries:Vec<_> =map.iter().collect();
          entries.sort_unstable_by(|(a,_),(b,_)|a.cmp(b));write_members(out,entries)?;}
        out.push('}');}}Ok(())""")
    require(inner(item(src,"write_members<'a>")),r"""
      for(i,(key,value)) in entries.into_iter().enumerate(){if i>0{out.push(',');}
        write_string(out,key);out.push(':');write_value(out,value)?;} Ok(())""")
    actual=block(src,"fn write_string(out: &mut String, s: &str) {")
    require(inner(actual),r"""
      out.push('"');let mut start=0;for(i,b) in s.bytes().enumerate(){
        if b>=0x20 && b!=b'"' && b!=b'\\'{continue;} out.push_str(&s[start..i]);
        match b { b'"'=>out.push_str("\\\""),b'\\'=>out.push_str("\\\\"),
          0x08=>out.push_str("\\b"),b'\t'=>out.push_str("\\t"),b'\n'=>out.push_str("\\n"),
          0x0c=>out.push_str("\\f"),b'\r'=>out.push_str("\\r"),
          _=>{const HEX:&[u8;16]=b"0123456789abcdef";out.push_str("\\u00");
            out.push(char::from(HEX[usize::from(b>>4)]));out.push(char::from(HEX[usize::from(b&15)]));}}
        start=i+1;} out.push_str(&s[start..]);out.push('"');""")
    digest=(ROOT/"crates/makoto-base/src/digest.rs").read_text()
    require(inner(block(digest,"pub fn to_hex(&self) -> String {")),
            'const HEX:&[u8;16]=b"0123456789abcdef";let mut s=String::with_capacity(64);'
            'for b in self.0{s.push(char::from(HEX[usize::from(b>>4)]));s.push(char::from(HEX[usize::from(b&15)]));}s')
    require(block(digest,"impl fmt::Display for Digest {"),
            'impl fmt::Display for Digest {fn fmt(&self,f:&mut fmt::Formatter<\'_>)->fmt::Result{write!(f,"sha256:{}",self.to_hex())}}')
    require(block(digest,"impl Serialize for Digest {"),
            'impl Serialize for Digest{fn serialize<S:Serializer>(&self,s:S)->Result<S::Ok,S::Error>{s.serialize_str(&self.to_string())}}')


def wire_cases(names, tags, profile, lean_path=None):
    # lake prepends its build directory to LEAN_PATH. With an explicit
    # directory, put that tree first after selecting the pinned toolchain.
    run = ["lake", "env"]
    if lean_path is not None:
        search = os.pathsep.join([str(lean_path.resolve(strict=True)), os.environ.get("LEAN_PATH", "")])
        run += ["env", "LEAN_PATH=" + search]
    run += ["lean", "-DwarningAsError=true"]
    # One typed value for every externally tagged step or selector. The same
    # byte strings are also submitted to serde and the actual Rust dispatcher.
    cases=payloads(names,tags,profile)
    cases.update(services_cases(names, tags))
    examples=[]
    for name, (raw, status, trace) in cases.items():
        if status!="accepted" and not name.startswith("select-") and name not in {"max-i64","empty-branches","wire-steps"}:
            continue
        c=json.loads(raw)
        def selector(s):
            parts=s.split("_")
            return "."+parts[0]+"".join(t.title() for t in parts[1:])
        def array(values):
            return "["+",".join(values)+"]"
        def step(s):
            if isinstance(s,str): return selector(s)
            key,arg=next(iter(s.items()))
            if isinstance(arg,list): suffix=" ".join(map(str,arg))
            elif isinstance(arg,str): suffix=selector(arg)
            else: suffix=str(arg) if arg>=0 else f"(BitVec.ofInt 16 ({arg}))"
            return selector(key)+" "+suffix
        def digest(d):
            return array(map(str,bytes.fromhex(d.removeprefix("sha256:"))))
        cert="{ toExpected := ⟨"+",".join([json.dumps(c["profile"]),digest(c["base"]),
                json.dumps(c["id"],ensure_ascii=False),digest(c["goal"])])+"⟩, translation := "+selector(c["translation"])
        cert+=", parts := "+array(map(selector,c.get("components",[])))+", cuts := "+array(map(str,c.get("cuts",[])))
        cert+=", steps := "+array(map(step,c.get("steps",[])))+", weights := "+array(array(map(str,w)) for w in c["weights"])+" }"
        if c.get("prepared"):
            cert = cert[:-1] + ", prepared := true }"
        examples.append((cert,raw))
    # Universal acceptance and serialization theorems go through leanchecker.
    # Here evaluate their encoder directly and compare every byte with the Rust
    # fixture. Checking outside Lean avoids adding runtime-evaluation axioms.
    with tempfile.TemporaryDirectory(prefix="makoto-evidence-wire-") as tmp:
        audit=Path(tmp)/"Audit.lean"
        audit.write_text(
            "import audit.NativeProof.EvidenceWire\nopen NativeProof.EvidenceReplay NativeProof.EvidenceWire\n"
            "def main : IO Unit := do\n  let cases : List Cert := [\n    "+
            ",\n    ".join(cert for cert,_ in examples)+"]\n  for c in cases do\n"
            "    let some bytes := canonical c | throw (IO.userError \"encoding rejected\")\n"
            "    let some text := String.fromUTF8? (ByteArray.mk bytes.toArray) | throw (IO.userError \"invalid UTF8\")\n"
            "    IO.println text\n")
        result = subprocess.run([*run, "--run", str(audit)], cwd=HERE.parents[1], stdout=subprocess.PIPE)
        if result.returncode:
            raise ValueError("Lean wire observer failed: " + result.stdout.decode(errors="replace")[:2000])
        if result.stdout.splitlines() != [raw for _,raw in examples]:
            raise ValueError("independent Lean serialization differs from Rust-checked fixture bytes")
        # Also reduce one complete, non-ASCII, accepted certificate in the
        # Lean kernel. The wider selector corpus uses the evaluator above.
        cert, raw = examples[0]
        text = json.dumps(raw.decode(), ensure_ascii=False)
        audit.write_text(
            "import audit.NativeProof.EvidenceWire\nopen NativeProof.EvidenceReplay NativeProof.EvidenceWire\n"
            "set_option maxRecDepth 8192\nset_option cbv.maxSteps 4000000\nset_option maxHeartbeats 12000000\n"
            f"theorem exactBytes : canonical ({cert} : Cert) = some {text}.toUTF8.toList := by cbv\n"
        )
        subprocess.run([*run, str(audit)], cwd=HERE.parents[1], check=True)
    print(f"Independent Lean encoder matched {len(examples)} Rust-checked serialized certificate encodings")


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--schema-only", action="store_true")
    parser.add_argument("--wire", action="store_true")
    parser.add_argument("--lean-path", type=Path, help="directory of compiled Lean modules for --wire")
    opts=parser.parse_args()
    source_writer()
    contract_projections()
    scope_check()
    lean, items, names, tags=extract(MODULE.read_text(), DERIVATION.read_text())
    path=HERE/"EvidenceSource.lean"
    if opts.write: path.write_text(lean)
    elif path.read_text() != lean: raise ValueError("native evidence source lift changed")
    if opts.wire:
        wire_cases(names, tags, items[-1].split('"')[1], opts.lean_path)
    elif not opts.schema_only:
        replay_cases(items,names,tags)

def payloads(names, tags, profile):

    initial = dict(profile=profile, base="sha256:"+"ab"*32, id="audit::λ", goal="sha256:"+"cd"*32,
                   translation="direct", weights=[[17]])
    wire = lambda obj: json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()
    cases = {}
    def add(name, status="rejected", trace=None, **changes):
        cases[name] = (wire({**initial, **changes}), status, trace)

    add("direct", "accepted", "leaf(17,direct);kernel(17,[17])")
    add("two-leaves", "accepted", "leaf(17,expanded);kernel(18,[18]);kernel(19,[19])",
        translation="expanded", weights=[[18],[19]])
    for tag in tags:
        label=snake(tag)
        add(label, "accepted",
            f"components(17,{label});leaf(18,direct);leaf(19,expanded);kernel(18,[18]);kernel(20,[20]);kernel(21,[21])",
            translation=label, components=["direct","expanded"], weights=[[18],[20],[21]])
    add("tree", "accepted", "tree(17,3,1);kernel(20,[20])", translation="tree",
        steps=["intro", {"exists":-32768}, {"by":"direct"}], weights=[[20]])
    add("wire-steps", "accepted", "tree(17,18,1);kernel(20,[20])", translation="tree",
        steps=[{"by":"direct"},"guards","intro",{"split":65535},{"premise":0},"codec","refute","invert",
               {"specialize":[3,65535]},{"witness_var":2},{"exists":32767},"left","right","contracts",
               {"call":8},{"condition":9},"recurrence","records"], weights=[[20]])
    add("pruned", "accepted", "prepare(17);cuts(37,2);kernel(37,[37])", translation="pruned",
        cuts=[0,4294967295], weights=[[37]])
    for name in names:
        if name not in {"Tree","Pruned"} and name not in tags:
            label=snake(name)
            # Lifted products belong to one prepared identity. See services_cases.
            if name == "LiftedProducts":
                add("select-"+label, trace="", translation=label)
            elif name not in {"Direct","Expanded","Thin"}:
                add("select-"+label, trace=f"leaf(17,{label})", translation=label)
    for field,wrong in [("id","another"),("base",initial["goal"]),("goal",initial["base"]),("profile","other")]:
        add("wrong-"+field,trace="",**{field:wrong})
    for field in initial:
        cases["missing-"+field]=(wire({k:v for k,v in initial.items() if k!=field}),"rejected","")
    add("unknown-field", trace="", forged=True)
    add("unknown-selector", trace="", translation="exact_source")
    add("bad-digest", trace="", goal="a"*64)
    add("uppercase-digest", trace="", goal=initial["goal"].upper())
    add("wrong-weights-type", trace="", weights=["17"])
    for name,n in [("negative",-1),("float",17.0),("oversized",2**64),
                   ("above-signed",2**63),("max-u64",2**64-1)]:
        add(name, trace="", weights=[[n]])
    add("max-i64", trace=f"leaf(17,direct);kernel(17,[{2**63-1}])", weights=[[2**63-1]])
    add("empty-branches", translation="thin", weights=[])
    add("unused-component", trace="", components=["direct"])
    add("wrong-group-size", translation="components", components=["direct"], weights=[[18]])
    add("missing-part-weight",translation="components",components=["direct","expanded"],weights=[[18],[20]])
    add("extra-kernel-weight",weights=[[17],[99]])
    add("last-weight-false",translation="expanded",weights=[[18],[100]])
    add("runtime-error","inconclusive","leaf(17,direct);kernel(17,[999])",weights=[[999]])
    add("tree-declined", translation="tree", trace="tree(17,0,1)")
    add("step-wrong-shape",translation="tree",steps=[{"specialize":[1]}])
    add("step-out-of-range",translation="tree",steps=[{"exists":32768}])
    add("tree-has-parts",translation="tree",steps=["intro"],components=["direct"])
    add("unselected-step",steps=["intro"])
    add("unselected-cut",cuts=[0])
    add("missing-cut",translation="pruned")
    add("bad-cut-width",translation="pruned",cuts=[2**32])
    for optional in ("cuts","components","steps"):
        add("empty-"+optional, trace="", **{optional:[]})
    raw=wire(initial)
    for name,contents in [
        ("space",b" "+raw), ("trailing",raw+b"\n"),("reordered",json.dumps(initial,ensure_ascii=False).encode()),
        ("duplicate",raw[:-1]+b',"weights":[[17]]}'),("utf8-escape",raw.replace("λ".encode(),br"\u03bb")),
        ("bad-utf8",raw.replace("λ".encode(),b"\xff")),("null",b"null"),("too-long",b" "*(2**20+1)),
        ("zero-padded-number",raw.replace(b"[17]",b"[017]")),
    ]: cases[name]=(contents,"rejected","")
    return cases


def services_cases(names, tags):
    """V2 goals use ordinary and specialized preparation routes under the same Ofuda."""
    doc = json.loads(payloads(names, tags, identity_rules.PROFILE_4)["direct"][0])
    cases = {}
    def add(name, trace="", accepted=False, **changes):
        cases["v4-" + name] = (identity_rules.canonical(dict(doc, **changes)),
                                 "accepted" if accepted else "rejected", trace)
    add("raw", "leaf(17,direct);kernel(17,[17])", True)
    routes = [("prepare", identity_rules.PROFILE_4, 117),
              ("contiguous", identity_rules.CONTIGUOUS, 217),
              ("push", identity_rules.GUARDED_PUSH, 317),
              ("host", identity_rules.HOST_EQUALITY, 417),
              ("crypto", identity_rules.CRYPTO_EQUALITY, 1817),
              ("constructor", identity_rules.CLOSED_CONSTRUCTOR, 517),
              ("data", identity_rules.GUARDED_DATA, 617),
              ("records", identity_rules.RECORD_CASES, 817),
              ("finite", identity_rules.FINITE_COLLECTIONS, 717),
              ("equality", identity_rules.CONSTRUCTOR_EQUALITY, 917),
              ("sequences", identity_rules.RECORD_SEQUENCES, 1017),
              ("contracts", identity_rules.FINITE_CONTRACTS, 1918),
              ("models", identity_rules.CONTRACT_MODELS, 2019),
              ("symbolic", identity_rules.SYMBOLIC_MODELS, 2221),
              ("closed_store", identity_rules.CLOSED_STORE, 1117),
              ("record_paths", identity_rules.RECORD_PATHS, 1217),
              ("structural_wf", identity_rules.STRUCTURAL_WF, 1317),
              ("fold_step", identity_rules.FOLD_STEP, 1417),
              ("map_cancel", identity_rules.MAP_CANCEL, 1517),
              ("map_updates", identity_rules.MAP_UPDATES, 1617),
              ("record_concat", identity_rules.RECORD_CONCAT, 1717),
              ("joined_reads", identity_rules.JOINED_READS, 2317),
              ("branch_reads", identity_rules.BRANCH_READS, 2417),
              ("frame_reads", identity_rules.FRAME_READS, 2517),
              ("big_integers", identity_rules.BIG_INTEGERS, 2617),
              ("signed_ranges", identity_rules.SIGNED_RANGES, 2717),
              ("offset_frames", identity_rules.OFFSET_FRAMES, 2817),
              ("vector_slice", identity_rules.VECTOR_SLICE, 2917),
              ("field_slice", identity_rules.FIELD_SLICE, 3017)]
    for key, profile, goal in routes:
        route = dict(profile=profile, prepared=True)
        # The synthetic symbolic goal is 2121 before erasure and 21
        # afterwards. It uses the same normal preparation as "prepare".
        ordinary = {"contracts": 18, "models": 19, "symbolic": 21}.get(key, 17)
        original = 2121 if key == "symbolic" else ordinary
        start = "prepare(2121);" if key == "symbolic" else f"{key}({original});"
        add(key, start + f"leaf({goal},direct);kernel({goal},[{goal}])", True,
            **route, weights=[[goal]])
        add(key+"-tree", start + f"tree({goal},1,1);kernel({goal+3},[{goal+3}])", True,
            **route, translation="tree", steps=["intro"], weights=[[goal+3]])
        add(key+"-pruned", start + f"prepare({goal});cuts({goal+20},1);kernel({goal+20},[{goal+20}])",
            True, **route, translation="pruned", cuts=[0], weights=[[goal+20]])
        add(key+"-parts", start + f"components({goal},components);leaf({goal+1},direct);"
            f"leaf({goal+2},direct);kernel({goal+1},[{goal+1}]);kernel({goal+2},[{goal+2}])",
            True, **route, translation="components", components=["direct","direct"], weights=[[goal+1],[goal+2]])
        add(key+"-unprepared-weight", start + f"leaf({goal},direct);kernel({goal},[{original}])", **route, weights=[[original]])
        for field, value in [("base",doc["goal"]),("id","wrong"),("goal",doc["base"])]:
            add(key+"-wrong-"+field, **route, **{field:value}, weights=[[goal]])
        # A canonical witness for one prepared goal cannot authorize a
        # different preparation selected by changing only its profile.
        for other, _, weight in routes:
            if other != key:
                # Non-contract routes add their offset to the erased goal.
                if other not in ("contracts", "models", "symbolic"):
                    weight += ordinary - 17
                add(key+"-with-"+other, start + f"leaf({goal},direct);kernel({goal},[{weight}])",
                    **route, weights=[[weight]])
        if profile != identity_rules.PROFILE_4:
            add(key+"-no-flag", profile=profile, weights=[[goal]])
            add(key+"-unknown", profile=profile+"0", prepared=True)
        legacy = identity_rules.PROFILE if key == "prepare" else profile
        data = identity_rules.canonical(dict(doc, profile=legacy, prepared=True, weights=[[goal]]))
        cases["v3-"+("prepared" if key == "prepare" else key)] = (data, "rejected", "")
    # Only the big integer identity admits lifted products, as a translation,
    # a component or a proof step. Every other route refuses before preparing.
    lifted = [("", dict(translation="lifted_products")),
              ("-part", dict(translation="components", components=["direct", "lifted_products"])),
              ("-step", dict(translation="tree", steps=["intro", {"by": "lifted_products"}]))]
    for form, change in lifted:
        for key, profile, goal in routes:
            if key == "big_integers":
                continue
            weights = [[goal+1], [goal+2]] if form == "-part" else [[goal+3 if form == "-step" else goal]]
            add("lifted-"+key+form, profile=profile, prepared=True, weights=weights, **change)
        add("lifted-raw"+form, weights=[[18], [19]] if form == "-part" else [[20 if form == "-step" else 17]], **change)
    big = dict(profile=identity_rules.BIG_INTEGERS, prepared=True)
    add("lifted", "big_integers(17);leaf(2617,lifted_products);kernel(2617,[2617])", True, **big,
        weights=[[2617]], translation="lifted_products")
    # Both ordinary identities and the other contract profile must be refused
    # even with valid weights for the selected route. The synthetic goal 20
    # exercises the fail-closed case where both input predicates hold.
    for key, original, profile, goal, other in [
            ("contracts", 18, identity_rules.FINITE_CONTRACTS, 1918, "models"),
            ("models", 19, identity_rules.CONTRACT_MODELS, 2019, "contracts")]:
        add(key+"-plain", weights=[[original]])
        add(key+"-fallback", prepared=True, weights=[[original+100]])
        add(key+"-contiguous", profile=identity_rules.CONTIGUOUS, prepared=True, weights=[[original+200]])
        add("ordinary-"+key, key+"(17)", profile=profile, prepared=True, weights=[[goal]])
        add(other+"-profile-"+key, profile=profile, prepared=True, weights=[[goal]])
        add("both-"+key, profile=profile, prepared=True, weights=[[goal]])
        # This goal has the concrete predicate and symbolic facts. Give it
        # valid weights for normal preparation of the full symbolic goal.
        # Only the concrete route's precedence should prevent its replay.
        add(key+"-symbolic", profile=identity_rules.SYMBOLIC_MODELS, prepared=True,
            weights=[[original + 2100 + 100]])
    # The symbolic route is optional when an ordinary proof can replay
    # after erasure. Neither the original input nor the normal preparation
    # of the full symbolic goal may leak into any ordinary route.
    add("symbolic-plain", "leaf(21,direct);kernel(21,[21])", True, weights=[[21]])
    add("symbolic-plain-leak", "leaf(21,direct);kernel(21,[2121])", weights=[[2121]])
    for key, profile, weight in routes:
        if key in ("contracts", "models", "symbolic"):
            continue
        erased = weight - 17 + 21
        start = f"{key}(21);leaf({erased},direct);kernel({erased},"
        add("symbolic-ordinary-"+key, start + f"[{erased}])", True,
            profile=profile, prepared=True, weights=[[erased]])
        add("symbolic-leak-"+key, start + f"[{erased+2100}])",
            profile=profile, prepared=True, weights=[[erased+2100]])
    add("ordinary-symbolic", profile=identity_rules.SYMBOLIC_MODELS, prepared=True, weights=[[117]])
    add("symbolic-declined", "prepare(2122)", profile=identity_rules.SYMBOLIC_MODELS, prepared=True,
        weights=[[2122]])
    # In goal 23 a bound variable repeats an identity. Its weights are valid, so only a
    # scope check refuses it. Without preparation either check does. A preparation could
    # remove the repetition, so the first check must come before it.
    add("scope-repeated", weights=[[23]])
    add("scope-prepared", prepared=True, weights=[[123]])
    # Preparing goal 24 repeats an identity. The pruned route has no other check of its goal.
    add("scope-copied", "prepare(24)", prepared=True, translation="pruned", cuts=[0], weights=[[144]])
    add("v3", profile=identity_rules.PROFILE)
    add("explicit-false", prepared=False)
    add("integer", prepared=1)
    return cases


def rust_dependencies():
    # Obtain the exact locked cargo units, including serde's proc-macro crate.
    cmd=["cargo","build","--offline","--locked","-p","makoto-base","--message-format=json"]
    artifacts=subprocess.run(cmd,cwd=ROOT,check=True,text=True,stdout=subprocess.PIPE).stdout
    libs={}
    for line in artifacts.splitlines():
        message=json.loads(line)
        if message["reason"]=="compiler-artifact":
            for path in message["filenames"]:
                if path.endswith(".rlib"): libs[message["target"]["name"]]=Path(path)
    return libs


def replay_cases(items, names, tags):
    selectors, step, cert, encode, check, replay, limit, profile=items
    cases=payloads(names,tags,profile.split('"')[1])
    cases.update(services_cases(names, tags))
    mutations=[
        ("CONTIGUOUS && version == Version::V4 && cert.prepared", "CONTIGUOUS && version == Version::V4", "v4-contiguous-no-flag"),
        ("GUARDED_PUSH && version == Version::V4 && cert.prepared", "GUARDED_PUSH && version == Version::V4", "v4-push-no-flag"),
        ("RECORD_CASES && version == Version::V4 && cert.prepared", "RECORD_CASES && version == Version::V4", "v4-records-no-flag"),
        ("FINITE_COLLECTIONS && version == Version::V4 && cert.prepared", "FINITE_COLLECTIONS && version == Version::V4", "v4-finite-no-flag"),
        ("CONSTRUCTOR_EQUALITY && version == Version::V4 && cert.prepared", "CONSTRUCTOR_EQUALITY && version == Version::V4", "v4-equality-no-flag"),
        ("linear4::prepare_equality(&obligation.goal, definitions)?", "obligation.goal", "v4-equality-unprepared-weight"),
        ("linear4::prepare_equality(", "linear4::prepare_constructor(", "v4-equality-with-constructor"),
        ("FINITE_CONTRACTS && version == Version::V4 && cert.prepared", "FINITE_CONTRACTS && version == Version::V4", "v4-contracts-no-flag"),
        ("!contracts && version == Version::V4 && definitions.contract_cases(&obligation.goal)", "false", "v4-contracts-plain"),
        ("!contracts && version == Version::V4 && definitions.contract_cases(&obligation.goal)",
         "!contracts && !symbolic && version == Version::V4 && definitions.contract_cases(&obligation.goal)",
         "v4-contracts-symbolic"),
        ("linear4::prepare_contract_cases(&obligation.goal, definitions)?", "obligation.goal", "v4-contracts-unprepared-weight"),
        ("linear4::prepare_contract_cases(", "linear4::prepare_collections(", "v4-contracts-with-finite"),
        ("CONTRACT_MODELS && version == Version::V4 && cert.prepared", "CONTRACT_MODELS && version == Version::V4", "v4-models-no-flag"),
        ("!models && version == Version::V4 && definitions.contract_models(&obligation.goal)", "false", "v4-models-plain"),
        ("!models && version == Version::V4 && definitions.contract_models(&obligation.goal)",
         "!models && !symbolic && version == Version::V4 && definitions.contract_models(&obligation.goal)",
         "v4-models-symbolic"),
        ("linear4::prepare_contract_models(&obligation.goal, definitions)?", "obligation.goal", "v4-models-unprepared-weight"),
        ("linear4::prepare_contract_models(", "linear4::prepare_collections(", "v4-models-with-finite"),
        ("SYMBOLIC_MODELS && version == Version::V4 && cert.prepared", "SYMBOLIC_MODELS && version == Version::V4", "v4-symbolic-no-flag"),
        ("linear4::prepare_symbolic_models(obligation, definitions)?", "obligation.goal", "v4-symbolic-unprepared-weight"),
        ("linear4::prepare_symbolic_models(obligation, definitions)?", "linear4::prepare(&obligation.goal, definitions)?", "v4-ordinary-symbolic"),
        ("linear4::prepare_symbolic_models(obligation, definitions)?", "linear4::prepare_symbolic_models(obligation, definitions).unwrap_or(obligation.goal)", "v4-symbolic-declined"),
        ("single_scope(&obligation.goal)?;", "", "v4-scope-prepared"),
        ("single_scope(goal)?;", "", "v4-scope-copied"),
        ("obligation.for_model_proof(symbolic)", "obligation.for_model_proof(symbolic || !cert.prepared)", "v4-symbolic-plain-leak"),
        ("obligation.for_model_proof(symbolic)", "obligation.for_model_proof(cert.prepared)", "v4-symbolic-leak-prepare"),
        ("RECORD_SEQUENCES && version == Version::V4 && cert.prepared", "RECORD_SEQUENCES && version == Version::V4", "v4-sequences-no-flag"),
        ("linear4::prepare_sequences(&obligation.goal, definitions)?", "obligation.goal", "v4-sequences-unprepared-weight"),
        ("linear4::prepare_sequences(", "linear4::prepare_records(", "v4-sequences-with-records"),
        ("linear4::prepare_sequences(", "linear4::prepare_equality(", "v4-sequences-with-equality"),
        ("CLOSED_STORE && version == Version::V4 && cert.prepared", "CLOSED_STORE && version == Version::V4", "v4-closed_store-no-flag"),
        ("linear4::prepare_closed_store(&obligation.goal, definitions)?", "obligation.goal", "v4-closed_store-unprepared-weight"),
        ("linear4::prepare_closed_store(", "linear4::prepare_records(", "v4-closed_store-with-records"),
        ("linear4::prepare_closed_store(", "linear4::prepare_equality(", "v4-closed_store-with-equality"),
        ("RECORD_PATHS && version == Version::V4 && cert.prepared", "RECORD_PATHS && version == Version::V4", "v4-record_paths-no-flag"),
        ("linear4::prepare_record_paths(&obligation.goal, definitions)?", "obligation.goal", "v4-record_paths-unprepared-weight"),
        ("linear4::prepare_record_paths(", "linear4::prepare_records(", "v4-record_paths-with-records"),
        ("linear4::prepare_record_paths(", "linear4::prepare_equality(", "v4-record_paths-with-equality"),
        ("STRUCTURAL_WF && version == Version::V4 && cert.prepared", "STRUCTURAL_WF && version == Version::V4", "v4-structural_wf-no-flag"),
        ("linear4::prepare_structural_wf(&obligation.goal, definitions)?", "obligation.goal", "v4-structural_wf-unprepared-weight"),
        ("linear4::prepare_structural_wf(", "linear4::prepare_records(", "v4-structural_wf-with-records"),
        ("linear4::prepare_structural_wf(", "linear4::prepare_equality(", "v4-structural_wf-with-equality"),
        ("FOLD_STEP && version == Version::V4 && cert.prepared", "FOLD_STEP && version == Version::V4", "v4-fold_step-no-flag"),
        ("linear4::prepare_fold_step(&obligation.goal, definitions)?", "obligation.goal", "v4-fold_step-unprepared-weight"),
        ("linear4::prepare_fold_step(", "linear4::prepare_structural_wf(", "v4-fold_step-with-structural_wf"),
        ("linear4::prepare_fold_step(", "linear4::prepare_map_cancel(", "v4-fold_step-with-map_cancel"),
        ("MAP_CANCEL && version == Version::V4 && cert.prepared", "MAP_CANCEL && version == Version::V4", "v4-map_cancel-no-flag"),
        ("linear4::prepare_map_cancel(&obligation.goal, definitions)?", "obligation.goal", "v4-map_cancel-unprepared-weight"),
        ("linear4::prepare_map_cancel(", "linear4::prepare_structural_wf(", "v4-map_cancel-with-structural_wf"),
        ("linear4::prepare_map_cancel(", "linear4::prepare_fold_step(", "v4-map_cancel-with-fold_step"),
        ("linear4::prepare_map_cancel(", "linear4::prepare_map_updates(", "v4-map_cancel-with-map_updates"),
        ("MAP_UPDATES && version == Version::V4 && cert.prepared", "MAP_UPDATES && version == Version::V4", "v4-map_updates-no-flag"),
        ("linear4::prepare_map_updates(&obligation.goal, definitions)?", "obligation.goal", "v4-map_updates-unprepared-weight"),
        ("linear4::prepare_map_updates(", "linear4::prepare_map_cancel(", "v4-map_updates-with-map_cancel"),
        ("linear4::prepare_map_updates(", "linear4::prepare_fold_step(", "v4-map_updates-with-fold_step"),
        ("linear4::prepare_map_updates(", "linear4::prepare_record_concat(", "v4-map_updates-with-record_concat"),
        ("RECORD_CONCAT && version == Version::V4 && cert.prepared", "RECORD_CONCAT && version == Version::V4", "v4-record_concat-no-flag"),
        ("linear4::prepare_record_concat(&obligation.goal, definitions)?", "obligation.goal", "v4-record_concat-unprepared-weight"),
        ("linear4::prepare_record_concat(", "linear4::prepare_map_updates(", "v4-record_concat-with-map_updates"),
        ("linear4::prepare_record_concat(", "linear4::prepare_map_cancel(", "v4-record_concat-with-map_cancel"),
        ("JOINED_READS && version == Version::V4 && cert.prepared", "JOINED_READS && version == Version::V4", "v4-joined_reads-no-flag"),
        ("linear4::prepare_joined_reads(&obligation.goal, definitions)?", "obligation.goal", "v4-joined_reads-unprepared-weight"),
        ("linear4::prepare_joined_reads(", "linear4::prepare_guarded_data(", "v4-joined_reads-with-data"),
        ("linear4::prepare_guarded_data(", "linear4::prepare_joined_reads(", "v4-data-with-joined_reads"),
        ("BRANCH_READS && version == Version::V4 && cert.prepared", "BRANCH_READS && version == Version::V4", "v4-branch_reads-no-flag"),
        ("linear4::prepare_branch_reads(&obligation.goal, definitions)?", "obligation.goal", "v4-branch_reads-unprepared-weight"),
        ("linear4::prepare_branch_reads(", "linear4::prepare_joined_reads(", "v4-branch_reads-with-joined_reads"),
        ("linear4::prepare_joined_reads(", "linear4::prepare_branch_reads(", "v4-joined_reads-with-branch_reads"),
        ("VECTOR_SLICE && version == Version::V4 && cert.prepared", "VECTOR_SLICE && version == Version::V4", "v4-vector_slice-no-flag"),
        ("linear4::prepare_vector_slice(&obligation.goal)?", "obligation.goal", "v4-vector_slice-unprepared-weight"),
        ("linear4::prepare_vector_slice(&obligation.goal)?", "linear4::prepare_contiguous(&obligation.goal, definitions)?", "v4-vector_slice-with-contiguous"),
        ("FIELD_SLICE && version == Version::V4 && cert.prepared", "FIELD_SLICE && version == Version::V4", "v4-field_slice-no-flag"),
        ("linear4::prepare_field_slice(&obligation.goal, definitions)?", "obligation.goal", "v4-field_slice-unprepared-weight"),
        ("linear4::prepare_field_slice(&obligation.goal, definitions)?", "linear4::prepare_vector_slice(&obligation.goal)?", "v4-field_slice-with-vector_slice"),
        ("linear4::prepare_vector_slice(&obligation.goal)?", "linear4::prepare_field_slice(&obligation.goal, definitions)?", "v4-vector_slice-with-field_slice"),
        ("FRAME_READS && version == Version::V4 && cert.prepared", "FRAME_READS && version == Version::V4", "v4-frame_reads-no-flag"),
        ("SIGNED_RANGES && version == Version::V4 && cert.prepared", "SIGNED_RANGES && version == Version::V4", "v4-signed_ranges-no-flag"),
        ("OFFSET_FRAMES && version == Version::V4 && cert.prepared", "OFFSET_FRAMES && version == Version::V4", "v4-offset_frames-no-flag"),
        ("linear4::prepare_frame_reads(&obligation.goal, definitions)?", "obligation.goal", "v4-frame_reads-unprepared-weight"),
        ("linear4::prepare_signed_ranges(&obligation.goal, definitions)?", "obligation.goal", "v4-signed_ranges-unprepared-weight"),
        ("linear4::prepare_offset_frames(&obligation.goal, definitions)?", "obligation.goal", "v4-offset_frames-unprepared-weight"),
        ("linear4::prepare_frame_reads(", "linear4::prepare_branch_reads(", "v4-frame_reads-with-branch_reads"),
        ("linear4::prepare_signed_ranges(", "linear4::prepare_frame_reads(", "v4-signed_ranges-with-frame_reads"),
        ("linear4::prepare_offset_frames(", "linear4::prepare_signed_ranges(", "v4-offset_frames-with-signed_ranges"),
        ("linear4::prepare_branch_reads(", "linear4::prepare_frame_reads(", "v4-branch_reads-with-frame_reads"),
        ("lifted(&cert.translation)", "false", "v4-lifted-prepare"),
        ("lifted(&cert.translation)", "false", "v4-lifted-raw"),
        ("cert.components.iter().any(lifted)", "false", "v4-lifted-contiguous-part"),
        ("matches!(s, derivation::Step::By(t) if lifted(t))", "false && matches!(s, derivation::Step::By(t) if lifted(t))", "v4-lifted-record_concat-step"),
        ("BIG_INTEGERS && version == Version::V4 && cert.prepared", "BIG_INTEGERS && version == Version::V4", "v4-big_integers-no-flag"),
        ("linear4::prepare_big_integers(&obligation.goal, definitions)?", "obligation.goal", "v4-big_integers-unprepared-weight"),
        ("linear4::prepare_big_integers(", "linear4::prepare_record_concat(", "v4-big_integers-with-record_concat"),
        ("linear4::prepare_frame_reads(", "linear4::prepare_signed_ranges(", "v4-frame_reads-with-signed_ranges"),
        ("linear4::prepare_signed_ranges(", "linear4::prepare_offset_frames(", "v4-signed_ranges-with-offset_frames"),
        ("linear4::prepare_records(&obligation.goal, definitions)?", "obligation.goal", "v4-records-unprepared-weight"),
        ("linear4::prepare_collections(&obligation.goal, definitions)?", "obligation.goal", "v4-finite-unprepared-weight"),
        ("linear4::prepare_records(", "linear4::prepare_constructor(", "v4-records-with-constructor"),
        ("linear4::prepare_collections(", "linear4::prepare_constructor(", "v4-finite-with-constructor"),
        ("GUARDED_DATA && version == Version::V4 && cert.prepared", "GUARDED_DATA && version == Version::V4", "v4-data-no-flag"),
        ("linear4::prepare_guarded_data(&obligation.goal, definitions)?", "obligation.goal", "v4-data-unprepared-weight"),
        ("linear4::prepare_guarded_data(", "linear4::prepare_constructor(", "v4-data-with-constructor"),
        ("CLOSED_CONSTRUCTOR && version == Version::V4 && cert.prepared", "CLOSED_CONSTRUCTOR && version == Version::V4", "v4-constructor-no-flag"),
        ("linear4::prepare_constructor(&obligation.goal, definitions)?", "obligation.goal", "v4-constructor-unprepared-weight"),
        ("linear4::prepare_constructor(", "linear4::prepare_host(", "v4-constructor-with-host"),
        ("HOST_EQUALITY && version == Version::V4 && cert.prepared", "HOST_EQUALITY && version == Version::V4", "v4-host-no-flag"),
        ("CRYPTO_EQUALITY && version == Version::V4 && cert.prepared", "CRYPTO_EQUALITY && version == Version::V4", "v4-crypto-no-flag"),
        ("linear4::prepare_crypto(&obligation.goal, definitions)?", "obligation.goal", "v4-crypto-unprepared-weight"),
        ("linear4::prepare_crypto(", "linear4::prepare_host(", "v4-crypto-with-host"),
        ("linear4::prepare_host(", "linear4::prepare_crypto(", "v4-host-with-crypto"),
        ("linear4::prepare_push(&obligation.goal, definitions)?", "obligation.goal", "v4-push-unprepared-weight"),
        ("linear4::prepare_host(&obligation.goal, definitions)?", "obligation.goal", "v4-host-unprepared-weight"),
        ("linear4::prepare_push(", "linear4::prepare_contiguous(", "v4-push-with-contiguous"),
        ("linear4::prepare_host(", "linear4::prepare_push(", "v4-host-with-push"),
        ("(!halves && !push && !host && !crypto && !constructor && !data && !records && !finite && !equality && !sequences && !contracts && !models && !symbolic && !closed_store && !record_paths && !structural_wf && !fold_step && !map_cancel && !map_updates && !record_concat && !joined_reads && !branch_reads && !vector_slice && !field_slice && !frame_reads && !signed_ranges && !offset_frames && !big_integers && cert.profile != version.profile())", "false", "v4-v3"),
        ("if cert.prepared && version != Version::V4", "if false && cert.prepared && version != Version::V4", "v3-prepared"),
        ("linear4::prepare_contiguous(&obligation.goal, definitions)?", "obligation.goal", "v4-contiguous-unprepared-weight"),
        ("linear4::prepare(&obligation.goal, definitions)?", "obligation.goal", "v4-prepare-unprepared-weight"),
        ("cert.encode()? != bytes", "false && cert.encode()? != bytes", "space"),
        ("cert.base != base", "false && cert.base != base", "v4-contiguous-wrong-base"),
        ("|| cert.id != obligation.id", "", "v4-prepare-wrong-id"),
        ("cert.goal != g.bundle.goal_names[i].digest", "false && cert.goal != g.bundle.goal_names[i].digest", "wrong-goal"),
        ("goals.len() != cert.components.len()", "false && goals.len() != cert.components.len()", "wrong-group-size"),
        ("branches.iter().zip(&cert.weights)", "branches.iter().zip(&cert.weights).take(1)", "last-weight-false"),
        ("kernel::check(branch, weights).map_err(ReplayError::Inconclusive)?", "kernel::check(branch, weights).unwrap_or(true)", "runtime-error"),
    ]
    functions=[]
    wrappers=[]
    for index,mut in enumerate([None,*mutations]):
        current=check
        if mut:
            before, after, _=mut
            if current.count(before)!=1: raise ValueError(f"absent mutation {before}")
            current=current.replace(before,after)
            # A changed control path must change the generated artifact or fail the lift.
            source=MODULE.read_text()
            try: changed=extract(source.replace(before,after),DERIVATION.read_text())[0]
            except (KeyError, ValueError): pass
            else:
                if changed==extract(source,DERIVATION.read_text())[0]: raise ValueError("untracked replay mutation")
        functions.append(current.replace("fn check(",f"fn check{index}(",1))
        wrappers.append(f"replay{index}")
        functions.append(replay.replace("fn replay(",f"fn replay{index}(",1).replace("match check(",f"match check{index}("))
    harness=(HERE/"evidence_decoder.rs").read_text()
    harness=harness.replace("// SCHEMA","\n".join([limit,profile,selectors,cert,encode]))
    symbolic = item(MODULE.with_name("linear4.rs").read_text(), "prepare_symbolic_models")
    harness=harness.replace("// SYMBOLIC", symbolic).replace("// PROJECTION", symbolic_projection())
    harness=harness.replace("// SCOPE", scope_check())
    harness=harness.replace("// STEPS",step).replace("// CHECKERS","\n".join(functions))
    harness=harness.replace("/* RUNNERS */",",".join(wrappers))
    libs = rust_dependencies()
    with tempfile.TemporaryDirectory(prefix="makoto-serialized-evidence-") as temp:
        temp=Path(temp)
        (temp/"main.rs").write_text(harness)
        executable=temp/"audit"
        rust=["rustc","--edition=2021",str(temp/"main.rs"),"-o",str(executable),
              "-L","dependency="+str(libs["serde"].parent)]
        for lib in ["serde","serde_json","makoto_base"]:
            rust.extend(["--extern",lib+"="+str(libs[lib])])
        subprocess.run(rust,check=True)
        for name,(wire,_,_) in cases.items(): (temp/name).write_bytes(wire)
        for index,mut in enumerate([None,*mutations]):
            active=[mut[2]] if mut else list(cases)
            result=subprocess.check_output([executable,temp,str(index),*active],text=True)
            for line, expected in zip(result.splitlines(), active, strict=True):
                actual,status,trace=line.split("|")
                _,want,expect_trace=cases[expected]
                if mut: want,expect_trace="accepted",None
                if actual!=expected or status!=want or (expect_trace is not None and trace!=expect_trace):
                    raise ValueError(f"{expected}: got {status} {trace}; expected {want} {expect_trace}")
    print(f"Rust certificate audit: {len(cases)} inputs, {len(names)} selectors, {len(mutations)} replay mutations")


if __name__=="__main__": main()
