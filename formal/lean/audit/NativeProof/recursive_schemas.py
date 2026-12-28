"""Lift Ukehi's countdown term walk and admission sequence for RecursiveSchemas.

The complete text of the `Descent` fields, `Descent::walk`, `intern`,
`number`, `new`, `check_requires`, `scoped`, the fact limit of `assume`, the
traversal budget, `measure` and `assess` is pinned, and with the binder check
of binder-scope.patch also `enter` and `leave`. Each decision the Lean model
depends on is a listed alternative that becomes a constant of
RecursiveSchemasSource.lean. Any other change to the pinned text is rejected
and needs a new interpretation. The pins compare normalized text; they do not
execute the Rust code.

The Lean model covers the ordinary measure path. In revisions with linked
folds we also check the exact fallback dispatch, outside that model. The
linked recognizer's own admission conditions need separate qualification.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUTPUT = HERE / "RecursiveSchemasSource.lean"
DESCENT = "crates/ukehi/src/countdown/descent.rs"
COUNTDOWN = "crates/ukehi/src/countdown.rs"
CHAIN = [
    "RecursiveSchemasSource", "RecursiveSchemas", "RecursiveSchemaKeys", "RecursiveSchemaCalls",
    "RecursiveSchemaWalk", "RecursiveSchemaSound", "RecursiveSchemaDecl", "RecursiveSchemaProgram",
    "RecursiveSchemaModel", "RecursiveSchemaCorpus",
]
REJECT = re.compile(r'Err\("(?:[^"\\]|\\.)*"\)')
STRING = re.compile(r'"(?:[^"\\]|\\.)*"')


def compact(text):
    """Remove comments and whitespace outside string literals. Diagnostic text
    cannot affect acceptance and is replaced by REJECT."""
    text = re.sub(r"//[^\n]*", "", text)
    parts, last = [], 0
    for literal in STRING.finditer(text):
        parts += [re.sub(r"\s+", "", text[last:literal.start()]), literal[0]]
        last = literal.end()
    return REJECT.sub("Err(REJECT)", "".join([*parts, re.sub(r"\s+", "", text[last:])]))


def method(source, name, following):
    parts = source.split(f"fn {name}(", 1)
    if len(parts) != 2:
        raise ValueError(f"missing method {name}")
    return compact(parts[1].split(f"fn {following}(", 1)[0])


def lift(text, pieces, what):
    """Match literal pieces and named alternatives; return each alternative's value."""
    regex, choices = "", {}
    for piece in pieces:
        if isinstance(piece, str):
            regex += re.escape(piece)
        else:
            name, options = piece
            choices[name] = options
            regex += f"(?P<{name}>" + "|".join(map(re.escape, options)) + ")"
    match = re.fullmatch(regex, text)
    if not match:
        raise ValueError(f"unsupported {what}")
    return {name: options[match[name]] for name, options in choices.items()}


def flag(name, present, absent=""):
    return (name, {present: True, absent: False})


# The binder check of binder-scope.patch: a witness, pattern or quantifier
# binder enters `scope` and must differ from every parameter, enclosing let and
# enclosing scoped binder; a let binder must not be in `scope`.
WITNESS = "letwitness=matcht{Term::Dite(w,..)|Term::CDite(_,w,..)=>Some(w.id),_=>None,};self.enter(witness)?;"
PATTERN = "for(pattern,a)inarms{letbound=matchpattern{Pat::Some(Some(x))=>Some(x.id),_=>None,};self.enter(bound)?;"
ENTER = ("&mutself,b:Option<Bid>)->Check{matchb{Some(b)ifself.env.contains_key(&b)||!self.scope.insert(b)=>"
         "{Err(REJECT)}_=>Ok(()),}}")
LEAVE = "&mutself,b:Option<Bid>){ifletSome(b)=b{self.scope.remove(&b);}}"
NUMBER = "&self,v:Key)->Option<i128>{ifletSymbol::Int(n)=self.nodes[v]{Some(n)}else{None}}"
FIELDS = [
    "structDescent<'a>{own:&'aQName,measure:Measure,params:Vec<Key>,table:HashMap<Symbol,Key>,nodes:Vec<Symbol>,"
    "env:BTreeMap<Bid,Key>,",
    ("_fieldScope", {"": False, "scope:BTreeSet<Bid>,": True}),
    "facts:Vec<(Op,Key,Key)>,budget:Budget,pubcalls:usize,}",
]

WALK = [
    "&mutself,t:&Term,d:usize)->Result<Key,&'staticstr>{self.budget.visit(d)?;letdepth=d+1;"
    "letnode=matcht{Term::Var(id)=>{returnOk(self.env.get(id).copied()"
    ".unwrap_or_else(||self.intern(Symbol::Var(*id))))}"
    "Term::Int(n)=>i128::try_from(n).map_or(Symbol::Unknown,Symbol::Int),"
    "Term::Not(a)=>Symbol::Not(self.walk(a,depth)?),"
    "Term::Infix(op,a,b)=>{letl=self.walk(a,depth)?;letr=self.walk(b,depth)?;",
    ("infixSwap", {"Symbol::Bin(*op,l,r)": False, "Symbol::Bin(*op,r,l)": True}),
    "}Term::Ite(c,a,b)|Term::CIte(_,c,a,b)|Term::Dite(_,c,a,b)|Term::CDite(_,_,c,a,b)=>{"
    "letguard=self.walk(c,depth)?;",
    ("_witnessEnter", {"": False, WITNESS: True}),
    "self.scoped(guard,",
    # The two scope polarities are lifted by lowering.sh recursive_descent.
    ("_trueScope", {"true": None, "false": None}),
    ",a,depth)?;self.scoped(guard,",
    ("_falseScope", {"true": None, "false": None}),
    ",b,depth)?;",
    ("_witnessLeave", {"": False, "self.leave(witness);": True}),
    "Symbol::Unknown}Term::Let(b,_,v,body)=>{letrhs=self.walk(v,depth)?;",
    # (letCollision, binder scope)
    ("_let", {"ifself.env.insert(b.id,rhs).is_some(){returnErr(REJECT);}": (True, False),
              "self.env.insert(b.id,rhs);": (False, False),
              "ifself.scope.contains(&b.id)||self.env.insert(b.id,rhs).is_some(){returnErr(REJECT);}": (True, True),
              "ifself.scope.contains(&b.id){returnErr(REJECT);}self.env.insert(b.id,rhs);": (False, True)}),
    "letk=self.walk(body,depth)?;self.env.remove(&b.id);",
    ("letReturnsBody", {"returnOk(k);": True, "returnOk(rhs);": False}),
    "}Term::App(head,args)=>{letmutkeys=vec![];forainargs{keys.push(self.walk(a,depth)?);}"
    "match(&**head,keys.as_slice()){(Term::SpecFn{module,name},_)"
    "if&self.own.module==module&&&self.own.name==name=>{",
    flag("selfCallChecked", "self.descent(&keys)?;"),
    "self.calls+=1;Symbol::Unknown}(Term::SpecFn{module,name},_)=>{Symbol::Call(module.clone(),name.clone(),keys)}"
    "(Term::Const(\"Makoto.Seq.len\"),[s])=>Symbol::Len(*s),"
    "(Term::Const(\"Makoto.Seq.get\"),[s,i])=>Symbol::Get(*s,*i),"
    "(Term::Const(\"Makoto.Seq.subrange\"),[s,a,b])=>",
    ("prefixSwap", {"Symbol::Prefix(*s,*a,*b)": False, "Symbol::Prefix(*s,*b,*a)": True}),
    ",_=>{",
    flag("fallbackHead", "self.walk(head,depth)?;"),
    "Symbol::Unknown}}}",
    flag("bareSelfRejected",
         "Term::SpecFn{module,name}ifmodule==&self.own.module&&name==&self.own.name=>{returnErr(REJECT)}"),
    "Term::Forall(b,_,a)|Term::Exists(b,_,a)=>{",
    # (quantifierCollision, binder scope)
    ("_quant", {"ifself.env.contains_key(&b.id){returnErr(REJECT);}": (True, False),
                "": (False, False),
                "self.enter(Some(b.id))?;": (True, True),
                "if!self.scope.insert(b.id){returnErr(REJECT);}": (False, True)}),
    flag("quantifierBody", "self.walk(a,depth)?;"),
    ("_quantLeave", {"": False, "self.leave(Some(b.id));": True}),
    "Symbol::Unknown}Term::BNot(a)|Term::Neg(a)|Term::Proj(a,_)=>{self.walk(a,depth)?;Symbol::Unknown}"
    "Term::StructUpdate(a,_,b)=>{self.walk(a,depth)?;self.walk(b,depth)?;Symbol::Unknown}"
    "Term::Match(s,arms)=>{self.walk(s,depth)?;",
    ("_patternEnter", {"for(_,a)inarms{": False, PATTERN: True}),
    "self.walk(a,depth)?;",
    ("_patternLeave", {"": False, "self.leave(bound);": True}),
    "}Symbol::Unknown}"
    "Term::ListLit(_,xs)=>{forainxs{self.walk(a,depth)?;}Symbol::Unknown}"
    "Term::StructLit(_,fields)=>{for(_,f)infields{self.walk(f,depth)?;}Symbol::Unknown}"
    "Term::Hole=>returnErr(REJECT),"
    "Term::Const(_)|Term::SpecFn{..}|Term::Ctor{..}|Term::Nat(_)|Term::True|Term::False|Term::BTrue"
    "|Term::BFalse|Term::Unit|Term::Type(_)|Term::NoneLit(_)=>Symbol::Unknown,};Ok(self.intern(node))}}",
]

INTERN = [
    "&mutself,s:Symbol)->Key{",
    ("internsUnknown", {"ifs!=Symbol::Unknown{": False, "{": True}),
    "ifletSome(&id)=self.table.get(&s){returnid;}self.table.insert(s.clone(),self.nodes.len());}"
    "letid=self.nodes.len();self.nodes.push(s);id}",
]

NEW = [
    "own:&'aQName,measure:Measure,params:&[Bv])->Self{letmutstate=Self{own,measure,params:vec![],"
    "table:HashMap::new(),nodes:vec![],env:BTreeMap::new(),",
    ("_newScope", {"": False, "scope:BTreeSet::new(),": True}),
    "facts:vec![],budget:Budget{left:MAX_NODES},calls:0,};forpinparams{letid=state.intern(Symbol::Var(p.id));"
    "state.params.push(id);state.env.insert(p.id,id);}state}",
]

REQUIRES = ("&mutself,terms:&[Term])->Check{letmutguards=vec![];fortinterms{guards.push(self.walk(t,0)?);}"
            "ifself.calls!=0{returnErr(REJECT);}forkinguards{self.assume(k,true,0)?;}Ok(())}")

SCOPED = ("&mutself,guard:Key,truth:bool,t:&Term,d:usize)->Result<Key,&'staticstr>{"
          "letmark=self.facts.len();self.assume(guard,truth,d)?;letk=self.walk(t,d)?;"
          "self.facts.truncate(mark);Ok(k)}")

ASSUME = re.compile(
    re.escape("&mutself,k:Key,truth:bool,depth:usize)->Check{self.budget.visit(depth)?;matchself.nodes[k]{"
              "Symbol::Not(a)=>self.assume(a,!truth,depth+1)?,Symbol::Bin(Op::And,a,b)iftruth=>{"
              "self.assume(a,true,depth+1)?;self.assume(b,true,depth+1)?;}Symbol::Bin(op,a,b)=>{"
              "let(op,l,r)=match(op,truth){")
    # The comparison arms are lifted by lowering.sh recursive_descent.
    + r"(?:\(Op::\w+,(?:true|false)\)\|\(Op::\w+,(?:true|false)\)=>\(Op::\w+,[ab],[ab]\),)+"
    + re.escape("_=>returnOk(()),};ifself.facts.len()>=") + r"(\d+)"
    + re.escape("{returnErr(LIMIT);}self.facts.push((op,l,r));}_=>{}}Ok(())}")
)

VISIT = "fnvisit(&mutself,depth:usize)->Check{ifdepth>MAX_DEPTH||self.left==0{returnErr(LIMIT);}self.left-=1;Ok(())}}"

MEASURE = (
    "fnmeasure(f:&SpecFn)->Option<Measure>{let[m]=f.decreases.as_slice()else{returnNone;};"
    "letparam=|arg:&Spec,list:bool|{letSpecKind::Local(id)=arg.kindelse{returnNone;};"
    "letty=&f.locals.get(id.index())?.ty;if!((list&&matches!(ty,Ty::Seq(_)))||(!list&&*ty==Ty::MathInt))"
    "{returnNone;}f.params.iter().position(|p|*p==id)};ifm.ty!=Ty::MathInt{returnNone;}"
    "match&m.kind{SpecKind::Local(_)=>Some(Measure::Scalar(param(m,false)?)),"
    "SpecKind::Binary(SpecBinOp::Sub,a,b)=>{let(high,low)=(param(a,false)?,param(b,false)?);"
    "(high!=low).then_some(Measure::Interval{high,low})}"
    "SpecKind::SeqLen(s)=>Some(Measure::Length(param(s,true)?)),_=>None,}}"
)

LINKED_MODULE = "pub(crate)modlinked;"
LINKED_DISPATCH = (
    "ifmatches!(f.decreases.as_slice(),[Spec{kind:SpecKind::Call(..),..}])"
    "&&linked::admit(p,f)?{returnOk(Ok(()));}"
)
ASSESS = [
    "fnassess(p:&Program,f:&SpecFn)->Result<Check,Diagnostic>{letSome(measure)=measure(f)else{",
    flag("_linked", LINKED_DISPATCH),
    "returnOk(Err(MEASURE));};iff.params.len()>128{returnOk(Err(LIMIT));}"
    "letparams:Vec<_>=f.params.iter().map(|_|Bv::new(\"parameter\")).collect();"
    "letmutsrc=source::Source{program:p,params:f.params.iter().copied().zip(params.iter().cloned()).collect(),"
    "bound:BTreeMap::new(),budget:Budget{left:MAX_NODES},};letmutraw=Descent::new(&f.name,measure,&params);"
    "letresult=(||{letmutguards=vec![];forcin&f.requires{guards.push(src.term(&c.prop,0)?);}"
    "raw.check_requires(&guards)?;raw.walk(&src.term(&f.body,0)?,0)?;Ok(())})();"
    "ifresult.is_err(){returnOk(result);}letdef=definition(p,f)?;letcarriers_match=matchmeasure{"
    "Measure::Scalar(i)=>def.params[i].1==Carrier::Int,Measure::Interval{high,low}=>{"
    "def.params[high].1==Carrier::Int&&def.params[low].1==Carrier::Int}"
    "Measure::Length(i)=>matches!(def.params[i].1,Carrier::List(_)),};"
    "if!carriers_match{returnOk(Err(MEASURE));}"
    "letparams:Vec<_>=def.params.iter().map(|(b,_,_)|b.clone()).collect();letm=matchmeasure{"
    "Measure::Scalar(i)=>params[i].var(),Measure::Interval{high,low}=>infix(Op::Sub,params[high].var(),"
    "params[low].var()),Measure::Length(i)=>seq_len(params[i].var()),};"
    "letexpected=Term::Proj(Box::new(infix(Op::Add,m,int(",
    ("rankOffset", {str(n): n for n in range(0, 10)}),
    "))),\"toNat\".into());iftermination_components(p,f,&def)?!=[expected]{returnOk(Err(MEASURE));}"
    "letmutlogic=Descent::new(&f.name,measure,&params);ifletErr(reason)=logic.walk(&def.body,0)"
    "{returnOk(Err(reason));}ifraw.calls==0||raw.calls!=logic.calls{returnOk(Err(REJECT));}Ok(Ok(()))}",
]


def admission(countdown):
    body = compact(countdown.split("#[cfg(test)]", 1)[0])
    depth = re.findall(r"constMAX_DEPTH:usize=([\d_]+);", body)
    nodes = re.findall(r"constMAX_NODES:usize=([\d_]+);", body)
    if len(depth) != 1 or len(nodes) != 1:
        raise ValueError("unsupported traversal budget")
    if body.count(VISIT) != 1:
        raise ValueError("unsupported traversal budget check")
    start = body.index("fnmeasure(")
    if not body[start:].startswith(MEASURE):
        raise ValueError("unsupported recursive measure")
    rest = body[start + len(MEASURE):]
    if not rest.startswith("fnassess("):
        raise ValueError("unsupported admission sequence")
    found = lift(rest, ASSESS, "admission sequence")
    # Historical --repo inputs have neither the linked module nor the
    # fallback. Omitting the fallback in a linked revision must fail.
    if body.count(LINKED_MODULE) != int(found.pop("_linked")):
        raise ValueError("unsupported linked admission dispatch")
    return {"maxDepth": int(depth[0].replace("_", "")), "maxNodes": int(nodes[0].replace("_", "")), **found}


def fields(descent):
    parts = descent.split("struct Descent<", 1)
    if len(parts) != 2:
        raise ValueError("missing Descent fields")
    return compact("struct Descent<" + parts[1].split("\n}", 1)[0] + "\n}")


def walk(descent):
    flags = lift(method(descent, "walk", "__end_of_file__"), WALK, "countdown term walk")
    flags.update(lift(method(descent, "intern", "number"), INTERN, "symbol interner"))
    flags.update(lift(method(descent, "new", "intern"), NEW, "parameter interning"))
    flags.update(lift(fields(descent), FIELDS, "Descent fields"))
    flags["letCollision"], let_scope = flags.pop("_let")
    flags["quantifierCollision"], quant_scope = flags.pop("_quant")
    scope = {let_scope, quant_scope, *(flags[k] for k in ["_witnessEnter", "_witnessLeave", "_patternEnter",
                                                       "_patternLeave", "_quantLeave", "_newScope", "_fieldScope"])}
    if len(scope) != 1:
        raise ValueError("incomplete binder scope check")
    flags["binderScope"] = scope.pop()
    if flags["binderScope"]:
        if method(descent, "enter", "leave") != ENTER or method(descent, "leave", "assume") != LEAVE:
            raise ValueError("unsupported binder scope check")
    elif "fn enter(" in descent or "fn leave(" in descent:
        raise ValueError("unsupported binder scope check")
    if method(descent, "number", "enter" if flags["binderScope"] else "assume") != NUMBER:
        raise ValueError("unsupported integer literal reading")
    if method(descent, "check_requires", "scoped").removesuffix("pub") != REQUIRES:
        raise ValueError("unsupported requires walk")
    if method(descent, "scoped", "walk").removesuffix("pub") != SCOPED:
        raise ValueError("unsupported conditional scope")
    facts = ASSUME.fullmatch(method(descent, "assume", "at_least"))
    if not facts:
        raise ValueError("unsupported guard assumption")
    flags["maxFacts"] = int(facts[1])
    return {k: v for k, v in flags.items() if not k.startswith("_")}


ORDER = [("maxDepth", "Nat"), ("maxNodes", "Nat"), ("maxFacts", "Nat"), ("rankOffset", "Int"),
         ("internsUnknown", "Bool"), ("infixSwap", "Bool"), ("prefixSwap", "Bool"), ("letReturnsBody", "Bool"),
         ("letCollision", "Bool"), ("quantifierCollision", "Bool"), ("bareSelfRejected", "Bool"),
         ("selfCallChecked", "Bool"), ("fallbackHead", "Bool"), ("quantifierBody", "Bool"),
         ("binderScope", "Bool")]


def module(values):
    rows = ["/- Generated from Ukehi's countdown term walk by recursive_schemas.py. -/",
            "namespace NativeProof.RecursiveSchemas"]
    for name, ty in ORDER:
        value = values[name]
        text = str(value).lower() if isinstance(value, bool) else str(value)
        rows.append(f"def {name} : {ty} := {text}")
    return "\n".join([*rows, "end NativeProof.RecursiveSchemas", ""])


def extract(descent, countdown):
    return module({**walk(descent), **admission(countdown)})


# Each case changes one decision. The extractor accepts the text, the generated
# constant changes, and the named module must then fail to check. A case lists
# alternative edits; the first whose original text occurs exactly once is used,
# so the same decisions are exercised with and without the binder check.
CASES = [
    (DESCENT, [("if s != Symbol::Unknown {", "{")], "RecursiveSchemaKeys"),
    (COUNTDOWN, [("infix(Op::Add, m, int(1))", "infix(Op::Add, m, int(0))")], "RecursiveSchemaCalls"),
    (DESCENT, [("Symbol::Bin(*op, l, r)", "Symbol::Bin(*op, r, l)")], "RecursiveSchemaSound"),
    (DESCENT, [("Symbol::Prefix(*s, *a, *b)", "Symbol::Prefix(*s, *b, *a)")], "RecursiveSchemaSound"),
    (DESCENT, [("self.env.remove(&b.id);\n                return Ok(k);",
                "self.env.remove(&b.id);\n                return Ok(rhs);")], "RecursiveSchemaSound"),
    (DESCENT, [("if self.env.insert(b.id, rhs).is_some() {\n"
                "                    return Err(\"colliding countdown let binder\");\n                }",
                "self.env.insert(b.id, rhs);"),
               ("if self.scope.contains(&b.id) || self.env.insert(b.id, rhs).is_some() {\n"
                "                    return Err(\"colliding countdown let binder\");\n                }",
                "if self.scope.contains(&b.id) {\n                    return Err(\"colliding countdown let binder\");\n"
                "                }\n                self.env.insert(b.id, rhs);")],
     "RecursiveSchemaSound"),
    (DESCENT, [("if self.env.contains_key(&b.id) {\n"
                "                    return Err(\"colliding countdown quantifier\");\n                }", ""),
               ("self.enter(Some(b.id))?;",
                "if !self.scope.insert(b.id) {\n                    return Err(\"colliding countdown binder\");\n"
                "                }")], "RecursiveSchemaSound"),
    (DESCENT, [("Term::SpecFn { module, name }\n                if module == &self.own.module && name == &self.own.name =>\n"
                "            {\n                return Err(\"unapplied recursive function in declaration\")\n            }", "")],
     "RecursiveSchemaSound"),
    (DESCENT, [("self.descent(&keys)?;", "")], "RecursiveSchemaSound"),
    (DESCENT, [("self.walk(head, depth)?;", "")], "RecursiveSchemaSound"),
    (DESCENT, [("return Err(\"colliding countdown quantifier\");\n                }\n                self.walk(a, depth)?;",
                "return Err(\"colliding countdown quantifier\");\n                }"),
               ("self.enter(Some(b.id))?;\n                self.walk(a, depth)?;", "self.enter(Some(b.id))?;")],
     "RecursiveSchemaSound"),
    (COUNTDOWN, [("const MAX_NODES: usize = 32_768;", "const MAX_NODES: usize = 16;")], "RecursiveSchemaCorpus"),
]


def run_mutations(repo, lean, lean_path):
    sources = {DESCENT: (repo / DESCENT).read_text(), COUNTDOWN: (repo / COUNTDOWN).read_text()}
    countdown = sources[COUNTDOWN]
    if LINKED_MODULE in compact(countdown):
        controls = json.loads((HERE / "runner" / "linked.json").read_text())
        for rule in controls:
            old, new = rule["original"], rule["changed"]
            if countdown.count(old) != 1:
                raise ValueError(f"missing unique dispatch mutation site: {old!r}")
            try:
                admission(countdown.replace(old, new))
            except ValueError as err:
                if str(err) != "unsupported admission sequence":
                    raise
            else:
                raise ValueError(f"unexpected accepted dispatch mutation: {new!r}")
        print(f"Rejected {len(controls)} changed linked dispatches.")
    deps = [HERE, *[Path(p) / "audit/NativeProof" for p in lean_path.split(os.pathsep) if p]]
    for case in [None, *CASES]:
        changed = dict(sources)
        broken = None
        if case is not None:
            path, edits, broken = case
            found = [(old, new) for old, new in edits if changed[path].count(old) == 1]
            if not found:
                raise ValueError(f"missing unique production mutation site: {edits[0][0]!r}")
            old, new = found[0]
            changed[path] = changed[path].replace(old, new)
        generated = extract(changed[DESCENT], changed[COUNTDOWN])
        if case is not None and generated == OUTPUT.read_text():
            raise ValueError(f"mutation did not change a lifted decision: {old!r}")
        with tempfile.TemporaryDirectory(prefix="makoto-recursive-schemas-") as where:
            directory = Path(where) / "audit/NativeProof"
            directory.mkdir(parents=True)
            seen = set()
            for root in deps:
                for dep in sorted(root.glob("*.olean")) + sorted(root.glob("*.ilean")):
                    stem = dep.name.split(".", 1)[0]
                    if stem in CHAIN or dep.name in seen:
                        continue
                    seen.add(dep.name)
                    (directory / dep.name).symlink_to(dep.resolve())
            (directory / "RecursiveSchemasSource.lean").write_text(generated)
            env = {**os.environ, "LEAN_PATH": os.pathsep.join([where, lean_path])}
            for name in CHAIN:
                unit = directory / f"{name}.lean"
                if name != "RecursiveSchemasSource":
                    unit.write_text((HERE / unit.name).read_text())
                checked = subprocess.run(
                    [lean, "-DwarningAsError=true", "-o", str(unit.with_suffix(".olean")), str(unit)],
                    cwd=where, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
                if name == broken:
                    if checked.returncode == 0 or not re.search(
                            rf"{unit.name}:\d+:\d+: error(?:\([^)]*\))?:", checked.stdout):
                        raise ValueError(f"expected the changed {name} proof to fail: {checked.stdout}")
                    first = re.search(rf"{unit.name}:(\d+):\d+: error[^\n]*", checked.stdout)
                    print(f"Mutation rejected by {name} (line {first[1]}): {old!r} -> {new!r}")
                    break
                if checked.returncode:
                    raise ValueError(f"{name} failed before the expected rejection {broken}: {checked.stdout}")
            else:
                if broken is not None:
                    raise ValueError(f"mutation was not rejected: {old!r}")
                print("Unchanged production text: all recursive schema modules check")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[3])
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--mutations", action="store_true", help="kernel-check altered production decisions")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--lean-path", default=os.environ.get("LEAN_PATH", ""))
    args = parser.parse_args()
    expected = extract((args.repo / DESCENT).read_text(), (args.repo / COUNTDOWN).read_text())
    if args.write:
        OUTPUT.write_text(expected)
    elif expected != OUTPUT.read_text():
        raise SystemExit("RecursiveSchemasSource.lean differs from the production countdown walk")
    print("RecursiveSchemasSource.lean matches the production countdown walk")
    if args.mutations:
        run_mutations(args.repo, args.lean, args.lean_path)


if __name__ == "__main__":
    sys.exit(main())
