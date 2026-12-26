"""Replay the soundness proof of the obligation generator and compare its obligations with Ukehi."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

import data_static as static

full, control, machine, check, digest = static.full, static.control, static.machine, static.check, static.digest
HERE, ROOT = static.HERE, static.ROOT
PARTS = "Wide Term Shape Spec Meaning Gen Run Model Place Step Join Loop Flow Switch While Call All Sound Prelude Instance Cases Stack Return Rule Level Calls Stated Rows".split()
MODULES = ["DataGoal"+name for name in PARTS]+["DataBytes","DataGoalAlone"]
VM, HARNESS = "DataGoalVM.lean", "data_goal.rs"
WIDE, TERM, SHAPE, SPEC, MEANING, GEN, RUN, MODEL, PLACE, STEP, JOIN, LOOP, FLOW, SWITCH, WHILE, CALL, ALL, SOUND, WORDS, INSTANCE, CASES, STACK, RETURN, RULE, LEVEL, CALLS, STATED, ROWS, \
    BYTES, ALONE = MODULES
SYMEX, RENDER = "crates/ukehi/src/symex.rs", "crates/ukehi/src/render.rs"
PRELUDE, LISTS = "formal/lean/Makoto/Prelude.lean", "formal/lean/Makoto/V2.lean"
FAMILIES = ("instance","case","aggregate","table","scalar","mixed","owned","calls","network","loans","lent","changes","given","slices","limits","sliced","contracts","spoken")
PIN = "db2a787e5488dfd28c0059e15b516d18356520c71472fe2efa05914594c35e1c"


def sources():
    return {name:(HERE/(name+".lean")).read_text() for name in MODULES}


def parents():
    """The prelude and the older modules that the proof imports."""
    new, old = sources(), static.sources()
    calls = {p.stem:p.read_text() for kind in ("DataCall*","DataConst","DataGhost*","Heap*") for p in HERE.glob(kind+".lean")}
    known = {**static.parents(),**old,**calls,**new,"Makoto.Prelude":(ROOT/PRELUDE).read_text(),"Makoto.V2":(ROOT/LISTS).read_text()}
    used = machine.closure(known,MODULES)
    return {name:text for name,text in used.items() if name not in new}


theorems = static.qualified


def audit(new):
    return machine.scalar.verified.theorem_audit(MODULES,theorems(new),[WORDS,STATED,ROWS,BYTES,ALONE])


# A changed definition or statement, and the theorem that must be the first to fail.
PROOFS = {
    "NoOverflow": (GEN,"let checked := fun (o : Op) => ([(Class.overflow,(Term.bin o a b).range t)],","let checked := fun (o : Op) => ([],",
                   STEP,"claimed"),
    "LateCount": (GEN,"(Class.shift,b.lt (.int (Data.bits t)))","(Class.shift,b.le (.int (Data.bits t)))",STEP,"claimed"),
    "NoDivisor": (GEN,"| .Rem => ([domain],","| .Rem => ([],",STEP,"claimed"),
    "OpenCast": (GEN,"else return ([(.overflow,a.range to)],a,[o])","else return ([],a,[o])",STEP,"rights"),
    "OldVersion": (GEN,"[law x] ++ ws,σ.cur.set l (some x)⟩","[law x] ++ ws,σ.cur⟩",JOIN,"versions"),
    "LongArray": (SHAPE,"[.le (.int 0) x,.lt x (.int m)]","[.le (.int 0) x,.le x (.int m)]",SHAPE,"condsRight"),
    "NoLength": (SHAPE,".both [(Term.len a).eq (.int m),",".both [(Term.len a).eq (.int (m+1)),",SHAPE,"condsRight"),
    "LongRange": (SPEC,"return quantified ex (named i) .MathInt [(a.le x).and (x.lt b)]",
                  "return quantified ex (named i) .MathInt [(a.le x).and (x.le b)]",SPEC,"encloses"),
    "OpenAssertion": (GEN,"σ.duties (some site) ds ++ [σ.raise site .assertion t],0,vers⟩","σ.duties (some site) ds,0,vers⟩",FLOW,"simples"),
    "OtherArguments": (SPEC,"let t := Term.app i (← renderAll E xs)","let t := Term.app i (.cons .yes (← renderAll E xs))",SPEC,"renders"),
    "SwappedRange": (SPEC,"return .part (← render E false a) (← render E false i) (← render E false j)",
                     "return .part (← render E false a) (← render E false j) (← render E false i)",SPEC,"renders"),
    "TrueDefault": (SPEC,"if m then if ty = .Bool then some (.prop false)","if m then if ty = .Bool then some (.prop true)",SPEC,"beyondRight"),
    "SwappedArm": (SPEC,"| .Option _,.None | .Option _,.Bind 0 [] => some (0,none)","| .Option _,.None | .Option _,.Bind 0 [] => some (1,none)",
                   SPEC,"armMatches"),
    "UntestedArm": (SPEC,"if final pat rest then if on = .Bool then render E m a else none","if rest.isEmpty then render E m a",SPEC,"rendersTree"),
    "OtherPayload": (SPEC,"Env.parts ty k a bs (i+1) (E.bind b.id (.payload ty k i a))","Env.parts ty k a bs (i+1) (E.bind b.id (.payload ty k 0 a))",
                     SPEC,"Shows.parts"),
    "OpenName": (SPEC,"guard (E.skips (named b.id))\n        return .pick","guard (E.skips (named b.id) || true)\n        return .pick",SPEC,"rendersArms"),
    "DummyMeaning": (MEANING,"| ⟨.SeqEmpty,_,_⟩ | ⟨.None,_,_⟩ => true\n  | _ => false","| ⟨.SeqEmpty,_,_⟩ | ⟨.None,_,_⟩ => true\n  | _ => true",
                     MEANING,"dummyRefused"),
    "SelfCall": (MEANING,"def grounded (p : Program) (level : Nat → Nat) : Bool := p.specFns.zipIdx.all fun (g,i) =>\n  says (fun j => decide (j < p.specFns.length) && decide (level j < level i)) g.body",
                 "def grounded (p : Program) (level : Nat → Nat) : Bool := p.specFns.zipIdx.all fun (g,i) =>\n  says (fun j => decide (j < p.specFns.length) && decide (level j ≤ level i)) g.body",
                 MEANING,"calls"),
    "OtherField": (GEN,"return .update i j a (← rebuild","return .update i 0 a (← rebuild",PLACE,"descend"),
    "LostFields": (GEN,"if i = j then inner else .payload ty k i a","if i = j then inner else .payload ty k 0 a",PLACE,"descend"),
    "ShortEnum": (GEN,"(x.lt (.int k))]","(x.lt (.int (k-1)))]",FLOW,"simples"),
    "LastIndex": (GEN,"[σ.raise site .bounds (i.lt m)]","[σ.raise site .bounds (i.le m)]",FLOW,"simples"),
    "NoVariant": (GEN,"[σ.raise site .variant t]","[]",FLOW,"simples"),
    "FirstField": (GEN,"| _ => x.eq (.payload ty k i a)","| _ => x.eq (.payload ty k 0 a)",SWITCH,"binds"),
    "OpenWildcard": (GEN,"some (.allOf (before.map .not))","some (.prop true)",SWITCH,"others"),
    "LostArm": (GEN,"return ⟨x.next.toList.map (Arm.mk t","return ⟨(x.next.toList.take 0).map (Arm.mk t",SWITCH,"armsAt"),
    "OpenArm": (GEN,"x.goals ++ y.goals,\n      m+x.used","y.goals,\n      m+x.used",SWITCH,"armsAt"),
    "OpenEquation": (GEN,"fun (a,v) => a.test.imp (x.eq v))","fun (_,v) => x.eq v)",JOIN,"merges"),
    "OpenFacts": (GEN,"(a.sym.facts.drop a.mark).map a.test.imp","a.sym.facts.drop a.mark",JOIN,"joins"),
    "EqualMeasure": (GEN,"[.le (.int 0) y,.lt x y]","[.le (.int 0) y,.le x y]",LOOP,"lowered"),
    "NegativeMeasure": (GEN,"[.le (.int 0) y,.lt x y]","[.lt x y]",LOOP,"lowered"),
    "SwappedBranch": (GEN,"(n+a.used) a.vers (σ.assume (t.eq .no))","(n+a.used) a.vers (σ.assume (t.eq .yes))",FLOW,"branches"),
    "OneArm": (GEN,"    let arms := a.next.toList.map (Arm.mk (t.eq .yes) (σ.facts.length+1)) ++\n      b.next",
               "    let arms := b.next",FLOW,"branches"),
    "NoPreservation": (GEN,"if f.mayDiverge then return gs else","if f.mayDiverge then return [] else",WHILE,"returned"),
    "NoEntry": (GEN,"let before := first ++ ds","let before := ds",WHILE,"loops"),
    "KeptLocal": (GEN,"(σ.at l).isSome else σ.at l == some t","(σ.at l).isSome else (σ.at l).isSome",WHILE,"loops"),
    "LostBreak": (GEN,"(h.assume (t.eq .no)) ((here true b.exits).map (·.sym))","(h.assume (t.eq .no)) []",WHILE,"loops"),
    "LostContinue": (GEN,"((here false b.exits).map (fun x => (x.site,x.sym)) ++ b.next","(b.next",WHILE,"loops"),
    "SwappedExit": (GEN,"site h (h.assume (t.eq .no))","site h (h.assume (t.eq .yes))",WHILE,"loops"),
    "LostPostcondition": (GEN,"return σ.raise site .postcondition t :: (← promises σ site result cs)","promises σ site result cs",
                          ALL,"promised"),
    "LastValues": (GEN,"if exclusive f l then σ.at l else t","if exclusive f l then σ.at l else σ.at l",ALL,"presents"),
    "FirstValues": (GEN,"if exclusive f l then σ.at l else t","if exclusive f l then t else t",ALL,"presents"),
    "OpenEnd": (GEN,"[σ.raise site .unreachable (.prop false)]","[]",ALL,"unreached"),
    "NoPrecondition": (GEN,"return σ.raise site .precondition t :: (← demands E σ site cs)","demands E σ site cs",CALL,"demanded"),
    "CallerValues": (GEN,"render p ⟨after,given,last.head?.map (·.2),[]⟩ true c.prop",
                     "render p ⟨σ.cur,given,last.head?.map (·.2),[]⟩ true c.prop",CALL,"repliedTo"),
    "GivenValues": (GEN,"render p ⟨after,given,last.head?.map (·.2),[]⟩ true c.prop",
                    "render p ⟨given,given,last.head?.map (·.2),[]⟩ true c.prop",CALL,"repliedTo"),
    "OtherType": (GEN,"guard (d.ty = ty ∧ stored ty)","guard (d.ty = d.ty ∧ stored ty)",CALL,"outcomeCases"),
    "OtherLength": (GEN,"[(Term.len x).eq (.len a)]","[(Term.len x).eq (.int 0)]",CALL,"finalsHold"),
    "OldFinal": (GEN,"(m+1) (j+1) r (cur.set k (some x))","(m+1) (j+1) r cur",CALL,"finalsEnv"),
    "OtherFinal": (GEN,"rebuild p true σ c.ty root q (.var (.free m d.ty))","rebuild p true σ c.ty root q (.var (.free (m+1) d.ty))",
                   CALL,"restored"),
    "KeptLent": (GEN,"writeBacks g ts (m+1) r {σ with cur := σ.cur.set l none}","writeBacks g ts (m+1) r σ",CALL,"restored"),
    "OtherReferent": (GEN,"guard (lends p ty d.ty && ts[k]? == some b)","guard (ts[k]? == some b)",CALL,"restored"),
    "SameVersion": (GEN,"if ls.contains l then renamed f n ls l else t","if ls.contains l then (renamed f n ls l).bind fun _ => t else t",CALL,"installedAt"),
    "NoDescent": (GEN,"    return ds ++ [σ.raise site .termination (descent new old)]\n  else some []","    return ds\n  else some []",CALL,"fallen"),
    "AnyLoanType": (GEN,"guard ((g.locals[k]?).any fun d => lends p ty d.ty)","guard (g.locals[k]?).isSome",CALL,"passSees"),
    "LongLoan": (GEN,"decide (u = t ∧ n ≤ most p t)","decide (u = t ∧ 0 ≤ n*most p t)",CALL,"lent"),
    "OtherElements": (GEN,"decide (u = t ∧ n ≤ most p t)","decide (n ≤ most p t)",CALL,"lent"),
    "OtherTerm": (GEN,"guard (lends p ty d.ty && ts[k]? == some b)","guard (lends p ty d.ty)",CALL,"restored"),
    "StoredRow": (GEN,"guard (d.ty = ty ∧ stored ty)","guard (d.ty = ty)",CALL,"outcomeCases"),
    "LongRow": (SHAPE,".le (.len a) (.int (most p t))",".le (.len a) (.int (most p t-1))",SHAPE,"conditionRight"),
    "RowRange": (SHAPE,"[.le (.int 0) x,.lt x (.len a)]","[.le (.int 0) x,.le x (.len a)]",SHAPE,"conditionRight"),
    "WideRow": (WIDE,"if wide p then 2^64-1 else","if wide p then 2^64 else",WIDE,"mostFits"),
    "EmptyRow": (GEN,"(Term.len (.var x.name)).eq (.len a)).toList","(Term.len (.var x.name)).eq (.int 0)).toList",JOIN,"lengthened"),
    "LongArguments": (SOUND,"(short : Within p f args)","(short : True)",SOUND,"starts'"),
    "ShorterRow": (RUN,"(slot t k).children.length = v.children.length","(slot t k).children.length ≤ v.children.length",CALL,"repliedTo"),
    "OpenExclusive": (GEN,"decide (q.mode = .RefMut)","decide (q.mode = .Ref)",RUN,"noKept"),
    "AnyLoan": (RULE,"  | none => two p f st g args","  | none => two p f st g (args.filter fun | .Value _ => true | _ => false)",RULE,"otherwiseCases"),
    "LentSum": (CALLS,"(arith .Add first first) (math (.Int \"2\"))","(arith .Add first first) (math (.Int \"3\"))",CALLS,"lentSettled"),
    "RaisedSum": (CALLS,"(arith .Add (math (.Old (var 0))) (math (.Int \"1\")))","(arith .Add (var 0) (math (.Int \"1\")))",
                  CALLS,"grownSettled"),
    "OtherDouble": (STATED,"arith .Mul (math (.Int \"2\"))","arith .Mul (math (.Int \"3\"))",STATED,"doubles"),
    "FarWrite": (ROWS,"some [at' 0 (.BoundsCheck 2 usize0 ⟨0,[]⟩)","some [at' 0 (.BoundsCheck 2 (.Const (.Int \"1\" .Usize)) ⟨0,[]⟩)",ROWS,"rowsSettled"),
    "FlatLevel": (RETURN,"∀ j ∈ calleesIn code, j = i ∨ level j < level i","∀ j ∈ calleesIn code, j = i ∨ level j ≤ level i",RETURN,"returns"),
    "SameLevel": (LEVEL,"decide (xs.getD j 0 < xs.getD i 0)","decide (xs.getD j 0 ≤ xs.getD i 0)",LEVEL,"layeredSound"),
    "LooseCallee": (STACK,"∀ o ∈ gs, o.cls ≠ .termination → o.Valid p","∀ o ∈ gs, o.cls ≠ .termination → o.cls ≠ .precondition → o.Valid p",
                    STACK,"correct"),
    "NoRequires": (STACK,"(pre : Requires p f args)\n    (input : Calls.Oracle := Calls.noInput) :\n    Ends (Promises p f args)",
                   "\n    (input : Calls.Oracle := Calls.noInput) :\n    Ends (Promises p f args)",STACK,"safeCalls"),
    "UnguardedFact": (GEN,".assume (test.imp goal)",".assume goal",FLOW,"simples"),
    "AssumedLemma": (GEN,"checks ++ facts.map (σ.raise site .lemmaLaw)","checks",FLOW,"simples"),
    "FarSum": (CALLS,"bounds,[adds \"2\"]","bounds,[adds \"3\"]",CALLS,"twiceValid"),
    "RisingMeasure": (CALLS,"none,[var 0],[],some downCode","none,[arith .Sub (math (.Int \"0\")) (var 0)],[],some downCode",CALLS,"downValid"),
    "FewerPremises": (SOUND,"""(made : goals p f = some gs) (valid : ∀ g ∈ gs, g.cls ≠ .termination → g.Valid p)
    (good : Static.Admissible p f args) (pre : Requires p f args) :
    Clean""","""(made : goals p f = some gs) (valid : ∀ g ∈ gs, g.cls ≠ .termination → g.cls ≠ .overflow → g.Valid p)
    (good : Static.Admissible p f args) (pre : Requires p f args) :
    Clean""",SOUND,"safe"),
    "ShortLoop": (INSTANCE,"(var 2),rel .Le (var 2) (var 0),","(var 2),rel .Lt (var 2) (var 0),",INSTANCE,"productValid"),
    "LongFill": (INSTANCE,".Let 3 (.Binary .Lt (.Copy 2)",".Let 3 (.Binary .Le (.Copy 2)",CASES,"fillValid"),
    "SmallRadix": (BYTES,"(bytes.length,bytes.reverse.foldl (fun n b => b.toNat + 256*n) 0)",
                   "(bytes.length,bytes.reverse.foldl (fun n b => b.toNat + 255*n) 0)",BYTES,"packQuickEq"),
    "OtherFuel": (BYTES,"guard (CoreBytes.encode n tree = some (pack bytes))","guard (CoreBytes.encode 256 tree = some (pack bytes))",
                  BYTES,"represents"),
    "UncheckedFunction": (ALONE,"theorem opensAlone (fine : Static.function p f = true)","theorem opensAlone",ALONE,"opensAlone"),
    "AnyFault": (ALONE,"∃ i ticks, Calls.entry bytes fid args b n = .rejected .limit i ticks","False",ALONE,"fromBytesCalls"),
    "NoCaller": (ALONE,"[⟨.Call (some 1) (.Fn 0) [.Value (.Copy 0)] [],0,span⟩,⟨.Return (some (.Copy 1)),1,span⟩]",
                 "[⟨.Return (some (.Copy 0)),0,span⟩]",ALONE,"refused"),
}

# A changed Ukehi, and functions whose obligations must then differ.
RUNS = {
    "NoOverflow": (SYMEX,"""                        self.raise(st, key, Class::Overflow, span, format!("`{shown}` fits in `{t}`"), None, range_claim(v.clone(), t));
                        v
                    }
                    BinOp::AddWrap""","""                        v
                    }
                    BinOp::AddWrap""",["add_u8","sub_i128","next"]),
    "LateCount": (SYMEX,"None, lt(b.clone(), int(t.bits())));","None, le(b.clone(), int(t.bits())));",["shl_u8","shr_i64"]),
    "OpenEquation": (SYMEX,"out.fact(imp(c.clone(), eq(v.clone(), vi)),","out.fact(eq(v.clone(), vi),",["join_three","two_measures"]),
    "SwappedBranch": (SYMEX,"(eq(ct, Term::BFalse), else_block)]","(eq(ct, Term::BTrue), else_block)]",["both_return","early"]),
    "EqualMeasure": (SYMEX,"parts.push(lt(new[j].clone(), old[j].clone()));","parts.push(le(new[j].clone(), old[j].clone()));",
                     ["product","two_measures"]),
    "KeptLocal": (SYMEX,"        modified_set(body, &mut modified);\n        let cut_mask","        let cut_mask",["product","loop_twice"]),
    "NoEntry": (SYMEX,"""                self.raise(&e, key, Class::InvariantEntry, inv.span, format!("invariant {} holds on entry: `{}`", j + 1, self.desc(&inv.prop)), None, claim.clone());
""","",["product","three_exits"]),
    "OpenExit": (SYMEX,"arms.push((eq(sel.var(), int(k as u64 + 1)), mark, Some(b)));","arms.push((eq(sel.var(), int(k as u64)), mark, Some(b)));",
                 ["three_exits"]),
    "LastIndex": (SYMEX,"self.raise(&st, key, Class::Bounds, span, what, None, lt(idx.clone(), len.clone()));",
                  "self.raise(&st, key, Class::Bounds, span, what, None, le(idx.clone(), len.clone()));",["read","write","pick"]),
    "NoVariant": (SYMEX,"self.raise(&st, key, Class::Variant, span, what, None, claim.clone());","",["payload_1","option_payload"]),
    "OpenWildcard": (SYMEX,"Pattern::Wildcard => conj_keep(tests.iter().map(|t| not(t.clone())).collect()),","Pattern::Wildcard => Term::True,",
                     ["area","switch_int","switch_bind"]),
    "FirstField": (SYMEX,"payload_of(self.p, &sty, sv.clone(), *variant, i as u32, span)?","payload_of(self.p, &sty, sv.clone(), *variant, 0, span)?",
                   ["switch_bind"]),
    "LostFields": (SYMEX,"payload_of(self.p, ty, root.clone(), *k, j, span)?.0","payload_of(self.p, ty, root.clone(), *k, 0, span)?.0",
                   ["payload_write_2"]),
    "NoPrecondition": (SYMEX,"""            self.raise(st, key, class, origin, format!("requires clause {} of `{}`", j + 1, f.name), None, claim);
""","",["twice","rounds","quiet"]),
    "NoDescent": (SYMEX,"            self.descent(st, &cenv, &f.decreases, key, span, &f.name.to_string())?;\n","",["down","lexical"]),
    "LostSummary": (SYMEX,"""                    let t = Rn::new(p, &post, false).prop(&ens.prop)?;
                    st.fact(t, why);
""","",["twice","rounds","records"]),
    "TrueLoan": (SYMEX,"            _ => self.place(st, pl, span),","            _ => self.place(st, pl, span).map(|(t, ty)| if ty == Ty::Bool { (Term::BTrue, ty) } else { (t, ty) }),",
                 ["onward","content","elements"]),
    "LostFinal": (SYMEX,"""            let fty = f.locals[formal.index()].ty.clone();
            self.wf_fact(st, &fty, &cw.var(), &origin, span)?;
""","""            let fty = f.locals[formal.index()].ty.clone();
""",["lifts","onward","climb"]),
    "LostRowLength": (SYMEX,"if matches!(fty.base(p), Ty::Array(..) | Ty::Slice(_)) {","if matches!(fty.base(p), Ty::Array(..)) {",
                      ["onward","mixes","rounds","wipe"]),
    "LostCutLength": (SYMEX,"if matches!(self.decl(*l, span)?.ty, Ty::Slice(_)) {","if false {",["fill","copies","rounds"]),
    "NarrowRow": (RENDER,"65535.into()","65536.into()",["head","copies","grid"]),
    "NarrowBytes": (RENDER,"MAX_SCRATCH_BYTES.into()","65535.into()",["count","mix"]),
    "NarrowWide": (RENDER,"BigInt::from(u64::MAX)","BigInt::from(u32::MAX)",["marks","fill"]),
    "LostLength": (SYMEX,"st.fact(eq(seq_len(cw.var()), seq_len(entry)), origin.clone());","let _ = entry;",["elements"]),
    "OldFinal": (SYMEX,"            post.cur[formal.index()] = Some(cw.var());\n","",["lifts","rounds","elements"]),
    "LostWriteBack": (SYMEX,"""st.fact(eq(new_versions[&pl.local].clone(), upd), format!("{origin}: write-back"));""","let _ = upd;",
                      ["lifts","content","elements"]),
    "OtherOrder": (SYMEX,"for l in &targets {","for l in targets.iter().rev() {",["onward"]),
    "LongArray": (RENDER,"vec![le(int(0), b.var()), lt(b.var(), int(*n))]","vec![le(int(0), b.var()), le(b.var(), int(*n))]",
                  ["wf_bytes","fill"]),
    "LostAssertion": (SYMEX,"""                self.raise(st, key, Class::Assert, span, format!("assertion `{}`", self.desc(prop)), Some(hint.clone()), claim.clone());
""","                let _ = hint;\n",["asserted"]),
    "NoFact": (SYMEX,"""                st.fact(claim, format!("s{s}: assertion"));
            }
            GhostKind::AssertBy""","""            }
            GhostKind::AssertBy""",["asserted"]),
    "LostRequires": (SYMEX,"""                    self.raise(st, key, Class::SpecWf, span, format!("`{}` satisfies requires clause {} of `{}`", self.desc(e), j + 1, sf.name), None, claim);
""","",["spoken","parts","ranges","around"]),
    "LostResult": (SYMEX,"""self.wf_fact(st, &sf.ret, &v, &format!("result of `{}`, under its domain", sf.name), span)""","Ok(())",["parts"]),
    "KeptFacts": (SYMEX,"""                        let r = self.wd(st, env, old, b, key);
                        st.truncate(m);
                        r""","""                        let _ = m;
                        self.wd(st, env, old, b, key)""",["spoken"]),
    "OpenArms": (SYMEX,"""st.fact(tag, format!("`{}` matches the arm's pattern", self.desc(s)));""","let _ = tag;",["numbers","choices","shapes"]),
    "LostPayload": (SYMEX,"""st.fact(eq(sv.clone(), app1("some", bv.var())), format!("payload of `{}`", self.desc(s)));""","",["parts","choices"]),
    "OpenRange": (SYMEX,"let claim = conj_keep(vec![le(int(0), av.clone()), le(av, bv.clone()), le(bv, seq_len(elements(p, &s.ty, sv)))]);",
                  "let _ = av;\n                let claim = conj_keep(vec![le(bv, seq_len(elements(p, &s.ty, sv)))]);",["ranges"]),
    "FirstPayload": (RENDER,"payload_of(p, sty, st.clone(), *variant, i as u32, span)?;\n                        binds.push","payload_of(p, sty, st.clone(), *variant, 0, span)?;\n                        binds.push",["shapes"]),
    "TestedLast": (RENDER,"SpecPattern::Bool(_) if boolean && !has_wild && k + 1 == arms.len() => {","SpecPattern::Bool(_) if boolean && has_wild && k + 1 == arms.len() => {",["numbers"]),
}


def production(tree=ROOT):
    """The manifests, the sources that the harness links, and the prelude. Ukehi is read from `tree`."""
    linked = ("base","core","validate")
    used = set(re.findall(r"\bmakoto_(\w+)",(HERE/HARNESS).read_text()))
    check(used <= set(linked),f"{HARNESS} uses {used}")
    folders = tuple(f"crates/makoto-{name}/" for name in linked)
    result = {path:value for path,value in control.production().items()
              if path.endswith(("Cargo.toml","Cargo.lock")) or path.startswith(folders)}
    # The common list does not contain the generator of the obligations.
    extra = [tree/PRELUDE,tree/LISTS,*(tree/"crates/ukehi/src").rglob("*.rs")]
    result |= {str(p.relative_to(tree)):digest(p.read_bytes()) for p in sorted(extra)}
    check({SYMEX,RENDER} <= set(result),"sources of the generator")
    return result


def inputs(new, old, tree=ROOT):
    return dict(lean=machine.digests(new),parents=machine.digests(old),audit=digest(audit(new).encode()),
                exercise=digest((HERE/VM).read_bytes()),harness=digest((HERE/HARNESS).read_bytes()),rust=production(tree),
                controls=digest(json.dumps([PROOFS,RUNS],sort_keys=True).encode()))


def family(name):
    return name.split("_")[0]


def measure(captures):
    """What the generated programs contain, and how many obligations Ukehi gave."""
    names = {name.rsplit(".",1)[0] for name in captures}
    inside = {name for name in names if family(name) != "outside"}
    check(set(captures) == {n+".json" for n in names} | {n+".goals" for n in inside},"missing or extra observations")
    batches, classes, forms = {}, Counter(), Counter()
    for name in sorted(names):
        raw = captures[name+".json"]
        program = json.loads(raw)
        check(raw == static.rust.canonical(program),"noncanonical Core")
        if name not in inside:
            continue
        rows = {}
        for line in captures[name+".goals"].decode().splitlines():
            if line.startswith("function "):
                rows[int(line[9:])] = []
            else:
                rows[max(rows)].append(line)
        bodies = [i for i,f in enumerate(program["fns"]) if f["body"] is not None]
        check(bodies == list(rows),"different functions")
        for fid, lines in rows.items():
            for form, data in static.walk(program["fns"][fid]["body"]):
                forms[form] += 1
                if form == "Let":
                    kind = data["rv"]
                    kind, more = (kind,{}) if isinstance(kind,str) else next(iter(kind.items()))
                    forms[kind+(" "+more["op"] if kind in ("Binary","Unary") else "")] += 1
            classes.update(re.match(r"#\w+\.(\w+)\.\d+ \[",line)[1] for line in lines)
        batches[name] = dict(functions=len(rows),obligations=sum(map(len,rows.values())))
    return dict(batches=batches,classes=dict(classes),statements=dict(forms),outside=sorted(names-inside),
                files={k:digest(v) for k,v in captures.items()})


def results(lines, stats):
    """Read a transcript in which every function agrees."""
    check(lines[-1] == "Finished.","incomplete transcript")
    totals, seen, refused, same = {name:Counter() for name in FAMILIES}, [], [], []
    for line in lines[:-1]:
        if m := re.fullmatch(r"(\S+): (\d+) functions, (\d+) equal, (\d+) obligations",line):
            batch = stats["batches"][m[1]]
            check(int(m[2]) == int(m[3]) == batch["functions"] and int(m[4]) == batch["obligations"],"difference in "+m[1])
            seen.append(m[1])
            totals[family(m[1])].update(functions=int(m[2]),obligations=int(m[4]))
        elif m := re.fullmatch(r"(\S+): refused by Lean",line):
            refused.append(m[1])
        else:
            m = re.fullmatch(r"The package of (instance\w*) is the decoded one\.",line)
            check(m,"unexpected line "+line)
            same.append(m[1])
    check(seen == sorted(stats["batches"]) and refused == stats["outside"] and same == ["instance","instance_calls","instance_grown","instance_lent","instance_loose","instance_rows","instance_stated"],"missing batch")
    return totals


def prepare(tree):
    tree.mkdir()
    for name in ("Cargo.toml","Cargo.lock"):
        shutil.copyfile(ROOT/name,tree/name)
    for name in ("crates","std"):
        shutil.copytree(ROOT/name,tree/name,ignore=shutil.ignore_patterns("target",".git"))
    (tree/PRELUDE).parent.mkdir(parents=True)
    for name in (PRELUDE,LISTS):
        shutil.copyfile(ROOT/name,tree/name)
    examples = tree/"crates/ukehi/examples"
    examples.mkdir(exist_ok=True)
    shutil.copyfile(HERE/HARNESS,examples/HARNESS)


def generate(work):
    tree = work/"source"
    prepare(tree)
    env = dict(os.environ,CARGO_TARGET_DIR=str(tree/"target"))

    def run(output, *more):
        output.mkdir(parents=True)
        subprocess.run(["cargo","run","-q","-j2","--locked","--offline","-p","ukehi","--example",HARNESS[:-3],
                        "--",str(output),*more],cwd=tree,env=env,check=True)

    run(work/"generated")
    for label,(name,old,new,_) in RUNS.items():
        target = tree/name
        text = target.read_text()
        check(text.count(old) == 1,"mutation site changed: "+label)
        target.write_text(text.replace(old,new))
        everything = work/"scratch"/label
        run(everything,"directed")
        target.write_text(text)
        folder = work/"changed"/label
        folder.mkdir(parents=True)
        for path in sorted(everything.glob("*.goals")):
            before = work/"generated"/path.name
            if path.read_bytes() != before.read_bytes():
                core = path.with_suffix(".json").name
                check((everything/core).read_bytes() == (work/"generated"/core).read_bytes(),"different programs")
                shutil.copyfile(path,folder/path.name)
                shutil.copyfile(everything/core,folder/core)
        shutil.rmtree(everything)
        print("Ran changed Ukehi",label,flush=True)


def exercise(tree, folder):
    """Compare a folder. Long programs need the largest stack of the main thread."""
    env = dict(os.environ,LEAN_PATH=str(tree),LEAN_NUM_THREADS="1")
    return subprocess.run(["sh","-c",'ulimit -s "$(ulimit -H -s)" && exec lean "$@"',"lean","-j1","-s131072","-M6800",
                           "--run",VM,str(folder)],cwd=tree,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)


def contrast(work, tree):
    """Every changed Ukehi must be noticed in the named functions."""
    lines = []
    for label,(_,_,_,cases) in RUNS.items():
        r = exercise(tree,work/"changed"/label)
        found = set()
        for m in re.finditer(r"^(\S+) function (\d+) differs:\n  Lean  (#\S+)?.*\n  Ukehi (#\S+)?",r.stdout,re.M):
            program = json.loads((work/"changed"/label/(m[1]+".json")).read_bytes())
            found.add(program["fns"][int(m[2])]["name"]["name"])
        for m in re.finditer(r"^(\S+) function (\d+) differs: \d+ obligations, Ukehi \d+$",r.stdout,re.M):
            program = json.loads((work/"changed"/label/(m[1]+".json")).read_bytes())
            found.add(program["fns"][int(m[2])]["name"]["name"])
        check(r.returncode != 0 and set(cases) <= found,f"unnoticed Ukehi {label}: {sorted(found)}\n{r.stdout[-900:]}")
        lines.append(f"Changed Ukehi {label} differs in {len(found)} functions, among them {' '.join(cases)}")
    return lines


def between(new, first, last):
    """Modules that have to be rebuilt to see a changed `first` in `last`."""
    affected = {first}
    for name in MODULES[MODULES.index(first)+1:]:
        if affected & set(machine.scalar.imports(new[name])):
            affected.add(name)
    wanted = {last}
    for name in reversed(MODULES[:MODULES.index(last)]):
        if any(name in machine.scalar.imports(new[x]) for x in wanted):
            wanted.add(name)
    return [name for name in MODULES if name in affected & wanted]


def reject(work, tree, new, label):
    first, old, changed, last, theorem = PROOFS[label]
    check(new[first].count(old) == 1,"mutation site changed: "+label)
    folder = work/"proofs"/label
    folder.mkdir(parents=True)
    altered = new | {first:new[first].replace(old,changed)}
    for name in between(new,first,last)[:-1]:
        (folder/(name+".lean")).write_text(altered[name])
        r = full.lean(tree,["-o",name+".olean",name+".lean"],[folder])
        check(r.returncode == 0,f"{label} failed early in {name}\n{r.stdout[-1800:]}")
    begin, end, text = static.statement(altered[last],theorem)
    (folder/(last+".lean")).write_text(text)
    r = full.lean(tree,[last+".lean"],[folder])
    errors = [int(x) for x in re.findall(re.escape(last)+r"\.lean:(\d+):\d+: error",r.stdout)]
    check(r.returncode != 0 and errors and all(begin <= x <= end for x in errors),
          f"{label} did not stop at {theorem}\n{r.stdout[-1800:]}")
    line = f"{theorem} rejected {label}"
    print(line,flush=True)
    return line


def validate(report, info, captures, changed):
    check(report["inputs"] == info,"different sources")
    stats = measure(captures)
    check(report["coverage"] == stats,"different observations")
    check(report["changed"] == {k:digest(v) for k,v in changed.items()},"different changed observations")
    check(set(report["proof"]) == set(info["lean"]) | set(info["parents"]),"missing module replay")
    check(all("sorryAx" not in x and "error:" not in x for xs in report["proof"].values() for x in xs),
          "invalid checker output")
    check(re.fullmatch(r"Audited \d+ theorem declarations\.",report["audit"]),"assumption audit")
    totals = results(report["results"],stats)
    check(report["rejected"] == [f"{PROOFS[k][4]} rejected {k}" for k in PROOFS],"missing proof control")
    check([re.match(r"Changed Ukehi (\S+) differs in \d+ functions, among them (.+)",x).groups()
           for x in report["compared"]] == [(k,' '.join(v[3])) for k,v in RUNS.items()],"missing comparison control")
    check(report["stale"] == ["Archive check refused changed Ukehi "+k for k in RUNS],"missing archive control")
    print(report["audit"])
    for name, row in totals.items():
        print(f"{name}: {row['functions']} functions with {row['obligations']} obligations, all equal to those of Ukehi.")
    print(f"{len(stats['outside'])} programs outside the fragment refused.")
    print(f"{len(PROOFS)} changed definitions and {len(RUNS)} changes of Ukehi rejected.")


def stale(work, report, new, old, captures):
    """The archive check must refuse the report once a source of Ukehi is changed."""
    tree, changed, lines = work/"source", tampered(work), []
    check(inputs(new,old,tree) == report["inputs"],"different copy")
    for label,(name,before,after,_) in RUNS.items():
        target = tree/name
        text = target.read_text()
        target.write_text(text.replace(before,after))
        try:
            validate(report,inputs(new,old,tree),captures,changed)
        except ValueError as e:
            check(str(e) == "different sources",f"{label} refused for another reason: {e}")
        else:
            check(False,"accepted stale Ukehi "+label)
        target.write_text(text)
        lines.append("Archive check refused changed Ukehi "+label)
    return lines


def tampered(folder):
    return {p.parent.name+"/"+p.name:p.read_bytes() for p in sorted((folder/"changed").glob("*/*"))}


def rerun(work, jobs, new, old, info):
    work.mkdir()
    generate(work)
    captures = full.files(work/"generated")
    stats = measure(captures)
    tree = work/"lean"
    tree.mkdir()
    proof = machine.replay(tree,{**old,**new},jobs)
    audited = machine.execute(tree,["--stdin"],audit(new))
    check(len(audited) == 1,"unexpected audit output")
    print(*audited,flush=True)
    (tree/VM).write_bytes((HERE/VM).read_bytes())
    r = exercise(tree,work/"generated")
    check(r.returncode == 0,"different obligations\n"+r.stdout[-3500:])
    lines = r.stdout.splitlines()
    results(lines,stats)
    compared = contrast(work,tree)
    print(*compared,sep="\n",flush=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        rejected = list(pool.map(lambda label: reject(work,tree,new,label),PROOFS))
    report = dict(inputs=info,proof=proof,audit=audited[0],coverage=stats,results=lines,
                  changed={k:digest(v) for k,v in tampered(work).items()},compared=compared,rejected=rejected)
    report["stale"] = stale(work,report,new,old,captures)
    print(*report["stale"],sep="\n",flush=True)
    raw = machine.scalar.canonical(report)
    (work/"report.json").write_bytes(raw)
    validate(report,info,captures,tampered(work))
    check(inputs(sources(),parents()) == info,"inputs changed during replay")
    print(digest(raw),flush=True)
    check(digest(raw) == PIN,"different report")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--work",type=Path,help="new folder for a complete run")
    mode.add_argument("--archive",type=Path,help="folder of an earlier complete run")
    parser.add_argument("--jobs",type=int,default=2,choices=(1,2))
    args = parser.parse_args()
    new, old = sources(), parents()
    info = inputs(new,old)
    if args.archive:
        folder = args.archive.resolve()
        raw = (folder/"report.json").read_bytes()
        check(digest(raw) == PIN,"wrong report digest")
        validate(json.loads(raw),info,full.files(folder/"generated"),tampered(folder))
        print("No Rust or Lean execution.")
        return
    rerun(args.work.resolve(),args.jobs,new,old,info)


if __name__ == "__main__":
    main()
