// Differential observer for the original Rust item walk, including malformed
// Core at the validator boundary. It never runs the target program.
use makoto_base::{Diagnostic, Diagnostics, Span};
use makoto_core::*;
use makoto_validate::{build, pretty};
use std::collections::{BTreeMap, BTreeSet};
use ukehi::{LedgerEntry, LedgerKind, Obligations};

type R<T> = Result<T, Diagnostic>;
pub(crate) struct Generated { obligations: Obligations }
mod codes { pub const LEDGER_ENTRY: &str = "K0203"; }

include!("implementation.rs");

fn prop() -> Spec { Spec::new(SpecKind::Bool(false), Ty::Bool, Span::DUMMY) }
fn ghost(kind: GhostKind) -> GhostStmt { GhostStmt { kind, site: Site(0), span: Span::DUMMY } }
fn assumed(n: u32) -> GhostStmt {
    GhostStmt { kind: GhostKind::Assume { prop: prop() }, site: Site(n), span: Span::DUMMY }
}
fn statement(kind: StmtKind) -> Stmt { Stmt { kind, site: Site(0), span: Span::DUMMY } }
fn inline(n: u32) -> Stmt {
    let g = assumed(n);
    Stmt { kind: StmtKind::Ghost(g.kind), site: g.site, span: g.span }
}
fn lemma(name: &str, body: Option<Vec<GhostStmt>>) -> Lemma {
    Lemma { name: QName::new("audit",name), params: vec![], locals: vec![], requires: vec![],
        ensures: vec![], decreases: vec![], body, public: false, span: Span::DUMMY }
}
fn function(name: &str, body: Block) -> Func {
    let mut f = build::intrinsic_func(Intrinsic::Println);
    f.name = QName::new("audit",name);
    f.intrinsic = None;
    f.effects.clear();
    f.body = Some(body);
    f
}

fn compiler_accepts(entries: Vec<LedgerEntry>) -> bool {
    let [legacy, services] = [ukehi::Rules::V1, ukehi::Rules::V2].map(|rules| {
        check_ledger(&Generated { obligations: Obligations { list: vec![], ledger: entries.clone(), rules } }).is_ok()
    });
    assert_eq!(legacy, services);
    legacy
}

pub fn observes() -> bool {
    let mut p = build::ProgramBuilder::new("ledger_audit").finish();
    if !compiler_accepts(ledger(&p).unwrap().0) { return false; }
    p.lemmas.push(lemma("clean",Some(vec![])));
    p.lemmas.push(lemma("unused",None));
    let inner = vec![
        ghost(GhostKind::AssertBy { prop: prop(), steps: vec![assumed(1)] }),
        ghost(GhostKind::AssertForall { binders: vec![], guard: None, prop: prop(), steps: vec![assumed(2)] }),
        ghost(GhostKind::If { cond: prop(), then_steps: vec![assumed(3)], else_steps: vec![assumed(4)] }),
        ghost(GhostKind::Match { scrutinee: prop(), arms: vec![
            GhostArm { pattern: SpecPattern::Bool(false), steps: vec![assumed(5)] },
            GhostArm { pattern: SpecPattern::Wildcard, steps: vec![assumed(6)] },
        ] }),
    ];
    p.lemmas.push(lemma("proof",Some(inner)));
    p.fns.push(function("clean",vec![]));
    let cond = Operand::Const(ConstVal::Bool(false));
    let branch = statement(StmtKind::If { cond: cond.clone(), then_block: vec![inline(7)], else_block: vec![inline(8)] });
    let switch = statement(StmtKind::Switch { scrutinee: cond.clone(), arms: vec![
        SwitchArm { pattern: Pattern::Bool(false), body: vec![inline(9)] },
        SwitchArm { pattern: Pattern::Wildcard, body: vec![inline(10)] },
    ] });
    let loop_stmt = statement(StmtKind::While { unroll: false, head: vec![inline(11)], cond, body: vec![inline(12)],
        invariants: vec![], decreases: vec![] });
    p.fns.push(function("uncalled",vec![statement(StmtKind::Unreachable),branch,switch,loop_stmt]));
    let entries = ledger(&p).unwrap().0;
    let mut ids = vec!["audit::unused".to_string()];
    ids.extend((1..=6).map(|n| format!("audit::proof#s{n}")));
    ids.extend((7..=12).map(|n| format!("audit::uncalled#s{n}")));
    let declared = format!("{} audit::unused: requires [] ensures []", LedgerKind::Axiom.as_str());
    let fields_match = entries.iter().enumerate().all(|(i, entry)| {
        let (kind, statement) = if i == 0 {
            (LedgerKind::Axiom, declared.as_str())
        } else {
            (LedgerKind::Assume, "false")
        };
        entry.kind == kind && entry.span == Span::DUMMY && entry.statement == statement
    });
    fields_match && entries.iter().map(|e| &e.id).eq(ids.iter()) && !compiler_accepts(entries)
}

pub fn validated_examples() {
    let mut p = build::ProgramBuilder::new("ledger_audit").finish();
    p.lemmas.push(lemma("unused_axiom",None));
    p.fns.push(function("uncalled",vec![inline(0),Stmt { kind: StmtKind::Return {value:None}, site:Site(1), span:Span::DUMMY }]));
    let obligations = ukehi::enumerate(&p).expect("valid whole-program Core");
    assert_eq!(obligations.ledger.iter().map(|e| e.id.as_str()).collect::<Vec<_>>(),
        ["audit::unused_axiom","audit::uncalled#s0"]);
    assert!(!compiler_accepts(obligations.ledger));
    // Ghost erasure in a valid model must leave the source ledger intact,
    // even for an uncalled function with no other ledger entries.
    let mut modeled = p.clone();
    modeled.lemmas.clear();
    let id = FnId((modeled.fns.len() - 1) as u32);
    let pin = contract_model_digest(&modeled, id).unwrap();
    modeled.fns[id.index()].contract_cases = vec![format!("model:sha256:{pin}")];
    let obligations = ukehi::enumerate_with(&modeled, ukehi::Rules::V2).expect("pinned pure function");
    assert_eq!(obligations.ledger.iter().map(|e| e.id.as_str()).collect::<Vec<_>>(), ["audit::uncalled#s0"]);
    assert!(!compiler_accepts(obligations.ledger));
    let mut flagged = p.clone();
    flagged.fns[0].clear_registers = true;
    assert!(ukehi::enumerate_with(&flagged, ukehi::Rules::V2).is_err());

    // The effect filter for carried modules must leave the ledger untouched.
    let text = "pub fn quiet(n: u8) -> u8 { n }
        #[clear_registers] pub fn hidden() uses alloc { assume false; }";
    let files = [("src/main.mkt", "use std::text; fn main() -> u8 { text::quiet(0) }".as_bytes()),
                 ("src/text.mkt", text.as_bytes())];
    let modules = BTreeSet::from(["text".to_owned()]);
    let checked = makoto_front::check_linked_package_with_carried_std(
        makoto_front::LanguageProfile::V0_2, &files,
        &makoto_front::Options { package: "app".into(), granted: Some(BTreeSet::new()) },
        &["text".to_owned()], &modules, &BTreeSet::new(), &modules,
    ).unwrap_or_else(|d| panic!("{}", d.render(&makoto_front::source_map(&files))));
    assert!(checked.effects.used.is_empty());
    assert!(checked.effects.per_fn.iter().all(|f| f.name.to_string() != "text::hidden"));
    assert!(checked.program.fns.iter().any(|f| f.name.to_string() == "text::hidden" && f.clear_registers));
    let obs = ukehi::enumerate_with(&checked.program, ukehi::Rules::V2).unwrap();
    assert_eq!(obs.ledger.iter().map(|e| e.id.as_str()).collect::<Vec<_>>(), ["text::hidden#s0"]);
    assert!(!compiler_accepts(obs.ledger));
    // A called big integer output record is accepted without a body only.
    for (i, unsigned) in [(Intrinsic::PrintBigInt, false), (Intrinsic::PrintBigUint, true)] {
        let mut big = build::ProgramBuilder::new("ledger_audit").finish();
        let record = FnId((big.fns.len() + 1) as u32);
        let arg = Arg::Value(Operand::Const(ConstVal::BigInt { value: "0".into(), unsigned }));
        let mut caller = function("shows",vec![
            statement(StmtKind::Call { dst: None, callee: Callee::Fn(record), args: vec![arg], ghost_args: vec![] }),
            Stmt { kind: StmtKind::Return {value:None}, site:Site(1), span:Span::DUMMY },
        ]);
        caller.effects = vec![Effect::Io];
        big.fns.push(caller);
        big.fns.push(build::intrinsic_func(i));
        let obligations = ukehi::enumerate_with(&big, ukehi::Rules::V2).expect("exact big integer output record");
        assert!(compiler_accepts(obligations.ledger));
        big.fns[record.index()].body = Some(vec![inline(0)]);
        assert!(ukehi::enumerate_with(&big, ukehi::Rules::V2).is_err());
    }
    let mut required = p.clone();
    required.fns[0].body = Some(vec![inline(0)]);
    assert!(ukehi::enumerate(&required).is_err());
    let mut input = build::intrinsic_func(Intrinsic::ReadByte);
    input.body = Some(vec![inline(0)]);
    p.fns.push(input);
    assert!(ukehi::enumerate(&p).is_err());
}
