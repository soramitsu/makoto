//! The small internal logic AST and its printer (appendix A1 §8.1).
//!
//! Terms are built with **scoped binder identities** ([`Bv`]): every binder node carries a
//! fresh identity and its A1 §2 *spelling*, and every bound occurrence refers to the identity.
//! Printed names are assigned only when a complete declaration is printed, in preorder: a
//! binder gets its spelling when that spelling is fresh against the binders active at that
//! point, and otherwise the first unused `z<n>` of the declaration (A1 §2, *Scoped binders*).
//! Substitution therefore never needs renaming, and capture is impossible by construction.
//!
//! Every global constant the printer can emit is either a fixed string of the prelude and
//! kernel vocabulary (`&'static str`) or a name assembled from re-validated identifier
//! components (A1 §2); no source text is ever copied.

use num_bigint::BigInt;
use std::sync::atomic::{AtomicU64, Ordering};

/// A binder identity. Identities are drawn from one process-wide counter, so they are unique
/// in every term; they never influence the printed text (only spellings and structure do).
pub type Bid = u64;

static NEXT_BID: AtomicU64 = AtomicU64::new(1);

pub(crate) fn fresh_bid() -> Bid {
    NEXT_BID.fetch_add(1, Ordering::Relaxed)
}

/// How a binder would like to be printed.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Spelling {
    /// The A1 §2 spelling of the binder's class (`x0_a`, `b3_i`, `w0`, `cr5`, `self0`, …).
    Fixed(String),
    /// A conditional witness `c<n>`, numbered from 1 in preorder of the printed declaration.
    Witness,
    /// A synthetic match-scrutinee or quantifier-endpoint `let` of a recursive definition,
    /// `m<n>`, numbered from 0 in preorder of the printed declaration.
    MatchLet,
}

/// A binder: identity plus preferred spelling.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Bv {
    pub id: Bid,
    pub spelling: Spelling,
}

impl Bv {
    pub fn new(spelling: impl Into<String>) -> Bv {
        Bv { id: fresh_bid(), spelling: Spelling::Fixed(spelling.into()) }
    }

    pub fn witness() -> Bv {
        Bv { id: fresh_bid(), spelling: Spelling::Witness }
    }

    pub fn match_let() -> Bv {
        Bv { id: fresh_bid(), spelling: Spelling::MatchLet }
    }

    /// A bound occurrence of this binder.
    pub fn var(&self) -> Term {
        Term::Var(self.id)
    }

    /// The preferred spelling (`c?` for a witness, whose number is assigned when printed).
    pub fn spelling(&self) -> &str {
        match &self.spelling {
            Spelling::Fixed(s) => s,
            Spelling::Witness => "c?",
            Spelling::MatchLet => "m?",
        }
    }
}

/// A Lean type: the carrier of a Core type (A1 §3), or `Prop`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Carrier {
    Unit,
    Bool,
    Int,
    Prop,
    List(Box<Carrier>),
    /// The 0.2 vector structure. Its list view and capacity are distinct fields.
    Vector(Box<Carrier>),
    /// Mathematical collections are finite functions, never executable storage.
    Map(Box<Carrier>, Box<Carrier>),
    Set(Box<Carrier>),
    Option(Box<Carrier>),
    /// A generated structure or inductive `MakotoPkg.m_<module>.T_<name>`.
    Named { module: String, name: String },
}

impl Carrier {
    fn is_atomic(&self) -> bool {
        !matches!(self, Carrier::List(_) | Carrier::Vector(_) | Carrier::Map(..) | Carrier::Set(_) | Carrier::Option(_))
    }
}

/// Infix operators and connectives.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Imp,
    Iff,
}

impl Op {
    pub fn symbol(self) -> &'static str {
        match self {
            Op::Add => "+",
            Op::Sub => "-",
            Op::Mul => "*",
            Op::Div => "/",
            Op::Mod => "%",
            Op::Eq => "=",
            Op::Ne => "≠",
            Op::Lt => "<",
            Op::Le => "≤",
            Op::Gt => ">",
            Op::Ge => "≥",
            Op::And => "∧",
            Op::Or => "∨",
            Op::Imp => "→",
            Op::Iff => "↔",
        }
    }
}

/// A `match` pattern of the logic.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Pat {
    /// `some x` or `some _`.
    Some(Option<Bv>),
    None,
    Ctor { module: String, ty: String, variant: String },
    Wild,
}

/// A term of the logic.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Term {
    /// A bound occurrence of a binder.
    Var(Bid),
    /// A fixed constant of the prelude or kernel vocabulary (`Makoto.Seq.len`, `decide`, …).
    Const(&'static str),
    /// `_`
    Hole,
    /// `MakotoPkg.m_<module>.T_<ty>.v_<variant>`
    Ctor { module: String, ty: String, variant: String },
    /// `MakotoPkg.m_<module>.sf_<name>`
    SpecFn { module: String, name: String },
    /// `(n : Int)`
    Int(BigInt),
    /// `(n : Nat)`
    Nat(BigInt),
    True,
    False,
    BTrue,
    BFalse,
    Unit,
    /// A type used as an explicit argument (`@dite Int …`).
    Type(Carrier),
    App(Box<Term>, Vec<Term>),
    Infix(Op, Box<Term>, Box<Term>),
    Not(Box<Term>),
    Neg(Box<Term>),
    /// Boolean negation `!a`.
    BNot(Box<Term>),
    Forall(Bv, Carrier, Box<Term>),
    Exists(Bv, Carrier, Box<Term>),
    /// `let x : C := v; body`
    Let(Bv, Carrier, Box<Term>, Box<Term>),
    /// `if C then a else b`
    Ite(Box<Term>, Box<Term>, Box<Term>),
    /// `if w : C then a else b`
    Dite(Bv, Box<Term>, Box<Term>, Box<Term>),
    /// `@ite K C (Classical.propDecidable _) a b`
    CIte(Carrier, Box<Term>, Box<Term>, Box<Term>),
    /// `@dite K C (Classical.propDecidable _) (fun w => a) (fun w => b)`
    CDite(Carrier, Bv, Box<Term>, Box<Term>, Box<Term>),
    Match(Box<Term>, Vec<(Pat, Term)>),
    /// `e.f`
    Proj(Box<Term>, String),
    /// `({ f := v, … } : C)`
    StructLit(Carrier, Vec<(String, Term)>),
    /// `{ e with f := v }`
    StructUpdate(Box<Term>, String, Box<Term>),
    /// `([a, b] : List C)` — the carrier is the element carrier.
    ListLit(Carrier, Vec<Term>),
    /// `(none : Option C)` — the carrier is the payload carrier.
    NoneLit(Carrier),
}

// -------------------------------------------------------------------------------------------
// Constructors

pub fn app(head: Term, args: Vec<Term>) -> Term {
    Term::App(Box::new(head), args)
}

pub fn app1(c: &'static str, a: Term) -> Term {
    app(Term::Const(c), vec![a])
}

pub fn infix(op: Op, a: Term, b: Term) -> Term {
    Term::Infix(op, Box::new(a), Box::new(b))
}

pub fn eq(a: Term, b: Term) -> Term {
    infix(Op::Eq, a, b)
}

pub fn le(a: Term, b: Term) -> Term {
    infix(Op::Le, a, b)
}

pub fn lt(a: Term, b: Term) -> Term {
    infix(Op::Lt, a, b)
}

pub fn and(a: Term, b: Term) -> Term {
    infix(Op::And, a, b)
}

pub fn imp(a: Term, b: Term) -> Term {
    infix(Op::Imp, a, b)
}

pub fn not(a: Term) -> Term {
    Term::Not(Box::new(a))
}

pub fn int(v: impl Into<BigInt>) -> Term {
    Term::Int(v.into())
}

pub fn nat(v: impl Into<BigInt>) -> Term {
    Term::Nat(v.into())
}

/// `Makoto.Seq.len e`
pub fn seq_len(e: Term) -> Term {
    app1("Makoto.Seq.len", e)
}

/// `Makoto.Seq.get e i`
pub fn seq_get(e: Term, i: Term) -> Term {
    app(Term::Const("Makoto.Seq.get"), vec![e, i])
}

/// A list-built conjunction (A1 §8.1): right-associated, identity `True`, a singleton is its
/// sole element. Components that are syntactically `True` are dropped (A1 §5 erasure); only
/// `wf` construction uses this erasure, so callers that must keep `True` use [`conj_keep`].
pub fn conj(parts: Vec<Term>) -> Term {
    conj_keep(parts.into_iter().filter(|t| *t != Term::True).collect())
}

/// A list-built conjunction without erasure.
pub fn conj_keep(parts: Vec<Term>) -> Term {
    let mut it = parts.into_iter().rev();
    match it.next() {
        None => Term::True,
        Some(last) => it.fold(last, |acc, t| and(t, acc)),
    }
}

/// A list-built disjunction: right-associated, identity `False`.
pub fn disj(parts: Vec<Term>) -> Term {
    let mut it = parts.into_iter().rev();
    match it.next() {
        None => Term::False,
        Some(last) => it.fold(last, |acc, t| infix(Op::Or, t, acc)),
    }
}

/// A list-built implication chain `g₁ → (g₂ → … → body)`; a `True` body erases the whole
/// guarded component (A1 §5).
pub fn imp_chain(guards: Vec<Term>, body: Term) -> Term {
    if body == Term::True {
        return Term::True;
    }
    guards.into_iter().rev().fold(body, |acc, g| imp(g, acc))
}

impl Term {
    /// Whether the term is syntactically `True`.
    pub fn is_true(&self) -> bool {
        *self == Term::True
    }

    /// Structural decidability (A1 §7): built only from `True`, `False`, connectives, and
    /// comparisons on `Int` or on carriers with a `DecidableEq` instance (every carrier the
    /// emitter produces has one); no quantifier, no call of a proposition-valued spec
    /// function, no `match` and no conditional at `Prop`.
    pub fn structurally_decidable(&self) -> bool {
        match self {
            Term::True | Term::False => true,
            Term::Not(a) => a.structurally_decidable(),
            Term::Infix(op, a, b) => match op {
                Op::And | Op::Or | Op::Imp | Op::Iff => {
                    a.structurally_decidable() && b.structurally_decidable()
                }
                Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge => true,
                Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod => false,
            },
            _ => false,
        }
    }

    /// Whether the printed form is atomic (A1 §8.1): an identifier or qualified name, a
    /// literal, or enclosed in its own parentheses.
    fn is_atomic(&self) -> bool {
        match self {
            Term::Var(_)
            | Term::Const(_)
            | Term::Hole
            | Term::Ctor { .. }
            | Term::SpecFn { .. }
            | Term::Int(_)
            | Term::Nat(_)
            | Term::True
            | Term::False
            | Term::BTrue
            | Term::BFalse
            | Term::Unit
            | Term::StructLit(..)
            | Term::ListLit(..)
            | Term::NoneLit(_) => true,
            Term::Type(c) => c.is_atomic(),
            Term::App(h, args) => args.is_empty() && h.is_atomic(),
            // `x0_p.f_a.f_b` is a qualified name; `(…).f_x` is not.
            Term::Proj(e, _) => e.is_name_like(),
            _ => false,
        }
    }

    fn is_name_like(&self) -> bool {
        match self {
            Term::Var(_) | Term::Const(_) | Term::Ctor { .. } | Term::SpecFn { .. } => true,
            Term::Proj(e, _) => e.is_name_like(),
            _ => false,
        }
    }
}

// -------------------------------------------------------------------------------------------
// Printer

/// A term that could not be printed (an unbound occurrence): an internal error.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrintError(pub String);

/// Prints one declaration. Naming state (active binders, `z<n>` and `c<n>` counters) is per
/// declaration, so a fresh `Printer` is used for each one.
pub struct Printer {
    out: String,
    /// Active binders, innermost last: identity and assigned name.
    scope: Vec<(Bid, String)>,
    next_z: u32,
    next_witness: u32,
    next_let: u32,
}

impl Default for Printer {
    fn default() -> Self {
        Printer::new()
    }
}

impl Printer {
    pub fn new() -> Printer {
        Printer { out: String::new(), scope: Vec::new(), next_z: 0, next_witness: 1, next_let: 0 }
    }

    pub fn finish(self) -> String {
        self.out
    }

    pub fn push_str(&mut self, s: &str) {
        self.out.push_str(s);
    }

    /// Choose the printed name of a binder (A1 §2): its spelling when fresh against the
    /// active binders, else the first unused `z<n>` of the declaration.
    fn choose(&mut self, b: &Bv) -> String {
        let wanted = match &b.spelling {
            Spelling::Fixed(s) => s.clone(),
            Spelling::Witness => {
                let n = self.next_witness;
                self.next_witness += 1;
                format!("c{n}")
            }
            Spelling::MatchLet => {
                let n = self.next_let;
                self.next_let += 1;
                format!("m{n}")
            }
        };
        let mut name = wanted;
        while self.scope.iter().any(|(_, active)| *active == name) {
            name = format!("z{}", self.next_z);
            self.next_z += 1;
        }
        name
    }

    /// Open a binder: choose its name and make it active. Returns the name.
    pub fn open(&mut self, b: &Bv) -> String {
        let name = self.choose(b);
        self.scope.push((b.id, name.clone()));
        name
    }

    /// Close the innermost `n` binders.
    pub fn close(&mut self, n: usize) {
        let keep = self.scope.len().saturating_sub(n);
        self.scope.truncate(keep);
    }

    fn lookup(&self, id: Bid) -> Result<&str, PrintError> {
        self.scope
            .iter()
            .rev()
            .find(|(b, _)| *b == id)
            .map(|(_, n)| n.as_str())
            .ok_or_else(|| PrintError(format!("unbound variable #{id}")))
    }

    pub fn carrier(&mut self, c: &Carrier) {
        match c {
            Carrier::Unit => self.out.push_str("Unit"),
            Carrier::Bool => self.out.push_str("Bool"),
            Carrier::Int => self.out.push_str("Int"),
            Carrier::Prop => self.out.push_str("Prop"),
            Carrier::List(e) => {
                self.out.push_str("List ");
                self.carrier_atomic(e);
            }
            Carrier::Vector(e) => {
                self.out.push_str("Makoto.V2.Vec ");
                self.carrier_atomic(e);
            }
            Carrier::Map(k, v) => {
                self.carrier_atomic(k);
                self.out.push_str(" → Option ");
                self.carrier_atomic(v);
            }
            Carrier::Set(e) => {
                self.carrier_atomic(e);
                self.out.push_str(" → Bool");
            }
            Carrier::Option(e) => {
                self.out.push_str("Option ");
                self.carrier_atomic(e);
            }
            Carrier::Named { module, name } => {
                self.out.push_str("MakotoPkg.m_");
                self.out.push_str(module);
                self.out.push_str(".T_");
                self.out.push_str(name);
            }
        }
    }

    fn carrier_atomic(&mut self, c: &Carrier) {
        if c.is_atomic() {
            self.carrier(c);
        } else {
            self.out.push('(');
            self.carrier(c);
            self.out.push(')');
        }
    }

    /// Print a term atomically (A1 §8.1).
    pub fn atomic(&mut self, t: &Term) -> Result<(), PrintError> {
        if t.is_atomic() {
            self.term(t)
        } else {
            self.out.push('(');
            self.term(t)?;
            self.out.push(')');
            Ok(())
        }
    }

    /// Print a term as such (not parenthesized as a whole).
    pub fn term(&mut self, t: &Term) -> Result<(), PrintError> {
        match t {
            Term::Var(id) => {
                let n = self.lookup(*id)?.to_string();
                self.out.push_str(&n);
            }
            Term::Const(c) => self.out.push_str(c),
            Term::Hole => self.out.push('_'),
            Term::Ctor { module, ty, variant } => {
                self.out.push_str(&format!("MakotoPkg.m_{module}.T_{ty}.v_{variant}"));
            }
            Term::SpecFn { module, name } => {
                let name = crate::names::spec_spelling(name);
                self.out.push_str(&format!("MakotoPkg.m_{module}.sf_{name}"));
            }
            Term::Int(n) => self.out.push_str(&format!("({n} : Int)")),
            Term::Nat(n) => self.out.push_str(&format!("({n} : Nat)")),
            Term::True => self.out.push_str("True"),
            Term::False => self.out.push_str("False"),
            Term::BTrue => self.out.push_str("true"),
            Term::BFalse => self.out.push_str("false"),
            Term::Unit => self.out.push_str("()"),
            Term::Type(c) => self.carrier(c),
            Term::App(h, args) => {
                self.term(h)?;
                for a in args {
                    self.out.push(' ');
                    self.atomic(a)?;
                }
            }
            Term::Infix(op, a, b) => {
                self.atomic(a)?;
                self.out.push(' ');
                self.out.push_str(op.symbol());
                self.out.push(' ');
                self.atomic(b)?;
            }
            Term::Not(a) => {
                self.out.push('¬');
                self.atomic(a)?;
            }
            Term::Neg(a) => {
                self.out.push('-');
                self.atomic(a)?;
            }
            Term::BNot(a) => {
                self.out.push('!');
                self.atomic(a)?;
            }
            Term::Forall(b, c, body) | Term::Exists(b, c, body) => {
                self.out.push_str(if matches!(t, Term::Forall(..)) { "∀ " } else { "∃ " });
                let n = self.open(b);
                self.out.push_str(&n);
                self.out.push_str(" : ");
                self.carrier(c);
                self.out.push_str(", ");
                let r = self.term(body);
                self.close(1);
                r?;
            }
            Term::Let(b, c, v, body) => {
                // Named first (preorder); the value lies outside the binder's scope.
                let n = self.choose(b);
                self.out.push_str("let ");
                self.out.push_str(&n);
                self.out.push_str(" : ");
                self.carrier(c);
                self.out.push_str(" := ");
                self.term(v)?;
                self.out.push_str("; ");
                self.scope.push((b.id, n));
                let r = self.term(body);
                self.close(1);
                r?;
            }
            Term::Ite(c, a, b) => {
                self.out.push_str("if ");
                self.term(c)?;
                self.out.push_str(" then ");
                self.atomic(a)?;
                self.out.push_str(" else ");
                self.atomic(b)?;
            }
            Term::Dite(w, c, a, b) => {
                let n = self.choose(w);
                self.out.push_str("if ");
                self.out.push_str(&n);
                self.out.push_str(" : ");
                self.term(c)?;
                self.out.push_str(" then ");
                self.scope.push((w.id, n.clone()));
                let r = self.atomic(a);
                self.close(1);
                r?;
                self.out.push_str(" else ");
                self.scope.push((w.id, n));
                let r = self.atomic(b);
                self.close(1);
                r?;
            }
            Term::CIte(k, c, a, b) => {
                self.out.push_str("@ite ");
                self.carrier_atomic(k);
                self.out.push(' ');
                self.atomic(c)?;
                self.out.push_str(" (Classical.propDecidable _) ");
                self.atomic(a)?;
                self.out.push(' ');
                self.atomic(b)?;
            }
            Term::CDite(k, w, c, a, b) => {
                let n = self.choose(w);
                self.out.push_str("@dite ");
                self.carrier_atomic(k);
                self.out.push(' ');
                self.atomic(c)?;
                self.out.push_str(" (Classical.propDecidable _) (fun ");
                self.out.push_str(&n);
                self.out.push_str(" => ");
                self.scope.push((w.id, n.clone()));
                let r = self.term(a);
                self.close(1);
                r?;
                self.out.push_str(") (fun ");
                self.out.push_str(&n);
                self.out.push_str(" => ");
                self.scope.push((w.id, n));
                let r = self.term(b);
                self.close(1);
                r?;
                self.out.push(')');
            }
            Term::Match(s, arms) => {
                self.out.push_str("match ");
                self.atomic(s)?;
                self.out.push_str(" with");
                for (p, body) in arms {
                    self.out.push_str(" | ");
                    let opened = match p {
                        Pat::Some(Some(b)) => {
                            let n = self.open(b);
                            self.out.push_str("some ");
                            self.out.push_str(&n);
                            1
                        }
                        Pat::Some(None) => {
                            self.out.push_str("some _");
                            0
                        }
                        Pat::None => {
                            self.out.push_str("none");
                            0
                        }
                        Pat::Ctor { module, ty, variant } => {
                            self.out.push_str(&format!("MakotoPkg.m_{module}.T_{ty}.v_{variant}"));
                            0
                        }
                        Pat::Wild => {
                            self.out.push('_');
                            0
                        }
                    };
                    self.out.push_str(" => ");
                    let r = self.atomic(body);
                    self.close(opened);
                    r?;
                }
            }
            Term::Proj(e, f) => {
                self.atomic(e)?;
                self.out.push('.');
                self.out.push_str(f);
            }
            Term::StructLit(c, fields) => {
                self.out.push('(');
                if fields.is_empty() {
                    self.out.push_str("{}");
                } else {
                    self.out.push_str("{ ");
                    for (k, (f, v)) in fields.iter().enumerate() {
                        if k > 0 {
                            self.out.push_str(", ");
                        }
                        self.out.push_str(f);
                        self.out.push_str(" := ");
                        self.term(v)?;
                    }
                    self.out.push_str(" }");
                }
                self.out.push_str(" : ");
                self.carrier(c);
                self.out.push(')');
            }
            Term::StructUpdate(e, f, v) => {
                self.out.push_str("{ ");
                self.atomic(e)?;
                self.out.push_str(" with ");
                self.out.push_str(f);
                self.out.push_str(" := ");
                self.term(v)?;
                self.out.push_str(" }");
            }
            Term::ListLit(c, xs) => {
                self.out.push_str("([");
                for (k, x) in xs.iter().enumerate() {
                    if k > 0 {
                        self.out.push_str(", ");
                    }
                    self.term(x)?;
                }
                self.out.push_str("] : List ");
                self.carrier_atomic(c);
                self.out.push(')');
            }
            Term::NoneLit(c) => {
                self.out.push_str("(none : Option ");
                self.carrier_atomic(c);
                self.out.push(')');
            }
        }
        Ok(())
    }
}

/// Print a carrier on its own (for diagnostics and the name map).
pub fn carrier_text(c: &Carrier) -> String {
    let mut p = Printer::new();
    p.carrier(c);
    p.finish()
}

/// Print a closed term on its own (for diagnostics and tests). Free occurrences are an error.
pub fn term_text(t: &Term) -> Result<String, PrintError> {
    let mut p = Printer::new();
    p.term(t)?;
    Ok(p.finish())
}

/// The canonical statement of a goal (A1 §8.1, §9): the proposition after `def G<n> : Prop :=`
/// with the definition body's two-space indentation removed, without a final line break.
/// Returns the statement and the printed names of the goal's top-level binders.
pub fn goal_statement(
    binders: &[(Bv, Carrier)],
    hyps: &[Term],
    claim: &Term,
) -> Result<(String, Vec<String>), PrintError> {
    goal_statement_parts(binders.iter().map(|(b, c)| (b, c)), hyps.iter(), claim)
}

/// Print the original hypotheses in order without copying their term trees.
pub(crate) fn goal_statement_parts<'a>(
    binders: impl ExactSizeIterator<Item = (&'a Bv, &'a Carrier)>,
    hyps: impl Iterator<Item = &'a Term>,
    claim: &Term,
) -> Result<(String, Vec<String>), PrintError> {
    let mut p = Printer::new();
    let mut names = Vec::new();
    let has_binders = binders.len() != 0;
    let indent = if has_binders { "  " } else { "" };
    if has_binders {
        p.push_str("∀");
        for (b, c) in binders {
            let n = p.open(b);
            p.push_str(" (");
            p.push_str(&n);
            p.push_str(" : ");
            p.carrier(c);
            p.push_str(")");
            names.push(n);
        }
        p.push_str(",\n");
    }
    for (k, h) in hyps.enumerate() {
        p.push_str(indent);
        p.push_str(&format!("(h{} : ", k + 1));
        p.term(h)?;
        p.push_str(") →\n");
    }
    p.push_str(indent);
    p.term(claim)?;
    Ok((p.finish(), names))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn print(t: &Term) -> String {
        term_text(t).unwrap()
    }

    #[test]
    fn literals_are_ascribed() {
        assert_eq!(print(&int(5)), "(5 : Int)");
        assert_eq!(print(&int(-5)), "(-5 : Int)");
        assert_eq!(print(&nat(4)), "(4 : Nat)");
        assert_eq!(print(&Term::NoneLit(Carrier::Int)), "(none : Option Int)");
        assert_eq!(
            print(&Term::ListLit(Carrier::List(Box::new(Carrier::Int)), vec![])),
            "([] : List (List Int))"
        );
    }

    #[test]
    fn a_renamed_binder_skips_occupied_fallback_names() {
        let binders = ["z0", "x", "z1", "x"].map(|name| (Bv::new(name), Carrier::Int));
        let claim = eq(binders[0].0.var(), binders[3].0.var());
        let (statement, names) = goal_statement(&binders, &[], &claim).unwrap();
        assert_eq!(names, ["z0", "x", "z1", "z2"]);
        assert!(statement.ends_with("  z0 = z2"), "{statement}");
    }

    #[test]
    fn operands_are_atomic() {
        let b = Bv::new("x0_a");
        let t = Term::Forall(
            b.clone(),
            Carrier::List(Box::new(Carrier::Int)),
            Box::new(le(int(0), seq_len(b.var()))),
        );
        assert_eq!(print(&t), "∀ x0_a : List Int, (0 : Int) ≤ (Makoto.Seq.len x0_a)");
        let t = Term::Forall(b.clone(), Carrier::Int, Box::new(not(eq(b.var(), Term::Neg(Box::new(b.var()))))));
        assert_eq!(print(&t), "∀ x0_a : Int, ¬(x0_a = (-x0_a))");
    }

    #[test]
    fn list_built_connectives_nest_right() {
        assert_eq!(print(&conj(vec![Term::False, Term::True, Term::False, Term::False])), "False ∧ (False ∧ False)");
        assert_eq!(print(&conj(vec![])), "True");
        assert_eq!(print(&disj(vec![])), "False");
        assert_eq!(print(&disj(vec![Term::True, Term::False, Term::True])), "True ∨ (False ∨ True)");
    }

    #[test]
    fn colliding_spellings_get_z_names() {
        // A callee binder spelled like an active caller binder is renamed; the caller's
        // occurrence inside it keeps its name.
        let outer = Bv::new("b0_i");
        let inner = Bv::new("b0_i");
        let t = Term::Forall(
            outer.clone(),
            Carrier::Int,
            Box::new(Term::Forall(inner.clone(), Carrier::Int, Box::new(eq(outer.var(), inner.var())))),
        );
        assert_eq!(print(&t), "∀ b0_i : Int, ∀ z0 : Int, b0_i = z0");
        // Sibling scopes do not collide.
        let a = Bv::new("w0");
        let b = Bv::new("w0");
        let t = and(
            Term::Forall(a.clone(), Carrier::Int, Box::new(eq(a.var(), a.var()))),
            Term::Forall(b.clone(), Carrier::Int, Box::new(eq(b.var(), b.var()))),
        );
        assert_eq!(print(&t), "(∀ w0 : Int, w0 = w0) ∧ (∀ w0 : Int, w0 = w0)");
    }

    #[test]
    fn witnesses_are_numbered_in_preorder() {
        let x = Bv::new("x0_n");
        let w1 = Bv::witness();
        let w2 = Bv::witness();
        let inner = Term::Dite(w2, Box::new(lt(x.var(), int(1))), Box::new(int(1)), Box::new(int(2)));
        let t = Term::Forall(
            x.clone(),
            Carrier::Int,
            Box::new(eq(
                Term::Dite(w1, Box::new(lt(x.var(), int(0))), Box::new(inner), Box::new(int(3))),
                int(0),
            )),
        );
        assert_eq!(
            print(&t),
            "∀ x0_n : Int, (if c1 : x0_n < (0 : Int) then (if c2 : x0_n < (1 : Int) then (1 : Int) else (2 : Int)) else (3 : Int)) = (0 : Int)"
        );
    }

    #[test]
    fn unbound_occurrences_are_errors() {
        let b = Bv::new("x0_a");
        assert!(term_text(&b.var()).is_err());
    }

    #[test]
    fn projections_of_names_are_atomic() {
        let p = Bv::new("x0_p");
        let t = Term::Forall(
            p.clone(),
            Carrier::Named { module: "geo".into(), name: "Point".into() },
            Box::new(le(
                Term::Proj(Box::new(p.var()), "f_x".into()),
                Term::Proj(Box::new(seq_get(p.var(), int(0))), "f_y".into()),
            )),
        );
        assert_eq!(
            print(&t),
            "∀ x0_p : MakotoPkg.m_geo.T_Point, x0_p.f_x ≤ ((Makoto.Seq.get x0_p (0 : Int)).f_y)"
        );
    }
}
