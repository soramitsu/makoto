//! Translate a counterexample to a Ukehi goal into a disjunction of systems of
//! integer inequalities. A goal follows if every system has a contradiction.
//! Binder identities are scoped. Neither their printed names nor source labels
//! take part in the translation.
use std::collections::{BTreeMap, HashMap, VecDeque};
use ukehi::term::{Bid, Carrier, Op, Term};
use ukehi::Goal;

type Row = Vec<i128>;
type Branch = Vec<Row>;
type Id = usize;
type Result<T> = std::result::Result<T, LowerError>;

#[derive(Debug)]
enum LowerError {
    Unsupported(&'static str),
    InvalidOrLimit(&'static str),
}

impl From<&'static str> for LowerError {
    fn from(msg: &'static str) -> Self {
        Self::InvalidOrLimit(msg)
    }
}

impl From<LowerError> for String {
    fn from(error: LowerError) -> Self {
        match error {
            LowerError::Unsupported(msg) | LowerError::InvalidOrLimit(msg) => msg.to_owned(),
        }
    }
}

fn unsupported<T>(reason: &'static str) -> Result<T> {
    Err(LowerError::Unsupported(reason))
}

const MAX_BINDERS: usize = 4096;
const MAX_VARS: usize = 64;
const MAX_HYPS: usize = 128;
const MAX_TERMS: usize = 4096;
const MAX_DEPTH: usize = 128;
const MAX_BRANCHES: usize = 128;
const MAX_ROWS: usize = 128;
const MAX_STEPS: usize = 65_536;
const OVERFLOW: &str = "integer coefficient outside the native proof range";
const LIMIT: &str = "native proof limit: formula expansion work";
const TYPE: &str = "invalid operand or carrier in the native integer proof fragment";
const DIVISION: &str = "unsupported integer division or remainder";
const SEQUENCES: &str = "unsupported sequence operation or literal";
const OPTIONS: &str = "unsupported option operation or literal";

fn unsupported_application(head: &Term) -> &'static str {
    match head {
        Term::SpecFn { .. } => "unsupported specification function call",
        Term::Const(name) if name.starts_with("Makoto.Seq.") || name.starts_with("List.") => {
            SEQUENCES
        }
        Term::Const("some" | "Option.isSome") => OPTIONS,
        Term::Const("Int.tdiv" | "Int.tmod") => DIVISION,
        Term::Const("Makoto.band" | "Makoto.bor" | "Makoto.bxor" | "Makoto.pow2") => {
            "unsupported bit operation or shift"
        }
        _ => "unsupported logic function application",
    }
}

#[derive(Clone)]
enum Value {
    Int(Row),
    Bool(Id),
    Prop(Id),
    // The element carrier and the length are all this profile knows about a sequence.
    Sequence { element: Carrier, length: Row },
}

impl Value {
    fn prop(self) -> Result<Id> {
        match self {
            Self::Prop(id) => Ok(id),
            _ => Err(TYPE.into()),
        }
    }

    fn has_carrier(&self, carrier: &Carrier) -> bool {
        matches!(
            (self, carrier),
            (Self::Int(_), Carrier::Int)
                | (Self::Bool(_), Carrier::Bool)
                | (Self::Prop(_), Carrier::Prop)
        ) || matches!((self, carrier), (Self::Sequence { element, .. }, Carrier::List(t)) if element == t.as_ref())
    }

    fn sequence(self) -> Result<(Carrier, Row)> {
        match self {
            Self::Sequence { element, length } => Ok((element, length)),
            _ => Err(TYPE.into()),
        }
    }
}

// All references point backward, including shared formulas introduced by `let`.
// This avoids duplicating terms during substitution.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) enum Formula {
    Constant(bool),
    Nonnegative(Row),
    Not(Id),
    And(Id, Id),
    Or(Id, Id),
    Iff(Id, Id),
}

#[derive(Clone, Copy)]
enum Sort<'a> {
    Int,
    Bool,
    Prop,
    List(&'a Carrier),
    Other(&'static str),
}

struct Lowering<'a> {
    width: usize,
    bound: BTreeMap<Bid, (usize, Sort<'a>)>,
    locals: BTreeMap<Bid, Value>,
    // Original binder position -> (dense column, value). Each list has a
    // distinct length column, including lists with the same element carrier.
    columns: BTreeMap<usize, (usize, Value)>,
    length_facts: Vec<Id>,
    formulas: Vec<Formula>,
    interned: HashMap<Formula, Id>,
    terms: usize,
}

impl Lowering<'_> {
    fn insert(&mut self, formula: Formula) -> Id {
        // Ukehi writes Boolean arm tests as equality with true or false.
        // Preserve the identity of that test across joins, so p ∨ ¬p does
        // not split otherwise unrelated cases.
        let formula = match formula {
            Formula::Not(a) => match self.formulas[a] {
                Formula::Constant(value) => Formula::Constant(!value),
                Formula::Not(inner) => return inner,
                _ => formula,
            },
            Formula::And(a, b) | Formula::Or(a, b) | Formula::Iff(a, b) => {
                let equal = matches!(formula, Formula::Iff(..));
                let decisive = matches!(formula, Formula::Or(..));
                if a == b {
                    if !equal {
                        return a;
                    }
                    Formula::Constant(true)
                } else if matches!(self.formulas[a], Formula::Not(inner) if inner == b)
                    || matches!(self.formulas[b], Formula::Not(inner) if inner == a)
                {
                    Formula::Constant(decisive)
                } else {
                    let constant = match (&self.formulas[a], &self.formulas[b]) {
                        (Formula::Constant(value), _) => Some((*value, b)),
                        (_, Formula::Constant(value)) => Some((*value, a)),
                        _ => None,
                    };
                    match constant {
                        Some((false, other)) if equal => return self.insert(Formula::Not(other)),
                        Some((value, other)) if equal || value != decisive => return other,
                        Some((value, _)) => Formula::Constant(value),
                        None => formula,
                    }
                }
            }
            _ => formula,
        };
        // Share the propositional atom for identical inequalities. Expansion
        // can then discard a case containing both signs of that same atom.
        if let Some(id) = self.interned.get(&formula) {
            return *id;
        }
        let id = self.formulas.len();
        self.formulas.push(formula.clone());
        self.interned.insert(formula, id);
        id
    }

    fn constant(&self, n: i128) -> Row {
        let mut row = vec![0; self.width];
        row[0] = n;
        row
    }

    fn nonnegative(&mut self, mut row: Row) -> Id {
        if row[1..].iter().all(|&n| n == 0) {
            self.insert(Formula::Constant(row[0] >= 0))
        } else {
            reduce_integer_row(&mut row);
            self.insert(Formula::Nonnegative(row))
        }
    }

    fn variable(&mut self, id: Bid) -> Result<Value> {
        if let Some(local) = self.locals.get(&id) {
            return Ok(local.clone());
        }
        let &(position, sort) = self
            .bound
            .get(&id)
            .ok_or("unbound variable in native proof goal")?;
        if let Sort::Other(reason) = sort {
            return unsupported(reason);
        }
        if let Some((_, value)) = self.columns.get(&position) {
            return Ok(value.clone());
        }
        if self.columns.len() >= MAX_VARS {
            return Err("native proof limit: referenced variables".into());
        }
        let column = self.columns.len() + 1;
        let mut row = self.constant(0);
        row[column] = 1;
        let value = match sort {
            Sort::Int => Value::Int(row),
            Sort::Bool => Value::Bool(self.nonnegative(row)),
            Sort::Prop => Value::Prop(self.nonnegative(row)),
            Sort::List(element) => {
                // The prelude defines len(s) as (List.length s : Int).
                // Every actual list is represented by a nonnegative value.
                let nonnegative = self.nonnegative(row.clone());
                self.length_facts.push(nonnegative);
                Value::Sequence {
                    element: element.clone(),
                    length: row,
                }
            }
            Sort::Other(_) => return Err(TYPE.into()),
        };
        self.columns.insert(position, (column, value.clone()));
        Ok(value)
    }

    fn visit(&mut self, depth: usize) -> Result<()> {
        self.terms += 1;
        if self.terms > MAX_TERMS || depth > MAX_DEPTH {
            return Err("native proof limit: term count or depth".into());
        }
        Ok(())
    }

    fn hypothesis(&mut self, t: &Term) -> Result<Id> {
        // Sequence equality implies length equality only in this direction.
        // Project only a whole, positive equality premise. In particular, do
        // not project equality inside a negation, implication, or conclusion.
        if let Term::Infix(Op::Eq, left, right) = t {
            self.visit(0)?;
            let left = self.term(left, 1)?;
            let right = self.term(right, 1)?;
            if let (
                Value::Sequence {
                    element: a,
                    length: x,
                },
                Value::Sequence {
                    element: b,
                    length: y,
                },
            ) = (&left, &right)
            {
                if a != b {
                    return Err(TYPE.into());
                }
                return self.int_binary(Op::Eq, x.clone(), y.clone())?.prop();
            }
            return self.binary(Op::Eq, left, right)?.prop();
        }
        self.term(t, 0)?.prop()
    }

    fn term(&mut self, t: &Term, depth: usize) -> Result<Value> {
        self.visit(depth)?;
        let child = depth + 1;
        match t {
            Term::Var(id) => self.variable(*id),
            Term::Int(n) => Ok(Value::Int(
                self.constant(i128::try_from(n).map_err(|_| OVERFLOW)?),
            )),
            Term::True | Term::False => Ok(Value::Prop(
                self.insert(Formula::Constant(matches!(t, Term::True))),
            )),
            Term::BTrue | Term::BFalse => Ok(Value::Bool(
                self.insert(Formula::Constant(matches!(t, Term::BTrue))),
            )),
            Term::Not(a) => {
                let id = self.term(a, child)?.prop()?;
                Ok(Value::Prop(self.insert(Formula::Not(id))))
            }
            Term::BNot(a) => match self.term(a, child)? {
                Value::Bool(id) => Ok(Value::Bool(self.insert(Formula::Not(id)))),
                _ => Err(TYPE.into()),
            },
            Term::Neg(a) => match self.term(a, child)? {
                Value::Int(a) => Ok(Value::Int(scale(a, -1)?)),
                _ => Err(TYPE.into()),
            },
            Term::Infix(op, left, right) => {
                let a = self.term(left, child)?;
                let b = self.term(right, child)?;
                self.binary(*op, a, b)
            }
            Term::App(f, args)
                if matches!(f.as_ref(), Term::Const("decide" | "Makoto.toBool"))
                    && args.len() == 1 =>
            {
                Ok(Value::Bool(self.term(&args[0], child)?.prop()?))
            }
            Term::App(f, args)
                if matches!(
                    f.as_ref(),
                    Term::Const(
                        "Makoto.Seq.len"
                            | "Makoto.Seq.update"
                            | "Makoto.Seq.push"
                            | "Makoto.Seq.concat"
                    )
                ) =>
            {
                // Ukehi supplies typed terms. Every index and every replacement
                // value preserves the length of update, including out-of-range
                // indices. Push appends one element regardless of its value.
                match (f.as_ref(), args.as_slice()) {
                    (Term::Const("Makoto.Seq.len"), [s]) => {
                        Ok(Value::Int(self.term(s, child)?.sequence()?.1))
                    }
                    (Term::Const("Makoto.Seq.update"), [s, _, _]) => {
                        let (element, length) = self.term(s, child)?.sequence()?;
                        Ok(Value::Sequence { element, length })
                    }
                    (Term::Const("Makoto.Seq.push"), [s, _]) => {
                        let (element, mut length) = self.term(s, child)?.sequence()?;
                        length[0] = length[0].checked_add(1).ok_or(OVERFLOW)?;
                        Ok(Value::Sequence { element, length })
                    }
                    (Term::Const("Makoto.Seq.concat"), [s, t]) => {
                        let (element, a) = self.term(s, child)?.sequence()?;
                        let (other, b) = self.term(t, child)?.sequence()?;
                        if element != other {
                            return Err(TYPE.into());
                        }
                        let length = combine(a, &b, i128::checked_add)?;
                        Ok(Value::Sequence { element, length })
                    }
                    _ => Err(TYPE.into()),
                }
            }
            Term::Let(binder, carrier, value, body) => {
                let value = self.term(value, child)?;
                if !value.has_carrier(carrier)
                    || self.locals.contains_key(&binder.id)
                    || self.bound.contains_key(&binder.id)
                {
                    return Err(TYPE.into());
                }
                self.locals.insert(binder.id, value);
                let result = self.term(body, child);
                self.locals.remove(&binder.id);
                result
            }
            Term::Forall(..) | Term::Exists(..) => unsupported("unsupported nested quantifier"),
            Term::Ite(..) | Term::Dite(..) | Term::CIte(..) | Term::CDite(..) => {
                unsupported("unsupported conditional expression")
            }
            Term::Match(..) => unsupported("unsupported pattern match"),
            Term::App(f, _) => unsupported(unsupported_application(f)),
            Term::SpecFn { .. } => unsupported("unsupported specification function call"),
            Term::ListLit(element, values) => Ok(Value::Sequence {
                element: element.clone(),
                length: self.constant(values.len() as i128),
            }),
            Term::NoneLit(..) => unsupported(OPTIONS),
            Term::Ctor { .. } | Term::Proj(..) | Term::StructLit(..) | Term::StructUpdate(..) => {
                unsupported("unsupported record or enum expression")
            }
            _ => unsupported("unsupported logic term"),
        }
    }

    fn binary(&mut self, op: Op, a: Value, b: Value) -> Result<Value> {
        match (a, b) {
            (Value::Sequence { element: a, .. }, Value::Sequence { element: b, .. })
                if a == b && matches!(op, Op::Eq | Op::Ne) =>
            {
                unsupported("unsupported sequence content equality")
            }
            (Value::Int(a), Value::Int(b)) => self.int_binary(op, a, b),
            (Value::Bool(a), Value::Bool(b)) if matches!(op, Op::Eq | Op::Ne) => {
                let eq = self.insert(Formula::Iff(a, b));
                Ok(Value::Prop(if op == Op::Ne {
                    self.insert(Formula::Not(eq))
                } else {
                    eq
                }))
            }
            (Value::Prop(a), Value::Prop(b)) => {
                let node = match op {
                    Op::And => Formula::And(a, b),
                    Op::Or => Formula::Or(a, b),
                    Op::Iff => Formula::Iff(a, b),
                    Op::Imp => Formula::Or(self.insert(Formula::Not(a)), b),
                    _ => return Err(TYPE.into()),
                };
                Ok(Value::Prop(self.insert(node)))
            }
            _ => Err(TYPE.into()),
        }
    }

    fn int_binary(&mut self, op: Op, a: Row, b: Row) -> Result<Value> {
        match op {
            Op::Add => Ok(Value::Int(combine(a, &b, i128::checked_add)?)),
            Op::Sub => Ok(Value::Int(combine(a, &b, i128::checked_sub)?)),
            Op::Mul if a[1..].iter().all(|&x| x == 0) => Ok(Value::Int(scale(b, a[0])?)),
            Op::Mul if b[1..].iter().all(|&x| x == 0) => Ok(Value::Int(scale(a, b[0])?)),
            Op::Le | Op::Gt => {
                let ge = self.nonnegative(combine(b, &a, i128::checked_sub)?);
                Ok(Value::Prop(if op == Op::Gt {
                    self.insert(Formula::Not(ge))
                } else {
                    ge
                }))
            }
            Op::Ge | Op::Lt => {
                let ge = self.nonnegative(combine(a, &b, i128::checked_sub)?);
                Ok(Value::Prop(if op == Op::Lt {
                    self.insert(Formula::Not(ge))
                } else {
                    ge
                }))
            }
            Op::Eq | Op::Ne => {
                let diff = combine(a, &b, i128::checked_sub)?;
                let neg = scale(diff.clone(), -1)?;
                let ge = self.nonnegative(diff);
                let le = self.nonnegative(neg);
                let eq = self.insert(Formula::And(ge, le));
                Ok(Value::Prop(if op == Op::Ne {
                    self.insert(Formula::Not(eq))
                } else {
                    eq
                }))
            }
            Op::Mul => unsupported("unsupported nonlinear integer product"),
            Op::Div | Op::Mod => unsupported(DIVISION),
            _ => Err(TYPE.into()),
        }
    }
}

fn scale(mut a: Row, n: i128) -> Result<Row> {
    for x in &mut a {
        *x = x.checked_mul(n).ok_or(OVERFLOW)?;
    }
    Ok(a)
}

fn combine(mut a: Row, b: &[i128], op: fn(i128, i128) -> Option<i128>) -> Result<Row> {
    for (x, &y) in a.iter_mut().zip(b) {
        *x = op(*x, y).ok_or(OVERFLOW)?;
    }
    Ok(a)
}

// If the variable part is a multiple g*k, then c + g*k ≥ 0 exactly
// when floor(c/g) + k ≥ 0, since k is an integer.
pub(super) fn reduce_integer_row(row: &mut [i128]) {
    let mut divisor = 0u128;
    for &coefficient in &row[1..] {
        let mut next = coefficient.unsigned_abs();
        while next != 0 {
            (divisor, next) = (next, divisor % next);
        }
        if divisor == 1 {
            return;
        }
    }
    if divisor == 0 {
        return;
    }
    if let Ok(positive) = i128::try_from(divisor) {
        row[0] = row[0].div_euclid(positive);
        for coefficient in &mut row[1..] {
            *coefficient /= positive;
        }
    } else {
        // g = 2^127. Each variable coefficient is zero or i128::MIN.
        // Every representable coefficient, including the constant, has
        // quotient 0 or -1 on floor division by this positive divisor.
        for coefficient in row {
            *coefficient = if *coefficient < 0 { -1 } else { 0 };
        }
    }
}

// Give v and -v a shared number and opposite signs. The constant is not
// part of the direction, so bounds on the same linear form can be compared.
fn directions(formulas: &[Formula]) -> Vec<Option<(usize, bool)>> {
    let mut numbers = HashMap::new();
    formulas
        .iter()
        .map(|formula| {
            let Formula::Nonnegative(row) = formula else {
                return None;
            };
            let linear = &row[1..];
            // No representable opposite exists for a row containing i128::MIN.
            if linear.contains(&i128::MIN) {
                return None;
            }
            let forward = *linear.iter().find(|&&x| x != 0)? > 0;
            let canonical = if forward {
                linear.to_vec()
            } else {
                linear.iter().map(|x| -x).collect()
            };
            let next = numbers.len();
            Some((*numbers.entry(canonical).or_insert(next), forward))
        })
        .collect()
}

#[derive(Clone)]
struct Case {
    // Every assignment is a requirement on this case. Revisit the gate and
    // its parents when that value becomes known, in either direction.
    changed: Vec<Id>,
    known: Vec<Option<bool>>,
    splits: VecDeque<Id>,
    // Store IDs until a branch survives, so branching never copies a matrix.
    rows: Vec<(Id, bool)>,
    // Tightest constant seen for each signed linear form on this path.
    tightest: BTreeMap<(usize, bool), i128>,
}

impl Case {
    fn assign(&mut self, id: Id, value: bool) -> bool {
        if let Some(known) = self.known[id] {
            return known == value;
        }
        self.known[id] = Some(value);
        self.changed.push(id);
        true
    }

    fn propagate(&mut self, id: Id, formulas: &[Formula]) -> bool {
        let result = self.known[id];
        match formulas[id] {
            Formula::Constant(_) | Formula::Nonnegative(_) => true,
            Formula::Not(a) => match (result, self.known[a]) {
                (Some(value), _) => self.assign(a, !value),
                (_, Some(value)) => self.assign(id, !value),
                _ => true,
            },
            Formula::And(a, b) | Formula::Or(a, b) => {
                // False determines a conjunction; true determines a disjunction.
                let decisive = matches!(formulas[id], Formula::Or(..));
                let (left, right) = (self.known[a], self.known[b]);
                if left == Some(decisive) || right == Some(decisive) {
                    return self.assign(id, decisive);
                }
                if left.is_some() && right.is_some() {
                    return self.assign(id, !decisive);
                }
                match result {
                    Some(value) if value != decisive => {
                        self.assign(a, value) && self.assign(b, value)
                    }
                    Some(value) if left.is_some() => self.assign(b, value),
                    Some(value) if right.is_some() => self.assign(a, value),
                    Some(_) => {
                        self.splits.push_back(id);
                        true
                    }
                    None => true,
                }
            }
            Formula::Iff(a, b) => match (result, self.known[a], self.known[b]) {
                (_, Some(left), Some(right)) => self.assign(id, left == right),
                (Some(equal), Some(left), _) => self.assign(b, equal == left),
                (Some(equal), _, Some(right)) => self.assign(a, equal == right),
                (Some(_), None, None) => {
                    self.splits.push_back(id);
                    true
                }
                _ => true,
            },
        }
    }

    fn rows(&self, formulas: &[Formula]) -> Result<Branch> {
        self.rows
            .iter()
            .copied()
            .map(|(id, positive)| {
                let Formula::Nonnegative(row) = &formulas[id] else {
                    return Err(TYPE.into());
                };
                if positive {
                    Ok(row.clone())
                } else {
                    // For integer values, ¬(r ≥ 0) is exactly -1-r ≥ 0.
                    // The constant -1-r[0] fits for every i128, including MIN.
                    let mut neg = row.clone();
                    neg[0] = -1 - neg[0];
                    for x in &mut neg[1..] {
                        *x = x.checked_neg().ok_or(OVERFLOW)?;
                    }
                    Ok(neg)
                }
            })
            .collect()
    }
}

// Each selected prefix is emitted as a branch. Choosing the earliest
// possible prefix weakens the goal presented to the contradiction checker.
enum Cuts<'a> {
    None,
    Produce(&'a mut Vec<u32>),
    Replay(&'a [u32]),
}
#[cfg(test)]
fn expand(formulas: &[Formula], pending: Vec<(Id, bool)>) -> Result<Vec<Branch>> {
    expand_with_cuts(formulas, pending, &mut Cuts::None)
}
fn expand_with_cuts(
    formulas: &[Formula],
    pending: Vec<(Id, bool)>,
    cuts: &mut Cuts<'_>,
) -> Result<Vec<Branch>> {
    let mut split_index = 0u32;
    let mut prefix_probes = 0usize;
    let directions = directions(formulas);
    let differences = super::lower_prefix::Differences::new(formulas);
    let mut prefix_work = 262_144;
    let mut parents = vec![Vec::new(); formulas.len()];
    let mut initial = Case {
        changed: Vec::new(),
        known: vec![None; formulas.len()],
        splits: VecDeque::new(),
        rows: Vec::new(),
        tightest: BTreeMap::new(),
    };
    for (id, formula) in formulas.iter().enumerate() {
        match *formula {
            Formula::Constant(value) => {
                initial.assign(id, value);
            }
            Formula::Nonnegative(_) => {}
            Formula::Not(a) => parents[a].push(id),
            Formula::And(a, b) | Formula::Or(a, b) | Formula::Iff(a, b) => {
                parents[a].push(id);
                if a != b {
                    parents[b].push(id);
                }
            }
        }
    }
    for (id, value) in pending {
        if !initial.assign(id, value) {
            return Ok(Vec::new());
        }
    }
    let mut cases = vec![initial];
    let mut branches = Vec::new();
    let mut steps = 0;
    'cases: while let Some(mut case) = cases.pop() {
        'propagate: loop {
            while let Some(id) = case.changed.pop() {
                if let Formula::Nonnegative(row) = &formulas[id] {
                    let positive = case.known[id].expect("queued assignment");
                    if case.rows.len() >= MAX_ROWS {
                        return Err("native proof limit: inequalities per branch".into());
                    }
                    case.rows.push((id, positive));
                    if let Some((direction, forward)) = directions[id] {
                        let sign = positive == forward;
                        let c = if positive { row[0] } else { -1 - row[0] };
                        // Test c + opposite < 0 without overflowing. Keep
                        // the prefix as an evidence obligation. Dropping its
                        // remaining conjuncts only weakens the conjunction.
                        if case
                            .tightest
                            .get(&(direction, !sign))
                            .is_some_and(|opposite| c <= -1 - opposite)
                        {
                            break 'propagate;
                        }
                        let tightest = case.tightest.entry((direction, sign)).or_insert(c);
                        *tightest = (*tightest).min(c);
                    }
                }
                for gate in std::iter::once(&id).chain(&parents[id]) {
                    steps += 1;
                    if steps > MAX_STEPS {
                        return Err(LIMIT.into());
                    }
                    if !case.propagate(*gate, formulas) {
                        continue 'cases;
                    }
                }
            }
            // Propagation to a fixed point has enforced every deterministic
            // consequence. Split only a gate still requiring a choice. The
            // two signs of its first input partition all remaining models.
            loop {
                let Some(gate) = case.splits.pop_front() else {
                    break 'propagate;
                };
                let (a, b, first) = match formulas[gate] {
                    Formula::And(a, b) => (a, b, false),
                    Formula::Or(a, b) | Formula::Iff(a, b) => (a, b, true),
                    _ => return Err(TYPE.into()),
                };
                if case.known[a].is_some() || case.known[b].is_some() {
                    continue;
                }
                split_index += 1;
                let stop = match cuts {
                    Cuts::None => false,
                    Cuts::Replay(remaining) => {
                        if remaining.first() == Some(&split_index) {
                            *remaining = &remaining[1..];
                            true
                        } else {
                            false
                        }
                    }
                    Cuts::Produce(found) if prefix_probes < 96 && case.rows.len() >= 3 => {
                        prefix_probes += 1;
                        if super::search::refute(&case.rows(formulas)?).is_some() {
                            found.push(split_index);
                            true
                        } else {
                            false
                        }
                    }
                    Cuts::Produce(_) => false,
                };
                if stop {
                    break 'propagate;
                }
                if differences.conflicts(&case.rows, &mut prefix_work) {
                    break 'propagate;
                }
                if cases.len() >= MAX_BRANCHES {
                    return Err(LIMIT.into());
                }
                let mut other = case.clone();
                other.assign(a, !first);
                cases.push(other);
                case.assign(a, first);
                break;
            }
        }
        if branches.len() >= MAX_BRANCHES {
            return Err("native proof limit: number of branches".into());
        }
        branches.push(case.rows(formulas)?);
    }
    Ok(branches)
}

#[cfg(test)]
pub(super) fn lower(goal: &Goal) -> std::result::Result<Vec<Branch>, String> {
    Ok(lower_with_notes(goal)?.0)
}

pub(super) fn lower_with_notes(
    goal: &Goal,
) -> std::result::Result<(Vec<Branch>, Option<String>), String> {
    translate(goal, &mut Cuts::None).map_err(String::from)
}

pub(super) fn find_cuts(goal: &Goal) -> std::result::Result<(Vec<u32>, Vec<Branch>), String> {
    let mut found = Vec::new();
    let (branches, _) = translate(goal, &mut Cuts::Produce(&mut found)).map_err(String::from)?;
    Ok((found, branches))
}

pub(super) fn replay_cuts(
    goal: &Goal,
    selections: &[u32],
) -> std::result::Result<Vec<Branch>, String> {
    if selections.len() > MAX_BRANCHES || selections.windows(2).any(|w| w[0] >= w[1]) {
        return Err("invalid native prefix selections".into());
    }
    let mut cuts = Cuts::Replay(selections);
    let (branches, _) = translate(goal, &mut cuts).map_err(String::from)?;
    if !matches!(cuts, Cuts::Replay([])) {
        return Err("native prefix selection was not reached".into());
    }
    Ok(branches)
}

/// The branches of one goal and the reason for the first omitted hypothesis, if any.
///
/// `lifted.rs` reads these rows by column and its soundness depends on two facts here. After
/// the constant, the columns are exactly the binders of `goal` that a lowered term mentions,
/// in the order of `goal.binders`. No other value takes a column. An omitted hypothesis can
/// leave its binders without columns, so it is always reported in the second component.
fn translate(goal: &Goal, cuts: &mut Cuts<'_>) -> Result<(Vec<Branch>, Option<String>)> {
    if goal.binders.len() > MAX_BINDERS || goal.hyps.len() > MAX_HYPS {
        return Err("native proof limit: binder declarations or hypotheses".into());
    }
    let mut ctx = Lowering {
        width: goal.binders.len().min(MAX_VARS) + 1,
        bound: BTreeMap::new(),
        locals: BTreeMap::new(),
        columns: BTreeMap::new(),
        length_facts: Vec::new(),
        formulas: Vec::new(),
        interned: HashMap::new(),
        terms: 0,
    };
    for (i, binder) in goal.binders.iter().enumerate() {
        let sort = match &binder.carrier {
            Carrier::Int => Sort::Int,
            Carrier::Bool => Sort::Bool,
            Carrier::Prop => Sort::Prop,
            Carrier::List(element) => Sort::List(element),
            Carrier::Option(_) => Sort::Other("unsupported option value"),
            Carrier::Vector(_) => Sort::Other("unsupported vector value"),
            Carrier::Map(..) | Carrier::Set(_) => Sort::Other("unsupported mathematical collection"),
            Carrier::Named { .. } => Sort::Other("unsupported record or enum value"),
            Carrier::Unit => Sort::Other("unsupported unit value"),
        };
        if ctx.bound.insert(binder.bv.id, (i, sort)).is_some() {
            return Err("duplicate native proof binder".into());
        }
    }
    // The conclusion must translate in full. Dropping an entire unsupported
    // hypothesis widens the possible counterexamples, so refuting every case
    // of this stronger goal is sufficient. Numeric bounds still fail closed.
    let claim = ctx.term(&goal.claim, 0)?.prop()?;
    let mut omitted = None;
    let mut pending = Vec::new();
    #[cfg(test)]
    let mut included = Vec::new();
    for hyp in &goal.hyps {
        let result = ctx.hypothesis(&hyp.term);
        #[cfg(test)]
        included.push(result.is_ok());
        match result {
            Ok(id) => pending.push((id, true)),
            Err(LowerError::Unsupported(reason)) => {
                omitted.get_or_insert_with(|| reason.to_owned());
            }
            Err(msg) => return Err(msg),
        }
    }
    pending.reverse();
    pending.extend(ctx.length_facts.iter().map(|&id| (id, true)));
    pending.push((claim, false));
    #[cfg(test)]
    let roots = super::audit::roots(&pending);
    let mut branches = expand_with_cuts(&ctx.formulas, pending, cuts)?;
    if branches.is_empty() {
        // A propositionally impossible counterexample still goes through replay.
        branches.push(vec![ctx.constant(-1)]);
    }
    // Drop unused columns and serialize the rest in the original binder order,
    // independent of Ukehi's process-local allocation of binder identities.
    let columns: Vec<_> = std::iter::once(0)
        .chain(ctx.columns.values().map(|(c, _)| *c))
        .collect();
    for branch in &mut branches {
        for row in branch {
            *row = columns.iter().map(|&c| row[c]).collect();
        }
    }
    #[cfg(test)]
    if let Some(roots) = roots {
        super::audit::dag(goal, &ctx.formulas, &roots, &included, &columns, ctx.columns.keys().copied(), &branches);
    }
    Ok((branches, omitted))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{app1, eq, infix, int, Bv};
    use ukehi::{GoalBinder, Hyp};

    fn goal(binders: &[(&Bv, Carrier)], hyps: Vec<Term>, claim: Term) -> Goal {
        Goal {
            binders: binders
                .iter()
                .map(|(bv, carrier)| GoalBinder {
                    bv: (*bv).clone(),
                    carrier: carrier.clone(),
                    source: String::new(),
                })
                .collect(),
            hyps: hyps
                .into_iter()
                .map(|term| Hyp {
                    term,
                    origin: String::new(),
                })
                .collect(),
            claim,
        }
    }

    // Evaluate the generated inequalities directly on small concrete values.
    // This is independent of the witness producer and the proof checker.
    fn counterexample(branches: &[Branch], values: &[i128]) -> bool {
        branches.iter().any(|rows| {
            rows.iter().all(|r| {
                assert_eq!(r.len(), values.len() + 1);
                r[0] + r[1..].iter().zip(values).map(|(a, b)| a * b).sum::<i128>() >= 0
            })
        })
    }

    #[test]
    fn replayed_prefixes_still_require_a_real_contradiction() {
        let x = Bv::new("x");
        let y = Bv::new("y");
        let z = Bv::new("z");
        let make = |min| {
            goal(
                &[(&x, Carrier::Int), (&y, Carrier::Int), (&z, Carrier::Int)],
                vec![
                    infix(Op::Ge, x.var(), int(0)),
                    infix(Op::Ge, y.var(), int(0)),
                    infix(Op::Or, eq(z.var(), int(3)), eq(z.var(), int(5))),
                ],
                infix(Op::Ge, infix(Op::Add, x.var(), y.var()), int(min)),
            )
        };
        let (cuts, rows) = find_cuts(&make(0)).unwrap();
        assert_eq!(cuts, vec![1]);
        assert_eq!(rows, replay_cuts(&make(0), &cuts).unwrap());
        for branch in &rows {
            let w = super::super::search::refute(branch).unwrap();
            assert!(super::super::kernel::check(branch, &w).unwrap());
        }
        let false_rows = replay_cuts(&make(1), &cuts).unwrap();
        assert!(counterexample(&false_rows, &[0, 0, 3]));
        assert!(false_rows
            .iter()
            .any(|r| super::super::search::refute(r).is_none()));
        assert!(replay_cuts(&make(0), &[1, 1]).is_err());
        assert!(replay_cuts(&make(0), &[u32::MAX]).is_err());
    }

    #[test]
    fn integer_relations_match_their_truth_tables() {
        let x = Bv::new("x");
        let y = Bv::new("y");
        for op in [Op::Eq, Op::Ne, Op::Lt, Op::Le, Op::Gt, Op::Ge] {
            let lhs = infix(Op::Add, infix(Op::Mul, int(-2), x.var()), int(3));
            let rhs = infix(Op::Sub, y.var(), int(1));
            let g = goal(
                &[(&x, Carrier::Int), (&y, Carrier::Int)],
                vec![],
                infix(op, lhs, rhs),
            );
            let branches = lower(&g).unwrap();
            for a in -3..=3 {
                for b in -3..=3 {
                    let (l, r) = (-2 * a + 3, b - 1);
                    let expected = match op {
                        Op::Eq => l == r,
                        Op::Ne => l != r,
                        Op::Lt => l < r,
                        Op::Le => l <= r,
                        Op::Gt => l > r,
                        Op::Ge => l >= r,
                        _ => unreachable!(),
                    };
                    assert_eq!(
                        counterexample(&branches, &[a, b]),
                        !expected,
                        "{op:?}, {a}, {b}"
                    );
                }
            }
        }
    }

    #[test]
    fn connectives_and_scoped_let_preserve_counterexamples() {
        let x = Bv::new("x");
        let p = Bv::new("p");
        let b = Bv::new("b");
        // Two let-bound variables may have the same spelling. The inner value
        // refers to the outer variable and uses its offset across substitution.
        let outer = Bv::new("a");
        let inner = Bv::new("a");
        let positive = Term::Let(
            outer.clone(),
            Carrier::Int,
            Box::new(infix(Op::Add, x.var(), int(1))),
            Box::new(Term::Let(
                inner.clone(),
                Carrier::Int,
                Box::new(infix(Op::Sub, outer.var(), int(2))),
                Box::new(infix(Op::Ge, inner.var(), int(0))),
            )),
        );
        let rhs = eq(Term::BNot(Box::new(b.var())), app1("decide", positive));
        for op in [Op::And, Op::Or, Op::Imp, Op::Iff] {
            let g = goal(
                &[(&x, Carrier::Int), (&p, Carrier::Prop), (&b, Carrier::Bool)],
                vec![infix(Op::Ge, x.var(), int(0))],
                infix(op, p.var(), rhs.clone()),
            );
            let branches = lower(&g).unwrap();
            for n in -2..=2 {
                for prop in [-1, 0] {
                    for boolean in [-1, 0] {
                        let (l, r) = (prop >= 0, (boolean < 0) == (n >= 1));
                        let expected = match op {
                            Op::And => l && r,
                            Op::Or => l || r,
                            Op::Imp => !l || r,
                            Op::Iff => l == r,
                            _ => unreachable!(),
                        };
                        assert_eq!(
                            counterexample(&branches, &[n, prop, boolean]),
                            n >= 0 && !expected
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn rejects_unsupported_sorts_scopes_and_overflow() {
        let x = Bv::new("x");
        for term in [
            eq(Term::BTrue, Term::True),
            app1("decide", Term::BTrue),
            eq(int(0), x.var()),
            eq(infix(Op::Add, int(i128::MAX), int(1)), int(0)),
            eq(infix(Op::Div, int(9), int(3)), int(3)),
            Term::Let(
                x.clone(),
                Carrier::Bool,
                Box::new(int(0)),
                Box::new(Term::True),
            ),
        ] {
            assert!(lower(&goal(&[], vec![], term)).is_err());
        }
        assert!(lower(&goal(
            &[(&x, Carrier::Int), (&x, Carrier::Int)],
            vec![],
            Term::True
        ))
        .is_err());
        assert!(lower(&goal(
            &[(&x, Carrier::Int)],
            vec![],
            eq(infix(Op::Mul, x.var(), x.var()), int(1))
        ))
        .is_err());
        assert_eq!(
            lower(&goal(&[], vec![], Term::True)).unwrap(),
            vec![vec![vec![-1]]]
        );
        assert!(counterexample(
            &lower(&goal(&[], vec![], Term::False)).unwrap(),
            &[]
        ));
    }

    #[test]
    fn direct_lengths_are_nonnegative_and_distinct_per_list() {
        use ukehi::term::seq_len;
        let a = Bv::new("xs");
        let b = Bv::new("xs");
        let n = Bv::new("n");
        let slice = Carrier::List(Box::new(Carrier::Int));
        let binders = [(&a, slice.clone()), (&b, slice), (&n, Carrier::Int)];
        let length = seq_len(a.var());
        for (op, expected) in [(Op::Ge, false), (Op::Lt, true)] {
            let g = goal(&binders, vec![], infix(op, length.clone(), int(0)));
            let rows = lower(&g).unwrap();
            assert_eq!(counterexample(&rows, &[0]), expected);
            assert_eq!(counterexample(&rows, &[7]), expected);
            assert!(!counterexample(&rows, &[-1]));
        }
        let g = goal(
            &binders,
            vec![infix(Op::Le, length, n.var())],
            infix(Op::Le, seq_len(b.var()), n.var()),
        );
        let rows = lower(&g).unwrap();
        assert!(counterexample(&rows, &[0, 2, 0]));
        assert!(!counterexample(&rows, &[2, 0, 0]));
        assert!(lower(&goal(&binders, vec![], eq(seq_len(n.var()), int(0)))).is_err());
        assert!(lower(&goal(&binders, vec![], eq(a.var(), int(0)))).is_err());
    }

    #[test]
    fn compound_lengths_match_list_operations_on_every_index() {
        use ukehi::term::{app, seq_len};
        let a = Bv::new("source");
        let alias = Bv::new("alias");
        let n = Bv::new("expected");
        let list = Carrier::List(Box::new(Carrier::Int));
        let binders = [(&a, list.clone()), (&n, Carrier::Int)];
        let pair = Term::ListLit(Carrier::Int, vec![int(8), int(4)]);
        for index in [-1, 0, 11] {
            let updated = app(
                Term::Const("Makoto.Seq.update"),
                vec![a.var(), int(index), int(0)],
            );
            let pushed = app(Term::Const("Makoto.Seq.push"), vec![updated, int(9)]);
            let concat = app(Term::Const("Makoto.Seq.concat"), vec![pair.clone(), pushed]);
            let length = Term::Let(
                alias.clone(),
                list.clone(),
                Box::new(concat),
                Box::new(seq_len(alias.var())),
            );
            let branches = lower(&goal(&binders, vec![], eq(length, n.var()))).unwrap();
            for size in 0..4 {
                for expected in 0..8 {
                    assert_eq!(
                        counterexample(&branches, &[size, expected]),
                        expected != size + 3
                    );
                }
            }
        }
        let empty = Term::ListLit(Carrier::Int, vec![]);
        assert!(!counterexample(
            &lower(&goal(&[], vec![], eq(seq_len(empty), int(0)))).unwrap(),
            &[]
        ));
    }

    #[test]
    fn equal_sequences_imply_equal_lengths_only_as_positive_premises() {
        use ukehi::term::{app, seq_len};
        let a = Bv::new("a");
        let b = Bv::new("b");
        let list = Carrier::List(Box::new(Carrier::Int));
        let binders = [(&a, list.clone()), (&b, list)];
        let pushed = app(Term::Const("Makoto.Seq.push"), vec![b.var(), int(1)]);
        let equal = eq(a.var(), pushed.clone());
        let lengths = eq(seq_len(a.var()), seq_len(pushed));
        let branches = lower(&goal(&binders, vec![equal.clone()], lengths.clone())).unwrap();
        for n in 0..5 {
            for m in 0..5 {
                assert!(!counterexample(&branches, &[n, m]));
            }
        }
        // Different one-element lists have equal lengths. Treating inequality
        // as a length difference would unsoundly eliminate this counterexample.
        let left = Term::ListLit(Carrier::Int, vec![int(4)]);
        let right = Term::ListLit(Carrier::Int, vec![int(7)]);
        let unequal = Term::Not(Box::new(eq(left.clone(), right.clone())));
        assert!(counterexample(
            &lower(&goal(&[], vec![unequal], Term::False)).unwrap(),
            &[]
        ));
        let false_equality = goal(&[], vec![], eq(left, right));
        assert!(lower(&false_equality).is_err());
        assert!(lower(&goal(&binders, vec![lengths], equal)).is_err());
    }

    #[test]
    fn sequence_theory_checks_arity_carriers_and_depth() {
        use ukehi::term::{app, seq_len};
        let ints = Term::ListLit(Carrier::Int, vec![]);
        let booleans = Term::ListLit(Carrier::Bool, vec![]);
        let ill_sorted = app(
            Term::Const("Makoto.Seq.concat"),
            vec![ints.clone(), booleans.clone()],
        );
        assert_eq!(
            lower(&goal(&[], vec![], eq(seq_len(ill_sorted), int(0)))).unwrap_err(),
            TYPE
        );
        assert_eq!(
            lower(&goal(&[], vec![eq(ints.clone(), booleans)], Term::True)).unwrap_err(),
            TYPE
        );
        let missing_value = app1("Makoto.Seq.push", ints.clone());
        assert_eq!(
            lower(&goal(&[], vec![], eq(seq_len(missing_value), int(0)))).unwrap_err(),
            TYPE
        );
        let mut nested = ints;
        for _ in 0..MAX_DEPTH {
            nested = app(Term::Const("Makoto.Seq.push"), vec![nested, int(0)]);
        }
        let too_deep = eq(seq_len(nested), int(0));
        assert!(lower(&goal(&[], vec![too_deep], Term::True))
            .unwrap_err()
            .contains("depth"));
    }

    #[test]
    fn weakness_applies_only_to_whole_hypotheses() {
        let a = Bv::new("xs");
        let slice = Carrier::List(Box::new(Carrier::Int));
        let binders = [(&a, slice.clone())];
        // An operation on sequence contents is outside this profile.
        let opaque = eq(ukehi::term::seq_get(a.var(), int(0)), int(10));
        let unknown = infix(Op::Or, opaque.clone(), Term::False);
        let g = goal(&binders, vec![unknown.clone()], Term::False);
        let (rows, omitted) = lower_with_notes(&g).unwrap();
        assert_eq!(omitted.as_deref(), Some(SEQUENCES));
        assert!(counterexample(&rows, &[]));
        assert_eq!(
            lower(&goal(&binders, vec![], unknown)).unwrap_err(),
            SEQUENCES
        );
        // Overflow and malformed active bindings fail even in hypotheses.
        let overflow = eq(infix(Op::Add, int(i128::MAX), int(1)), int(0));
        assert_eq!(
            lower(&goal(&binders, vec![overflow], Term::True)).unwrap_err(),
            OVERFLOW
        );
        assert!(lower(&goal(&binders, vec![Term::BTrue], Term::True)).is_err());
        // Unused declarations do not exhaust the arithmetic column budget.
        let many: Vec<_> = (0..MAX_VARS + 4).map(|_| Bv::new("a")).collect();
        let binders: Vec<_> = many.iter().map(|a| (a, slice.clone())).collect();
        let rows = lower(&goal(&binders, vec![], Term::False)).unwrap();
        assert!(counterexample(&rows, &[]));
    }

    #[test]
    fn guarded_ssa_propagates_and_a_missing_guard_keeps_its_counterexample() {
        let guards: Vec<_> = (0..24).map(|i| Bv::new(format!("guard{i}"))).collect();
        let states: Vec<_> = (0..=24).map(|i| Bv::new(format!("s{i}"))).collect();
        let binders: Vec<_> = guards
            .iter()
            .chain(&states)
            .map(|b| (b, Carrier::Prop))
            .collect();
        let run = |missing: Option<usize>| {
            // The assignments precede the guards they depend on. Splitting on
            // every implication in order reaches the branch budget long before
            // seeing that all but at most one guard already have known values.
            let mut hyps: Vec<_> = guards
                .iter()
                .zip(states.windows(2))
                .map(|(g, pair)| {
                    infix(
                        Op::Imp,
                        g.var(),
                        infix(Op::Iff, pair[1].var(), pair[0].var()),
                    )
                })
                .collect();
            hyps.extend(
                guards
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| Some(*i) != missing)
                    .map(|(_, g)| g.var()),
            );
            hyps.push(states[0].var());
            lower(&goal(&binders, hyps, states.last().unwrap().var())).unwrap()
        };
        let closed = run(None);
        assert_eq!(closed.len(), 1);
        assert!(super::super::kernel::check(&closed[0], &[1]).unwrap());
        let open = run(Some(12));
        let mut model = vec![0; binders.len()];
        model[12] = -1;
        model[guards.len() + 13..].fill(-1);
        assert!(counterexample(&open, &model));
        model[12] = 0;
        assert!(!counterexample(&open, &model));
    }

    #[test]
    fn exhaustive_boolean_arm_tests_introduce_no_branch_choices() {
        let flags: Vec<_> = (0..32).map(|i| Bv::new(format!("t{i}"))).collect();
        let binders: Vec<_> = flags.iter().map(|v| (v, Carrier::Bool)).collect();
        let hyps = flags
            .iter()
            .map(|v| infix(Op::Or, eq(v.var(), Term::BTrue), eq(v.var(), Term::BFalse)))
            .collect();
        assert_eq!(
            lower(&goal(&binders, hyps, Term::False)).unwrap(),
            vec![Branch::new()]
        );
        let p = Bv::new("p");
        for op in [Op::And, Op::Or, Op::Iff] {
            let negated = Term::Not(Box::new(p.var()));
            for (a, b, left, right) in [
                (p.var(), p.var(), [false, true], [false, true]),
                (p.var(), negated.clone(), [false, true], [true, false]),
                (negated, p.var(), [true, false], [false, true]),
                (Term::False, p.var(), [false, false], [false, true]),
                (Term::True, p.var(), [true, true], [false, true]),
                (p.var(), Term::False, [false, true], [false, false]),
                (p.var(), Term::True, [false, true], [true, true]),
            ] {
                let branches =
                    lower(&goal(&[(&p, Carrier::Prop)], vec![], infix(op, a, b))).unwrap();
                for i in 0..2 {
                    let expected = match op {
                        Op::And => left[i] && right[i],
                        Op::Or => left[i] || right[i],
                        Op::Iff => left[i] == right[i],
                        _ => unreachable!(),
                    };
                    assert_eq!(
                        counterexample(&branches, &[if i == 0 { -1 } else { 0 }]),
                        !expected
                    );
                }
            }
        }
    }

    #[test]
    fn shared_formula_graphs_match_exhaustive_truth_tables() {
        // Enumerate concrete assignments independently of propagation and proof
        // search. Include repeated operands and shared subformulas under each sign.
        let mut seed = 1u32;
        let mut draw = |size: usize| {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            ((u64::from(seed) * size as u64) >> 32) as usize
        };
        for _ in 0..256 {
            let mut formulas = vec![
                Formula::Nonnegative(vec![0, 1, 0, 0]),
                Formula::Nonnegative(vec![0, 0, 1, 0]),
                Formula::Nonnegative(vec![0, 0, 0, 1]),
                Formula::Constant(false),
                Formula::Constant(true),
            ];
            for _ in 0..16 {
                let a = draw(formulas.len());
                let b = draw(formulas.len());
                formulas.push(match draw(4) {
                    0 => Formula::Not(a),
                    1 => Formula::And(a, b),
                    2 => Formula::Or(a, b),
                    _ => Formula::Iff(a, b),
                });
            }
            let pending: Vec<_> = (0..3)
                .map(|_| (draw(formulas.len()), draw(2) != 0))
                .collect();
            let branches = expand(&formulas, pending.clone()).unwrap();
            for mask in 0..8 {
                let model = [0, 1, 2].map(|i| if mask & (1 << i) != 0 { 0 } else { -1 });
                let mut truth = vec![model[0] == 0, model[1] == 0, model[2] == 0];
                for f in &formulas[3..] {
                    truth.push(match *f {
                        Formula::Constant(v) => v,
                        Formula::Not(a) => !truth[a],
                        Formula::And(a, b) => truth[a] && truth[b],
                        Formula::Or(a, b) => truth[a] || truth[b],
                        Formula::Iff(a, b) => truth[a] == truth[b],
                        Formula::Nonnegative(_) => unreachable!(),
                    });
                }
                let expected = pending.iter().all(|&(i, positive)| truth[i] == positive);
                assert_eq!(counterexample(&branches, &model), expected);
            }
        }
    }

    #[test]
    fn branch_limit_never_silently_drops_a_counterexample() {
        let vars: Vec<_> = (0..8).map(|i| Bv::new(i.to_string())).collect();
        let binders: Vec<_> = vars.iter().map(|v| (v, Carrier::Int)).collect();
        // Eight distinct nonzero constraints expand to 256 satisfiable branches.
        let hyps = vars
            .iter()
            .map(|v| infix(Op::Ne, v.var(), int(0)))
            .collect();
        assert!(lower(&goal(&binders, hyps, Term::False)).is_err());
    }

    #[test]
    fn contradictory_prefix_still_requires_replay_and_keeps_satisfiable_siblings() {
        // x ≥ 0 ∧ (x ≤ -1 ∨ x ≥ 3) ∧ (y ≥ 0 ∨ y ≤ -1).
        let formulas = [
            Formula::Nonnegative(vec![0, 1, 0]),
            Formula::Nonnegative(vec![-1, -1, 0]),
            Formula::Nonnegative(vec![-3, 1, 0]),
            Formula::Nonnegative(vec![0, 0, 1]),
            Formula::Nonnegative(vec![-1, 0, -1]),
            Formula::Or(1, 2),
            Formula::Or(3, 4),
        ];
        let branches = expand(&formulas, vec![(6, true), (5, true), (0, true)]).unwrap();
        assert_eq!(branches.len(), 3);
        let prefix = branches.iter().find(|b| b.len() == 2).unwrap();
        assert!(super::super::kernel::check(prefix, &[1, 1]).unwrap());
        assert!(!super::super::kernel::check(prefix, &[0, 0]).unwrap());
        for x in -2..=5 {
            for y in -2..=2 {
                assert_eq!(counterexample(&branches, &[x, y]), x >= 3);
            }
        }
        // A tight equality with zero constant sum is still satisfiable.
        let equal = [
            Formula::Nonnegative(vec![i128::MIN + 1, 1]),
            Formula::Nonnegative(vec![i128::MAX, -1]),
            Formula::Nonnegative(vec![0, 1]),
        ];
        assert_eq!(
            expand(&equal, vec![(2, true), (1, true), (0, true)]).unwrap()[0].len(),
            3
        );
    }

    #[test]
    fn integer_row_reduction_uses_floor_on_signed_constants() {
        for c in -9..=9 {
            for variables in [[4, -6], [-6, 0], [8, 12], [-15, -10]] {
                let mut reduced = vec![c, variables[0], variables[1]];
                reduce_integer_row(&mut reduced);
                for x in -3..=3 {
                    for y in -3..=3 {
                        assert_eq!(
                            c + variables[0] * x + variables[1] * y >= 0,
                            reduced[0] + reduced[1] * x + reduced[2] * y >= 0
                        );
                    }
                }
            }
        }
        for (c, expected) in [(i128::MIN, -1), (-1, -1), (0, 0), (i128::MAX, 0)] {
            let mut extreme = [c, i128::MIN, 0];
            reduce_integer_row(&mut extreme);
            assert_eq!(extreme, [expected, -1, 0]);
        }
    }
}
