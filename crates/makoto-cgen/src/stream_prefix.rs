//! Skip the common prefix of two byte streams before the loop that compares them.
//!
//! A loop qualifies when an iteration that reads two equal bytes only advances its
//! cursors. The analysis evaluates one iteration symbolically for equal bytes, then for a
//! smaller and a larger left byte. Every limit tested by the equal iteration and each of
//! its subscripts bound the skip, which reads whole words. The original loop follows the
//! skip and still runs every iteration that the skip did not prove.
//!
//! Sums are modulo 2^64. They stand only for values of an unsigned 64-bit type, whose
//! arithmetic wraps in the same way in a release. A value that changes to another type
//! loses its sum. Only an unsigned conversion to 64 bits starts a new one.
use super::Function;
use crate::GenResult;
use makoto_base::Span;
use makoto_core::*;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

/// A value that an iteration reads and never changes, except through a cursor step.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum Term {
    Local(LocalId),
    Field(Place),
    Length(Place),
    /// `low + (high - low) / 2`, which lies in `low..high` if that interval is not empty.
    Middle(Box<[Sum; 2]>),
}

/// A sum modulo 2^64 in terms of the values at the start of an iteration.
#[derive(Clone, Debug, Default)]
pub(super) struct Sum {
    pub(super) terms: Vec<(Term, u64)>,
    pub(super) constant: u64,
}

impl Sum {
    pub(super) fn term(term: Term) -> Self {
        Self {
            terms: vec![(term, 1)],
            constant: 0,
        }
    }

    pub(super) fn scaled(&self, by: u64) -> Self {
        let terms = self
            .terms
            .iter()
            .map(|(t, k)| (t.clone(), k.wrapping_mul(by)))
            .filter(|(_, k)| *k != 0)
            .collect();
        Self {
            terms,
            constant: self.constant.wrapping_mul(by),
        }
    }

    pub(super) fn plus(&self, other: &Self) -> Self {
        let mut sum = self.clone();
        sum.constant = sum.constant.wrapping_add(other.constant);
        for (term, k) in &other.terms {
            match sum.terms.iter_mut().find(|(t, _)| t == term) {
                Some((_, total)) => *total = total.wrapping_add(*k),
                None => sum.terms.push((term.clone(), *k)),
            }
        }
        sum.terms.retain(|(_, k)| *k != 0);
        sum
    }

    pub(super) fn minus(&self, other: &Self) -> Self {
        self.plus(&other.scaled(u64::MAX))
    }

    /// The local that this sum consists of.
    pub(super) fn local(&self) -> Option<LocalId> {
        match self.terms.as_slice() {
            [(Term::Local(id), 1)] if self.constant == 0 => Some(*id),
            _ => None,
        }
    }

    /// Whether this is the middle of the interval that the limit describes.
    pub(super) fn is_middle_of(&self, limit: &Limit) -> bool {
        matches!(self.terms.as_slice(), [(Term::Middle(of), 1)]
            if self.constant == 0 && limit.ordered && of[0] == limit.low && of[1] == limit.high)
    }

    /// The change of this sum when every cursor advances by its own step.
    fn step(&self, cursors: &[(LocalId, u64)]) -> u64 {
        let moved = |term: &Term| match term {
            Term::Local(id) => cursors
                .iter()
                .find(|(c, _)| c == id)
                .map_or(0, |(_, step)| *step),
            _ => 0,
        };
        self.terms
            .iter()
            .fold(0, |n, (t, k)| n.wrapping_add(k.wrapping_mul(moved(t))))
    }
}

impl PartialEq for Sum {
    fn eq(&self, other: &Self) -> bool {
        let difference = self.minus(other);
        difference.terms.is_empty() && difference.constant == 0
    }
}

/// The element `place[index]`.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Access {
    pub(super) place: Place,
    pub(super) index: Sum,
}

/// Every skipped iteration needs `low < high`, or only `low != high`.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Limit {
    pub(super) low: Sum,
    pub(super) high: Sum,
    pub(super) ordered: bool,
}

#[derive(Debug)]
pub(super) struct Plan {
    /// Step `1` or, modulo 2^64, `-1` for each cursor.
    pub(super) cursors: Vec<(LocalId, u64)>,
    pub(super) limits: Vec<Limit>,
    pub(super) streams: [Access; 2],
    /// The other subscripts of an equal iteration. Each stays fixed or advances by one.
    pub(super) reads: Vec<(Access, u64)>,
    pub(super) exit: Exit,
}

/// What a first difference does.
#[derive(Debug)]
pub(super) enum Exit {
    /// Return a constant for a smaller, and one for a larger, left byte.
    Constants([ConstVal; 2]),
    /// Return a sum of the values that start the differing iteration.
    Position(Sum),
    /// Run the original iteration.
    Resume,
}

impl Plan {
    /// Whether one of the limits already keeps this subscript in bounds.
    pub(super) fn within(&self, access: &Access) -> bool {
        let end = Sum::term(Term::Length(access.place.clone()));
        self.limits
            .iter()
            .any(|l| l.ordered && l.low == access.index && l.high == end)
    }
}

#[derive(Clone, PartialEq)]
pub(super) enum Value {
    /// An integer of an unsigned 64-bit type.
    Sum(Sum),
    /// An unsigned integer below 64 bits, whose own arithmetic wraps earlier.
    Narrow(Term),
    Index(Access),
    Byte(Access),
    Known(ConstVal),
    /// Whether the limit holds, or with `false` whether it does not.
    Test(Limit, bool),
    /// Half of a sum, rounded down.
    Half(Sum),
    /// The integer that this iteration first gave to a local, which can change later.
    First(LocalId),
    /// Whether two such integers have one of the orders in the set.
    Ordered([LocalId; 2], Orders),
    Other,
}

/// A set of orders. The bits stand for less, equal and greater.
#[derive(Clone, Copy, PartialEq)]
pub(super) struct Orders(u8);

impl Orders {
    fn of(op: BinOp) -> Option<Self> {
        Some(Self(match op {
            BinOp::Lt => 0b001,
            BinOp::Eq => 0b010,
            BinOp::Le => 0b011,
            BinOp::Gt => 0b100,
            BinOp::Ne => 0b101,
            BinOp::Ge => 0b110,
            _ => return None,
        }))
    }

    pub(super) fn not(self) -> Self {
        Self(!self.0 & 0b111)
    }

    /// The same facts about the two values in the other sequence.
    pub(super) fn reversed(self) -> Self {
        Self((self.0 & 0b001) << 2 | self.0 & 0b010 | self.0 >> 2)
    }

    /// The orders in both sets, if there are any.
    pub(super) fn and(self, other: Self) -> Option<Self> {
        (self.0 & other.0 != 0).then_some(Self(self.0 & other.0))
    }
}

pub(super) enum Flow {
    Next,
    Again,
    Leave(Option<Value>),
}

/// One iteration in terms of the values that start it.
#[derive(Clone)]
pub(super) struct Iteration<'a> {
    program: &'a Program,
    pub(super) func: &'a Func,
    /// The order of the two bytes of `streams`.
    order: Ordering,
    /// Leave the comparisons that follow the head undecided.
    pub(super) open: bool,
    pub(super) values: BTreeMap<LocalId, Value>,
    /// Locals read before this iteration wrote them.
    entry: BTreeSet<LocalId>,
    pub(super) bound: BTreeSet<LocalId>,
    pub(super) carried: BTreeSet<LocalId>,
    pub(super) limits: Vec<Limit>,
    streams: Option<[Access; 2]>,
    /// The subscripts of the equal iteration.
    reads: Vec<Access>,
    pure: bool,
}

fn word(ty: &Ty) -> Option<IntTy> {
    match ty {
        Ty::Int(t) if !t.signed() && t.bits() <= 64 => Some(*t),
        _ => None,
    }
}

impl<'a> Iteration<'a> {
    pub(super) fn new(program: &'a Program, func: &'a Func) -> Self {
        Self {
            program,
            func,
            order: Ordering::Equal,
            open: false,
            values: BTreeMap::new(),
            entry: BTreeSet::new(),
            bound: BTreeSet::new(),
            carried: BTreeSet::new(),
            limits: Vec::new(),
            streams: None,
            reads: Vec::new(),
            pure: true,
        }
    }

    fn exact(&self) -> bool {
        self.order == Ordering::Equal && !self.open
    }

    /// The type of a local or of a chain of struct fields.
    fn field_type(&self, place: &Place) -> Option<&Ty> {
        let mut ty = &self.func.locals.get(place.local.index())?.ty;
        for proj in &place.proj {
            let (Proj::Field(i), Ty::Struct(id)) = (proj, ty) else {
                return None;
            };
            let TypeDef::Struct(s) = self.program.types.get(id.index())? else {
                return None;
            };
            ty = &s.fields.get(*i as usize)?.ty;
        }
        Some(ty)
    }

    /// Read a place that keeps its value from the start of the iteration.
    fn entry(&mut self, place: &Place, term: Term) -> Value {
        if self.values.contains_key(&place.local) {
            return Value::Other;
        }
        self.entry.insert(place.local);
        match self.field_type(place).and_then(word) {
            Some(t) if t.bits() == 64 => Value::Sum(Sum::term(term)),
            Some(_) => Value::Narrow(term),
            None => Value::Other,
        }
    }

    fn local(&mut self, id: LocalId) -> Value {
        match self.values.get(&id) {
            // A checked index is only a subscript of the place it was checked against.
            Some(Value::Index(_)) => Value::Other,
            Some(value) => value.clone(),
            None => self.entry(&Place::local(id), Term::Local(id)),
        }
    }

    pub(super) fn operand(&mut self, op: &Operand) -> Option<Value> {
        match op {
            Operand::Copy(id) => Some(self.local(*id)),
            Operand::Move(_) if self.open => Some(Value::Other),
            Operand::Move(_) => None,
            Operand::Const(c) => Some(match c.as_int() {
                Some((n, t)) if !t.signed() && t.bits() == 64 => Value::Sum(Sum {
                    terms: Vec::new(),
                    constant: n as u64,
                }),
                _ => Value::Known(c.clone()),
            }),
        }
    }

    fn load(&mut self, place: &Place) -> Value {
        let Some((Proj::Index(index), fields)) = place.proj.split_last() else {
            return match place.proj.as_slice() {
                [] => self.local(place.local),
                _ => self.entry(place, Term::Field(place.clone())),
            };
        };
        match self.values.get(index) {
            Some(Value::Index(access))
                if access.place.local == place.local && access.place.proj == fields =>
            {
                Value::Byte(access.clone())
            }
            _ => Value::Other,
        }
    }

    /// A subscript of a sequence whose storage and length cannot change in the iteration.
    fn access(&mut self, place: &Place, index: Value) -> Option<Access> {
        let sequence = matches!(
            self.field_type(place),
            Some(Ty::Slice(_) | Ty::Vec(_) | Ty::Array(_, 1..))
        );
        let Value::Sum(index) = index else {
            return None;
        };
        if !sequence || self.values.contains_key(&place.local) {
            return None;
        }
        self.entry.insert(place.local);
        Some(Access {
            place: place.clone(),
            index,
        })
    }

    /// Whether a release can fault here. Its other arithmetic wraps, and its casts truncate.
    fn faults(&self, op: BinOp, lhs: &Operand, rhs: &Operand) -> bool {
        let constant = |op: &Operand| match op {
            Operand::Const(c) => c.as_int(),
            _ => None,
        };
        let bits = match lhs {
            Operand::Copy(id) | Operand::Move(id) => {
                self.func.locals[id.index()].ty.as_int(self.program)
            }
            Operand::Const(_) => constant(lhs).map(|(_, ty)| ty),
        }
        .map_or(0, |ty| i128::from(ty.bits()));
        match (op, constant(rhs)) {
            (BinOp::Div | BinOp::Rem, divisor) => divisor.is_none_or(|(n, _)| n <= 0),
            (BinOp::Shl | BinOp::ShlWrap | BinOp::Shr, count) => {
                count.is_none_or(|(n, _)| !(0..bits).contains(&n))
            }
            _ => false,
        }
    }

    /// The value as the type of `dst` represents it. `BigInt` and `BigUint` never wrap, so
    /// arithmetic on them would leave the sums behind. A conversion keeps the order of
    /// bytes and of loaded values.
    fn typed(&self, dst: LocalId, value: Value) -> Value {
        let ty = self.func.locals[dst.index()].ty.base(self.program);
        let fits = match &value {
            Value::Sum(_) | Value::Half(_) => word(ty).is_some_and(|t| t.bits() == 64),
            Value::Narrow(_) => word(ty).is_some_and(|t| t.bits() < 64),
            Value::Known(ConstVal::Int { ty: own, .. }) => *ty == Ty::Int(*own),
            _ => true,
        };
        if fits { value } else { Value::Other }
    }

    fn rvalue(&mut self, rv: &Rvalue) -> Option<Value> {
        Some(match rv {
            Rvalue::Use(op) | Rvalue::Coerce(op) => self.operand(op)?,
            Rvalue::Load(place) => self.load(place),
            Rvalue::Len(place) => {
                let sequence = matches!(
                    self.field_type(place),
                    Some(Ty::Slice(_) | Ty::Vec(_) | Ty::Array(..))
                );
                if !sequence || self.values.contains_key(&place.local) {
                    return Some(Value::Other);
                }
                self.entry.insert(place.local);
                Value::Sum(Sum::term(Term::Length(place.clone())))
            }
            Rvalue::Unary { op, arg } => match (op, self.operand(arg)?) {
                (UnOp::Not, Value::Known(ConstVal::Bool(b))) => Value::Known(ConstVal::Bool(!b)),
                (UnOp::Not, Value::Test(limit, holds)) => Value::Test(limit, !holds),
                (UnOp::Not, Value::Ordered(pair, orders)) => Value::Ordered(pair, orders.not()),
                _ => Value::Other,
            },
            Rvalue::Cast { arg, to, .. } => match self.operand(arg)? {
                Value::Sum(sum) if !to.signed() && to.bits() == 64 => Value::Sum(sum),
                Value::Narrow(term) if !to.signed() && to.bits() == 64 => {
                    Value::Sum(Sum::term(term))
                }
                // Every byte keeps its value, and so its order, in these types.
                Value::Byte(byte) if *to == IntTy::U8 || to.bits() > 8 => Value::Byte(byte),
                _ => Value::Other,
            },
            Rvalue::Binary { op, lhs, rhs } => {
                if !self.open && self.faults(*op, lhs, rhs) {
                    return None;
                }
                let (x, y) = (self.operand(lhs)?, self.operand(rhs)?);
                self.binary(*op, x, y)
            }
            // Other values can consume an operand, allocate or fault.
            _ => return None,
        })
    }

    fn binary(&mut self, op: BinOp, x: Value, y: Value) -> Value {
        use BinOp::*;
        match (op, x, y) {
            (Add | AddWrap, Value::Sum(x), Value::Sum(y)) => Value::Sum(x.plus(&y)),
            (Sub | SubWrap, Value::Sum(x), Value::Sum(y)) => Value::Sum(x.minus(&y)),
            (Mul | MulWrap, Value::Sum(x), Value::Sum(k))
            | (Mul | MulWrap, Value::Sum(k), Value::Sum(x))
                if k.terms.is_empty() =>
            {
                Value::Sum(x.scaled(k.constant))
            }
            (Div, Value::Sum(x), Value::Sum(k))
                if self.open
                    && k == Sum {
                        terms: Vec::new(),
                        constant: 2,
                    } =>
            {
                Value::Half(x)
            }
            (Add | AddWrap, Value::Sum(low), Value::Half(distance))
            | (Add | AddWrap, Value::Half(distance), Value::Sum(low)) => {
                let high = low.plus(&distance);
                Value::Sum(Sum::term(Term::Middle(Box::new([low, high]))))
            }
            (Lt | Le | Gt | Ge | Eq | Ne, Value::Sum(x), Value::Sum(y)) => self.limit(op, x, y),
            (Lt | Le | Gt | Ge | Eq | Ne, Value::Byte(x), Value::Byte(y)) => self.compare(op, x, y),
            (_, Value::First(x), Value::First(y)) if x != y => {
                Orders::of(op).map_or(Value::Other, |orders| Value::Ordered([x, y], orders))
            }
            _ => Value::Other,
        }
    }

    /// Skipped iterations stay strictly inside each tested limit.
    fn limit(&mut self, op: BinOp, x: Sum, y: Sum) -> Value {
        let (low, high, ordered, value) = match op {
            BinOp::Lt => (x, y, true, true),
            BinOp::Ge => (x, y, true, false),
            BinOp::Gt => (y, x, true, true),
            BinOp::Le => (y, x, true, false),
            BinOp::Ne => (x, y, false, true),
            _ => (x, y, false, false),
        };
        let limit = Limit { low, high, ordered };
        if self.open {
            return Value::Test(limit, value);
        }
        if !self.limits.contains(&limit) {
            self.limits.push(limit);
        }
        Value::Known(ConstVal::Bool(value))
    }

    fn compare(&mut self, op: BinOp, x: Access, y: Access) -> Value {
        if x == y || self.open {
            return Value::Other;
        }
        let order = match &self.streams {
            None => {
                self.streams = Some([x, y]);
                self.order
            }
            Some([a, b]) if *a == x && *b == y => self.order,
            Some([a, b]) if *a == y && *b == x => self.order.reverse(),
            Some(_) => return Value::Other,
        };
        Value::Known(ConstVal::Bool(match op {
            BinOp::Lt => order.is_lt(),
            BinOp::Le => order.is_le(),
            BinOp::Gt => order.is_gt(),
            BinOp::Ge => order.is_ge(),
            BinOp::Eq => order.is_eq(),
            _ => order.is_ne(),
        }))
    }

    pub(super) fn bind(&mut self, dst: LocalId, value: Value) {
        self.bound.insert(dst);
        self.values.insert(dst, value);
    }

    /// Write a whole local that can hold its value into the next iteration.
    pub(super) fn assign(&mut self, dst: LocalId, value: Value) {
        if !self.bound.contains(&dst) {
            self.carried.insert(dst);
        }
        self.values.insert(dst, value);
    }

    /// A binding, a bounds check or an assignment of a whole local.
    pub(super) fn step(&mut self, stmt: &Stmt) -> Option<()> {
        match &stmt.kind {
            StmtKind::Let { dst, rv } => {
                let value = match self.rvalue(rv) {
                    Some(value) => value,
                    None if self.exact() => return None,
                    None => self.effect(),
                };
                let value = self.typed(*dst, value);
                let integer = matches!(self.func.locals[dst.index()].ty, Ty::Int(_));
                self.bind(
                    *dst,
                    match value {
                        Value::Other | Value::Byte(_) if self.open && integer => Value::First(*dst),
                        value => value,
                    },
                );
            }
            StmtKind::BoundsCheck { dst, index, place } => {
                let index = self.operand(index)?;
                let access = self.access(place, index);
                if !self.open {
                    match &access {
                        Some(access) if self.reads.contains(access) => {}
                        Some(access) if self.exact() => self.reads.push(access.clone()),
                        None if self.exact() => return None,
                        // Only the original iteration faults here if this leaves the place.
                        _ => {
                            self.effect();
                        }
                    }
                }
                let bytes = matches!(self.field_type(place),
                    Some(Ty::Slice(t) | Ty::Vec(t) | Ty::Array(t, _)) if **t == Ty::Int(IntTy::U8));
                let value = access.filter(|_| bytes).map_or(Value::Other, Value::Index);
                self.bind(*dst, value);
            }
            StmtKind::Assign { place, src } if place.proj.is_empty() => {
                let value = self.operand(src)?;
                let caller = |p: &Param| p.local == place.local && p.mode != ParamMode::Value;
                if self.func.params.iter().any(caller) {
                    if self.exact() {
                        return None;
                    }
                    self.pure = false;
                }
                self.assign(place.local, value);
            }
            _ => return None,
        }
        Some(())
    }

    pub(super) fn block(&mut self, stmts: &[Stmt]) -> Option<Flow> {
        for stmt in stmts {
            match &stmt.kind {
                StmtKind::Let { .. } | StmtKind::BoundsCheck { .. } => self.step(stmt)?,
                StmtKind::Assign { place, .. } if place.proj.is_empty() => self.step(stmt)?,
                StmtKind::If {
                    cond,
                    then_block,
                    else_block,
                } => {
                    let flow = match self.operand(cond)? {
                        Value::Known(ConstVal::Bool(true)) => self.block(then_block)?,
                        Value::Known(ConstVal::Bool(false)) => self.block(else_block)?,
                        _ if self.exact() => return None,
                        // The skip only pays off if no path resumes the traversal.
                        _ => {
                            let mut other = self.clone();
                            match (self.block(then_block)?, other.block(else_block)?) {
                                (Flow::Leave(_), Flow::Leave(_)) => return Some(Flow::Leave(None)),
                                (Flow::Next, Flow::Leave(_)) => {}
                                (Flow::Leave(_), Flow::Next) => *self = other,
                                (Flow::Next, Flow::Next) => self.join(&other),
                                _ => return None,
                            }
                            // The result now depends on a value that is not known here.
                            self.effect();
                            Flow::Next
                        }
                    };
                    let Flow::Next = flow else { return Some(flow) };
                }
                StmtKind::Return { value } => {
                    let result = match value {
                        // Keep the type of a literal, which a sum does not record.
                        Some(Operand::Const(c)) => Some(Value::Known(c.clone())),
                        Some(op) => Some(self.operand(op)?),
                        None => None,
                    };
                    return Some(Flow::Leave(result.filter(|_| self.pure)));
                }
                StmtKind::Break { .. } | StmtKind::Unreachable => return Some(Flow::Leave(None)),
                StmtKind::Continue { depth: 0 } => return Some(Flow::Again),
                StmtKind::Continue { .. } => return Some(Flow::Leave(None)),
                StmtKind::Ghost(_) => {}
                _ if self.exact() => return None,
                StmtKind::Assign { .. } | StmtKind::Drop { .. } => {
                    self.effect();
                }
                StmtKind::Call { dst, .. } => {
                    let value = self.effect();
                    if let Some(dst) = dst {
                        self.bind(*dst, value);
                    }
                }
                _ => return None,
            }
        }
        Some(Flow::Next)
    }

    /// Keep the values on which two paths agree.
    fn join(&mut self, other: &Self) {
        let ids: BTreeSet<_> = self
            .values
            .keys()
            .chain(other.values.keys())
            .copied()
            .collect();
        for id in ids {
            if self.values.get(&id) != other.values.get(&id) {
                self.values.insert(id, Value::Other);
            }
        }
    }

    fn effect(&mut self) -> Value {
        self.pure = false;
        Value::Other
    }

    /// One complete iteration from the test in the head.
    fn run(&mut self, head: &[Stmt], cond: &Operand, body: &[Stmt]) -> Option<Flow> {
        let Flow::Next = self.block(head)? else {
            return None;
        };
        match self.operand(cond)? {
            Value::Known(ConstVal::Bool(true)) => self.block(body),
            Value::Known(ConstVal::Bool(false)) => Some(Flow::Leave(None)),
            _ if self.exact() => None,
            _ => match self.block(body)? {
                Flow::Leave(_) => Some(Flow::Leave(None)),
                _ => None,
            },
        }
    }
}

pub(super) fn analyze(
    program: &Program,
    func: &Func,
    head: &[Stmt],
    cond: &Operand,
    body: &[Stmt],
) -> Option<Plan> {
    let start = Iteration::new(program, func);
    let mut equal = start.clone();
    let (Flow::Next | Flow::Again) = equal.run(head, cond, body)? else {
        return None;
    };
    let streams = equal.streams.clone()?;

    // The next iteration starts from the same values except for the cursors.
    let mut cursors = Vec::new();
    for id in &equal.carried {
        let Some(Value::Sum(next)) = equal.values.get(id) else {
            return None;
        };
        let step = next.minus(&Sum::term(Term::Local(*id)));
        if !step.terms.is_empty() || !matches!(step.constant, 1 | u64::MAX) {
            return None;
        }
        cursors.push((*id, step.constant));
    }
    let moves = |id: &LocalId| cursors.iter().any(|(c, _)| c == id);
    if equal
        .entry
        .iter()
        .any(|id| equal.bound.contains(id) && !moves(id))
        || cursors.iter().any(|(id, _)| equal.bound.contains(id))
        || streams.iter().any(|s| s.index.step(&cursors) != 1)
    {
        return None;
    }
    // Each distance shrinks by exactly one, so its entry value counts the iterations.
    let shrinks = |l: &Limit| {
        matches!(
            (l.low.step(&cursors), l.high.step(&cursors)),
            (1, 0) | (0, u64::MAX)
        )
    };
    if equal.limits.is_empty() || !equal.limits.iter().all(shrinks) {
        return None;
    }
    let mut reads = Vec::new();
    for read in equal.reads.iter().filter(|read| !streams.contains(read)) {
        let step = read.index.step(&cursors);
        if step > 1 {
            return None;
        }
        reads.push((read.clone(), step));
    }

    let mut results = Vec::new();
    for order in [Ordering::Less, Ordering::Greater] {
        let mut unequal = Iteration {
            order,
            limits: equal.limits.clone(),
            streams: Some(streams.clone()),
            reads: equal.reads.clone(),
            ..start.clone()
        };
        let Flow::Leave(result) = unequal.run(head, cond, body)? else {
            return None;
        };
        // A limit that no equal iteration tests has not been established.
        results.push(result.filter(|_| unequal.limits.len() == equal.limits.len()));
    }
    let scalar = |c: &ConstVal| matches!(c, ConstVal::Bool(_) | ConstVal::Int { .. });
    let exit = match <[_; 2]>::try_from(results) {
        Ok([Some(Value::Known(less)), Some(Value::Known(greater))])
            if scalar(&less) && scalar(&greater) =>
        {
            Exit::Constants([less, greater])
        }
        Ok([Some(Value::Sum(less)), Some(Value::Sum(greater))])
            if less == greater && func.ret == Ty::Int(IntTy::Usize) =>
        {
            Exit::Position(less)
        }
        _ => Exit::Resume,
    };
    Some(Plan {
        cursors,
        limits: equal.limits,
        streams,
        reads,
        exit,
    })
}

#[cfg(test)]
#[path = "stream_prefix_tests.rs"]
mod tests;

/// Included in a library unit that skips a common prefix.
pub(super) const PRELUDE: &str = include_str!("stream_prefix.h");

impl Function<'_, '_> {
    pub(super) fn sum(&mut self, sum: &Sum, span: Span) -> GenResult<String> {
        let mut text = String::new();
        for (term, k) in &sum.terms {
            let (narrow, value) = match term {
                Term::Local(id) => {
                    let (ty, value) = self.slot(*id, span)?;
                    (word(ty).is_none_or(|t| t.bits() < 64), value)
                }
                Term::Field(place) => {
                    let (ty, value) = self.place(place, span)?;
                    (word(&ty).is_none_or(|t| t.bits() < 64), value)
                }
                Term::Length(place) => (false, self.length(place, span)?.0),
                Term::Middle(_) => {
                    return Err(crate::bad_core(
                        span,
                        "the middle of an interval has no entry value",
                    ));
                }
            };
            let value = if narrow {
                format!("(uint64_t){value}")
            } else {
                value
            };
            text.push_str(&match (*k, text.is_empty()) {
                (1, true) => value,
                (1, false) => format!(" + {value}"),
                (u64::MAX, false) => format!(" - {value}"),
                (k, true) => format!("UINT64_C({k}) * {value}"),
                (k, false) => format!(" + UINT64_C({k}) * {value}"),
            });
        }
        if sum.constant != 0 || text.is_empty() {
            if !text.is_empty() {
                text.push_str(" + ");
            }
            text.push_str(&format!("UINT64_C({})", sum.constant));
        }
        Ok(if text.contains(' ') {
            format!("({text})")
        } else {
            text
        })
    }

    /// Advance the cursors over equal bytes, or return at the first difference.
    /// Nothing is skipped if a subscript would leave its sequence.
    pub(super) fn skip_common_prefix(&mut self, plan: &Plan, span: Span) -> GenResult<()> {
        self.out.open();
        for (i, limit) in plan.limits.iter().enumerate() {
            let (low, high) = (self.sum(&limit.low, span)?, self.sum(&limit.high, span)?);
            let distance = if limit.ordered {
                format!("{low} < {high} ? {high} - {low} : 0")
            } else {
                format!("{high} - {low}")
            };
            if i == 0 {
                self.out.line(format!("uint64_t shared = {distance};"));
            } else {
                self.out
                    .line(format!("const uint64_t limit{i} = {distance};"));
                self.out
                    .line(format!("if (limit{i} < shared) shared = limit{i};"));
            }
        }
        let mut guards = vec!["shared".to_owned()];
        let mut data = Vec::new();
        for (name, stream) in ["left", "right"].into_iter().zip(&plan.streams) {
            let start = self.sum(&stream.index, span)?;
            self.out.line(format!("const uint64_t {name} = {start};"));
            let len = self.length(&stream.place, span)?.0;
            if !plan.within(stream) {
                guards.push(format!("{name} <= {len} && shared <= {len} - {name}"));
            }
            let (ty, base) = self.place(&stream.place, span)?;
            let member = if matches!(ty, Ty::Vec(_)) {
                "ptr"
            } else {
                "data"
            };
            data.push(format!("{base}.{member} + {name}"));
        }
        for (i, (read, step)) in plan.reads.iter().enumerate() {
            if plan.within(read) {
                continue;
            }
            let start = self.sum(&read.index, span)?;
            let len = self.length(&read.place, span)?.0;
            if *step == 0 {
                guards.push(format!("{start} < {len}"));
            } else {
                self.out.line(format!("const uint64_t read{i} = {start};"));
                guards.push(format!("read{i} <= {len} && shared <= {len} - read{i}"));
            }
        }
        let streams = data.join(", ");
        self.out.begin(&format!("if ({})", guards.join(" && ")));
        // A function that releases values at its exit leaves the return to the loop.
        let exit = if self.owned.is_empty() {
            &plan.exit
        } else {
            &Exit::Resume
        };
        let mut skipped = "shared";
        match exit {
            // Under the guard, both ranges hold `shared` bytes and no limit ends the loop
            // within them. A difference returns what the loop would return at it. Without
            // one, the loop goes on after the ranges. If the guard fails, none of this
            // runs, and all results and faults are those of the loop.
            Exit::Constants([less, greater]) => {
                let less = self.operand(&Operand::Const(less.clone()), span)?.1;
                let greater = self.operand(&Operand::Const(greater.clone()), span)?.1;
                if less == greater {
                    self.out.line(format!(
                        "if (!mk_same_bytes({streams}, shared)) return {less};"
                    ));
                } else {
                    self.out.line(format!(
                        "const int order = mk_order_bytes({streams}, shared);"
                    ));
                    self.out
                        .line(format!("if (order) return order < 0 ? {less} : {greater};"));
                }
            }
            Exit::Position(_) | Exit::Resume => {
                skipped = "skipped";
                self.out.line(format!(
                    "const uint64_t skipped = mk_shared_bytes({streams}, shared);"
                ));
            }
        }
        for (cursor, step) in &plan.cursors {
            let sign = if *step == 1 { '+' } else { '-' };
            let cursor = self.slot(*cursor, span)?.1;
            self.out.line(format!("{cursor} {sign}= {skipped};"));
        }
        if let Exit::Position(sum) = exit {
            let position = self.sum(sum, span)?;
            self.out
                .line(format!("if (skipped < shared) return {position};"));
        }
        self.out.end();
        self.out.end();
        Ok(())
    }
}
