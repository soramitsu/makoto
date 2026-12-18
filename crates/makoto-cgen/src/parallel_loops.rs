//! Guarded scheduling of independent unit-stride stores in validated Core.
//!
//! The recognized body contains one destination, contiguous input streams, a chain of
//! total elementwise operations and a unit induction step. Any extra effect,
//! map with a remaining fault obligation, or other induction/write pattern stays scalar.
//! A guard checks bounds, offset arithmetic and invariant shift counts for the entire nonempty range
//! before the first store. Overlapping streams with a displacement keep their
//! sequential semantics. The original loop executes the last head, or all
//! iterations if any guard fails.
use crate::{integer, Mode};
use makoto_core::*;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// Each map step operates on an element or an earlier step. Only scalar
/// invariants and literal constants enter the kernel from outside the loop.
#[derive(Clone, PartialEq, Eq)]
struct Step {
    op: MapOp,
    lhs: Term,
    rhs: Term,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum MapOp {
    Infix(&'static str),
    SignedShiftRight,
}

#[derive(Clone, PartialEq, Eq)]
enum Term {
    Input(usize),
    Result(usize),
    Invariant(String),
}

impl Term {
    fn at(&self, lane: usize) -> String {
        match self {
            Self::Input(n) => format!("x{n}_{lane}"),
            Self::Result(n) => format!("t{n}_{lane}"),
            Self::Invariant(value) => value.clone(),
        }
    }

    fn depth(&self, depths: &[usize]) -> usize {
        match self {
            Self::Result(n) => depths[*n],
            _ => 0,
        }
    }
}

// Keep all target macros in a fixed compiler-owned prelude. The closed build
// recipe admits this exact text and screens the generated loops as usual.
pub(crate) const INTERLEAVE_TARGET: &str = "#if defined(__aarch64__) || defined(__arm64__)
enum { mk_interleave64 = 1 };
#else
enum { mk_interleave64 = 0 };
#endif
";

// AArch64 has fast scalar 64-bit multiplication. Expose independent chains
// to the instruction scheduler when a long dependency path limits throughput.
// Bound code growth and avoid interleaving short, memory-bound expressions.
fn interleave(bits: u32, steps: &[Step]) -> bool {
    if bits != 64 || steps.len() > 64 {
        return false;
    }
    let mut depths = Vec::with_capacity(steps.len());
    for step in steps {
        let depth = step.lhs.depth(&depths).max(step.rhs.depth(&depths))
            + usize::from(step.op == MapOp::Infix("*"));
        if depth >= 4 {
            return true;
        }
        depths.push(depth);
    }
    false
}

#[derive(Clone, PartialEq, Eq)]
enum Action {
    Fill,
    Copy,
    BackCopy,
    Map(Vec<Step>),
}

#[derive(Clone, PartialEq, Eq)]
struct Kernel {
    bits: u32,
    inputs: usize,
    action: Action,
    captures: usize,
}

impl Kernel {
    fn grain(&self) -> Option<usize> {
        // Streaming stores, copies and light maps saturate a core's memory
        // pipeline cheaply. Reserve dispatch for substantial work per element.
        let Action::Map(steps) = &self.action else {
            return None;
        };
        (steps.len() >= 16).then(|| 131_072_usize.div_ceil(steps.len()).max(1024))
    }

    fn name(&self, index: usize) -> String {
        let kind = match &self.action {
            Action::Copy => "copy",
            Action::BackCopy => "backcopy",
            Action::Fill => "fill",
            Action::Map(_) => return format!("mk_bulk_map{}_{index}", self.bits),
        };
        format!("mk_bulk_{kind}{}", self.bits)
    }

    // Every input is disjoint or exactly in place. Fetch the entire group
    // before its first store. Emit each operation across the group in turn.
    fn emit_lanes(&self, output: &mut String, steps: &[Step], width: usize) {
        let ty = format!("uint{}_t", self.bits);
        for n in 0..self.inputs {
            for lane in 0..width {
                writeln!(output, "        uint64_t x{n}_{lane} = src{n}[i + {lane}];").unwrap();
            }
        }
        for (n, step) in steps.iter().enumerate() {
            // Avoid signed promotions and preserve the word width at each step.
            for lane in 0..width {
                let lhs = step.lhs.at(lane);
                let rhs = step.rhs.at(lane);
                let value = match step.op {
                    MapOp::Infix(op) => format!("{lhs} {op} {rhs}"),
                    MapOp::SignedShiftRight => format!("mk_i_shr({lhs}, {rhs}, {}, 1)", self.bits),
                };
                writeln!(output, "        uint64_t t{n}_{lane} = ({ty})({value});").unwrap();
            }
        }
        let last = steps.len() - 1;
        for lane in 0..width {
            writeln!(output, "        dst[i + {lane}] = ({ty})t{last}_{lane};").unwrap();
        }
    }

    fn emit(&self, name: &str, output: &mut String) {
        let ty = format!("uint{}_t", self.bits);
        let input_type = if self.inputs > 1 {
            format!("const {ty} *const *")
        } else {
            format!("const {ty} *")
        };
        writeln!(output, "static void {name}_chunk(void *out, const void *in, size_t first, size_t count, const uint64_t *args) {{").unwrap();
        match &self.action {
            Action::Copy | Action::BackCopy => writeln!(
                output,
                "    (void)args; __builtin_memcpy(({ty} *)out + first, (const {ty} *)in + first, count * sizeof({ty}));"
            )
            .unwrap(),
            Action::Fill if self.bits == 8 => writeln!(
                output,
                "    (void)in; __builtin_memset((uint8_t *)out + first, (uint8_t)args[0], count);"
            )
            .unwrap(),
            Action::Fill => {
                writeln!(
                    output,
                    "    (void)in; {ty} *dst = ({ty} *)out + first; {ty} value = ({ty})args[0];"
                )
                .unwrap();
                // A word whose bytes all match has the same representation in
                // either byte order. Keep small fills in the typed store loop.
                writeln!(output, "    if (count >= 512 / sizeof(*dst) && value == (UINT{}_MAX / UINT8_MAX) * (uint8_t)value) {{", self.bits).unwrap();
                writeln!(output, "        __builtin_memset(dst, (uint8_t)value, count * sizeof(*dst));").unwrap();
                writeln!(output, "        return;\n    }}").unwrap();
                writeln!(
                    output,
                    "    for (size_t i = 0; i < count; i++) dst[i] = value;"
                )
                .unwrap();
            }
            Action::Map(steps) => {
                writeln!(output, "    {ty} *dst = ({ty} *)out + first;").unwrap();
                for n in 0..self.inputs {
                    let pointer = if self.inputs == 1 {
                        format!("({input_type})in")
                    } else {
                        format!("(({input_type})in)[{n}]")
                    };
                    writeln!(output, "    const {ty} *src{n} = {pointer} + first;").unwrap();
                }
                writeln!(output, "    (void)args;").unwrap();
                for arg in 0..self.captures {
                    writeln!(output, "    const uint64_t a{arg} = args[{arg}];").unwrap();
                }
                writeln!(output, "    size_t i = 0;").unwrap();
                if interleave(self.bits, steps) {
                    writeln!(output, "    if (mk_interleave64) for (; count - i >= 8; i += 8) {{").unwrap();
                    self.emit_lanes(output, steps, 8);
                    writeln!(output, "    }}").unwrap();
                }
                writeln!(output, "    for (; i < count; ++i) {{").unwrap();
                self.emit_lanes(output, steps, 1);
                writeln!(output, "    }}").unwrap();
            }
        }
        writeln!(
            output,
            "}}
static inline int {name}({ty} *out, {input_type}in, size_t count, const uint64_t *args) {{"
        )
        .unwrap();
        writeln!(output, "    if (count > SIZE_MAX / sizeof({ty})) return 0;").unwrap();
        if self.action != Action::Fill {
            // Equal pointers denote an independent in-place map. Displaced
            // overlap may carry a dependency between iterations.
            writeln!(output, "    uintptr_t d = (uintptr_t)out;").unwrap();
            if matches!(self.action, Action::Copy | Action::BackCopy) {
                writeln!(output, "    uintptr_t s = (uintptr_t)in;").unwrap();
                writeln!(output, "    if (d == s) return 1;").unwrap();
                let clobbers_future = if self.action == Action::Copy {
                    "d > s"
                } else {
                    "d < s"
                };
                writeln!(
                    output,
                    "    if ((d > s ? d - s : s - d) < count * sizeof({ty})) {{"
                )
                .unwrap();
                writeln!(output, "        if ({clobbers_future}) return 0;").unwrap();
                writeln!(
                    output,
                    "        __builtin_memmove(out, in, count * sizeof({ty}));"
                )
                .unwrap();
                writeln!(output, "        return 1;\n    }}").unwrap();
            } else {
                // Inputs may overlap each other freely. Every input must be
                // disjoint from the writes or aligned with its own output lane.
                for n in 0..self.inputs {
                    let input = if self.inputs == 1 {
                        "in".to_owned()
                    } else {
                        format!("in[{n}]")
                    };
                    writeln!(output, "    uintptr_t s{n} = (uintptr_t){input};").unwrap();
                    writeln!(output, "    if (d != s{n} && (d > s{n} ? d - s{n} : s{n} - d) < count * sizeof({ty})) return 0;").unwrap();
                }
            }
        }
        if let Some(grain) = self.grain() {
            writeln!(
                output,
                "    mk_parallel_apply(out, in, count, {grain}, args, {name}_chunk);"
            )
            .unwrap();
        } else {
            writeln!(output, "    {name}_chunk(out, in, 0, count, args);").unwrap();
        }
        writeln!(
            output,
            "    return 1;
}}"
        )
        .unwrap();
    }
}

/// Intern specialized kernels in first-use order so independent traversals
/// produce the same output and identical loop shapes share native code.
#[derive(Default)]
pub(crate) struct Kernels(Vec<Kernel>);

impl Kernels {
    pub(crate) fn prelude(&self) -> String {
        let mut output = String::new();
        if self
            .0
            .iter()
            .any(|k| matches!(&k.action, Action::Map(steps) if interleave(k.bits, steps)))
        {
            output.push_str(INTERLEAVE_TARGET);
        }
        if self.0.iter().any(|k| k.grain().is_some()) {
            output.push_str(include_str!("parallel.c"));
        }
        // Target preludes must stay first for the closed native recipe. The scalar
        // integer helpers are defined later, after the specialized worker bodies.
        if self.0.iter().any(|kernel| {
            matches!(&kernel.action, Action::Map(steps) if steps.iter().any(|s| s.op == MapOp::SignedShiftRight))
        }) {
            output.push_str("static inline uint64_t mk_i_shr(uint64_t, uint64_t, unsigned, int);\n");
        }
        for (i, kernel) in self.0.iter().enumerate() {
            kernel.emit(&kernel.name(i), &mut output);
        }
        output
    }
    fn register(&mut self, kernel: Kernel) -> String {
        if let Some(index) = self.0.iter().position(|k| *k == kernel) {
            return kernel.name(index);
        }
        let name = kernel.name(self.0.len());
        self.0.push(kernel);
        name
    }
}

#[derive(Clone)]
struct Stream {
    elem: IntTy,
    base: String,
    len: String,
    offset: String,
    checked_place: Place,
}

impl Stream {
    fn guard(&self, guard: &mut String, limit: &str) {
        if self.offset == "0" {
            if limit != self.len {
                write!(guard, " && {limit} <= {}", self.len).unwrap();
            }
        } else {
            write!(
                guard,
                " && {} <= {} && {limit} <= {} - {}",
                self.offset, self.len, self.len, self.offset
            )
            .unwrap();
        }
    }

    fn pointer(&self, index: &str) -> String {
        if self.offset == "0" {
            format!("({}.data + {index})", self.base)
        } else {
            format!("({}.data + ({} + {index}))", self.base, self.offset)
        }
    }
}

struct Loop<'a> {
    tables: Option<&'a crate::constant_tables::Bindings>,
    func: &'a Func,
    index: LocalId,
    /// Values written anywhere in this loop cannot be hoisted as invariant
    /// operands, including checked-index and expression temporaries.
    defined: BTreeSet<LocalId>,
}

impl Loop<'_> {
    fn scalar(&self, value: &Operand, ty: IntTy) -> Option<String> {
        match value {
            Operand::Const(ConstVal::Int { value, ty: t }) if *t == ty => {
                integer::literal(ty, value)
            }
            Operand::Copy(id)
                if !self.defined.contains(id)
                    && self.func.locals.get(id.index())?.ty == Ty::Int(ty)
                    && !self
                        .func
                        .params
                        .iter()
                        .any(|p| p.local == *id && p.mode != ParamMode::Value) =>
            {
                Some(format!("v{}", id.0))
            }
            _ => None,
        }
    }

    fn container(&self, p: &Place) -> Option<(String, String, IntTy)> {
        if !p.proj.is_empty() {
            return None;
        }
        let indirect = self.func.params.iter().any(|arg| {
            arg.local == p.local && matches!(arg.mode, ParamMode::Ref | ParamMode::RefMut)
        });
        let base = if let Some(table) = self.tables.and_then(|b| b.name(p.local)) {
            table
        } else if indirect {
            format!("(*v{})", p.local.0)
        } else {
            format!("v{}", p.local.0)
        };
        let (ty, len) = match &self.func.locals.get(p.local.index())?.ty {
            Ty::Slice(elem) => (elem, format!("{base}.len")),
            Ty::Array(elem, n) if *n > 0 => (elem, format!("UINT64_C({n})")),
            _ => return None,
        };
        let Ty::Int(elem) = **ty else { return None };
        Some((base, len, elem))
    }

    fn stream(&self, body: &mut &[Stmt]) -> Option<Stream> {
        // The checked addition is proven in range by offset <= len and
        // limit <= len - offset. Match the exact result consumed by the check.
        let (index, offset) = match &body.first()?.kind {
            StmtKind::Let {
                dst,
                rv:
                    Rvalue::Binary {
                        op: BinOp::Add,
                        lhs,
                        rhs,
                    },
            } => {
                let other = if *lhs == Operand::Copy(self.index) {
                    rhs
                } else if *rhs == Operand::Copy(self.index) {
                    lhs
                } else {
                    return None;
                };
                let offset = if other == &Operand::Const(ConstVal::int(0, IntTy::Usize)) {
                    "0".into()
                } else {
                    self.scalar(other, IntTy::Usize)?
                };
                *body = &body[1..];
                (*dst, offset)
            }
            _ => (self.index, "0".to_string()),
        };
        let StmtKind::BoundsCheck {
            dst,
            index: used,
            place,
        } = &body.first()?.kind
        else {
            return None;
        };
        if *used != Operand::Copy(index) {
            return None;
        }
        let (base, len, elem) = self.container(place)?;
        let checked_place = Place {
            local: place.local,
            proj: vec![Proj::Index(*dst)],
        };
        *body = &body[1..];
        Some(Stream {
            elem,
            base,
            len,
            offset,
            checked_place,
        })
    }
}

/// Strip the one loop-carried scalar update. Compound assignment lowers to
/// Load(index), checked Add, Assign, while plain i = i + 1 omits the Load.
pub(crate) fn before_increment<'a>(
    body: &'a [Stmt],
    index: LocalId,
    step: &Operand,
) -> Option<&'a [Stmt]> {
    strip_step(body, index, step, BinOp::Add)
}

/// Reverse traversal consumes a leading checked decrement before the element.
pub(crate) fn after_decrement<'a>(
    body: &'a [Stmt],
    index: LocalId,
    step: &Operand,
) -> Option<(&'a [Stmt], Site)> {
    let step_len = if matches!(
        body.first()?.kind,
        StmtKind::Let {
            rv: Rvalue::Load(_),
            ..
        }
    ) {
        3
    } else {
        2
    };
    let (prefix, rest) = body.split_at_checked(step_len)?;
    strip_step(prefix, index, step, BinOp::Sub)?
        .is_empty()
        .then_some((rest, prefix[step_len - 2].site))
}

fn strip_step<'a>(
    body: &'a [Stmt],
    index: LocalId,
    step: &Operand,
    operation: BinOp,
) -> Option<&'a [Stmt]> {
    let [prefix @ .., add, store] = body else {
        return None;
    };
    let StmtKind::Let {
        dst,
        rv: Rvalue::Binary { op, lhs, rhs },
    } = &add.kind
    else {
        return None;
    };
    if *op != operation
        || rhs != step
        || store.kind
            != (StmtKind::Assign {
                place: Place::local(index),
                src: Operand::Copy(*dst),
            })
    {
        return None;
    }
    if *lhs == Operand::Copy(index) {
        return Some(prefix);
    }
    let (load, prefix) = prefix.split_last()?;
    let StmtKind::Let {
        dst,
        rv: Rvalue::Load(place),
    } = &load.kind
    else {
        return None;
    };
    (*place == Place::local(index) && *lhs == Operand::Copy(*dst)).then_some(prefix)
}

/// An independent contiguous traversal, after checking its complete Core body.
pub(crate) struct LoopPlan {
    index: LocalId,
    descending: bool,
    limit: String,
    guard: String,
    dest: Stream,
    sources: Vec<Stream>,
    action: Action,
    args: Vec<String>,
}

impl LoopPlan {
    pub(crate) fn analyze(
        func: &Func,
        head: &[Stmt],
        cond: &Operand,
        body: &[Stmt],
        mode: Mode,
        tables: Option<&crate::constant_tables::Bindings>,
    ) -> Option<Self> {
        let (condition, length) = head.split_last()?;
        let StmtKind::Let {
            dst: test,
            rv:
                Rvalue::Binary {
                    op: order @ (BinOp::Lt | BinOp::Gt),
                    lhs: Operand::Copy(index),
                    rhs,
                },
        } = &condition.kind
        else {
            return None;
        };
        if cond != &Operand::Copy(*test)
            || func.locals.get(index.index())?.ty != Ty::Int(IntTy::Usize)
            || func.params.iter().any(|p| p.local == *index)
        {
            return None;
        }
        let mut defined = BTreeSet::from([*index]);
        for s in head.iter().chain(body) {
            if let StmtKind::Let { dst, .. } | StmtKind::BoundsCheck { dst, .. } = &s.kind {
                // Only owned scalar scratch slots may disappear. The validator
                // checks fresh initialization, prohibits moving Copy scalars, and
                // exports only the head state to the continuation of a While.
                let decl = func.locals.get(dst.index())?;
                if decl.mutable
                    || !matches!(decl.ty, Ty::Int(_) | Ty::Bool)
                    || func.params.iter().any(|p| p.local == *dst)
                    || !defined.insert(*dst)
                {
                    return None;
                }
            }
        }
        let analysis = Loop {
            tables,
            func,
            index: *index,
            defined,
        };
        let limit = match length {
            [] => analysis.scalar(rhs, IntTy::Usize)?,
            [len] => {
                let StmtKind::Let {
                    dst,
                    rv: Rvalue::Len(place),
                } = &len.kind
                else {
                    return None;
                };
                if *rhs != Operand::Copy(*dst) {
                    return None;
                }
                analysis.container(place)?.1
            }
            _ => return None,
        };

        let one = Operand::Const(ConstVal::int(1, IntTy::Usize));
        let descending = *order == BinOp::Gt;
        let work = if descending {
            after_decrement(body, *index, &one)?.0
        } else {
            before_increment(body, *index, &one)?
        };
        let (store, mut reads) = work.split_last()?;
        let StmtKind::Assign { place, src: value } = &store.kind else {
            return None;
        };
        // The destination check can precede the expression, as in an indexed
        // assignment, or follow computations in named immutable bindings.
        let mut checked = Vec::new();
        let mut sources = Vec::new();
        let mut operations = Vec::new();
        while let Some((stmt, rest)) = reads.split_first() {
            let mut tail = reads;
            if let Some(stream) = analysis.stream(&mut tail) {
                checked.push(stream);
                reads = tail;
                continue;
            }
            match &stmt.kind {
                StmtKind::Let {
                    rv: Rvalue::Load(p),
                    ..
                } => {
                    let source = checked.iter().find(|s| s.checked_place == *p)?;
                    sources.push(source.clone());
                    operations.push(stmt);
                }
                StmtKind::Let {
                    rv:
                        Rvalue::Binary { .. }
                        | Rvalue::Unary {
                            op: UnOp::BitNot, ..
                        },
                    ..
                } if !sources.is_empty() => operations.push(stmt),
                _ => return None,
            }
            reads = rest;
        }
        let dest = checked.iter().find(|s| &s.checked_place == place)?;
        let cursor = format!("v{}", index.0);
        let (low, high) = if descending {
            (&limit, &cursor)
        } else {
            (&cursor, &limit)
        };
        let mut guard = format!("{low} < {high}");
        // Guard even a check whose value the body discards. A failed check
        // must take the ordered loop, including stores before its first fault.
        for stream in &checked {
            stream.guard(&mut guard, high);
        }
        if sources.iter().any(|s| s.elem != dest.elem) {
            return None;
        }
        let mut args = Vec::new();
        let action = if sources.is_empty() {
            args.push(analysis.scalar(value, dest.elem)?);
            Action::Fill
        } else {
            analysis.map(&operations, value, dest.elem, &mut args, &mut guard, mode)?
        };
        Some(Self {
            index: *index,
            descending,
            limit,
            guard,
            dest: dest.clone(),
            sources,
            action: if descending && action == Action::Copy {
                Action::BackCopy
            } else {
                action
            },
            args,
        })
    }

    pub(crate) fn byte_copy(&self) -> Option<(LocalId, LocalId)> {
        let [source] = self.sources.as_slice() else {
            return None;
        };
        (!self.descending && self.action == Action::Copy && self.dest.elem == IntTy::U8)
            .then_some((self.dest.checked_place.local, source.checked_place.local))
    }

    // Only advance after checking the same bounds as the ordinary bulk copy.
    // On overlap the original directional loop remains authoritative.
    pub(crate) fn hold_copy(&self) -> String {
        let index = format!("v{}", self.index.0);
        format!(
            "if ({} && mk_hold_copy(pending, {}, {}, {} - {index})) {index} = {};",
            self.guard,
            self.dest.pointer(&index),
            self.sources[0].pointer(&index),
            self.limit,
            self.limit
        )
    }

    /// A descending byte copy from and to the tracked slice can relocate a
    /// deferred suffix. The range guards run before either pointer is formed.
    pub(crate) fn shift_pending(&self, dst: LocalId) -> Option<String> {
        let [source] = self.sources.as_slice() else {
            return None;
        };
        if self.action != Action::BackCopy
            || self.dest.elem != IntTy::U8
            || self.dest.checked_place.local != dst
            || source.checked_place.local != dst
        {
            return None;
        }
        Some(format!(
            "if ({} && mk_shift_pending(pending, {}, {}, v{} - {})) v{} = {}; else mk_commit_copy(pending);",
            self.guard, self.dest.pointer(&self.limit), source.pointer(&self.limit),
            self.index.0, self.limit, self.index.0, self.limit
        ))
    }

    /// The subsequent checksum must read exactly the source bytes of this copy.
    /// The native helper checks for shifted overlap before performing either operation.
    pub(crate) fn checksum_copy(
        &self,
        data: LocalId,
        start: &str,
        end: &str,
        result: LocalId,
    ) -> Option<(String, String)> {
        let [source] = self.sources.as_slice() else {
            return None;
        };
        if self.descending
            || self.action != Action::Copy
            || self.dest.elem != IntTy::U8
            || source.checked_place.local != data
            || source.offset != "0"
        {
            return None;
        }
        let index = format!("v{}", self.index.0);
        let mut guard = self.guard.clone();
        if index != start {
            write!(guard, " && {index} == {start}").unwrap();
        }
        if self.limit != end {
            write!(guard, " && {} == {end}", self.limit).unwrap();
        }
        write!(
            guard,
            " && mk_crc64_try_copy({}, {}, {} - {index}, &v{})",
            self.dest.pointer(&index),
            source.pointer(&index),
            self.limit,
            result.0
        )
        .unwrap();
        Some((guard, format!("{index} = {};", self.limit)))
    }

    pub(crate) fn emit(self, kernels: &mut Kernels) -> String {
        let index = format!("v{}", self.index.0);
        let limit = self.limit;
        let (low, high) = if self.descending {
            (&limit, &index)
        } else {
            (&index, &limit)
        };
        let bits = self.dest.elem.bits();
        let source = match self.sources.as_slice() {
            [] => "NULL".to_owned(),
            [one] => one.pointer(low),
            many => {
                // The compound literal lives through the synchronous worker join.
                let pointers = many.iter().map(|s| s.pointer(low)).collect::<Vec<_>>();
                format!("(const uint{bits}_t *[]){{{}}}", pointers.join(", "))
            }
        };
        let name = kernels.register(Kernel {
            bits,
            inputs: self.sources.len(),
            action: self.action,
            captures: self.args.len(),
        });
        let captures = if self.args.is_empty() {
            "NULL".to_owned()
        } else {
            format!("(const uint64_t[]){{{}}}", self.args.join(", "))
        };
        let out = self.dest.pointer(low);
        let guard = self.guard;
        format!("if ({guard} && {name}({out}, {source}, {high} - {low}, {captures})) {index} = {limit};")
    }
}

impl Loop<'_> {
    fn map(
        &self,
        map: &[&Stmt],
        output: &Operand,
        ty: IntTy,
        captures: &mut Vec<String>,
        guard: &mut String,
        mode: Mode,
    ) -> Option<Action> {
        if let [stmt] = map {
            let StmtKind::Let {
                dst,
                rv: Rvalue::Load(_),
            } = &stmt.kind
            else {
                return None;
            };
            return (*output == Operand::Copy(*dst)).then_some(Action::Copy);
        }
        // Only expose a term after its definition in the original traversal.
        // Every accepted operation must be total and feed the final store.
        let mut terms = BTreeMap::new();
        let mut steps = Vec::new();
        let mut guarded_counts = BTreeSet::new();
        let mut input = 0;
        for stmt in map {
            let StmtKind::Let { dst, rv } = &stmt.kind else {
                return None;
            };
            if matches!(rv, Rvalue::Load(_)) {
                terms.insert(*dst, (Term::Input(input), false));
                input += 1;
                continue;
            }
            // An integer complement is a lane-width XOR with all bits set.
            // Reuse the binary path, including its dependency and use checks.
            let mask;
            let (op, lhs, rhs) = match rv {
                Rvalue::Binary { op, lhs, rhs } => (*op, lhs, rhs),
                Rvalue::Unary {
                    op: UnOp::BitNot,
                    arg,
                } if !ty.is_wide() => {
                    let ones = if ty.signed() { -1 } else { ty.max() };
                    mask = Operand::Const(ConstVal::int(ones, ty));
                    (BinOp::BitXor, arg, &mask)
                }
                _ => return None,
            };
            // Source proof replay establishes checked-operation safety for every
            // admitted input. The unsigned carrier and per-step truncation
            // then implement the same value as the ordinary release backend.
            // Checked builds preserve the original first arithmetic fault.
            let operator = match op {
                BinOp::Add if mode == Mode::Release => MapOp::Infix("+"),
                BinOp::Sub if mode == Mode::Release => MapOp::Infix("-"),
                BinOp::Mul if mode == Mode::Release => MapOp::Infix("*"),
                BinOp::AddWrap => MapOp::Infix("+"),
                BinOp::SubWrap => MapOp::Infix("-"),
                BinOp::MulWrap => MapOp::Infix("*"),
                BinOp::BitXor => MapOp::Infix("^"),
                BinOp::BitAnd => MapOp::Infix("&"),
                BinOp::BitOr => MapOp::Infix("|"),
                BinOp::Shr | BinOp::ShlWrap | BinOp::Shl => {
                    if let Operand::Const(c) = rhs {
                        let (amount, IntTy::U32) = c.as_int()? else {
                            return None;
                        };
                        if !(0..i128::from(ty.bits())).contains(&amount) {
                            return None;
                        }
                    }
                    match op {
                        BinOp::Shr if ty.signed() => MapOp::SignedShiftRight,
                        BinOp::Shr => MapOp::Infix(">>"),
                        BinOp::ShlWrap => MapOp::Infix("<<"),
                        BinOp::Shl if mode == Mode::Release => MapOp::Infix("<<"),
                        _ => return None,
                    }
                }
                _ => return None,
            };
            let mut elementwise = false;
            let mut operand = |o: &Operand, t| {
                if let Operand::Copy(id) = o {
                    if let Some((expr, used)) = terms.get_mut(id) {
                        elementwise = true;
                        *used = true;
                        return Some(expr.clone());
                    }
                }
                let expr = self.scalar(o, t)?;
                if matches!(o, Operand::Const(_)) {
                    return Some(Term::Invariant(expr));
                }
                let which = captures.iter().position(|v| *v == expr).unwrap_or_else(|| {
                    captures.push(expr);
                    captures.len() - 1
                });
                Some(Term::Invariant(format!("a{which}")))
            };
            let lhs = operand(lhs, ty)?;
            let mut right = operand(rhs, if op.is_shift() { IntTy::U32 } else { ty })?;
            if let (true, Operand::Copy(id)) = (op.is_shift(), rhs) {
                let Term::Invariant(count) = right else {
                    return None;
                };
                // A foreign call can violate the proved count bound. In checked mode,
                // keep the original iteration and fault order if any capture is out of range.
                if mode == Mode::Checked && guarded_counts.insert(*id) {
                    write!(guard, " && v{} < {}U", id.0, ty.bits()).unwrap();
                }
                right = Term::Invariant(format!("({count} & {}U)", ty.bits() - 1));
            }
            if !elementwise {
                return None;
            }
            terms.insert(*dst, (Term::Result(steps.len()), false));
            steps.push(Step {
                op: operator,
                lhs,
                rhs: right,
            });
        }
        let Operand::Copy(result) = output else {
            return None;
        };
        let (expr, used) = terms.get_mut(result)?;
        *used = true;
        let last = steps.len().checked_sub(1)?;
        (*expr == Term::Result(last) && terms.values().all(|(_, used)| *used))
            .then_some(Action::Map(steps))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn interleaving_tracks_multiply_depth_on_either_operand_and_bounds_code_size() {
        let mut steps = vec![
            Step {
                op: MapOp::Infix("*"),
                lhs: Term::Input(0),
                rhs: Term::Invariant("7".into()),
            };
            4
        ];
        assert!(!interleave(64, &steps));
        steps[1].rhs = Term::Result(0);
        steps[2].lhs = Term::Result(1);
        steps[3].rhs = Term::Result(2);
        assert!(interleave(64, &steps));
        assert!(!interleave(32, &steps));
        steps[2].op = MapOp::Infix("^");
        assert!(!interleave(64, &steps));
        steps[2].op = MapOp::Infix("*");
        steps.resize(64, steps[0].clone());
        assert!(interleave(64, &steps));
        steps.push(steps[0].clone());
        assert!(!interleave(64, &steps));
    }
}
