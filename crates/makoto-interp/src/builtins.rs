//! [0.2] The intrinsics that act on bound parameter slots: byte output, the heap operations
//! (ch. 01 §8.9), the task, lock and atomic operations (§8.12), and the host operations the
//! interpreter answers from its world file (D-197). `fs`, `net` and the cryptographic host
//! operations are refused: such tests run native.
//!
//! An intrinsic called outside its precondition (its trusted contract, ch. 03 §6.2) has no
//! defined result. With contract checking the precondition check has already recorded the
//! violation; the run then ends `inconclusive`.

use crate::exec::{elements, elements_mut, internal, Abort, Frame, Machine, X};
use crate::sched::{errno, Wait, NO_DEADLINE};
use crate::value::{arith, arith_wide, Slot, Value};
use makoto_core::*;
use std::sync::Arc;

/// How an intrinsic call ended.
pub(crate) enum Outcome {
    /// It completed with this result.
    Done(Value),
    /// It completed with this result at a switch point.
    Switch(Value),
    /// The running task is blocked in it; the scheduler delivers its result on wake-up.
    Blocked,
}

/// Selected console operations and `os_wipe`, executed on their arguments without binding
/// parameters (`print_str` carries a literal, not a typed argument).
pub(crate) fn is_direct_intrinsic(i: Intrinsic) -> bool {
    matches!(
        i,
        Intrinsic::PrintInt
            | Intrinsic::PrintUint
            | Intrinsic::PrintBigInt
            | Intrinsic::PrintBigUint
            | Intrinsic::PrintBool
            | Intrinsic::PrintStr
            | Intrinsic::Println
            | Intrinsic::ReadByte
            | Intrinsic::Host(HostOp::Wipe)
    )
}

/// Byte budget of the native `mk_vec_grow` helper, before division by element size.
const RESERVE_LIMIT: u64 = 1 << 62;

fn breach<T>(what: impl Into<String>) -> X<T> {
    Err(Abort::Inconclusive(format!("intrinsic precondition violated: {}", what.into())))
}

fn val<'a>(params: &'a [Slot], k: usize) -> X<&'a Value> {
    match params.get(k).and_then(Slot::value) {
        Some(v) => Ok(v),
        None => internal(format!("intrinsic parameter {k} has no value")),
    }
}

fn val_mut<'a>(params: &'a mut [Slot], k: usize) -> X<&'a mut Value> {
    match params.get_mut(k).and_then(Slot::value_mut) {
        Some(v) => Ok(v),
        None => internal(format!("intrinsic parameter {k} has no value")),
    }
}

fn take(params: &mut [Slot], k: usize) -> X<Value> {
    match params.get_mut(k).and_then(Slot::take_value) {
        Some(v) => Ok(v),
        None => internal(format!("intrinsic parameter {k} has no value")),
    }
}

fn u64_of(v: &Value) -> X<u64> {
    match v {
        Value::Int(x, _) => u64::try_from(*x).or_else(|_| internal("a negative count")),
        _ => internal("an integer parameter is not an integer"),
    }
}

fn bytes_of(v: &Value) -> X<Vec<u8>> {
    let Some(xs) = elements(v) else { return internal("a byte slice parameter is not a sequence") };
    xs.iter()
        .map(|x| match x {
            Value::Int(b, IntTy::U8) => Ok(*b as u8),
            _ => internal("a byte slice holds a non-byte"),
        })
        .collect()
}

/// Write `data` at the start of a byte buffer.
fn fill(buf: &mut Value, data: &[u8]) -> X<()> {
    let Some(xs) = elements_mut(buf) else { return internal("a byte buffer parameter is not a sequence") };
    if data.len() > xs.len() {
        return internal("a write beyond a byte buffer");
    }
    for (x, b) in xs.iter_mut().zip(data) {
        *x = Value::Int(i128::from(*b), IntTy::U8);
    }
    Ok(())
}

fn task_of(v: &Value) -> X<u64> {
    match v {
        Value::Task(t) => Ok(*t),
        _ => internal("a task parameter is not a task"),
    }
}

fn cell_of(v: &Value) -> X<u64> {
    match v {
        Value::Mutex(c) | Value::Atomic(c) => Ok(*c),
        _ => internal("a cell parameter is not a mutex or atomic"),
    }
}

/// The `Vec` behind a `&mut Vec<T>` parameter: its elements and capacity.
fn vec_mut(v: &mut Value) -> X<(&mut Vec<Value>, &mut u64)> {
    match v {
        Value::Vec(xs, cap) => Ok((xs, cap)),
        _ => internal("a Vec parameter is not a Vec"),
    }
}

impl<'p> Machine<'p> {
    pub(crate) fn builtin(&mut self, _fr: &mut Frame<'p>, _s: &Stmt, target: &Func, i: Intrinsic, params: &mut [Slot]) -> X<Outcome> {
        match i {
            Intrinsic::PrintBytes | Intrinsic::EprintBytes => {
                let b = bytes_of(val(params, 0)?)?;
                if i == Intrinsic::PrintBytes {
                    self.emit(&b)?;
                } else {
                    self.emit_err(&b)?;
                }
                Ok(Outcome::Done(Value::Unit))
            }
            Intrinsic::Heap(op) => self.heap(op, target, params).map(Outcome::Done),
            Intrinsic::Sync(op) => self.sync(op, params),
            Intrinsic::Host(op) => {
                let ret = match &target.ret {
                    Ty::Int(t) => *t,
                    _ => IntTy::I64,
                };
                self.host(op, params, ret)
            }
            _ => internal(format!("intrinsic {i:?} is a console intrinsic")),
        }
    }

    fn heap(&mut self, op: HeapOp, target: &Func, params: &mut [Slot]) -> X<Value> {
        Ok(match op {
            HeapOp::VecEnvCopy => {
                let (data, cap) = vec_mut(val_mut(params, 0)?)?;
                let mut n = 0usize;
                for (key, value) in &self.world.env {
                    if key.is_empty() || key.contains(&0) || key.contains(&b'=') || value.contains(&0) {
                        return Ok(Value::Int(-i128::from(errno::EINVAL), IntTy::I64));
                    }
                    let Some(size) = n.checked_add(key.len()).and_then(|s| s.checked_add(value.len()))
                        .and_then(|s| s.checked_add(2)).filter(|s| *s <= i64::MAX as usize) else {
                        return Ok(Value::Int(-i128::from(errno::EINVAL), IntTy::I64));
                    };
                    n = size;
                }
                if n as u64 <= *cap {
                    data.clear();
                    for (key, value) in &self.world.env {
                        let bytes = key.iter().copied().chain([b'=']).chain(value.iter().copied()).chain([0]);
                        data.extend(bytes.map(|b| Value::Int(i128::from(b), IntTy::U8)));
                    }
                }
                Value::Int(n as i128, IntTy::I64)
            }
            HeapOp::EnvLookup => {
                let data = bytes_of(val(params, 0)?)?;
                let name = bytes_of(val(params, 1)?)?;
                let out = val_mut(params, 2)?;
                let status = if name.is_empty() || name.contains(&b'=') || name.contains(&0) {
                    -errno::EINVAL
                } else if let Some(value) = data.split_inclusive(|b| *b == 0).find_map(|entry| {
                    entry.strip_suffix(&[0])?.strip_prefix(name.as_slice())?.strip_prefix(b"=")
                }) {
                    let cap = elements(out).map_or(0, Vec::len);
                    fill(out, &value[..value.len().min(cap)])?;
                    value.len() as i64
                } else {
                    -errno::ENOENT
                };
                Value::Int(i128::from(status), IntTy::I64)
            }
            HeapOp::VecNew => Value::Vec(Vec::new(), 0),
            HeapOp::VecTryReserve => {
                let vector = &target.locals[target.params[0].local.index()].ty;
                let Ty::Vec(element) = vector.base(self.p) else {
                    return internal("vec_try_reserve expects a vector");
                };
                let stride = self.layouts.stride(self.p, element);
                let n = u64_of(val(params, 1)?)?;
                let (len, cap) = {
                    let (xs, cap) = vec_mut(val_mut(params, 0)?)?;
                    (xs.len() as u64, *cap)
                };
                // A size refusal must not consume an allocation-oracle answer.
                let limit = stride.map_or(0, |bytes| RESERVE_LIMIT / bytes);
                let ok = match len.checked_add(n) {
                    Some(want) if want <= cap => true,
                    Some(want) if want <= limit => {
                        // The native growth policy (`mk_vec_grow`): double, or exactly the
                        // request when doubling is not enough.
                        if self.allocate() {
                            let next = if cap <= limit / 2 && cap * 2 > want { cap * 2 } else { want };
                            *vec_mut(val_mut(params, 0)?)?.1 = next;
                            true
                        } else {
                            false
                        }
                    }
                    _ => false,
                };
                Value::Bool(ok)
            }
            HeapOp::VecPush => {
                let x = take(params, 1)?;
                let (xs, cap) = vec_mut(val_mut(params, 0)?)?;
                if xs.len() as u64 >= *cap {
                    return breach("vec_push requires len < cap");
                }
                xs.push(x);
                Value::Unit
            }
            HeapOp::VecPop => {
                let (xs, _) = vec_mut(val_mut(params, 0)?)?;
                Value::Option(xs.pop().map(Box::new))
            }
            HeapOp::VecInsert => {
                let i = u64_of(val(params, 1)?)? as usize;
                let x = take(params, 2)?;
                let (xs, cap) = vec_mut(val_mut(params, 0)?)?;
                if i > xs.len() || xs.len() as u64 >= *cap {
                    return breach("vec_insert requires i <= len < cap");
                }
                xs.insert(i, x);
                Value::Unit
            }
            HeapOp::VecRemove | HeapOp::VecSwapRemove => {
                let i = u64_of(val(params, 1)?)? as usize;
                let (xs, _) = vec_mut(val_mut(params, 0)?)?;
                if i >= xs.len() {
                    return breach(format!("{} requires i < len", op.name()));
                }
                if op == HeapOp::VecRemove {
                    xs.remove(i)
                } else {
                    xs.swap_remove(i)
                }
            }
            HeapOp::VecTruncate => {
                let n = u64_of(val(params, 1)?)?;
                let (xs, _) = vec_mut(val_mut(params, 0)?)?;
                xs.truncate(usize::try_from(n).unwrap_or(usize::MAX));
                Value::Unit
            }
            HeapOp::VecExtendFromSlice => {
                let s = match elements(val(params, 1)?) {
                    Some(s) => s.clone(),
                    None => return internal("vec_extend_from_slice: the slice is not a sequence"),
                };
                let (xs, cap) = vec_mut(val_mut(params, 0)?)?;
                if (xs.len() + s.len()) as u64 > *cap {
                    return breach("vec_extend_from_slice requires len + s.len() <= cap");
                }
                xs.extend(s);
                Value::Unit
            }
            HeapOp::VecReverse => {
                match elements_mut(val_mut(params, 0)?) {
                    Some(xs) => xs.reverse(),
                    None => return internal("vec_reverse: not a sequence"),
                }
                Value::Unit
            }
            HeapOp::VecCapacity => match val(params, 0)? {
                Value::Vec(_, cap) => Value::Int(i128::from(*cap), IntTy::Usize),
                _ => return internal("vec_capacity: not a Vec"),
            },
            HeapOp::SliceSwap => {
                let i = u64_of(val(params, 1)?)? as usize;
                let j = u64_of(val(params, 2)?)? as usize;
                let Some(xs) = elements_mut(val_mut(params, 0)?) else { return internal("slice_swap: not a sequence") };
                if i >= xs.len() || j >= xs.len() {
                    return breach("slice_swap requires i, j < len");
                }
                xs.swap(i, j);
                Value::Unit
            }
            HeapOp::BoxTryNew | HeapOp::SharedTryNew => {
                let x = take(params, 0)?;
                if self.allocate() {
                    let v = if op == HeapOp::BoxTryNew { Value::Box(Box::new(x)) } else { Value::Shared(Arc::new(x)) };
                    Value::Option(Some(Box::new(v)))
                } else {
                    // The payload is dropped.
                    Value::Option(None)
                }
            }
            HeapOp::SharedClone => match val(params, 0)? {
                v @ Value::Shared(_) => v.clone(),
                _ => return internal("shared_clone: not a Shared"),
            },
            HeapOp::MemReplace => {
                let x = take(params, 1)?;
                std::mem::replace(val_mut(params, 0)?, x)
            }
            HeapOp::MemSwap => {
                let b = take(params, 1)?;
                let a = std::mem::replace(val_mut(params, 0)?, b);
                params[1] = Slot::Val(a);
                Value::Unit
            }
        })
    }

    fn sync(&mut self, op: SyncOp, params: &mut [Slot]) -> X<Outcome> {
        let i64v = |x: i64| Value::Int(i128::from(x), IntTy::I64);
        let done = |v: Value| Ok(Outcome::Done(v));
        match op {
            SyncOp::TaskJoin => {
                let t = task_of(&take(params, 0)?)?;
                let finished = match self.sched.meta_mut(t) {
                    Some(m) => m.done,
                    None => return internal(format!("task_join of unknown task {t}")),
                };
                if finished {
                    match self.sched.reap(t) {
                        Some(v) => Ok(Outcome::Switch(v)),
                        None => internal(format!("task {t} finished without a result")),
                    }
                } else {
                    self.cur.wait = Wait::Join(t);
                    Ok(Outcome::Blocked)
                }
            }
            SyncOp::TaskDetach => {
                let t = task_of(&take(params, 0)?)?;
                match self.sched.meta_mut(t) {
                    Some(m) if m.done => {
                        self.sched.reap(t);
                    }
                    Some(m) => m.detached = true,
                    None => return internal(format!("task_detach of unknown task {t}")),
                }
                done(Value::Unit)
            }
            SyncOp::TaskCancel => {
                let t = task_of(val(params, 0)?)?;
                if let Some(m) = self.sched.meta_mut(t) {
                    m.cancelled = true;
                    if matches!(m.wait, Wait::Park(_) | Wait::Sleep(_)) {
                        m.wait = Wait::Ready;
                        m.wake_value = Some(i64v(-errno::ECANCELED));
                    }
                }
                done(Value::Unit)
            }
            SyncOp::TaskYield => Ok(Outcome::Switch(Value::Unit)),
            SyncOp::TaskPark => {
                let deadline = u64_of(val(params, 0)?)?;
                if self.cur.cancelled {
                    return Ok(Outcome::Switch(i64v(-errno::ECANCELED)));
                }
                if self.cur.permit {
                    self.cur.permit = false;
                    return Ok(Outcome::Switch(i64v(0)));
                }
                if deadline != NO_DEADLINE && deadline <= self.sched.now {
                    return Ok(Outcome::Switch(i64v(-errno::ETIMEDOUT)));
                }
                self.cur.wait = Wait::Park((deadline != NO_DEADLINE).then_some(deadline));
                Ok(Outcome::Blocked)
            }
            SyncOp::TaskUnpark => {
                let t = u64_of(val(params, 0)?)?;
                if t == self.cur.id {
                    self.cur.permit = true;
                } else if let Some(m) = self.sched.meta_mut(t) {
                    if !m.done {
                        if matches!(m.wait, Wait::Park(_)) {
                            m.wait = Wait::Ready;
                            m.wake_value = Some(i64v(0));
                        } else {
                            m.permit = true;
                        }
                    }
                }
                done(Value::Unit)
            }
            SyncOp::TaskCurrent => done(Value::Int(i128::from(self.cur.id), IntTy::U64)),
            SyncOp::TaskId => done(Value::Int(i128::from(task_of(val(params, 0)?)?), IntTy::U64)),
            SyncOp::RuntimeWorkers => done(Value::Int(1, IntTy::U32)),
            SyncOp::MutexNew => {
                let x = take(params, 0)?;
                done(Value::Mutex(self.sched.new_cell(x)))
            }
            SyncOp::AtomicNew => {
                let x = take(params, 0)?;
                done(Value::Atomic(self.sched.new_cell(x)))
            }
            SyncOp::MutexIntoInner | SyncOp::AtomicIntoInner => {
                let c = cell_of(&take(params, 0)?)?;
                done(self.sched.into_inner(c)?)
            }
            SyncOp::AtomicLoad => {
                let c = cell_of(val(params, 0)?)?;
                match &self.sched.cell(c)?.content {
                    Some(v) => done(v.clone()),
                    None => internal("an atomic cell without content"),
                }
            }
            SyncOp::AtomicStore | SyncOp::AtomicSwap => {
                let c = cell_of(val(params, 0)?)?;
                let x = take(params, 1)?;
                let old = self.sched.cell(c)?.content.replace(x);
                match old {
                    Some(v) if op == SyncOp::AtomicSwap => done(v),
                    Some(_) => done(Value::Unit),
                    None => internal("an atomic cell without content"),
                }
            }
            SyncOp::AtomicCompareExchange => {
                let c = cell_of(val(params, 0)?)?;
                let expected = take(params, 1)?;
                let new = take(params, 2)?;
                let cell = self.sched.cell(c)?;
                let Some(prev) = cell.content.clone() else { return internal("an atomic cell without content") };
                if prev == expected {
                    cell.content = Some(new);
                }
                done(prev)
            }
            SyncOp::AtomicFetchAddWrap => {
                let c = cell_of(val(params, 0)?)?;
                let x = take(params, 1)?;
                let cell = self.sched.cell(c)?;
                let Some(prev) = cell.content.clone() else { return internal("an atomic cell without content") };
                let sum = match (&prev, &x) {
                    (Value::Int(a, t), Value::Int(b, _)) if !t.is_wide() => {
                        arith(BinOp::AddWrap, *t, *a, *b).map(|r| Value::Int(r, *t))
                    }
                    _ => match (prev.as_big(), x.as_big()) {
                        (Some((a, t)), Some((b, _))) => arith_wide(BinOp::AddWrap, t, &a, &b).map(|r| Value::int_big(r, t)),
                        _ => return internal("atomic_fetch_add_wrap on a non-integer"),
                    },
                };
                match sum {
                    Ok(v) => cell.content = Some(v),
                    Err(_) => return internal("a wrapping add faulted"),
                }
                done(prev)
            }
        }
    }

    /// The next number of a world sequence, or the end of the run.
    fn world_next(&mut self, which: &str) -> X<i64> {
        let (seq, pos) = match which {
            "steady_ms" => (&self.world.steady_ms, &mut self.world_pos.steady),
            _ => (&self.world.unix_ms, &mut self.world_pos.unix),
        };
        match seq.get(*pos) {
            Some(v) => {
                *pos += 1;
                Ok(*v)
            }
            None => Err(Abort::Inconclusive(format!("the world's `{which}` sequence is exhausted"))),
        }
    }

    fn host(&mut self, op: HostOp, params: &mut [Slot], ret: IntTy) -> X<Outcome> {
        let int = |x: i64| Value::Int(i128::from(x), ret);
        match op {
            HostOp::Arg => {
                let i = u64_of(val(params, 0)?)?;
                let Some(arg) = usize::try_from(i).ok().and_then(|i| self.world.args.get(i)).cloned() else {
                    return Ok(Outcome::Done(int(-errno::ENOENT)));
                };
                let out = val_mut(params, 1)?;
                if elements(out).map_or(0, Vec::len) < arg.len() {
                    return Ok(Outcome::Done(int(-errno::ENOBUFS)));
                }
                fill(out, &arg)?;
                Ok(Outcome::Done(int(arg.len() as i64)))
            }
            HostOp::EnvGet => {
                let name = bytes_of(val(params, 0)?)?;
                if name.is_empty() || name.contains(&b'=') || name.contains(&0) {
                    return Ok(Outcome::Done(int(-errno::EINVAL)));
                }
                let Some(value) = self.world.env.get(&name).cloned() else {
                    return Ok(Outcome::Done(int(-errno::ENOENT)));
                };
                let out = val_mut(params, 1)?;
                let cap = elements(out).map_or(0, Vec::len);
                fill(out, &value[..value.len().min(cap)])?;
                Ok(Outcome::Done(int(value.len() as i64)))
            }
            HostOp::SteadyMs | HostOp::SteadyNs => {
                let v = self.world_next("steady_ms")?;
                self.sched.now = self.sched.now.max(v as u64);
                let result = if op == HostOp::SteadyNs { v.checked_mul(1_000_000).unwrap_or(-34) } else { v };
                Ok(Outcome::Done(int(result)))
            }
            HostOp::UnixMs => Ok(Outcome::Done(int(self.world_next("unix_ms")?))),
            HostOp::UnixSeconds => Ok(Outcome::Done(int(self.world_next("unix_ms")?.div_euclid(1000)))),
            HostOp::Sleep | HostOp::SleepUntil => {
                let n = u64_of(val(params, 0)?)?;
                let deadline = if op == HostOp::Sleep { self.sched.now.saturating_add(n) } else { n };
                if self.cur.cancelled {
                    return Ok(Outcome::Switch(int(-errno::ECANCELED)));
                }
                if deadline <= self.sched.now {
                    return Ok(Outcome::Switch(int(0)));
                }
                self.cur.wait = Wait::Sleep(deadline);
                Ok(Outcome::Blocked)
            }
            HostOp::Random => {
                let n = u64_of(val(params, 1)?)?;
                let cap = elements(val(params, 0)?).map_or(0, Vec::len) as u64;
                if n > cap {
                    return Ok(Outcome::Done(int(-errno::EINVAL)));
                }
                let start = self.world_pos.random;
                let end = start.saturating_add(n as usize);
                let Some(bytes) = self.world.random.get(start..end).map(<[u8]>::to_vec) else {
                    return Err(Abort::Inconclusive("the world's `random_hex` bytes are exhausted".into()));
                };
                self.world_pos.random = end;
                fill(val_mut(params, 0)?, &bytes)?;
                Ok(Outcome::Done(int(0)))
            }
            // `fs`, `net` and the cryptographic operations (D-197), and process hardening
            // (`env`, D-206): a test world has no process attributes to change.
            _ => Err(Abort::Io(std::io::Error::other(format!("{} requires checked native execution", op.name())))),
        }
    }
}
