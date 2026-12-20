//! [0.2] Tasks, cells and the seeded cooperative scheduler (ch. 03 §6.4, ch. 05 §11.8).
//!
//! All tasks run on the interpreter's one OS thread. A task leaves the processor only at a
//! switch point: a blocking intrinsic (`task_join`, `task_park`, the `time` sleeps),
//! `task_yield`, and both ends of a `WithLock`. At a switch point the scheduler picks the
//! next task among the runnable ones with a pseudo-random generator seeded by
//! `--sched-seed`, so a seed fixes the interleaving. A `WithLock` body has no switch point
//! (its effects are within `alloc`), so a lock is never seen held by another task and lock
//! bodies are atomic, as atomic operations are.
//!
//! Time is virtual. A timed wait (a sleep, a park with a deadline) ends only when no task
//! is runnable: the waiter with the earliest deadline then wakes and the clock moves to its
//! deadline. If nothing is runnable and nothing waits on a deadline while the entry task is
//! blocked, the run is a deadlock and ends `inconclusive`.

use crate::exec::{internal, Abort, Event, Frame, Machine, X};
use crate::value::{CellId, Slot, TaskId, Value};
use makoto_core::{FnId, IntTy, LocalId};
use std::collections::BTreeMap;

/// The entry task's id. Spawned tasks are numbered from 2, as in the native runtime.
pub(crate) const MAIN_TASK: TaskId = 1;

/// Tasks alive at once beyond which `Spawn` fails like a refused allocation.
pub(crate) const MAX_LIVE_TASKS: usize = 4096;

/// The `u64::MAX` deadline of the `time` and `net` operations: none.
pub(crate) const NO_DEADLINE: u64 = u64::MAX;

/// Windows services translate Win32 and Winsock errors to Linux errno values.
/// The interpreter must report the same negated values as the native runtime.
#[cfg(any(target_os = "linux", windows))]
pub(crate) mod errno {
    pub const ENOENT: i64 = 2;
    pub const EINVAL: i64 = 22;
    pub const ENOBUFS: i64 = 105;
    pub const ETIMEDOUT: i64 = 110;
    pub const ECANCELED: i64 = 125;
}
#[cfg(not(any(target_os = "linux", windows)))]
pub(crate) mod errno {
    pub const ENOENT: i64 = 2;
    pub const EINVAL: i64 = 22;
    pub const ENOBUFS: i64 = 55;
    pub const ETIMEDOUT: i64 = 60;
    pub const ECANCELED: i64 = 89;
}

/// SplitMix64: small, fast and fully determined by its seed.
#[derive(Clone, Debug)]
pub(crate) struct SplitMix64(u64);

impl SplitMix64 {
    pub(crate) fn new(seed: u64) -> Self {
        SplitMix64(seed)
    }

    pub(crate) fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A value in `0..n` (`n > 0`).
    pub(crate) fn below(&mut self, n: u64) -> u64 {
        // The modulo bias is irrelevant for scheduling.
        self.next() % n
    }
}

/// Why a task cannot run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Wait {
    Ready,
    /// `task_park`, with its absolute deadline (`None` for no deadline).
    Park(Option<u64>),
    /// `os_sleep_ms` / `os_sleep_until`, until the absolute deadline.
    Sleep(u64),
    /// `task_join` of this task.
    Join(TaskId),
}

/// The scheduling state of one task.
#[derive(Clone, Debug)]
pub(crate) struct TaskMeta {
    pub id: TaskId,
    pub wait: Wait,
    /// The destination of the blocking call this task is suspended in.
    pub wake_dst: Option<LocalId>,
    /// The result that call delivers when the task resumes.
    pub wake_value: Option<Value>,
    pub permit: bool,
    pub cancelled: bool,
    pub detached: bool,
    /// The task has returned; `result` holds its value until it is joined.
    pub done: bool,
    pub result: Option<Value>,
}

impl TaskMeta {
    pub(crate) fn new(id: TaskId) -> Self {
        TaskMeta {
            id,
            wait: Wait::Ready,
            wake_dst: None,
            wake_value: None,
            permit: false,
            cancelled: false,
            detached: false,
            done: false,
            result: None,
        }
    }

    pub(crate) fn main() -> Self {
        Self::new(MAIN_TASK)
    }

    /// Make a blocked task runnable, delivering `v` to its suspended call.
    fn wake(&mut self, v: Value) {
        self.wait = Wait::Ready;
        self.wake_value = Some(v);
    }
}

/// A task that is not running now.
struct Parked<'p> {
    meta: TaskMeta,
    frames: Vec<Frame<'p>>,
}

/// A mutex or atomic cell. A mutex's content is absent while it is locked.
#[derive(Clone, Debug)]
pub(crate) struct Cell {
    pub content: Option<Value>,
}

pub(crate) struct Sched<'p> {
    rng: SplitMix64,
    /// Every task but the running one (whose state is `Machine::cur`).
    tasks: BTreeMap<TaskId, Parked<'p>>,
    next_task: TaskId,
    cells: BTreeMap<CellId, Cell>,
    next_cell: CellId,
    /// Tasks spawned in this run.
    pub spawned: u64,
    /// The virtual clock: the latest `os_steady_ms` reading or expired deadline.
    pub now: u64,
}

impl<'p> Sched<'p> {
    pub(crate) fn new(seed: u64) -> Self {
        Sched {
            rng: SplitMix64::new(seed),
            tasks: BTreeMap::new(),
            next_task: MAIN_TASK + 1,
            cells: BTreeMap::new(),
            next_cell: 1,
            spawned: 0,
            now: 0,
        }
    }

    /// Tasks alive besides the running one.
    pub(crate) fn live_tasks(&self) -> usize {
        self.tasks.values().filter(|t| !t.meta.done).count() + 1
    }

    /// Whether any other task exists (a switch can then change the running task).
    pub(crate) fn has_others(&self) -> bool {
        self.tasks.values().any(|t| !t.meta.done)
    }

    /// A new runnable task with its first frame.
    pub(crate) fn spawn(&mut self, frame: Frame<'p>) -> TaskId {
        let id = self.next_task;
        self.next_task += 1;
        self.spawned += 1;
        self.tasks.insert(id, Parked { meta: TaskMeta::new(id), frames: vec![frame] });
        id
    }

    pub(crate) fn meta_mut(&mut self, id: TaskId) -> Option<&mut TaskMeta> {
        self.tasks.get_mut(&id).map(|t| &mut t.meta)
    }

    /// Remove a finished task's record, returning its result.
    pub(crate) fn reap(&mut self, id: TaskId) -> Option<Value> {
        let t = self.tasks.remove(&id)?;
        t.meta.result
    }

    // --- cells

    pub(crate) fn new_cell(&mut self, v: Value) -> CellId {
        let id = self.next_cell;
        self.next_cell += 1;
        self.cells.insert(id, Cell { content: Some(v) });
        id
    }

    pub(crate) fn cell(&mut self, id: CellId) -> X<&mut Cell> {
        match self.cells.get_mut(&id) {
            Some(c) => Ok(c),
            None => internal(format!("no cell {id}")),
        }
    }

    /// Take a cell's content out of the store (consuming the mutex or atomic).
    pub(crate) fn into_inner(&mut self, id: CellId) -> X<Value> {
        match self.cells.remove(&id).and_then(|c| c.content) {
            Some(v) => Ok(v),
            None => internal(format!("cell {id} is consumed or locked")),
        }
    }

    /// Lock a mutex cell: its content, or `None` if another task holds it.
    pub(crate) fn lock(&mut self, id: CellId) -> X<Option<Value>> {
        Ok(self.cell(id)?.content.take())
    }

    pub(crate) fn unlock(&mut self, id: CellId, content: Value) -> X<()> {
        let c = self.cell(id)?;
        if c.content.is_some() {
            return internal(format!("unlock of mutex cell {id}, which is not locked"));
        }
        c.content = Some(content);
        Ok(())
    }
}

impl<'p> Machine<'p> {
    /// Run the entry task (and every task it spawns) to the entry's return.
    pub(crate) fn run_main(&mut self, fid: FnId, params: Vec<Slot<'p>>) -> X<(Value, Vec<Slot<'p>>)> {
        if self.limits.max_call_depth == 0 {
            return Err(Abort::Limit(crate::ResourceLimit::CallDepth(0)));
        }
        let frame = self.enter(fid, params, None)?;
        let mut frames = vec![frame];
        self.cur = TaskMeta::main();
        loop {
            match self.run_frames(&mut frames)? {
                Event::Returned(v, finals) => {
                    if self.cur.id == MAIN_TASK {
                        // The entry's return ends the execution; other tasks are discarded.
                        return Ok((v, finals));
                    }
                    self.finish_task(v);
                    frames = self.reschedule(None)?;
                }
                Event::Switch => frames = self.reschedule(Some(frames))?,
            }
        }
    }

    /// The running task returned `v`: keep it for a joiner, or discard it if detached.
    fn finish_task(&mut self, v: Value) {
        let mut meta = std::mem::replace(&mut self.cur, TaskMeta::new(0));
        meta.done = true;
        let joiner = self.sched.tasks.values_mut().find(|t| t.meta.wait == Wait::Join(meta.id)).map(|t| t.meta.id);
        match joiner {
            Some(j) => {
                if let Some(t) = self.sched.meta_mut(j) {
                    t.wake(v);
                }
            }
            None if meta.detached => {}
            None => {
                meta.result = Some(v);
                self.sched.tasks.insert(meta.id, Parked { meta, frames: Vec::new() });
            }
        }
    }

    /// At a switch point: park the running task (if `frames` is given), pick the next one
    /// and return its frames.
    fn reschedule(&mut self, frames: Option<Vec<Frame<'p>>>) -> X<Vec<Frame<'p>>> {
        // Fast path: the running task is alone and runnable.
        let frames = match frames {
            Some(frames) if self.cur.wait == Wait::Ready && !self.sched.has_others() => return Ok(frames),
            other => other,
        };
        if let Some(frames) = frames {
            let meta = std::mem::replace(&mut self.cur, TaskMeta::new(0));
            self.sched.tasks.insert(meta.id, Parked { meta, frames });
        }
        let ready: Vec<TaskId> =
            self.sched.tasks.values().filter(|t| !t.meta.done && t.meta.wait == Wait::Ready).map(|t| t.meta.id).collect();
        let next = if ready.is_empty() {
            self.expire_earliest()?
        } else if ready.len() == 1 {
            ready[0]
        } else {
            ready[self.sched.rng.below(ready.len() as u64) as usize]
        };
        let Some(Parked { mut meta, mut frames }) = self.sched.tasks.remove(&next) else {
            return internal("the scheduler picked a missing task");
        };
        if let Some(v) = meta.wake_value.take() {
            if let Some(d) = meta.wake_dst.take() {
                match frames.last_mut() {
                    Some(fr) => fr.slots[d.index()] = Slot::Val(v),
                    None => return internal("a suspended task without frames"),
                }
            }
        }
        meta.wake_dst = None;
        self.cur = meta;
        Ok(frames)
    }

    /// No task is runnable: wake the timed waiter with the earliest deadline (lowest id on a
    /// tie), or report the deadlock.
    fn expire_earliest(&mut self) -> X<TaskId> {
        let earliest = self
            .sched
            .tasks
            .values()
            .filter_map(|t| match t.meta.wait {
                Wait::Park(Some(d)) | Wait::Sleep(d) if !t.meta.done && d != NO_DEADLINE => Some((d, t.meta.id)),
                _ => None,
            })
            .min();
        let Some((deadline, id)) = earliest else {
            let blocked: Vec<String> = self
                .sched
                .tasks
                .values()
                .filter(|t| !t.meta.done)
                .map(|t| format!("task {} {}", t.meta.id, describe(t.meta.wait)))
                .collect();
            return Err(Abort::Inconclusive(format!("deadlock: no runnable task ({})", blocked.join(", "))));
        };
        self.sched.now = self.sched.now.max(deadline);
        let Some(meta) = self.sched.meta_mut(id) else { return internal("a timed waiter vanished") };
        let v = match meta.wait {
            Wait::Park(_) => -errno::ETIMEDOUT,
            _ => 0,
        };
        meta.wake(Value::Int(i128::from(v), IntTy::I64));
        Ok(id)
    }
}

fn describe(w: Wait) -> String {
    match w {
        Wait::Ready => "is runnable".into(),
        Wait::Park(_) => "is parked".into(),
        Wait::Sleep(d) => format!("sleeps until {d}"),
        Wait::Join(t) => format!("joins task {t}"),
    }
}
