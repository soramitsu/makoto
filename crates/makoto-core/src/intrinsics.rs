//! [0.2] The polymorphic intrinsic families: heap operations (`kotowari/01-language.md` §8.9)
//! and task, lock and atomic operations (§8.12).
//!
//! Each operation is a family of Core records. One `Func` record exists per instantiation
//! that the program uses, in module `@builtin`, named by its source name followed by the
//! canonical type arguments ([`crate::names::instance_name`], for example
//! `vec_try_reserve<u8>`), with the parameters and result of [`HeapOp::signature`] or
//! [`SyncOp::signature`] at that instantiation and its trusted contract from
//! `std::intrinsics` as `Intrinsic`-origin clauses (ch. 03 §6.2, D-181). The C entry points
//! of the runtime are named `mk_*` (plan §1.7).
//!
//! This module only names the operations and states their schemas. Building records,
//! checking them (validator `E0925`) and giving them meaning are the business of the front
//! end, the validator and the consumers.

use crate::{Effect, IntTy, ParamMode, Ty};
use serde::{Deserialize, Serialize};

/// One formal parameter of an intrinsic instantiation. `name` is the source name of the
/// record's parameter local (`LocalOrigin::Source { name, shadow: 0 }`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntrinsicParam {
    pub name: &'static str,
    pub mode: ParamMode,
    /// For a reference parameter, the referent type.
    pub ty: Ty,
}

/// The signature of one instantiation of a polymorphic intrinsic.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntrinsicSig {
    pub params: Vec<IntrinsicParam>,
    pub ret: Ty,
}

fn p(name: &'static str, mode: ParamMode, ty: Ty) -> IntrinsicParam {
    IntrinsicParam { name, mode, ty }
}

fn val(name: &'static str, ty: Ty) -> IntrinsicParam {
    p(name, ParamMode::Value, ty)
}

fn shared(name: &'static str, ty: Ty) -> IntrinsicParam {
    p(name, ParamMode::Ref, ty)
}

fn excl(name: &'static str, ty: Ty) -> IntrinsicParam {
    p(name, ParamMode::RefMut, ty)
}

fn bx(t: &Ty) -> Box<Ty> {
    Box::new(t.clone())
}

fn usize_ty() -> Ty {
    Ty::Int(IntTy::Usize)
}

fn u64_ty() -> Ty {
    Ty::Int(IntTy::U64)
}

macro_rules! intrinsic_family {
    ($(#[$doc:meta])* $ty:ident { $( $(#[$m:meta])* $id:ident => $name:literal, )+ }) => {
        $(#[$doc])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
        pub enum $ty { $( $(#[$m])* $id, )+ }

        impl $ty {
            /// Every operation, in declaration order.
            pub const ALL: &'static [$ty] = &[ $( Self::$id, )+ ];

            /// The operation with this source name.
            pub fn named(name: &str) -> Option<Self> {
                match name { $( $name => Some(Self::$id), )+ _ => None }
            }

            /// The source name, which is also the record name without its type arguments.
            pub fn name(self) -> &'static str {
                match self { $( Self::$id => $name, )+ }
            }
        }
    };
}

intrinsic_family! {
    /// [0.2] Heap operations (`kotowari/01-language.md` §8.9). The environment byte operations have
    /// fixed types. Other operations take one executable type argument `T`.
    HeapOp {
        /// `vec_new<T>() -> Vec<T>`: empty, `cap = 0`.
        VecNew => "vec_new",
        /// `vec_try_reserve<T>(v: &mut Vec<T>, n: usize) -> bool` (`alloc`).
        VecTryReserve => "vec_try_reserve",
        /// `vec_push<T>(v: &mut Vec<T>, x: T)`: requires `len < cap`.
        VecPush => "vec_push",
        /// `vec_pop<T>(v: &mut Vec<T>) -> Option<T>`.
        VecPop => "vec_pop",
        /// `vec_insert<T>(v: &mut Vec<T>, i: usize, x: T)`: requires `i ≤ len < cap`.
        VecInsert => "vec_insert",
        /// `vec_remove<T>(v: &mut Vec<T>, i: usize) -> T`: requires `i < len`.
        VecRemove => "vec_remove",
        /// `vec_swap_remove<T>(v: &mut Vec<T>, i: usize) -> T`: requires `i < len`.
        VecSwapRemove => "vec_swap_remove",
        /// `vec_truncate<T>(v: &mut Vec<T>, n: usize)`.
        VecTruncate => "vec_truncate",
        /// `vec_extend_from_slice<T: Copy>(v: &mut Vec<T>, s: &[T])`: requires
        /// `len + s.len() ≤ cap`.
        VecExtendFromSlice => "vec_extend_from_slice",
        /// `vec_reverse<T>(v: &mut [T])`.
        VecReverse => "vec_reverse",
        /// `vec_capacity<T>(v: &Vec<T>) -> usize`.
        VecCapacity => "vec_capacity",
        /// `slice_swap<T>(s: &mut [T], i: usize, j: usize)`: requires `i, j < len`.
        SliceSwap => "slice_swap",
        /// `box_try_new<T>(x: T) -> Option<Box<T>>` (`alloc`).
        BoxTryNew => "box_try_new",
        /// `shared_try_new<T>(x: T) -> Option<Shared<T>>` (`alloc`).
        SharedTryNew => "shared_try_new",
        /// `shared_clone<T>(s: &Shared<T>) -> Shared<T>`: no allocation.
        SharedClone => "shared_clone",
        /// `mem_replace<T>(p: &mut T, x: T) -> T`.
        MemReplace => "mem_replace",
        /// `mem_swap<T>(a: &mut T, b: &mut T)`.
        MemSwap => "mem_swap",
        /// Size or copy the read-only environment into existing capacity.
        VecEnvCopy => "vec_env_copy",
        /// Pure lookup on the byte snapshot, with a bounded output loan.
        EnvLookup => "env_lookup",
    }
}

impl HeapOp {
    /// The number of type arguments of an instantiation.
    pub fn type_params(self) -> usize {
        match self {
            Self::VecEnvCopy | Self::EnvLookup => 0,
            _ => 1,
        }
    }

    /// Whether the type argument must be Copy (`vec_extend_from_slice<T: Copy>`).
    pub fn requires_copy(self) -> bool {
        self == HeapOp::VecExtendFromSlice
    }

    /// Allocation requires `alloc` and environment capture requires `env`.
    /// Lookup on captured bytes and other nonallocating operations are pure.
    pub fn effect(self) -> Option<Effect> {
        match self {
            HeapOp::VecTryReserve | HeapOp::BoxTryNew | HeapOp::SharedTryNew => Some(Effect::Alloc),
            HeapOp::VecEnvCopy => Some(Effect::Env),
            HeapOp::EnvLookup
            | HeapOp::VecNew
            | HeapOp::VecPush
            | HeapOp::VecPop
            | HeapOp::VecInsert
            | HeapOp::VecRemove
            | HeapOp::VecSwapRemove
            | HeapOp::VecTruncate
            | HeapOp::VecExtendFromSlice
            | HeapOp::VecReverse
            | HeapOp::VecCapacity
            | HeapOp::SliceSwap
            | HeapOp::SharedClone
            | HeapOp::MemReplace
            | HeapOp::MemSwap => None,
        }
    }

    /// The signature at the type arguments `args` (ch. 01 §8.9), or `None` when `args` has
    /// the wrong length. Whether the arguments are admissible (executable, Copy where
    /// required) is checked by the validator, not here.
    pub fn signature(self, args: &[Ty]) -> Option<IntrinsicSig> {
        if self.type_params() == 0 {
            if !args.is_empty() {
                return None;
            }
            let byte = Ty::Int(IntTy::U8);
            let bytes = Ty::Slice(bx(&byte));
            let params = match self {
                Self::VecEnvCopy => vec![excl("data", Ty::Vec(bx(&byte)))],
                Self::EnvLookup => vec![shared("data", bytes.clone()), shared("name", bytes.clone()), excl("out", bytes)],
                _ => return None,
            };
            return Some(IntrinsicSig { params, ret: Ty::Int(IntTy::I64) });
        }
        let [t] = args else { return None };
        let vec = Ty::Vec(bx(t));
        let (params, ret) = match self {
            HeapOp::VecEnvCopy | HeapOp::EnvLookup => return None,
            HeapOp::VecNew => (vec![], vec.clone()),
            HeapOp::VecTryReserve => (vec![excl("v", vec.clone()), val("n", usize_ty())], Ty::Bool),
            HeapOp::VecPush => (vec![excl("v", vec.clone()), val("x", t.clone())], Ty::Unit),
            HeapOp::VecPop => (vec![excl("v", vec.clone())], Ty::Option(bx(t))),
            HeapOp::VecInsert => {
                (vec![excl("v", vec.clone()), val("i", usize_ty()), val("x", t.clone())], Ty::Unit)
            }
            HeapOp::VecRemove | HeapOp::VecSwapRemove => {
                (vec![excl("v", vec.clone()), val("i", usize_ty())], t.clone())
            }
            HeapOp::VecTruncate => (vec![excl("v", vec.clone()), val("n", usize_ty())], Ty::Unit),
            HeapOp::VecExtendFromSlice => {
                (vec![excl("v", vec.clone()), shared("s", Ty::Slice(bx(t)))], Ty::Unit)
            }
            HeapOp::VecReverse => (vec![excl("v", Ty::Slice(bx(t)))], Ty::Unit),
            HeapOp::VecCapacity => (vec![shared("v", vec.clone())], usize_ty()),
            HeapOp::SliceSwap => {
                (vec![excl("s", Ty::Slice(bx(t))), val("i", usize_ty()), val("j", usize_ty())], Ty::Unit)
            }
            HeapOp::BoxTryNew => (vec![val("x", t.clone())], Ty::Option(Box::new(Ty::Box(bx(t))))),
            HeapOp::SharedTryNew => (vec![val("x", t.clone())], Ty::Option(Box::new(Ty::Shared(bx(t))))),
            HeapOp::SharedClone => (vec![shared("s", Ty::Shared(bx(t)))], Ty::Shared(bx(t))),
            HeapOp::MemReplace => (vec![excl("p", t.clone()), val("x", t.clone())], t.clone()),
            HeapOp::MemSwap => (vec![excl("a", t.clone()), excl("b", t.clone())], Ty::Unit),
        };
        Some(IntrinsicSig { params, ret })
    }
}

intrinsic_family! {
    /// [0.2] Task, lock and atomic operations (`kotowari/01-language.md` §8.12). The task
    /// operations on a handle take the task's result type `R` as their type argument, the
    /// lock and atomic operations the content type `T`; the others take none.
    SyncOp {
        /// `task_join<R>(t: Task<R>) -> R`: consumes `t`.
        TaskJoin => "task_join",
        /// `task_detach<R>(t: Task<R>)`: consumes `t`; requires `R` affine.
        TaskDetach => "task_detach",
        /// `task_cancel<R>(t: &Task<R>)`.
        TaskCancel => "task_cancel",
        /// `task_yield()`.
        TaskYield => "task_yield",
        /// `task_park(deadline_ms: u64) -> i64`: 0 when unparked, `-ETIMEDOUT`, `-ECANCELED`.
        TaskPark => "task_park",
        /// `task_unpark(id: u64)`: a permit is kept if the target is not parked.
        TaskUnpark => "task_unpark",
        /// `task_current() -> u64`.
        TaskCurrent => "task_current",
        /// `task_id<R>(t: &Task<R>) -> u64`.
        TaskId => "task_id",
        /// `runtime_workers() -> u32`.
        RuntimeWorkers => "runtime_workers",
        /// `mutex_new<T>(x: T) -> Mutex<T>` (no effect).
        MutexNew => "mutex_new",
        /// `mutex_into_inner<T>(m: Mutex<T>) -> T`: consumes `m`.
        MutexIntoInner => "mutex_into_inner",
        /// `atomic_new<T>(x: T) -> Atomic<T>`.
        AtomicNew => "atomic_new",
        /// `atomic_load<T>(a: &Atomic<T>) -> T`.
        AtomicLoad => "atomic_load",
        /// `atomic_store<T>(a: &Atomic<T>, x: T)`.
        AtomicStore => "atomic_store",
        /// `atomic_swap<T>(a: &Atomic<T>, x: T) -> T`.
        AtomicSwap => "atomic_swap",
        /// `atomic_compare_exchange<T>(a: &Atomic<T>, expected: T, new: T) -> T`: returns the
        /// previous value; the exchange happened iff it equals `expected`.
        AtomicCompareExchange => "atomic_compare_exchange",
        /// `atomic_fetch_add_wrap<T>(a: &Atomic<T>, x: T) -> T`: unrefined `T` only.
        AtomicFetchAddWrap => "atomic_fetch_add_wrap",
        /// `atomic_into_inner<T>(a: Atomic<T>) -> T`: consumes `a`.
        AtomicIntoInner => "atomic_into_inner",
    }
}

impl SyncOp {
    /// The number of type arguments of an instantiation: 0 or 1.
    pub fn type_params(self) -> usize {
        match self {
            SyncOp::TaskYield
            | SyncOp::TaskPark
            | SyncOp::TaskUnpark
            | SyncOp::TaskCurrent
            | SyncOp::RuntimeWorkers => 0,
            SyncOp::TaskJoin
            | SyncOp::TaskDetach
            | SyncOp::TaskCancel
            | SyncOp::TaskId
            | SyncOp::MutexNew
            | SyncOp::MutexIntoInner
            | SyncOp::AtomicNew
            | SyncOp::AtomicLoad
            | SyncOp::AtomicStore
            | SyncOp::AtomicSwap
            | SyncOp::AtomicCompareExchange
            | SyncOp::AtomicFetchAddWrap
            | SyncOp::AtomicIntoInner => 1,
        }
    }

    /// Whether the operation acts on an `Atomic<T>`, whose `T` must be an integer type or a
    /// refinement of one (`E0433`).
    pub fn is_atomic(self) -> bool {
        matches!(
            self,
            SyncOp::AtomicNew
                | SyncOp::AtomicLoad
                | SyncOp::AtomicStore
                | SyncOp::AtomicSwap
                | SyncOp::AtomicCompareExchange
                | SyncOp::AtomicFetchAddWrap
                | SyncOp::AtomicIntoInner
        )
    }

    /// The effect charged at each call (ch. 01 §8.12): `thread` for the task operations and
    /// for all seven atomic operations; none for `mutex_new` and `mutex_into_inner`.
    pub fn effect(self) -> Option<Effect> {
        match self {
            SyncOp::MutexNew | SyncOp::MutexIntoInner => None,
            SyncOp::TaskJoin
            | SyncOp::TaskDetach
            | SyncOp::TaskCancel
            | SyncOp::TaskYield
            | SyncOp::TaskPark
            | SyncOp::TaskUnpark
            | SyncOp::TaskCurrent
            | SyncOp::TaskId
            | SyncOp::RuntimeWorkers
            | SyncOp::AtomicNew
            | SyncOp::AtomicLoad
            | SyncOp::AtomicStore
            | SyncOp::AtomicSwap
            | SyncOp::AtomicCompareExchange
            | SyncOp::AtomicFetchAddWrap
            | SyncOp::AtomicIntoInner => Some(Effect::Thread),
        }
    }

    /// The signature at the type arguments `args` (ch. 01 §8.12), or `None` when `args` has
    /// the wrong length.
    pub fn signature(self, args: &[Ty]) -> Option<IntrinsicSig> {
        if args.len() != self.type_params() {
            return None;
        }
        let t = args.first();
        let arg = || t.cloned().expect("arity checked above");
        let task = || Ty::Task(Box::new(arg()));
        let atomic = || Ty::Atomic(Box::new(arg()));
        let (params, ret) = match self {
            SyncOp::TaskJoin => (vec![val("t", task())], arg()),
            SyncOp::TaskDetach => (vec![val("t", task())], Ty::Unit),
            SyncOp::TaskCancel => (vec![shared("t", task())], Ty::Unit),
            SyncOp::TaskYield => (vec![], Ty::Unit),
            SyncOp::TaskPark => (vec![val("deadline_ms", u64_ty())], Ty::Int(IntTy::I64)),
            SyncOp::TaskUnpark => (vec![val("id", u64_ty())], Ty::Unit),
            SyncOp::TaskCurrent => (vec![], u64_ty()),
            SyncOp::TaskId => (vec![shared("t", task())], u64_ty()),
            SyncOp::RuntimeWorkers => (vec![], Ty::Int(IntTy::U32)),
            SyncOp::MutexNew => (vec![val("x", arg())], Ty::Mutex(Box::new(arg()))),
            SyncOp::MutexIntoInner => (vec![val("m", Ty::Mutex(Box::new(arg())))], arg()),
            SyncOp::AtomicNew => (vec![val("x", arg())], atomic()),
            SyncOp::AtomicLoad => (vec![shared("a", atomic())], arg()),
            SyncOp::AtomicStore => (vec![shared("a", atomic()), val("x", arg())], Ty::Unit),
            SyncOp::AtomicSwap => (vec![shared("a", atomic()), val("x", arg())], arg()),
            SyncOp::AtomicCompareExchange => {
                (vec![shared("a", atomic()), val("expected", arg()), val("new", arg())], arg())
            }
            SyncOp::AtomicFetchAddWrap => (vec![shared("a", atomic()), val("x", arg())], arg()),
            SyncOp::AtomicIntoInner => (vec![val("a", atomic())], arg()),
        };
        Some(IntrinsicSig { params, ret })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_round_trip_and_match_the_plan() {
        let heap: Vec<&str> = HeapOp::ALL.iter().map(|o| o.name()).collect();
        assert_eq!(
            heap,
            [
                "vec_new",
                "vec_try_reserve",
                "vec_push",
                "vec_pop",
                "vec_insert",
                "vec_remove",
                "vec_swap_remove",
                "vec_truncate",
                "vec_extend_from_slice",
                "vec_reverse",
                "vec_capacity",
                "slice_swap",
                "box_try_new",
                "shared_try_new",
                "shared_clone",
                "mem_replace",
                "mem_swap",
                "vec_env_copy",
                "env_lookup"
            ]
        );
        let sync: Vec<&str> = SyncOp::ALL.iter().map(|o| o.name()).collect();
        assert_eq!(
            sync,
            [
                "task_join",
                "task_detach",
                "task_cancel",
                "task_yield",
                "task_park",
                "task_unpark",
                "task_current",
                "task_id",
                "runtime_workers",
                "mutex_new",
                "mutex_into_inner",
                "atomic_new",
                "atomic_load",
                "atomic_store",
                "atomic_swap",
                "atomic_compare_exchange",
                "atomic_fetch_add_wrap",
                "atomic_into_inner"
            ]
        );
        for op in HeapOp::ALL {
            assert_eq!(HeapOp::named(op.name()), Some(*op));
            let fixed = matches!(op, HeapOp::VecEnvCopy | HeapOp::EnvLookup);
            assert_eq!(op.signature(&[]).is_some(), fixed);
            assert!(op.signature(&[Ty::Bool, Ty::Bool]).is_none());
            assert_eq!(op.signature(&[Ty::Int(IntTy::U8)]).is_some(), !fixed);
        }
        for op in SyncOp::ALL {
            assert_eq!(SyncOp::named(op.name()), Some(*op));
            let args = vec![Ty::Int(IntTy::U64); op.type_params()];
            assert!(op.signature(&args).is_some(), "{op:?}");
            let wrong = vec![Ty::Int(IntTy::U64); 1 - op.type_params()];
            assert!(op.signature(&wrong).is_none(), "{op:?}");
        }
    }

    #[test]
    fn schemas() {
        let u8t = Ty::Int(IntTy::U8);
        let sig = HeapOp::VecTryReserve.signature(&[u8t.clone()]).unwrap();
        assert_eq!(sig.ret, Ty::Bool);
        assert_eq!(sig.params[0], excl("v", Ty::Vec(Box::new(u8t.clone()))));
        assert_eq!(sig.params[1], val("n", Ty::Int(IntTy::Usize)));
        let sig = HeapOp::BoxTryNew.signature(&[u8t.clone()]).unwrap();
        assert_eq!(sig.ret, Ty::Option(Box::new(Ty::Box(Box::new(u8t.clone())))));
        let sig = SyncOp::TaskJoin.signature(&[u8t.clone()]).unwrap();
        assert_eq!(sig.params, vec![val("t", Ty::Task(Box::new(u8t.clone())))]);
        assert_eq!(sig.ret, u8t);
        assert_eq!(SyncOp::TaskPark.signature(&[]).unwrap().ret, Ty::Int(IntTy::I64));
        assert_eq!(HeapOp::VecTryReserve.effect(), Some(Effect::Alloc));
        assert_eq!(HeapOp::VecPush.effect(), None);
        assert_eq!(HeapOp::VecEnvCopy.effect(), Some(Effect::Env));
        assert_eq!(HeapOp::EnvLookup.effect(), None);
        let copy = HeapOp::VecEnvCopy.signature(&[]).unwrap();
        assert_eq!(copy.params, vec![excl("data", Ty::Vec(Box::new(u8t.clone())))]);
        assert_eq!(copy.ret, Ty::Int(IntTy::I64));
        let lookup = HeapOp::EnvLookup.signature(&[]).unwrap();
        let bytes = Ty::Slice(Box::new(u8t.clone()));
        assert_eq!(lookup.params, vec![shared("data", bytes.clone()), shared("name", bytes.clone()), excl("out", bytes)]);
        assert_eq!(lookup.ret, Ty::Int(IntTy::I64));
        assert_eq!(SyncOp::MutexNew.effect(), None);
        assert_eq!(SyncOp::AtomicLoad.effect(), Some(Effect::Thread));
        assert!(HeapOp::VecExtendFromSlice.requires_copy());
    }

    #[test]
    fn tags_are_variant_names() {
        assert_eq!(serde_json::to_string(&HeapOp::VecTryReserve).unwrap(), "\"VecTryReserve\"");
        assert_eq!(serde_json::to_string(&SyncOp::AtomicFetchAddWrap).unwrap(), "\"AtomicFetchAddWrap\"");
    }
}
