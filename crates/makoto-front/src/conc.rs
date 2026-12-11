//! Hooks for tasks, locks and atomics (plan lane L4). Lane L2 lands this module empty: the
//! concurrency constructs are refused at load by the 0.2 gate (`gate.rs`) until L4 adds them.
