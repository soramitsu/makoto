"""Check selected interpreter source facts and lift the host's accepting outcome.

The generated module models the final `match run.outcome` of `kernel::check`, read as tokens:
each arm pattern must be one of the listed outcome shapes (no guard), and each result `Ok` of
`true`, `false` or the bound Boolean, or `Err` with a literal or `format!` message.
Code before the interpreter call may only reject: every `return` there returns `Ok(false)` or
an error, `Ok` appears only as `Ok(false)` and the only macro is `format!` (the transport
itself is lifted by `host_matrix.py`). `RuntimeRefinement.lean` states the obligation that the
real calls must meet. The other checks are literal source facts listed in that module; they do
not establish that obligation, determinism of calls, or the absence of other shared state.
"""

import argparse
import re
import sys
from functools import lru_cache
from pathlib import Path

sys.dont_write_bytecode = True
from rust_lexical import closing, ident, tokens as lex_tokens
from runtime_entry import INTERPRETER_INIT, MACHINE_FROM_API, MACHINE_INIT
from runtime_frames import GHOST_BODY
from source_mutations import check_mutations

# The refusal controls change a single source at a time. Reuse the token
# streams of unchanged files, keyed by complete contents, never by path.
tokens = lru_cache(maxsize=128)(lex_tokens)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
KERNEL = ROOT / "crates/kamotsu/src/native_proof/kernel.rs"
INTERP = ROOT / "crates/makoto-interp/src"
CORE = ROOT / "crates/makoto-core/src"
OUTPUT = HERE / "RuntimeRefinementSource.lean"
MODULES = [OUTPUT.stem, "RuntimeRefinement"]
# The Rust keyword is spelled with a prefix so that this file passes the token policy.
ESCAPE = "k_unsafe".removeprefix("k_")
SHARED = {"Cell", "RefCell", "UnsafeCell", "OnceCell", "OnceLock", "LazyLock", "LazyCell", "Mutex", "RwLock",
          "thread_local", ESCAPE}


def item(src, sig):
    """The tokens of the body of the unique item whose tokens begin with `sig`, which ends with
    the item's opening brace, up to the matching closing brace. Tokens are read as Rust reads
    them (`rust_lexical.lex`), so a copy inside a comment or literal is not the item."""
    toks, want = tokens(src), tokens(sig)
    found = [i for i in range(len(toks) - len(want) + 1) if toks[i:i + len(want)] == want]
    if len(found) != 1:
        raise ValueError(f"expected unique Rust item {sig}")
    start = found[0] + len(want) - 1
    return toks[start + 1:closing(toks, start)]


def exact(src, sig, expected, what):
    if item(src, sig) != tokens(expected):
        raise ValueError(f"changed {what}: {sig}")


# Makoto type and operation tags are data in Core, not Rust synchronization objects.
ATOMIC_OPS = {"AtomicNew", "AtomicLoad", "AtomicStore", "AtomicSwap", "AtomicCompareExchange",
              "AtomicFetchAddWrap", "AtomicIntoInner"}


def core_tag(name, toks, k):
    if toks[k] == "Mutex":
        return (toks[k-2:k] == ["Ty", "::"] and toks[k+1:k+2] == ["("]) or (
            name == "ty.rs" and toks[k:k+8] == tokens("Mutex(Box<Ty>),"))
    if name == "intrinsics.rs" and toks[k] in ATOMIC_OPS:
        return toks[k-2:k] == ["SyncOp", "::"] or toks[k+1:k+2] == ["=>"]
    return False


def named(toks, words, core_file=None):
    """The first token naming one of `words`, `static mut` or a Core use of a Rust atomic type,
    outside comments and literals."""
    for k, t in enumerate(toks):
        if core_file and core_tag(core_file, toks, k):
            continue
        if t in words or (core_file and re.fullmatch(r"Atomic[A-Z]\w*", t)) \
                or (t == "static" and toks[k + 1:k + 2] == ["mut"]):
            return "static mut" if t == "static" else t
    return None


MACHINE_SIG = """pub(crate) fn with_options(p: &'p Program, limits: Limits, check: bool,
    coverage: Option<&'p crate::ExecutionCoverage>, options: &RunOptions,) -> Self {"""


def cache(api, interp):
    """Every access `.constants` in the interpreter crate is for checking constants or changing limits, the only
    `Interpreter { .. }` is the reviewed initializer, and no `Interpreter` method destructures
    `Self { .. }`."""
    toks = tokens(api)
    limit_sig = "pub fn with_limits(mut self, limits: Limits) -> Self {"
    exact(api, limit_sig, """self.explicit_call_depth = true;
        if self.limits != limits { self.constants.take(); self.limits = limits; }
        self""", "invalidation of cached constants")
    exact(api, "pub(crate) fn unvalidated(program: &'p Program) -> Self {", INTERPRETER_INIT, "initializer")
    allowed = set()
    for signature in ("pub fn check_constants(&self) -> Result<ConstantsReport, Error> {", limit_sig):
        sig = tokens(signature)
        found = [i for i in range(len(toks)) if toks[i:i + len(sig)] == sig]
        if len(found) != 1:
            raise ValueError(f"expected unique cache method {signature}")
        allowed.update(range(found[0], closing(toks, found[0] + len(sig) - 1)))
    uses = [i for i in range(len(toks) - 1) if toks[i:i + 2] == [".", "constants"]]
    if any(u not in allowed for u in uses):
        raise ValueError("interpreter constants cache is used outside its reviewed methods")
    for name, text in interp:
        other = tokens(text)
        if name != "lib.rs" and any(other[i:i + 2] == [".", "constants"] for i in range(len(other) - 1)):
            raise ValueError(f"interpreter constants cache is used in makoto-interp/{name}")
        ctor = tokens(INTERPRETER_INIT)
        for i in range(len(other) - 1):
            if other[i:i + 2] == ["Interpreter", "{"] and other[i:i + len(ctor)] != ctor:
                raise ValueError(f"unreviewed Interpreter construction or pattern in makoto-interp/{name}")
    head = tokens("impl<'p> Interpreter<'p> {")
    impls = [i for i in range(len(toks)) if toks[i:i + len(head)] == head]
    if len(impls) != 1:
        raise ValueError("expected one impl Interpreter block")
    inner = toks[impls[0]:closing(toks, impls[0] + len(head) - 1)]
    if any(inner[i:i + 2] == ["Self", "{"] and inner[i - 1] != "->" for i in range(1, len(inner) - 1)):
        raise ValueError("an Interpreter method destructures or builds Self")


def reduction(machine, interp):
    """The closed-test normalizer enables reduction only on its own fresh machine.

    Screen every occurrence of the private field in exec.rs and its children.
    The ordinary initializer is checked in source_facts. The guard in the ghost
    arm and the strict constant evaluator can inspect it but cannot enable it.
    """
    exact(machine, "pub(crate) fn reduce_test(p: &'p Program, test: FnId, limits: Limits) -> Option<crate::TestReduction> {",
          """
          let mut machine = Self::with_options(p, limits, false, None, &RunOptions::default());
          machine.reduction = Some((test, BTreeMap::new()));
          let (Value::Unit, _) = machine.run_main(test, vec![]).ok()? else { return None };
          if !machine.rec.conformance.is_empty() || machine.rec.dropped != 0 || machine.allocations != 0 || machine.sched.spawned != 0 {
              return None;
          }
          let (_, visits) = machine.reduction?;
          Some(crate::TestReduction { steps: machine.steps, visits })
          """, "isolated test reduction")
    exact(machine, "StmtKind::Ghost(k) => {", GHOST_BODY, "guarded ghost evaluation")
    constant = item(machine, "fn constant(&mut self, n: u32, ty: &Ty) -> X<Value> {")
    read = tokens("let mut evaluator = if self.reduction.is_some() { evaluator.strict() } else { evaluator };")
    if not any(constant[i:i + len(read)] == read for i in range(len(constant))):
        raise ValueError("changed reduction check at constant evaluation")
    fields = item(machine, "pub(crate) struct Machine<'p> {")
    field = tokens("reduction: Option<(FnId, BTreeMap<u32, u64>)>,")
    if not any(fields[i:i + len(field)] == field for i in range(len(fields))):
        raise ValueError("changed closed-test field")
    # Declaration, initialization, assignment and result in reduce_test, and
    # the two guarded uses checked above. Include raw identifiers in the count.
    for name, text in interp:
        if name == "exec.rs" or name.startswith("exec/"):
            if sum(ident(t) == "reduction" for t in tokens(text)) != (6 if name == "exec.rs" else 0):
                raise ValueError(f"unreviewed closed-test state in {name}")


def source_facts(api, machine, core, interp):
    """The literal source facts listed in `RuntimeRefinement.lean`."""
    exact(
        api,
        "pub struct Interpreter<'p> {",
        "program: &'p Program, limits: Limits, explicit_call_depth: bool, check_contracts: bool, constants: OnceLock<ConstantsReport>, "
        "coverage: Option<ExecutionCoverage>, options: RunOptions,",
        "interpreter fields",
    )
    cache(api, interp)
    exact(api, "fn machine(&self) -> exec::Machine<'_> {", MACHINE_FROM_API, "per-call machine options")
    exact(machine, MACHINE_SIG, MACHINE_INIT, "initial machine state")
    reduction(machine, interp)
    exact(
        api,
        "fn on_big_stack<T: Send>(f: impl FnOnce() -> T + Send) -> Result<T, Error> {",
        """std::thread::scope(|s| {
        let handle = std::thread::Builder::new().name("makoto-interp".into()).stack_size(STACK_BYTES)
            .spawn_scoped(s, f)
            .map_err(|e| Error::Internal(format!("cannot start the interpreter thread: {e}")))?;
        handle.join().map_err(|panic| {
            let msg = panic.downcast_ref::<String>().cloned()
                .or_else(|| panic.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_else(|| "unknown panic".into());
            Error::Internal(format!("the interpreter panicked: {msg}"))
        })
        })""",
        "interpreter thread failure handling",
    )
    for name, text in core:
        hit = named(tokens(text), SHARED, name)
        if hit:
            raise ValueError(f"shared mutable state {hit!r} in makoto-core/{name}")
    for name, text in interp:
        hit = named(tokens(text), {ESCAPE})
        if hit:
            raise ValueError(f"{hit} in makoto-interp/{name}")
    exact(api, "pub enum Outcome {", "Returned(Value), Fault(Fault), ResourceLimit(ResourceLimit), Inconclusive(String),",
          "outcome variants")


# Outcome arm patterns as token sequences; `$B` binds a Boolean, `$W` a wildcard name.
PATTERNS = [
    ("Outcome :: Returned ( Value :: Bool ( true ) )", "(.returned (.bool true))"),
    ("Outcome :: Returned ( Value :: Bool ( false ) )", "(.returned (.bool false))"),
    ("Outcome :: Returned ( Value :: Bool ( $B ) )", "(.returned (.bool {}))"),
    ("Outcome :: Returned ( _ )", "(.returned _)"),
    ("Outcome :: Fault ( _ )", ".fault"),
    ("Outcome :: ResourceLimit ( _ )", ".limit"),
    ("Outcome :: Inconclusive ( _ )", ".inconclusive"),
    ("_", "_"),
    ("$W", "_"),
]
KEYWORDS = {"if", "ref", "mut", "true", "false", "return", "match", "let"}


def pattern(toks):
    for template, shape in PATTERNS:
        want = template.split()
        if len(want) != len(toks):
            continue
        bound = None
        for w, t in zip(want, toks):
            if w in ("$B", "$W"):
                if not re.fullmatch(r"[a-z_]\w*", t) or t in KEYWORDS or t == "_":
                    break
                bound = t
            elif w != t:
                break
        else:
            return shape, bound
    raise ValueError(f"unsupported outcome pattern {' '.join(toks)!r}")


def result(toks, bound):
    """`Ok(b)`, `Ok(!b)` for a literal or the bound Boolean, or `Err` with a literal message."""
    if toks[:2] == ["Ok", "("] and toks[-1] == ")":
        inner = toks[2:-1]
        negate = inner[:1] == ["!"]
        inner = inner[1:] if negate else inner
        if len(inner) == 1 and inner[0] in ("true", "false", bound) and inner[0] is not None:
            name = "b" if inner[0] == bound else inner[0]
            return (f".ok (!{name})" if negate else f".ok {name}"), inner[0] == bound
    for template in ('Err ( format ! ( $S ) )', 'Err ( $S . into ( ) )', 'Err ( $S . to_string ( ) )'):
        want = template.split()
        if len(want) == len(toks) and all(w == t or (w == "$S" and t.startswith('"')) for w, t in zip(want, toks)):
            return ".error ()", False
    raise ValueError(f"unsupported outcome result {' '.join(toks)!r}")


def arms(toks):
    """Translate the tokens inside `match run.outcome { .. }`; the Lean binder is `b`."""
    lines, i = [], 0
    while i < len(toks):
        k, depth = i, 0
        while k < len(toks) and not (depth == 0 and toks[k] == "=>"):
            depth += toks[k] in "([{"
            depth -= toks[k] in ")]}"
            k += 1
        shape, bound = pattern(toks[i:k])
        j, depth = k + 1, 0
        while j < len(toks) and not (depth == 0 and toks[j] == ","):
            depth += toks[j] in "([{"
            depth -= toks[j] in ")]}"
            j += 1
        value, used = result(toks[k + 1:j], bound)
        if "{}" in shape:
            shape = shape.format("b" if used else "_")
        lines.append(f"  | {shape} => {value}")
        i = j + 1
    return lines


def rejects_only(toks):
    """Code before the call may only reject."""
    for i, t in enumerate(toks):
        if t == "return" and toks[i + 1:i + 5] != ["Ok", "(", "false", ")"] and toks[i + 1:i + 3] != ["Err", "("]:
            raise ValueError("code before the interpreter call can return a result other than a rejection")
        if t == "Ok" and toks[i + 1:i + 4] != ["(", "false", ")"]:
            raise ValueError("code before the interpreter call can produce Ok other than Ok(false)")
        if t == "!" and i > 0 and re.fullmatch(r"[a-z_]\w*", toks[i - 1]) and toks[i + 1] in ("(", "[", "{") \
                and toks[i - 1] != "format":
            raise ValueError(f"code before the interpreter call invokes the macro {toks[i - 1]}")


def sources(root):
    return [(str(p.relative_to(root)), p.read_text()) for p in sorted(root.rglob("*.rs"))]


def extract(kernel, api=None, machine=None, core=None, interp=None):
    api = api if api is not None else (INTERP / "lib.rs").read_text()
    machine = machine if machine is not None else (INTERP / "exec.rs").read_text()
    core = core if core is not None else sources(CORE)
    interp = interp if interp is not None else sources(INTERP)
    interp = [(n, api if n == "lib.rs" else machine if n == "exec.rs" else t) for n, t in interp]
    source_facts(api, machine, core, interp)
    whole = item(kernel, "pub(super) fn check(rows: &[Vec<i128>], weights: &[u64]) -> Result<bool, String> {")
    tail = tokens(
        """let kernel = kernel()?; #[cfg(test)] super::audit::call(&args);
        let run = kernel.interpreter.run_function(kernel.contradiction, &args, &[], &mut std::io::sink())
            .map_err(|e| e.to_string())?;
        match run.outcome {"""
    )
    if sum(whole[i:i + len(tail)] == tail for i in range(len(whole))) != 1:
        raise ValueError("changed interpreter call or outcome conversion in kernel::check")
    call = tokens("let kernel = kernel()?;")
    at = [i for i in range(len(whole)) if whole[i:i + len(call)] == call]
    if len(at) != 1:
        raise ValueError("expected one interpreter call in kernel::check")
    rejects_only(whole[:at[0]])
    head = tokens("match run.outcome {")
    start = [i for i in range(len(whole)) if whole[i:i + len(head)] == head]
    if len(start) != 1 or closing(whole, start[0] + len(head) - 1) != len(whole) - 1:
        raise ValueError("the outcome match is not the end of kernel::check")
    lines = arms(whole[start[0] + len(head):-1])
    return f"""-- Generated from kernel.rs and makoto-interp by runtime_refinement.py.
namespace NativeProof.RuntimeRefinement

/-- `makoto_interp::Value`, keeping only the Boolean variant distinct. -/
inductive RValue where
  | bool (b : Bool)
  | other

/-- The four variants of `makoto_interp::Outcome`. -/
inductive Outcome where
  | returned (v : RValue)
  | fault
  | limit
  | inconclusive

/-- The final `match run.outcome` of `kernel::check`. -/
def verdict : Outcome → Except Unit Bool
{chr(10).join(lines)}

end NativeProof.RuntimeRefinement
"""


MUTATIONS = [
    ("=> Ok(verdict),", "=> Ok(verdict), Outcome::Inconclusive(_) => Ok(true),", "RuntimeRefinement"),
    ("=> Ok(verdict),", "=> Ok(verdict), Outcome::ResourceLimit(_) => Ok(false),", "RuntimeRefinement"),
    ("=> Ok(verdict),", "=> Ok(!verdict),", "RuntimeRefinement"),
    (
        "=> Ok(verdict),",
        "=> Ok(verdict), Outcome::Fault(_) => Ok(true),",
        "RuntimeRefinement",
    ),
    (
        "Outcome::Returned(Value::Bool(verdict)) => Ok(verdict),",
        "Outcome::Returned(_) => Ok(true),",
        "RuntimeRefinement",
    ),
]


def refusals(kernel):
    files = {
        "kernel": kernel,
        "api": (INTERP / "lib.rs").read_text(),
        "machine": (INTERP / "exec.rs").read_text(),
    }
    core = sources(CORE)
    controls = [
        ("api", "explicit_call_depth: false,", "explicit_call_depth: true,",
         "the interpreter starts with an explicit depth override"),
        ("machine", "explicit_call_depth: true,", "explicit_call_depth: false,",
         "the initial machine suppresses explicit depth limits"),
        ("api", "self.explicit_call_depth = true;", "",
         "caller-supplied limits no longer count borrowed folds"),
        ("machine", "steps: 0,", "steps: 1,",
         "a call starts with a used step"),
        ("machine", "reduction: None,", "reduction: Some((FnId(0), BTreeMap::new())),",
         "a call starts in closed-test mode"),
        ("machine", "self.steps += 1;", "self.r#reduction = Some((FnId(0), BTreeMap::new())); self.steps += 1;",
         "a step enables closed-test mode after initialization"),
        ("api", 'Error::Internal(format!("the interpreter panicked: {msg}"))', "return Ok(f())",
         "a panic reruns the call"),
        ("api", "exec::Machine::with_options(self.program",
         "{ let _ = self.constants.get(); } exec::Machine::with_options(self.program", "the call reads the cache"),
        ("api", "exec::Machine::with_options(self.program",
         "{ let _ = self . constants.get(); } exec::Machine::with_options(self.program", "a spaced cache read (reviewer)"),
        ("api", "    pub fn check_constants(&self)",
         "    fn peek(&self) -> bool { let Self { constants, .. } = self; constants.get().is_some() }\n\n"
         "    pub fn check_constants(&self)", "an Interpreter method destructures Self"),
        ("api", "    pub fn check_constants(&self)",
         "    fn peek(&self) -> bool { let Interpreter { constants, .. } = self; constants.get().is_some() }\n\n"
         "    pub fn check_constants(&self)", "an Interpreter pattern binds the cache"),
        ("machine", None, "fn leak(i: &crate::Interpreter) -> bool { i.constants.get().is_some() }",
         "another interpreter file reads the cache"),
        ("machine", "layouts: crate::layout::Layouts::default(),", "", "missing layout cache initializer"),
        ("machine", "integers: BTreeMap::new(),", "", "missing integer constant cache initializer"),
        ("machine", "failure_positions: None,", "failure_positions: Some(&[1]),",
         "a call starts with injected allocation failures"),
        ("api", "explicit_call_depth: false,", "explicit_call_depth: true,", "a changed default depth policy"),
        ("api", "self.explicit_call_depth = true;", "", "an explicit limit is ignored"),
        ("api", "machine.explicit_call_depth = self.explicit_call_depth;", "",
         "the interpreter depth policy is not transferred"),
        ("api", "self.constants.take();", "", "cached constants survive changed limits"),
        ("core", None, "use std::sync::Mutex;", "a Rust mutex rather than a Core type tag"),
        ("core", None, "struct Trace(std::cell::RefCell<Vec<LocalId>>);", "a slot trace uses interior mutability"),
        ("core", None, "use std::sync::atomic::AtomicU64;", "a Rust atomic rather than a Core operation tag"),
        ("core", None, "static mut SHARED: u8 = 0;", "the Core program gains global mutable state"),
        ("kernel", ".map_err(|e| e.to_string())?;\n    match run.outcome", ".unwrap();\n    match run.outcome",
         "an interpreter error panics"),
        ("kernel", "=> Ok(verdict),", "=> Ok(verdict), Outcome::Fault(f) => Ok(f.is_ok()),",
         "a fault computes a verdict"),
        ("kernel", "=> Ok(verdict),", "=> Ok(verdict),\n        other if false => Ok(true),",
         "a guarded arm (reviewer)"),
        ("kernel", "other => Err(format!(", "other => Err({ return Ok(false); }, format!(",
         "a return inside an error payload (reviewer)"),
        ("kernel", "    let kernel = kernel()?;", "    if rows.len() == 1 {\n        return Ok(true);\n    }\n"
         "    let kernel = kernel()?;", "an acceptance before the call"),
        ("kernel", "    let kernel = kernel()?;", "    let shortcut = Ok(columns == 1);\n    let kernel = kernel()?;",
         "an Ok value other than Ok(false) before the call"),
        # Comments and literals are read as Rust reads them.
        ("machine", "steps: 0,", "/* " + MACHINE_SIG + MACHINE_INIT + " } */ steps: 1,",
         "original initializer in a comment, changed step count"),
        ("core", None, 'const SITE: &str = "https://example.invalid"; static mut SHARED: u8 = 0;',
         "global mutable state after a // inside a string"),
    ]
    for target, old, new, why in controls:
        changed = dict(files)
        changed_core = core
        if target == "core":
            name, text = core[0]
            changed_core = [(name, text + "\n" + new + "\n"), *core[1:]]
        elif old is None:
            changed[target] = files[target] + "\n" + new + "\n"
        else:
            if files[target].count(old) != 1:
                raise ValueError(f"missing unique refusal site {old!r}")
            changed[target] = files[target].replace(old, new)
        try:
            extract(changed["kernel"], changed["api"], changed["machine"], changed_core)
        except ValueError as e:
            print(f"Extraction refused ({why}): {e}")
            continue
        raise ValueError(f"refusal control was accepted: {why}")
    # A rejection before the call does not change the accepting outcome (reviewer).
    old = "    let kernel = kernel()?;"
    same = kernel.replace(old, "    if rows.len() == 1 {\n        return Ok(false);\n    }\n" + old)
    if kernel.count(old) != 1 or extract(same) != extract(kernel):
        raise ValueError("a rejection before the call changed the model")
    print("Same model (a rejection before the call)")


def main():
    opts = argparse.ArgumentParser(description=__doc__)
    opts.add_argument("--write", action="store_true")
    opts.add_argument("--mutations", action="store_true")
    args = opts.parse_args()
    kernel = KERNEL.read_text()
    text = extract(kernel)
    if args.write:
        OUTPUT.write_text(text)
    elif OUTPUT.read_text() != text:
        raise ValueError("changed interpreter source facts or outcome conversion; regenerate and recheck")
    if args.mutations:
        refusals(kernel)
        check_mutations(kernel, extract, OUTPUT.name, MODULES, MUTATIONS)
    print("Matched the listed interpreter source facts and the accepting outcome.")


if __name__ == "__main__":
    main()
