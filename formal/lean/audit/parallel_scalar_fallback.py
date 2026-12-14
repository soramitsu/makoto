"""Lift the scalar C loop following a declined bulk call on valid input slices."""

import re
import subprocess

from parallel_guards import changed, extract, grouped_locals


HELPERS = {
    "mk_i_mask": """static inline uint64_t mk_i_mask(unsigned width) {
    return UINT64_MAX >> ((64U - width) & 63U);
}""",
    "mk_i_narrow": """static inline uint64_t mk_i_narrow(uint64_t x, unsigned width) {
    return x & mk_i_mask(width);
}""",
    "mk_i_shr": """static inline uint64_t mk_i_shr(uint64_t x, uint64_t k, unsigned width, int is_signed) {
    k &= (width - 1U) & 63U;
    if (!is_signed) return x >> k;
    uint64_t mask = mk_i_mask(width);
    uint64_t sign = (mask >> 1) + 1;
    // x ^ sign biases the signed value by 2^(width-1), a multiple of 2^k.
    // Subtracting the shifted bias recovers the floor quotient, modulo the word width.
    return (((x ^ sign) >> k) - (sign >> k)) & mask;
}""",
    "mk_i_add_fails": """static inline int mk_i_add_fails(uint64_t a, uint64_t b, unsigned width, int is_signed) {
    uint64_t result = mk_i_narrow(a + b, width);
    uint64_t sign = UINT64_C(1) << ((width - 1U) & 63U);
    if (is_signed) return ((a ^ result) & (b ^ result) & sign) != 0;
    return result < a;
}""",
}


CHECKED_FAULT = """static _Noreturn void mk_checked_fault(const char *message, size_t length, int status) {
    (void)fwrite(message, 1, length, stderr);
    exit(status);
}"""
FAULT_CLASSES = {101: "bounds", 102: "overflow", 104: "shift"}


def fault_message(line, status, site):
    call = re.fullmatch(r'mk_checked_fault\("((?:\\[0-3][0-7]{2})+)", ([1-9][0-9]*), ([1-9][0-9]*)\);', line)
    if not call or call[3] != str(status) or call[2] != str(len(call[1]) // 4):
        raise ValueError("unexpected scalar fault call, length or status")
    message = bytes(int(call[1][i + 1:i + 4], 8) for i in range(0, len(call[1]), 4))
    prefix = f"main::mix#s{site}.{FAULT_CLASSES[status]}.1 src/main.mkt:".encode()
    span = re.fullmatch(re.escape(prefix) + rb"([1-9][0-9]*)\.\.([1-9][0-9]*)\n", message)
    if not span or int(span[1]) >= int(span[2]):
        raise ValueError("unexpected scalar fault site or class")
    return message


def read_loop(code, arity, runtime, checked):
    name, wrapper = extract(code, arity, runtime, checked_mode=checked)
    if code.count("typedef struct { uint64_t *data; uint64_t len; } mk_slice_uint64_t;") != 1:
        raise ValueError("unexpected word slice element or length type")
    for key, helper in HELPERS.items():
        if (checked or key != "mk_i_add_fails") and code.count(helper) != 1:
            raise ValueError(f"unrecognized integer helper {key} in scalar loop")
    if code.count(CHECKED_FAULT) != int(checked):
        raise ValueError("unexpected scalar fault helper")

    cursor = "v4" if runtime else "v3"
    params = ["mk_slice_uint64_t *v0", "mk_slice_uint64_t *v1",
              "uint64_t v2" if arity == 1 else "mk_slice_uint64_t *v2"]
    if runtime:
        params.append("uint32_t v3")
    proto = r"^static mk_unit mk_fn[0-9]+\(" + re.escape(", ".join(params)) + r"\) \{\n(.*?)^\}"
    bodies = re.findall(proto, code, re.M | re.S)
    if len(bodies) != 1:
        raise ValueError("expected one scalar map caller")
    setup, loop = bodies[0].split("    for (;;) {\n")
    lines = setup.splitlines()
    prefix = [line for slot in range(arity + 1) for line in
              (f"    mk_slice_uint64_t view{slot} = *v{slot};", f"    v{slot} = &view{slot};")]
    prefix += [f"    (void)&v{k};" for k in range(len(params))]
    calls = [line for line in code.splitlines() if line.startswith("    if (") and f"{name}(" in line]
    if (len(calls) != 1 or lines[:len(prefix)] != prefix
            or lines[-2:] != [f"    {cursor} = UINT64_C(0);", calls[0]]):
        raise ValueError("expected zero cursor and validated bulk call before scalar loop")
    locals_ = lines[len(prefix):-2]
    seq = [line.strip() for line in loop.splitlines()]
    n, test = f"v{len(params) + 1}", f"v{len(params) + 2}"
    if (seq[:3] != [f"{n} = (*v0).len;", f"{test} = ((uint64_t)({cursor}) < (uint64_t)({n}));",
                    f"if (!({test})) break;"] or seq[-2:] != ["}", "return (mk_unit){0};"]):
        raise ValueError("unexpected scalar loop guard or return")

    lines = seq[3:-2]
    pos = 0
    faults = 0

    def take(expected):
        nonlocal pos
        if lines[pos:pos + 1] != [expected]:
            raise ValueError(f"expected {expected} at scalar instruction {pos}")
        pos += 1

    def fault(condition, status):
        nonlocal faults
        if checked:
            take(f"if ({condition}) {{")
            if pos == len(lines):
                raise ValueError("missing scalar fault call")
            # Each fresh local contributes one site. The store before the
            # checked increment has its own site without a new local.
            site = fresh - len(params) + 1 + int(status == 102)
            fault_message(lines[pos], status, site)
            take(lines[pos])
            take("}")
            faults += 1

    def index(slot):
        fault(f"{cursor} >= (*v{slot}).len", 101)
        rhs = cursor if checked else (f"(({cursor}) < (*v{slot}).len ? ({cursor}) : "
                                     f"({cursor}) % ((*v{slot}).len + ((*v{slot}).len == 0)))")
        return assign(rhs)

    fresh = len(params) + 3

    def assign(rhs):
        nonlocal fresh
        var = f"v{fresh}"
        take(f"{var} = {rhs};")
        fresh += 1
        return var

    # Retain the actual data flow in the lifted definitions. The store follows
    # all loads, so each operand uses the same current scalar memory.
    words = {"v2": "seed"} if arity == 1 else {}
    bindings = []
    for slot in range(1, arity + 1):
        idx = index(slot)
        words[assign(f"(*v{slot}).data[{idx}]")] = f"(xs {slot - 1})"

    literal = r"UINT64_C\((0|[1-9][0-9]*)\)"

    def operand(token):
        if token in words:
            return words[token]
        m = re.fullmatch(literal, token, re.ASCII)
        if m and int(m[1]) < 2**64:
            return m[1]
        raise ValueError(f"unexpected scalar word operand {token}")

    dst_index = None
    while pos < len(lines):
        line = lines[pos]
        if line.startswith("(*v0).data["):
            break
        if (line == f"if ({cursor} >= (*v0).len) {{" or f" < (*v0).len ?" in line) and dst_index is None:
            dst_index = index(0)
            continue
        shift_check = None
        if checked and line.startswith("if (((uint64_t)("):
            tested = re.fullmatch(r"if \(\(\(uint64_t\)\((.*)\) >= 64U\)\) \{", line)
            if not tested:
                raise ValueError("unexpected scalar shift check")
            shift_check = tested[1]
            fault(f"((uint64_t)({shift_check}) >= 64U)", 104)
            if pos == len(lines):
                raise ValueError("missing guarded scalar shift")
            line = lines[pos]
        rhs = line.partition(" = ")[2].removesuffix(";")
        narrow = re.fullmatch(r"mk_i_narrow\(\(uint64_t\)\((v[0-9]+)\) ([*^]) \(uint64_t\)\((.*)\), 64\)", rhs)
        shift = re.fullmatch(r"mk_i_shr\((v[0-9]+), (.*), 64, 0\)", rhs)
        if checked and shift_check != (shift[2] if shift else None):
            raise ValueError("scalar shift missing its exact check")
        if narrow:
            a, op, b = narrow.groups()
            expr = f"{operand(a)} {'^^^' if op == '^' else '*'} {operand(b)}"
        elif shift:
            a, k = shift.groups()
            num = re.fullmatch(literal, k, re.ASCII)
            if num and int(num[1]) < 64:
                count = num[1]
            elif runtime and k == "v3":
                count = "(shift.val &&& 63)"
            else:
                raise ValueError("scalar shift count outside its checked range")
            expr = f"{operand(a)} >>> ({count} : Nat)"
        else:
            raise ValueError(f"unrecognized scalar arithmetic {line}")
        var = assign(rhs)
        words[var] = var
        bindings.append(f"  let {var} : Word := {expr}")

    if pos == len(lines):
        raise ValueError("missing scalar store")
    store = re.fullmatch(r"\(\*v0\).data\[(v[0-9]+)\] = (v[0-9]+);", lines[pos])
    if not store or store[1] != dst_index or store[2] not in words:
        raise ValueError("wrong scalar store address or value")
    bindings.append("  " + words[store[2]])
    take(lines[pos])
    old = assign(cursor)
    fault(f"mk_i_add_fails({old}, UINT64_C(1), 64, 0)", 102)
    nxt = assign(f"mk_i_narrow((uint64_t)({old}) + (uint64_t)(UINT64_C(1)), 64)")
    take(f"{cursor} = {nxt};")
    if pos != len(lines):
        raise ValueError("additional scalar loop operations")
    if code.count("mk_checked_fault") != faults + int(checked):
        raise ValueError("unexpected scalar fault helper reference")
    types = ["uint64_t"] * (fresh - len(params))
    types[2] = "uint8_t"
    if locals_ != grouped_locals(code, len(params), types):
        raise ValueError("unexpected scalar local type or setup")
    grain = int(re.search(r"mk_parallel_apply\(out, in, count, ([1-9][0-9]*), args,", wrapper)[1])
    return bindings, grain


def wrong_store(code):
    read, = re.findall(r"^        (v[0-9]+) = \(\*v1\).data\[v[0-9]+\];$", code, re.M)
    (prefix, old), = re.findall(r"^(        \(\*v0\).data\[v[0-9]+\] = )(v[0-9]+);$", code, re.M)
    return code.replace(prefix + old + ";", prefix + read + ";")


def check_fallback_controls(ordinary, optimized, arity, runtime):
    def reject(code, checked, old, new, reason):
        candidate = changed(code, old, new)
        try:
            read_loop(candidate, arity, runtime, checked)
        except ValueError as error:
            if reason not in str(error):
                raise
        else:
            raise ValueError(f"accepted a changed scalar caller: {old}")

    for code, checked in [(ordinary, True), (optimized, False)]:
        decl = f"MK_UNUSED_LOCAL uint8_t v{6 if runtime else 5};"
        reason = "runtime-shift map" if runtime else "scalar local type"
        reject(code, checked, decl, decl.replace("uint8_t", "uint64_t"), reason)
        reject(code, checked, decl, decl.replace(";", ", v99;"), reason)
        reject(code, checked, "if (!is_signed) return x >> k;", "if (!is_signed) return x << k;",
               "unrecognized integer helper mk_i_shr")
    reject(optimized, False, HELPERS["mk_i_mask"], CHECKED_FAULT + "\n" + HELPERS["mk_i_mask"],
           "unexpected scalar fault helper")
    for old, new in [("exit(status);", "exit(0);"), ("length, stderr", "length, stdout")]:
        reject(ordinary, True, CHECKED_FAULT, CHECKED_FAULT.replace(old, new), "unexpected scalar fault helper")
    lines = ordinary.splitlines()
    for status in FAULT_CLASSES:
        i = next(i for i, line in enumerate(lines)
                 if 'mk_checked_fault("' in line and line.endswith(f", {status});"))
        call = lines[i]
        reject(ordinary, True, call, call.replace(f", {status});", ", 0);"), "fault call, length or status")
        if status == 104:
            reject(ordinary, True, "\n".join(lines[i-1:i+2]) + "\n", "", "shift missing its exact check")
        if status == 101:
            reject(ordinary, True, call, re.sub(r'", [0-9]+,', '", 1,', call), "fault call, length or status")
            reject(ordinary, True, call, call.replace(r"\163\064\056", r"\163\065\056"), "fault site or class")


def compiled_store_control(folder, code, mode, arity, runtime, mutated):
    from parallel_callback_controls import mix

    caller, = re.findall(r"^static mk_unit (mk_fn[0-9]+)\(mk_slice_uint64_t \*v0, [^;\n]+ \{$", code, re.M)
    capture = ("UINT64_C(5)" if arity == 1 else "&keys") + (", argc == 3 ? 64U : 32U" if runtime else "")
    first = mix(3, 5, 32 if runtime else 30)
    second = mix(first, 5, 32 if runtime else 30)
    expected = (3, 3) if mutated else (first, second)
    # The one-word displacement forces the wrapper to decline. Iteration two
    # reads the value stored by iteration one in this very memory.
    probe = folder / f"fallback-{mode}-{'changed' if mutated else 'original'}"
    c = f"""
int main(int argc, char **argv) {{
    uint64_t mem[] = {{3, 7, 0, 5, 5}};
    mk_slice_uint64_t out = {{mem+1, 2}}, src = {{mem, 2}}, keys = {{mem+3, 2}};
    (void)argv;
    (void)keys;
    if (argc == 2) src.len = 0;
    (void){caller}(&out, &src, {capture});
    return !(mem[0] == 3 && mem[1] == UINT64_C({expected[0]}) &&
             mem[2] == UINT64_C({expected[1]}) && mem[3] == 5 && mem[4] == 5);
}}
"""
    source = probe.with_suffix(".c")
    source.write_text("#define main compiler_entry\n" + code + "\n#undef main\n" + c)
    subprocess.run(["cc", "-std=c11", "-O1", source, "-o", probe], check=True)
    subprocess.run([probe], check=True)
    if mode == "ordinary" and not mutated:
        # A short source and an out-of-range runtime shift both prevent
        # dispatch. Observe the first failing scalar site in each case.
        faults = [(["short"], 101, 4)]
        if runtime:
            faults.append((["bad", "shift"], 104, 7 if arity == 1 else 9))
        for args, status, site in faults:
            call = next(line.strip() for line in code.splitlines()
                        if 'mk_checked_fault("' in line and line.endswith(f", {status});"))
            result = subprocess.run([probe, *args], capture_output=True)
            if result.returncode != status or result.stdout or result.stderr != fault_message(call, status, site):
                raise ValueError(f"wrong scalar fault output or exit status at site {site}")


def lift_fallback(ordinary, optimized, arity, runtime, folder=None):
    bindings, grain = read_loop(ordinary, arity, runtime, True)
    if read_loop(optimized, arity, runtime, False) != (bindings, grain):
        raise ValueError("different valid-input scalar programs in ordinary and release modes")
    check_fallback_controls(ordinary, optimized, arity, runtime)
    capture = (" (seed : Word)" if arity == 1 else "") + (" (shift : Fin 64)" if runtime else "")
    args = (" seed" if arity == 1 else "") + (" shift" if runtime else "")
    guard = "scalar" if arity == 1 else "paired"
    value = f"def fallbackValue{capture} (xs : Fin {arity} → Word) : Word :=\n" + "\n".join(bindings)
    bad = wrong_store(ordinary)
    bad_bindings, bad_grain = read_loop(bad, arity, runtime, True)
    mutated = wrong_store(optimized)
    if read_loop(mutated, arity, runtime, False) != (bad_bindings, bad_grain):
        raise ValueError("changed scalar stores differ between ordinary and release")
    if folder is not None:
        for mode, original, altered in [("ordinary", ordinary, bad), ("release", optimized, mutated)]:
            compiled_store_control(folder, original, mode, arity, runtime, False)
            compiled_store_control(folder, altered, mode, arity, runtime, True)
    bad_value = f"def changedFallbackValue{capture} (xs : Fin {arity} → Word) : Word :=" + "\n" + "\n".join(bad_bindings)
    values = (" 5" if arity == 1 else "") + (" 32" if runtime else "")
    inputs = "(fun _ => 3)" if arity == 1 else "(fun k => if k.val = 0 then 3 else 5)"
    passed = f"GuardAudit.Source.{guard} count d addresses"
    selected = f"(0 : Word) < count ∧ (∀ k, count ≤ lengths k) ∧ {passed}"
    scalar = f"runCallerScalar checked dst src (fallbackValue{args}) lengths count"
    return value + f"""

theorem fallbackValue_source{capture} : fallbackValue{args} = sourceWord{args} := by
  calc
    fallbackValue{args} = emittedWord{args} := by funext xs; rfl
    _ = sourceWord{args} := emittedWord_eq{args}

open scoped Classical in
theorem caller_result (checked apple interleave : Bool) (count d : Word) (addresses : Fin {arity} → Word)
    (dst : Nat) (src : Fin {arity} → Nat){capture} (lengths : Fin {arity} → Word)
    (valid : ∀ k, count ≤ lengths k) (mem : WordMemory)
    (destAddress : d.toNat = dst * 8) (srcAddress : ∀ k, (addresses k).toNat = src k * 8)
    (order : (chunks : Word) → List (Fin chunks.toNat))
    (once : ∀ chunks, DispatchAudit.Source.dispatch apple count {grain} = some chunks →
      ((order chunks).map Fin.val).Perm (List.range chunks.toNat)) :
    (if {selected} then
      {scalar} count
        (runDispatch apple count {grain} order
          (fun first len fits => runWordCallback dst (wordValues8 src{args}) (wordValues1 src{args})
            first len 0 interleave fits (BitVec.le_def.mpr (Nat.zero_le _))) mem)
    else {scalar} 0 mem) =
      some ((groupIndices (count := count.toNat) 0 count.toNat (by omega)).foldl
        (MultiMap.step dst src (fun _ => sourceWord{args})) mem) := by
  rw [fallbackValue_source]
  split
  · rename_i accepted
    rw [runCallerScalar, dif_neg (by simp)]
    rw [map_result apple interleave count d addresses dst src{args} mem destAddress srcAddress accepted.2.2 order once]
  · exact callerScalar_eq_sequential checked dst src (sourceWord{args}) lengths count 0 count.toNat (by simp) valid mem

open scoped Classical in
/-- An accepted bulk call runs an admitted lane trace. A declined call starts
the scalar loop on the initial memory. Trace obligations apply only on entry
to the bulk call. Refinement of platform executions to these traces is external. -/
theorem caller_interleaved_result (checked apple : Bool) (count d : Word) (addresses : Fin {arity} → Word)
    (dst : Nat) (src : Fin {arity} → Nat){capture} (lengths : Fin {arity} → Word)
    (valid : ∀ k, count ≤ lengths k) (mem : WordMemory)
    (destAddress : d.toNat = dst * 8) (srcAddress : ∀ k, (addresses k).toNat = src k * 8)
    (order : (chunks : Word) → List (Fin chunks.toNat)) (trace : List (LaneAccess count.toNat {arity}))
    (regs : LaneAccess.Registers count.toNat {arity})
    (admitted : (0 : Word) < count → {passed} →
      (∀ chunks, DispatchAudit.Source.dispatch apple count {grain} = some chunks →
        ((order chunks).map Fin.val).Perm (List.range chunks.toNat)) ∧
      (LaneAccess.stores trace).Perm (scheduledIndices apple count {grain} order) ∧
      LaneAccess.ready (fun _ _ => false) trace) :
    (if {selected} then
      {scalar} count (LaneAccess.execute dst src (emittedWord{args}) mem regs trace)
    else {scalar} 0 mem) =
      some ((groupIndices (count := count.toNat) 0 count.toNat (by omega)).foldl
        (MultiMap.step dst src (fun _ => sourceWord{args})) mem) := by
  split
  · rename_i accepted
    obtain ⟨once, covered, ready⟩ := admitted accepted.1 accepted.2.2
    rw [interleaved_result apple true count d addresses dst src{args} mem destAddress srcAddress
      accepted.2.2 order once trace covered ready regs]
    have serial := caller_result checked apple true count d addresses dst src{args} lengths valid mem
      destAddress srcAddress order once
    rwa [if_pos accepted] at serial
  · rw [fallbackValue_source]
    exact callerScalar_eq_sequential checked dst src (sourceWord{args}) lengths count 0 count.toNat (by simp) valid mem

run_cmd checkLaneAxioms `Callback.fallbackValue_source
run_cmd checkLaneAxioms `Callback.caller_result
run_cmd checkLaneAxioms `Callback.caller_interleaved_result

set_option linter.unusedVariables false in
{bad_value}

theorem changed_fallback_store : changedFallbackValue{values} {inputs} ≠
    sourceWord{values} {inputs} := by
  rw [← fallbackValue_source]
  decide +kernel
run_cmd checkLaneAxioms `Callback.changed_fallback_store
"""
