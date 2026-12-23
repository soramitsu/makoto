"""A fallible mixed call using independent signed endpoints for its three loans."""

from chain_cases import generate_cases, probes
from dual_slice import ENDPOINTS, MIXED, PARAMETERS, requires
from forest_inputs import temps


SIZE = MIXED[0]
ROOTS = {f"p{i}": SIZE for i in range(3)}


def fixture(finish):
    domains = (*MIXED[3:6], finish, *MIXED[7:])
    params = ["start: i64", "x: u8", *(p + ": i64" for p in PARAMETERS[1:])]
    arrays = ", ".join(f"{name}: &mut [u8; {n}]" for name, n in ROOTS.items())
    src = f"""fn put(a: &mut [u8], b: &[u8], c: &mut [u8], z: Box<u8>)
    requires a.len() > 0
    requires b.len() > 0
    requires c.len() > 0
{{
    a[0] = b[0];
    c[0] = *z;
}}

fn fill({arrays}, {", ".join(params)})
    uses alloc
{requires(domains)}
{{
{ENDPOINTS}
    match box_try_new(x) {{
        Some(z) => {{
            put(&mut p0[a + 0..b + 0], &p1[a + 0..b + 0], &mut p2[a + 0..b + 0], z);
        }}
        None => {{}}
    }}
}}

fn main() {{}}
""".encode()
    bounds = ", ".join(f"⟨{lo},{hi}⟩" for lo, hi in domains)
    return src, f"⟨{SIZE},{bounds}⟩"


def sample(finish, shift, checks):
    # Fix the lower endpoint at its maximum. Witness a successful allocation
    # and follow the checked temporaries up to the failing goal.
    span = -2 * shift
    upper = finish + span
    return {"x0_start": 10, "x0_step": 2, "x0_delta": 2,
            "x0_finish": finish, "x0_stride": -2, "x0_shift": shift,
            "x0_offset": 4, "x0_lo": 14, "x0_a": 14,
            "x0_span": span, "x0_hi": upper, "x0_b": upper,
            **temps(1, *([14, upper] * checks))}


CHANGES = list(range(4, 25))
EMPTY = tuple(f"main::fill#s17.precondition.{i}" for i in (1, 2, 3))
EDITS = (
    ("Empty", *fixture((18, 21)), CHANGES, EMPTY, [sample(18, 2, 6)] * 3, {}, ("cr6", "t0_0"), False),
    ("Long", *fixture((19, 22)), CHANGES, "main::fill#s10.bounds.2", sample(22, -3, 1),
     {}, ("cr6", "t0_0"), False),
)
CASES = (("Loans", fixture(MIXED[6]), 24,
          "d9dfe407ebeaf57c8ab4d631f6187c64dfc28a82cf51c85a77dbe3e141510835", EDITS),)

MODULES = ["ObservedDualMixLoans"]
NAMES = [f"DualMix.Cases.Loans.{name}" for name in ("source", "matched", "valid", "correct")]
CONTROLS = [".".join(filter(None, ("DualMix.Cases.Loans", edit, scope, name)))
            for edit, _, _, _, failed, values, *_ in EDITS
            for scope, _, _ in probes(failed, values)
            for name in ("false_row", "rejected")]


def generate(directory, exe, work, controls, kamotsu):
    generate_cases(directory, exe, work, controls, kamotsu, "DualMix", CASES, ROOTS, signed=True)
