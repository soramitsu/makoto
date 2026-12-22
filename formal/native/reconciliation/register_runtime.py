"""Primitive slice of Sail 0.19's default GMP runtime.

Observe the source files handed to this build. The declaration checks bind
the value model to calls, widths, pointer directions and loop bounds. They
do not prove the C compiler, allocator, GMP, or the initialization of a
specific process. The token specifications follow sail.c and sail.h at
7ac8131a08d46be253625755d5a985be6920e876. See REGISTER-SOURCE-NOTICES.txt.
"""
from hashlib import sha256
import re

if __package__:
    from . import regenerated_census as census
else:
    import regenerated_census as census

check = census.check
INPUTS = {
    "sail_failure.c": "65550d3c8037a09cdfe06a813159465076512582605627c69b269fdcb57e86cf",
    "sail.c": "d5770a018f6fe7b4dae2eea68c1bbd807b1f3176009d91df33adc9f442bacb52",
    "sail.h": "59fe021abb80ec89b166001569e13f00fee5d5db0619f028ce946b5520144b46",
}
HEADER = [
    "typedef int64_t mach_int;",
    """static inline bool not(bool b)
{
     return !b;
}""",
    "typedef mpz_t sail_int;",
    "typedef uint64_t fbits;",
    """typedef struct {
  mp_bitcnt_t len;
  mpz_t *bits;
} lbits;""",
    "#define CREATE(type) create_ ## type",
    "#define RECREATE(type) recreate_ ## type",
    "#define COPY(type) copy_ ## type",
    "#define KILL(type) kill_ ## type",
    "#define EQUAL(type) eq_ ## type",
    "#define CONVERT_OF(type1, type2) convert_ ## type1 ## _of_ ## type2",
]
DECLARATIONS = {
    "sail_assert": r"""unit sail_assert(bool b, const_sail_string msg) {
      if (b) return UNIT;
      fprintf(stderr, "Assertion failed: %s\n", msg);
      exit(EXIT_FAILURE);
    }""",
    "safe_rshift": """fbits safe_rshift(const fbits x, const fbits n) {
      if (n >= 64) { return 0ul; } else { return x >> n; }
    }""",
    "update_fbits": """fbits update_fbits(const fbits op, const uint64_t n, const fbits bit) {
      if ((bit & 1) == 1) { return op | (bit << n); }
      else { return op & ~(bit << n); }
    }""",
    "normalize_lbits": """void normalize_lbits(lbits *rop) {
      mpz_set_ui(sail_lib_tmp1, 1);
      mpz_mul_2exp(sail_lib_tmp1, sail_lib_tmp1, rop->len);
      mpz_sub_ui(sail_lib_tmp1, sail_lib_tmp1, 1);
      mpz_and(*rop->bits, *rop->bits, sail_lib_tmp1);
    }""",
    "vector_subrange_lbits": """void vector_subrange_lbits(lbits *rop, const lbits op,
       const sail_int n_mpz, const sail_int m_mpz) {
      uint64_t n = mpz_get_ui(n_mpz);
      uint64_t m = mpz_get_ui(m_mpz);
      rop->len = n - (m - 1ul);
      mpz_fdiv_q_2exp(*rop->bits, *op.bits, m);
      normalize_lbits(rop);
    }""",
    "vector_update_subrange_lbits": """void vector_update_subrange_lbits(lbits *rop, const lbits op,
       const sail_int n_mpz, const sail_int m_mpz, const lbits slice) {
      uint64_t n = mpz_get_ui(n_mpz);
      uint64_t m = mpz_get_ui(m_mpz);
      mpz_set(*rop->bits, *op.bits);
      rop->len = op.len;
      for (uint64_t i = 0; i < n - (m - 1ul); i++) {
        if (mpz_tstbit(*slice.bits, i)) { mpz_setbit(*rop->bits, i + m); }
        else { mpz_clrbit(*rop->bits, i + m); }
      }
    }""",
    "zero_extend": """void zero_extend(lbits *rop, const lbits op, const sail_int len) {
      assert(op.len <= mpz_get_ui(len)); rop->len = mpz_get_ui(len); mpz_set(*rop->bits, *op.bits);
    }""",
    "CONVERT_OF(lbits, fbits)": """void CONVERT_OF(lbits, fbits)(lbits *rop, const fbits op,
        const uint64_t len, const bool direction) {
      rop->len = len;
      mpz_set_ui(*rop->bits, op & safe_rshift(UINT64_MAX, 64 - len));
    }""",
    "CONVERT_OF(fbits, lbits)": """fbits CONVERT_OF(fbits, lbits)(const lbits op,
        const bool direction) { return mpz_get_ui(*op.bits); }""",
    "CREATE(lbits)": """void CREATE(lbits)(lbits *rop) {
      rop->bits = (mpz_t *)sail_malloc(sizeof(mpz_t)); rop->len = 0; mpz_init(*rop->bits);
    }""",
    "RECREATE(lbits)": """void RECREATE(lbits)(lbits *rop) {
      rop->len = 0; mpz_set_ui(*rop->bits, 0);
    }""",
    "COPY(lbits)": """void COPY(lbits)(lbits *rop, const lbits op) {
      rop->len = op.len; mpz_set(*rop->bits, *op.bits);
    }""",
    "KILL(lbits)": """void KILL(lbits)(lbits *rop) {
      mpz_clear(*rop->bits); sail_free(rop->bits);
    }""",
    "sail_int_get_ui": """uint64_t sail_int_get_ui(const mpz_t op) { return mpz_get_ui(op); }""",
    "CONVERT_OF(sail_int, mach_int)": """void CONVERT_OF(sail_int, mach_int)(sail_int *rop,
        const mach_int op) { mpz_set_si(*rop, op); }""",
    "CREATE(sail_int)": "void CREATE(sail_int)(sail_int *rop) { mpz_init(*rop); }",
    "RECREATE(sail_int)": "void RECREATE(sail_int)(sail_int *rop) { mpz_set_ui(*rop, 0); }",
    "COPY(sail_int)": "void COPY(sail_int)(sail_int *rop, const sail_int op) { mpz_set(*rop, op); }",
    "KILL(sail_int)": "void KILL(sail_int)(sail_int *rop) { mpz_clear(*rop); }",
}
CONTROLS = [
    ("sail_assert", "if (b)", "if (!b)"),
    ("vector_update_subrange_lbits", "i < n", "i <= n"),
    ("vector_update_subrange_lbits", "mpz_clrbit", "mpz_setbit"),
    ("vector_subrange_lbits", "m - 1ul", "m + 1ul"),
    ("normalize_lbits", "mpz_and", "mpz_ior"),
    ("COPY(lbits)", "*rop->bits, *op.bits", "*op.bits, *rop->bits"),
    ("zero_extend", "assert(op.len <=", "assert(op.len >"),
    ("safe_rshift", "x >> n", "x << n"),
    ("update_fbits", "op | (bit", "op & (bit"),
]


def canonical(text):
    return b" ".join(census.lex(text.encode()))


def receipt(parts):
    return dict(inputs=INPUTS, declarations=HEADER,
                tokens_sha256={k: sha256(canonical(v)).hexdigest() for k, v in parts.items()},
                controls=[list(row) for row in CONTROLS])


def project(library):
    source = census.pin.read(library/"sail.c", 1 << 20, INPUTS["sail.c"]).decode()
    failures = census.pin.read(library/"sail_failure.c", 1 << 20, INPUTS["sail_failure.c"]).decode()
    header = census.pin.read(library/"sail.h", 1 << 20, INPUTS["sail.h"]).decode()
    for line in HEADER:
        check(header.count("\n"+line+"\n") == 1, "missing runtime declaration "+line)
    observed = {}
    for name, template in DECLARATIONS.items():
        signature = r"^\w+ " + re.escape(name) + r"\([^{};]+\)\s*\{.*?^\}"
        matches = re.findall(signature, failures if name == "sail_assert" else source, re.M | re.S)
        check(len(matches) == 1 and canonical(matches[0]) == canonical(template), "wrong runtime function "+name)
        observed[name], = matches
    for name, before, after in CONTROLS:
        changed = observed[name].replace(before, after, 1)
        check(canonical(changed) != canonical(DECLARATIONS[name]), "accepted runtime mutation "+before)
    return receipt(observed)


def verify(record):
    check(record == receipt(DECLARATIONS), "changed runtime observations")
