"""Project mk_fn25 through mk_fn27, the string accessors and their arithmetic.

The projection admits two variants per marked expression. Every other
instruction, including the guards, loop edges and unsigned narrowing, must
match the reviewed translation. The full release digest is also mandatory
at the outside boundary. Mutants go through the same operand decoder.
"""
from hashlib import sha256
from pathlib import Path
import re

from get_allocation import require
from linked_goals import prove_module
from wide_reserve import PROCESS

# Fields in SearchC.Program order. In each pair the first operand is the
# released one and the second supplies an independent control.
FIELDS = {
    "zeroLength": {"((*v0).f0).len": "true", "0": "false"},
    "firstByte": {"v2": "true", "0": "false"},
    "skipByte": {"1": "1", "2": "2"},
    "wrongFactor": {"3": "3", "2": "2"},
    "nextByte": {"v7": ".saved", "v5": ".advanced"},
    "wrongDivisor": {"4": "4", "3": "3"},
    "quotient": {"1": "true", "0": "false"},
    "skipComparison": {"1": "1", "2": "2"},
    "shifted": {"v10": ".saved", "v8": ".advanced"},
    "overlook": {"0": "false", "1": "true"},
    "skipEntry": {"1": "1", "2": "2"},
    "firstEntry": {"v9": "true", "0": "false"},
    "nextEntry": {"v7": ".saved", "v5": ".advanced"},
}

SCHEMAS = (
    """static inline uint64_t mk_i_mask(unsigned width) {
    return UINT64_MAX >> ((64U - width) & 63U);
}""",
    """static inline uint64_t mk_i_narrow(uint64_t x, unsigned width) {
    return x & mk_i_mask(width);
}""",
    """static inline uint64_t mk_i_udivrem(uint64_t a, uint64_t b, int remainder) {
    if (b == 0) return 0;
    return remainder ? a % b : a / b;
}""",
    """static uint64_t mk_fn25(mk_s5 *v0) {
    (void)&v0;
    MK_UNUSED_LOCAL uint64_t v1, v2, v3, v4, v5, v7, v8, v9, v11, v12, v13;
    MK_UNUSED_LOCAL uint8_t v6, v10;
    v1 = UINT64_C(0);
    v2 = UINT64_C(0);
    v3 = mk_fn38(&((*v0)));
    v4 = v3;
    v5 = v2;
    for (;;) {
        v6 = ((uint64_t)(v5) < (uint64_t)(v4));
        if (!(v6)) break;
        v7 = v5;
        v8 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(@skipByte@)), 64);
        v5 = v8;
        v9 = mk_i_narrow((uint64_t)(v1) * (uint64_t)(UINT64_C(@wrongFactor@)), 64);
        v10 = mk_fn33(&((*v0)), @nextByte@);
        v11 = mk_i_narrow((uint64_t)(v10), 64);
        v12 = mk_i_narrow((uint64_t)(v9) + (uint64_t)(v11), 64);
        v13 = mk_i_udivrem(v12, UINT64_C(@wrongDivisor@), @quotient@);
        v1 = v13;
    }
    return v1;
}""",
    """static uint8_t mk_fn26(mk_s5 *v0, mk_s5 *v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL uint64_t v2, v3, v5, v6, v7, v8, v10, v11;
    MK_UNUSED_LOCAL uint8_t v4, v9, v12, v13, v14;
    v2 = mk_fn38(&((*v0)));
    v3 = mk_fn38(&((*v1)));
    v4 = !(((v2) == (v3)));
    if (v4) {
        return 0;
    }
    v5 = UINT64_C(0);
    v6 = mk_fn38(&((*v0)));
    v7 = v6;
    v8 = v5;
    for (;;) {
        v9 = ((uint64_t)(v8) < (uint64_t)(v7));
        if (!(v9)) break;
        v10 = v8;
        v11 = mk_i_narrow((uint64_t)(v8) + (uint64_t)(UINT64_C(@skipComparison@)), 64);
        v8 = v11;
        v12 = mk_fn33(&((*v0)), v10);
        v13 = mk_fn33(&((*v1)), @shifted@);
        v14 = !(((v12) == (v13)));
        if (v14) {
            return @overlook@;
        }
    }
    return 1;
}""",
    """static mk_opt_uint64_t mk_fn27(mk_vec_mk_s6 *v0, mk_s5 *v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_opt_uint64_t v11, v12;
    MK_UNUSED_LOCAL uint64_t v2, v3, v4, v5, v7, v8, v9;
    MK_UNUSED_LOCAL uint8_t v6, v10;
    v2 = UINT64_C(0);
    v3 = ((*v0)).len;
    v4 = v3;
    v5 = v2;
    for (;;) {
        v6 = ((uint64_t)(v5) < (uint64_t)(v4));
        if (!(v6)) break;
        v7 = v5;
        v8 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(@skipEntry@)), 64);
        v5 = v8;
        v9 = ((v7) < ((*v0)).len ? (v7) : (v7) % (((*v0)).len + (((*v0)).len == 0)));
        v10 = mk_fn26(&((*v0).ptr[@firstEntry@].f0), &((*v1)));
        if (v10) {
            v11 = (mk_opt_uint64_t){ .tag = 1, .value = @nextEntry@ };
            return v11;
        }
    }
    v12 = (mk_opt_uint64_t){0};
    return v12;
}""",
    """static uint8_t mk_fn33(mk_s5 *v0, uint64_t v1) {
    (void)&v0;
    (void)&v1;
    uint64_t v2;
    (void)&v2;
    uint8_t v3;
    (void)&v3;
    v2 = ((v1) < ((*v0).f0).len ? (v1) : (v1) % (((*v0).f0).len + (((*v0).f0).len == 0)));
    v3 = (*v0).f0.ptr[@firstByte@];
    return v3;
}""",
    """static uint64_t mk_fn38(mk_s5 *v0) {
    (void)&v0;
    uint64_t v1;
    (void)&v1;
    v1 = @zeroLength@;
    return v1;
}""",
)


def project(source):
    values = {}
    spans = {}
    for schema in SCHEMAS:
        header = schema.splitlines()[0]
        require(source.count(header) == 1, f"missing or repeated {header}")
        if " mk_fn" in header:
            require(source.count(header.removesuffix(" {") + ";") == 1, f"wrong prototype for {header}")
        pieces = schema.split("@")
        pattern = re.escape(pieces[0])
        for name, tail in zip(pieces[1::2], pieces[2::2], strict=True):
            choices = "|".join(map(re.escape, FIELDS[name]))
            pattern += f"(?P<{name}>{choices})" + re.escape(tail)
        match = re.compile(pattern).match(source, source.index(header))
        require(match, f"unrecognized C instructions in {header}")
        for name, text in match.groupdict().items():
            require(name not in values, f"repeated C search operand {name}")
            values[name] = FIELDS[name][text]
            spans[name] = match.span(name)
    require(values.keys() == FIELDS.keys(), "missing C search operands")
    return "⟨" + ", ".join(values[name] for name in FIELDS) + "⟩", spans


def render(raw: bytes):
    require(sha256(raw).hexdigest() == PROCESS, "review changed C before search replay")
    source = raw.decode("ascii")
    code, spans = project(source)
    edits = []
    for name, (before, after) in FIELDS.items():
        start, end = spans[name]
        require(source[start:end] == before, f"changed search site {name}")
        changed, _ = project(source[:start] + after + source[end:])
        require(changed != code, f"ineffective search control {name}")
        edits.append(f"private def {name} : Program := {changed}")
    template = Path(__file__).with_name("SearchC.lean.inc").read_text(encoding="utf-8")
    require(template.count("@program@") == template.count("@edits@") == 1, "review C search markers")
    return template.replace("@program@", code).replace("@edits@", "\n".join(edits))


def check(work, env):
    prove_module(work, "SearchC", "", render((work / "process.c").read_bytes()), env)
    print(f"Checked the C hash, comparison, search and accessors with {len(FIELDS)} altered operands.", flush=True)
