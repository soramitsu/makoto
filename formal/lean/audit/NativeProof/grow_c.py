"""Read the pinned vector growth and heap allocation bodies as one closed program."""
from hashlib import sha256
from pathlib import Path
import re

from get_allocation import require
from linked_goals import prove_module
from wide_reserve import PROCESS


# Fixed syntax enforces order and all data dependencies. The numbered
# alternatives are operands and policies exercised by the mutation tests.
ALLOC = """static inline void *mk_heap_alloc(uint64_t size, uint64_t align) {
    (void)align;
    return calloc(1, size ? (size_t)size : 1);
}
static inline void *mk_heap_realloc(void *p, uint64_t old_size, uint64_t new_size, uint64_t align) {
    void *q = mk_heap_alloc(@useNewSize@, align);
    if (q && p) {
        memcpy(q, p, (size_t)(@minimum@));
        free(@releaseOld@);
    }
    return q;
}"""

GROW = """static inline void *mk_vec_grow(void *ptr, uint64_t len, uint64_t *cap, uint64_t n, uint64_t size, uint64_t align, uint8_t *ok) {
    const uint64_t limit = UINT64_C(@limit@)@scaleLimit@;
    *ok = 1;
    if (n @roomInclusive@ *cap - len) return ptr;
    *ok = 0;
    if (len > limit || n > limit - len) return ptr;
    uint64_t want = len + n;
    uint64_t next = *cap <= limit@half@ && *cap * @factor@ > want ? *cap * @factor@ : want;
    void *grown = mk_heap_realloc(@canonicalNull@, @oldScaled@, @newScaled@, align);
    if (!grown) return @keepOnError@;
    *cap = @commit@;
    *ok = @signal@;
    return grown;
}"""

FIELDS = {
    "limit": {"4611686018427387904": "4611686018427387904"},
    "scaleLimit": (" / size", ""),
    "roomInclusive": ("<=", "<"),
    "half": {" / 2": "2", "": "1"},
    "factor": {"2": "2", "1": "1"},
    "oldScaled": ("*cap * size", "*cap"),
    "newScaled": ("next * size", "next"),
    "canonicalNull": ("*cap ? ptr : 0", "ptr"),
    "useNewSize": ("new_size", "old_size"),
    "minimum": ("old_size < new_size ? old_size : new_size", "new_size"),
    "releaseOld": ("p", "q"),
    "keepOnError": ("ptr", "grown"),
    "commit": ("next", "*cap"),
    "signal": ("1", "0"),
}

EDITS = (
    ("noDouble", "*cap * 2 > want ? *cap * 2", "*cap * 1 > want ? *cap * 1"),
    ("exactFit", "n <= *cap - len", "n < *cap - len"),
    ("unscaled", "4611686018427387904) / size", "4611686018427387904)"),
    ("overDouble", "*cap <= limit / 2", "*cap <= limit"),
    ("shortCopy", "*cap * size, next * size", "*cap, next * size"),
    ("shortGrant", "next * size, align", "next, align"),
    ("oldGrant", "mk_heap_alloc(new_size", "mk_heap_alloc(old_size"),
    ("longCopy", "old_size < new_size ? old_size : new_size", "new_size"),
    ("freeNew", "free(p);", "free(q);"),
    ("keepSentinel", "*cap ? ptr : 0", "ptr"),
    ("stale", "*cap = next;", "*cap = *cap;"),
    ("silent", "*cap = next;\n    *ok = 1;", "*cap = next;\n    *ok = 0;"),
    ("lost", "if (!grown) return ptr;", "if (!grown) return grown;"),
)


def fragment(text, schema):
    first = schema.splitlines()[0]
    require(text.count(first) == 1, f"missing or repeated {first}")
    start = text.index(first)
    end = start
    for _ in range(schema.count("\n}")):
        end = text.index("\n}", end) + 2
    return text[start:end]


def project(source):
    found = {}
    for schema in (ALLOC, GROW):
        body = fragment(source, schema)
        pieces = re.split(r"@(\w+)@", schema)
        pattern = re.escape(pieces[0])
        for key, tail in zip(pieces[1::2], pieces[2::2], strict=True):
            choices = FIELDS[key]
            if key in found:
                pattern += f"(?P={key})"
            else:
                found[key] = None
                pattern += f"(?P<{key}>" + "|".join(map(re.escape, choices)) + ")"
            pattern += re.escape(tail)
        match = re.fullmatch(pattern, body)
        require(match is not None, "unsupported growth or allocator statement")
        for key, token in match.groupdict().items():
            choices = FIELDS[key]
            found[key] = choices[token] if isinstance(choices, dict) else str(token == choices[0]).lower()
    require(found.keys() == FIELDS.keys(), "missing growth operand")
    return "{ " + ", ".join(f"{k} := {found[k]}" for k in FIELDS) + " }"


def render(raw):
    require(sha256(raw).hexdigest() == PROCESS, "review changed process C before projecting growth")
    text = raw.decode("ascii")
    program = project(text)
    parts = "\n".join(fragment(text, schema) for schema in (ALLOC, GROW))
    edits = []
    seen = {program}
    for label, before, after in EDITS:
        require(parts.count(before) == 1, f"changed growth site {label}")
        changed = project(parts.replace(before, after))
        require(changed not in seen, f"ineffective or duplicate growth control {label}")
        seen.add(changed)
        edits.append(f"private def {label} : Program := {changed}")
    template = Path(__file__).with_name("GrowC.lean.inc").read_text(encoding="utf-8")
    require(template.count("@program@") == template.count("@edits@") == 1, "growth template sites")
    return template.replace("@program@", program).replace("@edits@", "\n".join(edits))


def check(work, env):
    prove_module(work, "GrowC", "", render((work / "process.c").read_bytes()), env)
    print(f"Checked projected allocation, reallocation and vector growth with {len(EDITS)} C edits.", flush=True)
