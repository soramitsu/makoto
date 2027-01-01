// Check that the ELF object of a program says what its Mach-O object says.
//   same PROGRAM.macho PROGRAM.elf
// The two writers share the generator, so the contents have to agree: the
// code of every function apart from the instructions that make room for its
// frame, the constants, the globals, and the name and place of every
// symbol and relocation. The start of a function is computed here again
// from the size of the frame, for pages of 16 KiB and of 4 KiB.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct file { uint8_t *data; size_t size; };
// An object, however it is written. A place is a section and an offset.
enum { CODE = 1, CONSTANTS = 2, GLOBALS = 3 };
struct symbol { const char *name; int section, shared; uint64_t at; };
struct relocation { uint64_t at; uint32_t symbol; int kind; };
struct object {
    const uint8_t *code, *constants;
    uint64_t code_size, constants_size, globals_size;
    struct symbol *symbols;
    struct relocation *relocations;
    uint32_t symbol_count, relocation_count;
};

static _Noreturn void differ(const char *what, uint64_t where) {
    printf("the objects differ in %s %llu\n", what, (unsigned long long)where);
    exit(1);
}

static struct file load(const char *name) {
    struct file f;
    FILE *in = fopen(name, "rb");
    if (!in || fseek(in, 0, SEEK_END)) { fprintf(stderr, "same: cannot read %s\n", name); exit(2); }
    f.size = (size_t)ftell(in);
    rewind(in);
    f.data = malloc(f.size + 1);
    if (!f.data || fread(f.data, 1, f.size, in) != f.size) { fprintf(stderr, "same: cannot read %s\n", name); exit(2); }
    fclose(in);
    return f;
}

// A number of n bytes at an offset of the file.
static uint64_t get(struct file f, uint64_t at, int n) {
    uint64_t v = 0;
    if (at > f.size || (uint64_t)n > f.size - at) differ("the size of a file, at byte", at);
    for (int i = n - 1; i >= 0; i--) v = v << 8 | f.data[at + i];
    return v;
}

static const uint8_t *range(struct file f, uint64_t at, uint64_t size) {
    if (at > f.size || size > f.size - at) differ("the size of a file, at byte", at);
    return f.data + at;
}

static struct object macho(struct file f) {
    struct object o = {0};
    // One segment with three sections, then the version and the symbols.
    uint64_t s = 32 + 72, symtab = s + 3 * 80 + 24, bases[4] = {0};
    if (get(f, 0, 4) != 0xfeedfacf || get(f, symtab, 4) != 2) differ("the form of the Mach-O file", 0);
    for (int i = 0; i < 3; i++) bases[i + 1] = get(f, s + 80 * i + 32, 8);
    o.code_size = get(f, s + 40, 8);
    o.constants_size = get(f, s + 80 + 40, 8);
    o.globals_size = get(f, s + 160 + 40, 8);
    o.code = range(f, get(f, s + 48, 4), o.code_size);
    o.constants = range(f, get(f, s + 80 + 48, 4), o.constants_size);
    o.symbol_count = (uint32_t)get(f, symtab + 12, 4);
    o.symbols = calloc(o.symbol_count + 1, sizeof *o.symbols);
    uint64_t table = get(f, symtab + 8, 4), strings = get(f, symtab + 16, 4);
    for (uint32_t i = 0; i < o.symbol_count; i++) {
        uint64_t at = table + 16 * i, type = get(f, at + 4, 1), section = get(f, at + 5, 1);
        const char *name = (const char *)range(f, strings + get(f, at, 4), 2);
        if (*name != '_') differ("the underscore of symbol", i);
        o.symbols[i] = (struct symbol){name + 1, (int)section, type & 1, get(f, at + 8, 8) - (section < 4 ? bases[section] : 0)};
    }
    o.relocation_count = (uint32_t)get(f, s + 60, 4);
    o.relocations = calloc(o.relocation_count + 1, sizeof *o.relocations);
    for (uint32_t i = 0; i < o.relocation_count; i++) {
        uint64_t at = get(f, s + 56, 4) + 8 * i, word = get(f, at + 4, 4);
        int kind = word >> 24 == 0x2d ? 283 : word >> 24 == 0x3d ? 275 : word >> 24 == 0x4c ? 277 : 0;
        o.relocations[i] = (struct relocation){get(f, at, 4), word & 0xffffff, kind};
    }
    return o;
}

static struct object elf(struct file f) {
    struct object o = {0};
    uint64_t table = get(f, 40, 8), at[9], size[9];
    if (get(f, 0, 4) != 0x464c457f || get(f, 18, 2) != 183 || get(f, 60, 2) != 9) differ("the form of the ELF file", 0);
    for (int i = 0; i < 9; i++) at[i] = get(f, table + 64 * i + 24, 8), size[i] = get(f, table + 64 * i + 32, 8);
    o.code_size = size[1], o.constants_size = size[3], o.globals_size = size[4];
    o.code = range(f, at[1], size[1]);
    o.constants = range(f, at[3], size[3]);
    o.symbol_count = (uint32_t)(size[6] / 24 - 1);
    o.symbols = calloc(o.symbol_count + 1, sizeof *o.symbols);
    for (uint32_t i = 0; i < o.symbol_count; i++) {
        uint64_t s = at[6] + 24 * (i + 1), section = get(f, s + 6, 2), end;
        const char *name = (const char *)range(f, at[7] + get(f, s, 4), 1);
        int kind = section == 1 ? CODE : section == 3 ? CONSTANTS : section == 4 ? GLOBALS : 0;
        o.symbols[i] = (struct symbol){name, kind, get(f, s + 4, 1) >> 4 == 1, get(f, s + 8, 8)};
        end = o.symbols[i].at + get(f, s + 16, 8);
        // The symbols of one section are in order and do not overlap.
        if (kind && end > (kind == CODE ? size[1] : kind == CONSTANTS ? size[3] : size[4])) differ("the size of symbol", i);
        if (i && kind && kind == o.symbols[i - 1].section && o.symbols[i - 1].at + get(f, s - 24 + 16, 8) > o.symbols[i].at) differ("the size of symbol", i - 1);
        // What is local comes first, and the header of the table says where it ends.
        if ((i + 1 < get(f, table + 64 * 6 + 44, 4)) == o.symbols[i].shared) differ("the order of symbol", i);
    }
    o.relocation_count = (uint32_t)(size[2] / 24);
    o.relocations = calloc(o.relocation_count + 1, sizeof *o.relocations);
    for (uint32_t i = 0; i < o.relocation_count; i++) {
        uint64_t r = at[2] + 24 * i;
        if (get(f, r + 16, 8)) differ("the addend of relocation", i);
        o.relocations[i] = (struct relocation){get(f, r, 8), (uint32_t)get(f, r + 12, 4) - 1, (int)get(f, r + 8, 4)};
    }
    return o;
}

static uint32_t word(const uint8_t *code, uint64_t at) {
    return (uint32_t)code[at] | (uint32_t)code[at + 1] << 8 | (uint32_t)code[at + 2] << 16 | (uint32_t)code[at + 3] << 24;
}

// The start of a function whose frame has size bytes, in at most 12 words.
static int start(uint32_t *w, uint64_t size, uint64_t page) {
    uint64_t pages = size / page, rest = size % page;
    int n = 0;
    w[n++] = 0xa9bf7bfd; // stp x29, x30, [sp, #-16]!
    w[n++] = 0x910003fd; // mov x29, sp
    if (pages) {
        // mov x17, #pages, without the halves that are zero
        if (pages & 0xffff) w[n++] = 0xd2800011 | (uint32_t)(pages & 0xffff) << 5;
        if (pages >> 16) w[n++] = (pages & 0xffff ? 0xf2a00011 : 0xd2a00011) | (uint32_t)(pages >> 16) << 5;
        w[n++] = 0xd14003ff | (uint32_t)(page / 4096) << 10; // sub sp, sp, #page
        w[n++] = 0xf90003ff; // str xzr, [sp]
        w[n++] = 0xf1000631; // subs x17, x17, #1
        w[n++] = 0x54ffffa1; // b.ne to the sub
    }
    if (rest >= 4096) w[n++] = 0xd14003ff | (uint32_t)(rest / 4096) << 10;
    if (rest % 4096) w[n++] = 0xd10003ff | (uint32_t)(rest % 4096) << 10;
    if (pages && rest) w[n++] = 0xf90003ff;
    return n;
}

// The size of the frame from such a start, for pages of 16 KiB.
static uint64_t frame(const uint8_t *code, uint64_t at, uint64_t end) {
    uint64_t pages = 0, rest = 0;
    at += 8;
    if (at < end && (word(code, at) & 0xffe0001f) == 0xd2800011) pages = word(code, at) >> 5 & 0xffff, at += 4;
    if (at < end && (word(code, at) & 0xdfe0001f) == 0xd2a00011) pages |= (uint64_t)(word(code, at) >> 5 & 0xffff) << 16, at += 4;
    if (pages) at += 16;
    if (at < end && (word(code, at) & 0xffc003ff) == 0xd14003ff) rest = (uint64_t)(word(code, at) >> 10 & 0xfff) << 12, at += 4;
    if (at < end && (word(code, at) & 0xffc003ff) == 0xd10003ff) rest += word(code, at) >> 10 & 0xfff;
    return pages * 16384 + rest;
}

int main(int argc, char **argv) {
    if (argc != 3) { fputs("see the head of same.c\n", stderr); return 2; }
    struct object m = macho(load(argv[1])), e = elf(load(argv[2]));
    if (m.symbol_count != e.symbol_count) differ("the number of symbols", e.symbol_count);
    if (m.relocation_count != e.relocation_count) differ("the number of relocations", e.relocation_count);
    if (m.constants_size != e.constants_size || memcmp(m.constants, e.constants, e.constants_size)) differ("the constants", 0);
    if (m.globals_size != e.globals_size) differ("the size of the globals", e.globals_size);
    for (uint32_t i = 0; i < m.symbol_count; i++) {
        struct symbol a = m.symbols[i], b = e.symbols[i];
        if (strcmp(a.name, b.name) || a.section != b.section || a.shared != b.shared) differ("symbol", i);
        if (a.section != CODE && a.at != b.at) differ("the place of symbol", i);
    }
    // The functions are first, in order, and the entry point is the last
    // symbol that is defined.
    uint32_t next = 0, functions = 0, probed = 0;
    for (uint32_t i = 0; i < m.symbol_count; i++) {
        if (m.symbols[i].section != CODE) continue;
        uint32_t following = i + 1;
        while (following < m.symbol_count && m.symbols[following].section != CODE) following++;
        int last = following == m.symbol_count;
        uint64_t from = m.symbols[i].at, to = last ? m.code_size : m.symbols[following].at;
        uint64_t other = e.symbols[i].at, end = last ? e.code_size : e.symbols[following].at;
        uint32_t want[12];
        uint64_t size = frame(m.code, from, to);
        int a = start(want, size, 16384);
        for (int k = 0; k < a; k++) if (from + 4 * k >= to || word(m.code, from + 4 * k) != want[k]) differ("the start on macOS of function", i);
        int b = start(want, size, 4096);
        for (int k = 0; k < b; k++) if (other + 4 * k >= end || word(e.code, other + 4 * k) != want[k]) differ("the start on Linux of function", i);
        if (to - from - 4 * a != end - other - 4 * b || memcmp(m.code + from + 4 * a, e.code + other + 4 * b, to - from - 4 * a)) differ("the code of function", i);
        for (; next < m.relocation_count && m.relocations[next].at < to; next++) {
            struct relocation r = m.relocations[next], s = e.relocations[next];
            if (r.at - from - 4 * a != s.at - other - 4 * b || r.symbol != s.symbol || r.kind != s.kind || !r.kind) differ("relocation", next);
        }
        functions++;
        probed += size >= 4096;
    }
    if (next != m.relocation_count) differ("relocation", next);
    printf("%u functions, %u of them with other probes, %u relocations and %u symbols agree\n", functions, probed, next, m.symbol_count);
    return 0;
}
