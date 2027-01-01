// Change one thing in an ELF file for arm64, for the tests of link.sh and
// verify.sh. The parts are located from the headers of the file.
//   tamper FILE show PART                    print its offset and size
//   tamper FILE show relocations             print their number
//   tamper FILE flip PART N OUT              change the lowest bit of byte N
//   tamper FILE grow SECTION N OUT           add N to the size of a section
//   tamper FILE type SECTION N OUT           give a section another type
//   tamper FILE flags SECTION N OUT          give a section other flags
//   tamper FILE relocation N FIELD OUT       change a relocation of .text
//   tamper FILE rename FROM TO OUT           rename a symbol, to no longer a name
//   tamper FILE symbol NAME N OUT            give a symbol another kind
//   tamper FILE add NAME OUT                 add an undefined symbol
//   tamper FILE remove NAME OUT              remove an undefined symbol
//   tamper FILE cut N OUT                    drop the last N bytes
//   tamper FILE extend N OUT                 add N zero bytes at the end
// PART is header, segments, sections or the name of a section. FIELD is
// address, symbol, type or addend.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct header {
    uint8_t magic[16];
    uint16_t type, machine;
    uint32_t version;
    uint64_t entry, segments, sections;
    uint32_t flags;
    uint16_t size, segment_size, segment_count, section_size, section_count, names;
};
struct section {
    uint32_t name, type;
    uint64_t flags, address, offset, size;
    uint32_t link, info;
    uint64_t alignment, each;
};
struct symbol { uint32_t name; uint8_t kind, other; uint16_t section; uint64_t value, size; };
struct relocation { uint64_t address; uint32_t type, symbol; int64_t addend; };

// Additions go to the end of the file, so the buffer has room for them.
enum { ROOM = 1 << 20 };
static uint8_t *file;
static size_t size;

static void die(const char *text, const char *name) {
    fprintf(stderr, "tamper: %s %s\n", text, name);
    exit(2);
}

static void read_file(const char *name) {
    FILE *in = fopen(name, "rb");
    if (!in || fseek(in, 0, SEEK_END)) die("cannot read", name);
    size = (size_t)ftell(in);
    rewind(in);
    file = calloc(1, size + ROOM);
    if (!file || fread(file, 1, size, in) != size) die("cannot read", name);
    fclose(in);
    if (size < sizeof(struct header) || memcmp(file, "\177ELF\2\1\1", 7)) die("not an ELF file:", name);
}

static void write_file(const char *name) {
    FILE *out = fopen(name, "wb");
    if (!out || fwrite(file, 1, size, out) != size || fclose(out)) die("cannot write", name);
}

static struct header *header(void) { return (void *)file; }
static struct section *section(size_t i) { return (struct section *)(void *)(file + header()->sections) + i; }

static struct section *find(const char *name) {
    struct section *names = section(header()->names);
    for (size_t i = 1; i < header()->section_count; i++)
        if (!strcmp((char *)file + names->offset + section(i)->name, name)) return section(i);
    return NULL;
}

static struct section *need(const char *name) {
    struct section *s = find(name);
    if (!s) die("no section", name);
    return s;
}

static void part(const char *name, size_t *from, size_t *count) {
    struct section *s;
    if (!strcmp(name, "header")) *from = 0, *count = sizeof(struct header);
    else if (!strcmp(name, "segments")) *from = header()->segments, *count = (size_t)header()->segment_count * header()->segment_size;
    else if (!strcmp(name, "sections")) *from = header()->sections, *count = (size_t)header()->section_count * header()->section_size;
    else if ((s = find(name)) && s->type != 8) *from = s->offset, *count = s->size;
    else die("no part", name);
}

// A copy at the end of the file, with extra bytes behind it.
static void *moved(struct section *s, size_t extra) {
    size = (size + 15) / 16 * 16;
    if (s->size + extra > ROOM - 64) die("too large:", "the addition");
    void *at = memcpy(file + size, file + s->offset, s->size);
    s->offset = size;
    s->size += extra;
    size += s->size;
    return at;
}

static struct symbol *symbol(const char *name, int undefined) {
    struct section *table = need(".symtab");
    struct symbol *s = (void *)(file + table->offset);
    for (size_t i = 1; i < table->size / sizeof *s; i++)
        if ((!undefined || !s[i].section) && !strcmp((char *)file + need(".strtab")->offset + s[i].name, name)) return s + i;
    die("no symbol", name);
    return NULL;
}

static void relocation(size_t n, const char *field) {
    struct section *table = need(".rela.text");
    if (n >= table->size / sizeof(struct relocation)) die("no relocation", "with this number");
    struct relocation *r = (struct relocation *)(void *)(file + table->offset) + n;
    size_t symbols = need(".symtab")->size / sizeof(struct symbol);
    if (!strcmp(field, "address")) r->address += 4;
    else if (!strcmp(field, "symbol")) r->symbol = r->symbol + 1 < symbols ? r->symbol + 1 : 1;
    // CALL26 becomes JUMP26, ADR_PREL_PG_HI21 its form without a check, and
    // ADD_ABS_LO12_NC the one for a load of a byte.
    else if (!strcmp(field, "type")) r->type = r->type == 283 ? 282 : r->type + 1;
    else if (!strcmp(field, "addend")) r->addend += 4;
    else die("no field", field);
}

static void rename_symbol(const char *from, const char *to) {
    struct section *names = need(".strtab");
    size_t length = strlen(from) + 1, seen = 0;
    if (strlen(to) + 1 > length) die("too long:", to);
    for (size_t i = names->offset + 1; i + length <= names->offset + names->size; i++) {
        if (file[i - 1] || memcmp(file + i, from, length)) continue;
        memset(file + i, 0, length);
        memcpy(file + i, to, strlen(to));
        seen++;
    }
    if (!seen) die("no symbol", from);
}

static void add(const char *name) {
    struct section *table = need(".symtab"), *names = need(".strtab");
    struct symbol new = {.name = (uint32_t)names->size, .kind = 16};
    size_t count = table->size / sizeof new;
    struct symbol *all = moved(table, sizeof new);
    all[count] = new;
    char *text = moved(names, strlen(name) + 1);
    strcpy(text + new.name, name);
}

// The symbols behind it move up, so relocations against them now name
// another symbol, as in a file that never had this one.
static void remove_symbol(const char *name) {
    struct section *table = need(".symtab");
    struct symbol *s = symbol(name, 1), *end = (void *)(file + table->offset + table->size);
    memmove(s, s + 1, (size_t)(end - (s + 1)) * sizeof *s);
    table->size -= sizeof *s;
}

static size_t number(const char *text) { return (size_t)strtoull(text, NULL, 10); }

int main(int argc, char **argv) {
    if (argc < 4) die("see the head of", "tamper.c");
    const char *what = argv[2], *first = argv[3], *second = argc > 5 ? argv[4] : "";
    size_t from, count;
    read_file(argv[1]);
    if (!strcmp(what, "show") && !strcmp(first, "relocations")) { printf("%zu\n", (size_t)(need(".rela.text")->size / sizeof(struct relocation))); return 0; }
    if (!strcmp(what, "show")) { part(first, &from, &count); printf("%zu %zu\n", from, count); return 0; }
    if (!strcmp(what, "flip")) {
        part(first, &from, &count);
        if (number(second) >= count) die("too few bytes in", first);
        file[from + number(second)] ^= 1;
    } else if (!strcmp(what, "grow")) need(first)->size += number(second);
    else if (!strcmp(what, "type")) need(first)->type = (uint32_t)number(second);
    else if (!strcmp(what, "flags")) need(first)->flags = number(second);
    else if (!strcmp(what, "relocation")) relocation(number(first), second);
    else if (!strcmp(what, "rename")) rename_symbol(first, second);
    else if (!strcmp(what, "symbol")) symbol(first, 0)->kind = (uint8_t)number(second);
    else if (!strcmp(what, "add")) add(first);
    else if (!strcmp(what, "remove")) remove_symbol(first);
    else if (!strcmp(what, "cut")) size -= number(first);
    else if (!strcmp(what, "extend")) size += number(first);
    else die("no change", what);
    write_file(argv[argc - 1]);
    return 0;
}
