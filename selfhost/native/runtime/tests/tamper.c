// Change one thing in a Mach-O file for arm64, for the tests of link.sh and
// verify.sh. The parts are located from the headers of the file.
//   tamper FILE show PART                    print its offset and size
//   tamper FILE show relocations             print their number
//   tamper FILE flip PART N OUT              change the lowest bit of byte N
//   tamper FILE grow SEGMENT,SECTION N OUT   add N to the size of a section
//   tamper FILE section SEGMENT,SECTION NAME OUT     give a section another name
//   tamper FILE relocation N FIELD OUT       change a relocation of __text
//   tamper FILE rename FROM TO OUT           rename a symbol, to no longer a name
//   tamper FILE add NAME OUT                 add an undefined symbol
//   tamper FILE remove NAME OUT              remove an undefined symbol
//   tamper FILE imports DELTA OUT            change the number of bound imports
//   tamper FILE cut N OUT                    drop the last N bytes
//   tamper FILE extend N OUT                 add N zero bytes at the end
// PART is header, commands, symbols, strings, indirect, fixups, signature
// or SEGMENT,SECTION. FIELD is address, symbol, type, length, pcrel, extern
// or addend.
#include <mach-o/fixup-chains.h>
#include <mach-o/loader.h>
#include <mach-o/nlist.h>
#include <mach-o/reloc.h>
#include <mach-o/arm64/reloc.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

// Additions go to the end of the file, so the buffer has room for them.
enum { ROOM = 1 << 20 };
static uint8_t *file;
static size_t size;

static struct symtab_command *symtab;
static struct dysymtab_command *dysymtab;
static struct section_64 *text;
static struct segment_command_64 *owner; // of the section found last
static struct linkedit_data_command *fixups, *signature;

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
}

static void write_file(const char *name) {
    FILE *out = fopen(name, "wb");
    if (!out || fwrite(file, 1, size, out) != size || fclose(out)) die("cannot write", name);
}

static struct section_64 *section(const char *name) {
    struct mach_header_64 *header = (void *)file;
    uint8_t *at = file + sizeof *header;
    for (uint32_t i = 0; i < header->ncmds; i++) {
        struct segment_command_64 *segment = (void *)at;
        struct section_64 *s = (void *)(segment + 1);
        for (uint32_t k = 0; segment->cmd == LC_SEGMENT_64 && k < segment->nsects; k++) {
            char full[40];
            snprintf(full, sizeof full, "%.16s,%.16s", s[k].segname, s[k].sectname);
            if (strcmp(full, name)) continue;
            owner = segment;
            return s + k;
        }
        at += segment->cmdsize;
    }
    return NULL;
}

static void commands(void) {
    struct mach_header_64 *header = (void *)file;
    if (size < sizeof *header || header->magic != MH_MAGIC_64) die("not a Mach-O file:", "the input");
    uint8_t *at = file + sizeof *header;
    for (uint32_t i = 0; i < header->ncmds; i++) {
        struct load_command *c = (void *)at;
        if (c->cmd == LC_SYMTAB) symtab = (void *)at;
        if (c->cmd == LC_DYSYMTAB) dysymtab = (void *)at;
        if (c->cmd == LC_DYLD_CHAINED_FIXUPS) fixups = (void *)at;
        if (c->cmd == LC_CODE_SIGNATURE) signature = (void *)at;
        at += c->cmdsize;
    }
    text = section("__TEXT,__text");
    if (!symtab || !dysymtab || !text) die("missing parts in", "the input");
}

static void part(const char *name, size_t *from, size_t *count) {
    struct mach_header_64 *header = (void *)file;
    struct section_64 *s;
    if (!strcmp(name, "header")) *from = 0, *count = sizeof *header;
    else if (!strcmp(name, "commands")) *from = sizeof *header, *count = header->sizeofcmds;
    else if (!strcmp(name, "symbols")) *from = symtab->symoff, *count = symtab->nsyms * sizeof(struct nlist_64);
    else if (!strcmp(name, "strings")) *from = symtab->stroff, *count = symtab->strsize;
    else if (!strcmp(name, "indirect")) *from = dysymtab->indirectsymoff, *count = dysymtab->nindirectsyms * 4;
    else if (fixups && !strcmp(name, "fixups")) *from = fixups->dataoff, *count = fixups->datasize;
    else if (signature && !strcmp(name, "signature")) *from = signature->dataoff, *count = signature->datasize;
    else if ((s = section(name)) && (s->flags & SECTION_TYPE) != S_ZEROFILL) *from = s->offset, *count = s->size;
    else die("no part", name);
}

static void *append(const void *data, size_t count, size_t extra) {
    size = (size + 15) / 16 * 16;
    if (count + extra > ROOM - 64) die("too large:", "the addition");
    void *at = file + size;
    memcpy(at, data, count);
    size += count + extra;
    return at;
}

// An addend is a relocation of its own in front of the one it belongs to.
static void addend(uint32_t n) {
    struct relocation_info *r = (void *)(file + text->reloff);
    if (n && r[n - 1].r_type == ARM64_RELOC_ADDEND) n--;
    if (r[n].r_type == ARM64_RELOC_ADDEND) {
        r[n].r_symbolnum += 4;
        return;
    }
    struct relocation_info *moved = append(r, text->nreloc * sizeof *r, sizeof *r);
    memmove(moved + n + 1, moved + n, (text->nreloc - n) * sizeof *r);
    moved[n].r_symbolnum = 4;
    moved[n].r_pcrel = 0;
    moved[n].r_length = 2;
    moved[n].r_extern = 0;
    moved[n].r_type = ARM64_RELOC_ADDEND;
    text->reloff = (uint32_t)((uint8_t *)moved - file);
    text->nreloc++;
}

static void relocation(uint32_t n, const char *field) {
    if (n >= text->nreloc) die("no relocation", "with this number");
    struct relocation_info *r = (struct relocation_info *)(void *)(file + text->reloff) + n;
    if (!strcmp(field, "address")) r->r_address += 4;
    else if (!strcmp(field, "symbol")) r->r_symbolnum = (r->r_symbolnum + 1) % symtab->nsyms;
    else if (!strcmp(field, "type")) r->r_type ^= 1;
    else if (!strcmp(field, "length")) r->r_length ^= 1;
    else if (!strcmp(field, "pcrel")) r->r_pcrel ^= 1;
    else if (!strcmp(field, "extern")) r->r_extern ^= 1;
    else if (!strcmp(field, "addend")) addend(n);
    else die("no field", field);
}

static struct nlist_64 *undefined(const char *name) {
    struct nlist_64 *s = (void *)(file + symtab->symoff);
    for (uint32_t i = 0; i < symtab->nsyms; i++)
        if ((s[i].n_type & N_TYPE) == N_UNDF && !strcmp((char *)file + symtab->stroff + s[i].n_un.n_strx, name)) return s + i;
    die("no undefined symbol", name);
    return NULL;
}

// Rename every occurrence: in the string table, and in an executable also
// in the names that the dynamic linker binds.
static void rename_symbol(const char *from, const char *to) {
    size_t length = strlen(from) + 1, seen = 0;
    if (strlen(to) + 1 > length) die("too long:", to);
    for (size_t i = 1; i + length <= size; i++) {
        if (file[i - 1] || memcmp(file + i, from, length)) continue;
        memset(file + i, 0, length);
        memcpy(file + i, to, strlen(to));
        seen++;
    }
    if (!seen) die("no symbol", from);
}

static void add(const char *name) {
    struct nlist_64 *table = append(file + symtab->symoff, symtab->nsyms * sizeof *table, sizeof *table);
    table[symtab->nsyms] = (struct nlist_64){.n_un.n_strx = symtab->strsize, .n_type = N_UNDF | N_EXT};
    symtab->symoff = (uint32_t)((uint8_t *)table - file);
    symtab->nsyms++;
    dysymtab->nundefsym++;
    char *names = append(file + symtab->stroff, symtab->strsize, strlen(name) + 1);
    strcpy(names + symtab->strsize, name);
    symtab->stroff = (uint32_t)((uint8_t *)names - file);
    symtab->strsize += strlen(name) + 1;
}

// The symbols behind it move up, so relocations against them now name
// another symbol, as in a file that never had this one.
static void remove_symbol(const char *name) {
    struct nlist_64 *s = undefined(name), *table = (void *)(file + symtab->symoff);
    memmove(s, s + 1, (size_t)(table + symtab->nsyms - (s + 1)) * sizeof *s);
    symtab->nsyms--;
    dysymtab->nundefsym--;
}

static size_t number(const char *text) { return (size_t)strtoull(text, NULL, 10); }

int main(int argc, char **argv) {
    if (argc < 4) die("see the head of", "tamper.c");
    const char *what = argv[2], *first = argv[3], *second = argc > 5 ? argv[4] : "";
    size_t from, count;
    read_file(argv[1]);
    commands();
    if (!strcmp(what, "show") && !strcmp(first, "relocations")) { printf("%u\n", text->nreloc); return 0; }
    if (!strcmp(what, "show")) { part(first, &from, &count); printf("%zu %zu\n", from, count); return 0; }
    if (!strcmp(what, "flip")) {
        part(first, &from, &count);
        if (number(second) >= count) die("too few bytes in", first);
        file[from + number(second)] ^= 1;
    } else if (!strcmp(what, "grow")) {
        struct section_64 *s = section(first);
        if (!s) die("no section", first);
        s->size += number(second);
        owner->vmsize += number(second);
    } else if (!strcmp(what, "section")) {
        struct section_64 *s = section(first);
        if (!s || strlen(second) > sizeof s->sectname) die("no section", first);
        memset(s->sectname, 0, sizeof s->sectname);
        memcpy(s->sectname, second, strlen(second));
    } else if (!strcmp(what, "relocation")) relocation((uint32_t)number(first), second);
    else if (!strcmp(what, "rename")) rename_symbol(first, second);
    else if (!strcmp(what, "add")) add(first);
    else if (!strcmp(what, "remove")) remove_symbol(first);
    else if (!strcmp(what, "imports")) {
        if (!fixups) die("no bound imports in", argv[1]);
        ((struct dyld_chained_fixups_header *)(void *)(file + fixups->dataoff))->imports_count += (uint32_t)atoi(first);
    } else if (!strcmp(what, "cut")) size -= number(first);
    else if (!strcmp(what, "extend")) size += number(first);
    else die("no change", what);
    write_file(argv[argc - 1]);
    return 0;
}
