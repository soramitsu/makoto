// Included only in the disposable five-output table harness. Keep the
// original stdio writes. A completed line enters the journal when its
// LF is submitted, independently of buffering or eventual flush order.
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    unsigned char tag;
    const char *path;
    FILE *file;
    int opened;
    unsigned char line[4096];
    size_t used;
} OutputChannel;

static OutputChannel output_owner = {.tag = 'A'};
static OutputChannel output_reply = {.tag = 'R'};
static OutputChannel output_files[] = {
    {.tag = 'P', .path = "plain.search"},
    {.tag = 'T', .path = "transfer.log"},
    {.tag = 'L', .path = "lookup.log"},
};

static unsigned char output_journal[256 * 1024];
static size_t output_length;

// Defined before the stdio redirects so a failed check cannot recurse.
#define OUTPUT_CHECK(test) do { if (!(test)) { \
    fprintf(stderr, "output observer line %d: %s\n", __LINE__, #test); exit(1); \
} } while (0)

static FILE *output_open(const char *path, const char *mode) {
    for (size_t i = 0; i < sizeof(output_files) / sizeof(output_files[0]); ++i) {
        OutputChannel *out = &output_files[i];
        if (strcmp(path, out->path) != 0) continue;
        // The driver removes transfer.log before launching the process.
        const char *expected = out->opened || out->tag == 'T' ? "a" : "w";
        OUTPUT_CHECK(!out->file && strcmp(mode, expected) == 0);
        out->file = fopen(path, mode);
        OUTPUT_CHECK(out->file);
        out->opened = 1;
        return out->file;
    }
    OUTPUT_CHECK(0);
}

static OutputChannel *output_channel(FILE *file) {
    OUTPUT_CHECK(file);
    if (file == stdout) return &output_reply;
    if (file == stderr) return &output_owner;
    for (size_t i = 0; i < sizeof(output_files) / sizeof(output_files[0]); ++i)
        if (file == output_files[i].file) return &output_files[i];
    OUTPUT_CHECK(0);
}

static int output_close(FILE *file) {
    OutputChannel *out = output_channel(file);
    OUTPUT_CHECK(out->file && !out->used && !ferror(file));
    OUTPUT_CHECK(fclose(file) == 0);
    out->file = NULL;
    return 0;
}

static void output_record(FILE *file, const void *data, size_t count) {
    OutputChannel *out = output_channel(file);
    const unsigned char *bytes = data;
    for (size_t i = 0; i < count; ++i) {
        OUTPUT_CHECK(out->used < sizeof(out->line));
        out->line[out->used++] = bytes[i];
        if (bytes[i] != '\n') continue;
        OUTPUT_CHECK(1 + out->used <= sizeof(output_journal) - output_length);
        output_journal[output_length++] = out->tag;
        memcpy(output_journal + output_length, out->line, out->used);
        output_length += out->used;
        out->used = 0;
    }
}

// The fixture's formats use integers, characters and strings. Copy
// the argument list so even expressions with effects are evaluated once.
#if defined(__GNUC__) || defined(__clang__)
__attribute__((format(printf, 2, 3)))
#endif
static int output_fprintf(FILE *file, const char *format, ...) {
    char text[4096];
    va_list args, copy;
    va_start(args, format);
    va_copy(copy, args);
    int n = vsnprintf(text, sizeof(text), format, copy);
    va_end(copy);
    OUTPUT_CHECK(n >= 0 && (size_t)n < sizeof(text));
    int written = vfprintf(file, format, args);
    va_end(args);
    OUTPUT_CHECK(written == n);
    output_record(file, text, (size_t)n);
    return written;
}

static int output_fputs(const char *text, FILE *file) {
    int result = fputs(text, file);
    OUTPUT_CHECK(result >= 0);
    output_record(file, text, strlen(text));
    return result;
}

static int output_fputc(int c, FILE *file) {
    unsigned char b = (unsigned char)c;
    int result = fputc(c, file);
    OUTPUT_CHECK(result == b);
    output_record(file, &b, 1);
    return result;
}

static size_t output_fwrite(const void *data, size_t size, size_t n, FILE *file) {
    if (!size || !n) return fwrite(data, size, n, file);
    OUTPUT_CHECK(n <= sizeof(output_journal) / size);
    size_t result = fwrite(data, size, n, file);
    OUTPUT_CHECK(result == n);
    output_record(file, data, size * n);
    return result;
}

static void output_finish(void) {
    OUTPUT_CHECK(fflush(stdout) == 0 && !ferror(stdout) && !output_reply.used);
    OUTPUT_CHECK(fflush(stderr) == 0 && !ferror(stderr) && !output_owner.used);
    for (size_t i = 0; i < sizeof(output_files) / sizeof(output_files[0]); ++i) {
        OutputChannel *out = &output_files[i];
        OUTPUT_CHECK(out->opened && !out->file && !out->used);
    }
    FILE *journal = fopen("output.lines", "wb");
    OUTPUT_CHECK(journal);
    OUTPUT_CHECK(fwrite(output_journal, 1, output_length, journal) == output_length);
    OUTPUT_CHECK(fclose(journal) == 0);
}

#undef OUTPUT_CHECK
#undef fopen
#undef fclose
#undef printf
#undef fprintf
#undef fputs
#undef fputc
#undef putchar
#undef fwrite
#define fopen output_open
#define fclose output_close
#define printf(...) output_fprintf(stdout, __VA_ARGS__)
#define fprintf output_fprintf
#define fputs output_fputs
#define fputc output_fputc
#define putchar(c) output_fputc((c), stdout)
#define fwrite output_fwrite
