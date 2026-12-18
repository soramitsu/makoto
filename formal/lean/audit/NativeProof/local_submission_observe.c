// Only in a disposable audit build. Read back the actual bytes after each
// library call. These helpers precede both sets of stdio redirects.
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>

#define READBACK(test) do { if (!(test)) { \
    fprintf(stderr, "stdio readback line %d: %s\n", __LINE__, #test); exit(1); \
} } while (0)

typedef struct {
    const char *path;
    unsigned char tag;
    FILE *live;
    int reader;
    off_t offset;
} Readback;

static Readback destinations[] = {
    {.path = "plain.search", .tag = 'P'},
    {.path = "lookup.log", .tag = 'L'},
    {.path = "transfer.log", .tag = 'T'}
};
static Readback standard_error = {.tag = 'A', .reader = STDERR_FILENO};
static Readback standard_output = {.tag = 'R', .reader = STDOUT_FILENO};
static unsigned char submissions[1024 * 1024];
static size_t submitted;

static Readback *destination(FILE *f) {
    READBACK(f);
    if (f == stdout) return &standard_output;
    if (f == stderr) return &standard_error;
    for (size_t i = 0; i < sizeof(destinations) / sizeof(*destinations); ++i)
        if (destinations[i].live == f) return &destinations[i];
    READBACK(0);
}

static void save_submission(FILE *f, int op, int tag, const void *bytes, size_t n) {
    int fd = fileno(f);
    READBACK(fd >= 0 && fd < 256 && n <= 4096);
    READBACK(5 + n <= sizeof(submissions) - submitted);
    unsigned char *p = submissions + submitted;
    p[0] = (unsigned char)op;
    p[1] = (unsigned char)fd;
    p[2] = (unsigned char)tag;
    p[3] = (unsigned char)n;
    p[4] = (unsigned char)(n >> 8);
    if (n) memcpy(p + 5, bytes, n);
    submitted += 5 + n;
}

static void readback_position(FILE *f, Readback *out, off_t end) {
    struct stat actual, expected;
    READBACK(fstat(fileno(f), &actual) == 0 && fstat(out->reader, &expected) == 0);
    READBACK(S_ISREG(actual.st_mode) && actual.st_dev == expected.st_dev &&
             actual.st_ino == expected.st_ino && actual.st_size == end);
}

static FILE *readback_open(const char *path, const char *mode) {
    for (size_t i = 0; i < sizeof(destinations) / sizeof(*destinations); ++i) {
        Readback *out = &destinations[i];
        if (strcmp(out->path, path)) continue;
        READBACK(!out->live && (!strcmp(mode, "a") || !strcmp(mode, "w")));
        FILE *f = fopen(path, mode);
        READBACK(f && fileno(f) > STDERR_FILENO);
        out->reader = open(out->path, O_RDONLY);
        READBACK(out->reader >= 0);
        out->live = f;
        readback_position(f, out, out->offset);
        save_submission(f, mode[0], out->tag, NULL, 0);
        return f;
    }
    READBACK(0);
}

static int readback_close(FILE *f) {
    Readback *out = destination(f);
    READBACK(out->live == f);
    readback_position(f, out, out->offset);
    save_submission(f, 'c', out->tag, NULL, 0);
    READBACK(fclose(f) == 0 && close(out->reader) == 0);
    out->live = NULL;
    return 0;
}

static void readback_write(FILE *f, int op, size_t n) {
    Readback *out = destination(f);
    unsigned char bytes[4096];
    READBACK(n <= sizeof(bytes) && fflush(f) == 0);
    off_t end = out->offset + (off_t)n;
    readback_position(f, out, end);
    READBACK(ftello(f) == end);
    READBACK(pread(out->reader, bytes, n, out->offset) == (ssize_t)n);
    save_submission(f, op, out->tag, bytes, n);
    out->offset = end;
}

static int readback_vfprintf(FILE *f, const char *fmt, va_list args) {
    int n = vfprintf(f, fmt, args);
    READBACK(n >= 0);
    readback_write(f, 'p', (size_t)n);
    return n;
}

static int readback_fputs(const char *s, FILE *f) {
    int result = fputs(s, f);
    READBACK(result >= 0);
    readback_write(f, 's', strlen(s));
    return result;
}

static int readback_fputc(int c, FILE *f) {
    int result = fputc(c, f);
    READBACK(result != EOF);
    readback_write(f, 't', 1);
    return result;
}

static size_t readback_fwrite(const void *p, size_t width, size_t count, FILE *f) {
    size_t result = fwrite(p, width, count, f);
    READBACK(!width || count <= 4096 / width);
    if (width && count) {
        READBACK(result == count);
        readback_write(f, 'b', width * count);
    }
    return result;
}

static void readback_finish(void) {
    readback_position(stdout, &standard_output, standard_output.offset);
    readback_position(stderr, &standard_error, standard_error.offset);
    FILE *f = fopen("submissions.bin", "wb");
    READBACK(f && fwrite(submissions, 1, submitted, f) == submitted && fclose(f) == 0);
}

#undef READBACK
#undef fopen
#undef fclose
#undef vfprintf
#undef fputs
#undef fputc
#undef fwrite
#define fopen readback_open
#define fclose readback_close
#define vfprintf readback_vfprintf
#define fputs readback_fputs
#define fputc readback_fputc
#define fwrite readback_fwrite
