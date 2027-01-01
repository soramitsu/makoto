/* Make the Windows observations that a POSIX shell cannot. The shell host
 * compiles this file with the recipe's freestanding runtime. It probes each
 * handle before a child receives it and prints complete exit statuses. The
 * Makoto checkers decide whether an observation is acceptable.
 *
 *   observer native MACHINE               require this processor architecture
 *   observer status PROGRAM [ARGUMENT]    print the child's exit status
 *   observer each PROGRAM LAST            the same for each argument on stdin
 *   observer run SOURCE DENIED PROGRAM    use fresh handles in this directory */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define WIN __declspec(dllimport)
typedef unsigned long DWORD;
typedef unsigned short WCHAR;
typedef void *HANDLE;
typedef struct { DWORD size; void *descriptor; int inherit; } security_attributes;
typedef struct {
    DWORD size;
    WCHAR *reserved, *desktop, *title;
    DWORD x, y, width, height, columns, rows, fill, flags;
    WCHAR show, extra;
    void *data;
    HANDLE input, output, errors;
} startup_info;
typedef struct { HANDLE process, thread; DWORD process_id, thread_id; } process_info;
_Static_assert(sizeof(startup_info) == 104 && sizeof(process_info) == 24, "Windows process ABI");

WIN WCHAR *GetCommandLineW(void);
WIN WCHAR **CommandLineToArgvW(const WCHAR *, int *);
WIN DWORD GetLastError(void);
WIN HANDLE GetStdHandle(DWORD);
WIN HANDLE GetCurrentProcess(void);
WIN int IsWow64Process2(HANDLE, WCHAR *, WCHAR *);
WIN int CloseHandle(HANDLE);
WIN int CreatePipe(HANDLE *, HANDLE *, security_attributes *, DWORD);
WIN int DuplicateHandle(HANDLE, HANDLE, HANDLE, HANDLE *, DWORD, int, DWORD);
WIN HANDLE CreateFileW(const WCHAR *, DWORD, DWORD, security_attributes *, DWORD, DWORD, HANDLE);
WIN int ReadFile(HANDLE, void *, DWORD, DWORD *, void *);
WIN int WriteFile(HANDLE, const void *, DWORD, DWORD *, void *);
WIN int CreateProcessW(const WCHAR *, WCHAR *, security_attributes *, security_attributes *, int, DWORD,
                       void *, const WCHAR *, startup_info *, process_info *);
WIN DWORD WaitForSingleObject(HANDLE, DWORD);
WIN int GetExitCodeProcess(HANDLE, DWORD *);
WIN int TerminateProcess(HANDLE, unsigned);
WIN int MultiByteToWideChar(unsigned, DWORD, const char *, int, WCHAR *, int);

static const char *decimal(DWORD value) {
    static char buffers[4][11];
    static unsigned used;
    char *digits = buffers[used++ % 4] + 10;
    *digits = 0;
    do *--digits = (char)('0' + value % 10); while (value /= 10);
    return digits;
}
static _Noreturn void fail(const char *message) {
    const char *code = decimal(GetLastError());
    fputs(message, stderr);
    fputs(", Windows error ", stderr);
    fputs(code, stderr);
    fputs("\n", stderr);
    exit(1);
}
static bool is(const WCHAR *text, const char *name) {
    while (*name && *text == (WCHAR)*name) ++text, ++name;
    return !*text && !*name;
}
static void close(HANDLE handle) {
    if (!CloseHandle(handle)) fail("cannot close a handle");
}

// Quote one argument as CommandLineToArgvW and the C runtimes read it.
static WCHAR line[32768];
static size_t used;
static void put(WCHAR character) {
    if (used + 1 >= sizeof line / sizeof *line) fail("the command line is too long");
    line[used++] = character;
    line[used] = 0;
}
static void append(const WCHAR *text) {
    if (used) put(' ');
    put('"');
    for (size_t slashes = 0;; ++text) {
        if (*text == '\\') { ++slashes; continue; }
        if (!*text || *text == '"') slashes *= 2;
        for (; slashes; --slashes) put('\\');
        if (!*text) break;
        if (*text == '"') put('\\');
        put(*text);
    }
    put('"');
}

static HANDLE inherited(HANDLE handle) {
    HANDLE copy;
    if (!DuplicateHandle(GetCurrentProcess(), handle, GetCurrentProcess(), &copy, 0, 1, 2))
        fail("cannot pass a handle to the child");
    return copy;
}
// Run the command line for at most 30 seconds and return its full status.
static DWORD spawn(HANDLE input, HANDLE output, HANDLE errors) {
    startup_info startup = { .size = sizeof startup, .flags = 0x100, .input = inherited(input),
                             .output = inherited(output), .errors = inherited(errors) };
    process_info process;
    if (!CreateProcessW(NULL, line, NULL, NULL, 1, 0, NULL, NULL, &startup, &process)) fail("cannot start the program");
    close(startup.input);
    close(startup.output);
    close(startup.errors);
    close(process.thread);
    DWORD status;
    if (WaitForSingleObject(process.process, 30000) != 0) {
        (void)TerminateProcess(process.process, 1);
        (void)WaitForSingleObject(process.process, 5000);
        fail("the program did not finish within 30 seconds");
    }
    if (!GetExitCodeProcess(process.process, &status)) fail("cannot read the exit status");
    close(process.process);
    return status;
}
static void report(DWORD status) {
    if (fputs(decimal(status), stdout) || fputs("\n", stdout)) fail("cannot report the exit status");
}

// Check a one-byte Kernel32 request on the actual handle for the child.
static void probe(bool write, HANDLE handle, DWORD error) {
    uint8_t byte = 0;
    DWORD count = 0;
    int ok = write ? WriteFile(handle, &byte, 1, &count, NULL) : ReadFile(handle, &byte, 1, &count, NULL);
    DWORD code = ok ? 0 : GetLastError();
    if (code == error && count == 0) return;
    const char *parts[] = { "expected error ", decimal(error), " and zero bytes, got ", decimal(code), " and ",
                            decimal(count), " bytes\n" };
    for (size_t i = 0; i < sizeof parts / sizeof *parts; ++i) fputs(parts[i], stderr);
    exit(1);
}
static HANDLE open(const WCHAR *path, DWORD access, DWORD disposition) {
    HANDLE file = CreateFileW(path, access, 3, NULL, disposition, 0x80, NULL);
    if (file == (HANDLE)-1) fail("cannot open an observation file");
    return file;
}
enum { CREATE_NEW = 1, OPEN_EXISTING = 3 };
static const DWORD GENERIC_READ = 0x80000000, GENERIC_WRITE = 0x40000000;

// The pipes hold one MiB, so a child whose output exceeds it times out.
enum { CAPACITY = 1048576 };
static void capture(HANDLE pipe, const WCHAR *path) {
    static uint8_t block[4096];
    HANDLE file = open(path, GENERIC_WRITE, CREATE_NEW);
    for (;;) {
        DWORD count, written;
        if (!ReadFile(pipe, block, sizeof block, &count, NULL)) {
            if (GetLastError() == 109) break;
            fail("cannot read the program's output");
        }
        if (count && (!WriteFile(file, block, count, &written, NULL) || written != count))
            fail("cannot keep the program's output");
    }
    close(file);
    close(pipe);
}

static int observe(const WCHAR *source, const WCHAR *denied, const WCHAR *program) {
    static const WCHAR input_name[] = u"input", *const names[2] = { u"stdout", u"stderr" };
    bool closed = is(source, "closed"), byte = is(source, "byte-then-closed");
    bool writable = is(source, "write-only");
    HANDLE input, sender, outputs[2], receivers[2] = { NULL, NULL };
    if (closed || byte) {
        if (!CreatePipe(&input, &sender, NULL, 0)) fail("cannot create a pipe");
        DWORD count;
        if (byte && (!WriteFile(sender, "", 1, &count, NULL) || count != 1)) fail("cannot fill the pipe");
        close(sender);
        if (closed) probe(false, input, 109);
    } else {
        if (!writable && !is(source, "empty")) fail("unknown standard input");
        close(open(input_name, GENERIC_WRITE, CREATE_NEW));
        input = open(input_name, writable ? GENERIC_WRITE : GENERIC_READ, OPEN_EXISTING);
        probe(false, input, writable ? 5 : 0);
    }
    if (!is(denied, "none") && !is(denied, "stdout") && !is(denied, "stderr")) fail("unknown denied stream");
    for (int i = 0; i < 2; ++i) {
        if (is(denied, i ? "stderr" : "stdout")) {
            close(open(names[i], GENERIC_WRITE, CREATE_NEW));
            outputs[i] = open(names[i], GENERIC_READ, OPEN_EXISTING);
            probe(true, outputs[i], 5);
        } else if (!CreatePipe(&receivers[i], &outputs[i], NULL, CAPACITY)) {
            fail("cannot create a pipe");
        }
    }
    append(program);
    DWORD status = spawn(input, outputs[0], outputs[1]);
    if (byte) probe(false, input, 109);
    close(input);
    for (int i = 0; i < 2; ++i) {
        close(outputs[i]);
        if (receivers[i]) capture(receivers[i], names[i]);
    }
    report(status);
    return 0;
}

// A child writes its own diagnostics to stderr. Only its status may reach
// the standard output of this process.
static DWORD child_status(void) {
    HANDLE errors = GetStdHandle((DWORD)-12);
    return spawn(GetStdHandle((DWORD)-10), errors, errors);
}
static int each(const WCHAR *program, const WCHAR *last) {
    static char text[65536];
    static WCHAR argument[4096];
    size_t size = 0;
    for (int c; (c = fgetc(stdin)) != EOF;) {
        if (size == sizeof text) fail("too many arguments");
        text[size++] = (char)c;
    }
    if (ferror(stdin) || !size || text[size - 1] != '\n') fail("cannot read the arguments");
    HANDLE empty = open(u"NUL", GENERIC_READ, OPEN_EXISTING), errors = GetStdHandle((DWORD)-12);
    for (size_t start = 0, end; start < size; start = end + 1) {
        for (end = start; text[end] != '\n'; ++end) if (!text[end]) fail("invalid argument");
        int count = end == start ? 0 : MultiByteToWideChar(65001, 8, text + start, (int)(end - start), argument, 4095);
        if (count <= 0) fail("invalid argument");
        argument[count] = 0;
        used = 0;
        append(program);
        append(argument);
        append(last);
        report(spawn(empty, errors, errors));
    }
    return 0;
}

static int native(const WCHAR *expected) {
    WCHAR process, machine;
    // The host architecture matters even if this process runs under emulation.
    if (!IsWow64Process2(GetCurrentProcess(), &process, &machine)) fail("cannot read the native architecture");
    DWORD value = 0;
    for (; *expected >= '0' && *expected <= '9' && value < 65536; ++expected) value = value * 10 + *expected - '0';
    return *expected || value != machine;
}

int makoto_main(void) {
    int count = 0;
    WCHAR **args = CommandLineToArgvW(GetCommandLineW(), &count);
    if (!args) fail("cannot read the command line");
    if (count == 3 && is(args[1], "native")) return native(args[2]);
    if (count == 4 && is(args[1], "each")) return each(args[2], args[3]);
    if (count == 5 && is(args[1], "run")) return observe(args[2], args[3], args[4]);
    if ((count == 3 || count == 4) && is(args[1], "status")) {
        for (int i = 2; i < count; ++i) append(args[i]);
        report(child_status());
        return 0;
    }
    fputs("usage: observer native|status|each|run ...\n", stderr);
    return 2;
}
