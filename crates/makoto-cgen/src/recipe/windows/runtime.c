#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

// These declarations use the Windows ARM64 and x64 representations of DWORD,
// HANDLE, WCHAR and SIZE_T. The loader supplies the fixed Kernel32 imports.
typedef unsigned long DWORD;
typedef void *HANDLE;
typedef unsigned short WCHAR;
_Static_assert(sizeof(DWORD) == 4 && sizeof(WCHAR) == 2, "Windows integer ABI");
_Static_assert(sizeof(size_t) == 8 && sizeof(HANDLE) == 8, "Windows address ABI");

__declspec(dllimport) _Noreturn void ExitProcess(DWORD status);
__declspec(dllimport) WCHAR *GetCommandLineW(void);
__declspec(dllimport) DWORD GetLastError(void);
__declspec(dllimport) HANDLE GetProcessHeap(void);
__declspec(dllimport) HANDLE GetStdHandle(DWORD selector);
__declspec(dllimport) void *HeapAlloc(HANDLE heap, DWORD flags, size_t size);
__declspec(dllimport) int HeapFree(HANDLE heap, DWORD flags, void *block);
__declspec(dllimport) int ReadFile(HANDLE file, void *buffer, DWORD count, DWORD *read, void *overlapped);
__declspec(dllimport) int WriteFile(HANDLE file, const void *buffer, DWORD count, DWORD *written, void *overlapped);

struct MakotoStream {
    DWORD selector;
#ifdef MAKOTO_SERVICES
    _Atomic int failed;
#else
    int failed;
#endif
};

#ifdef MAKOTO_SERVICES
extern void mk_console_begin(void);
extern void mk_console_end(void);
#else
#define mk_console_begin() ((void)0)
#define mk_console_end() ((void)0)
#endif

static FILE input = { (DWORD)-10, 0 };
static FILE output = { (DWORD)-11, 0 };
static FILE errors = { (DWORD)-12, 0 };
FILE *const stdin = &input;
FILE *const stdout = &output;
FILE *const stderr = &errors;

_Noreturn void exit(int status) {
    ExitProcess((DWORD)status);
}

void *calloc(size_t count, size_t size) {
    if (size != 0 && count > SIZE_MAX / size) return NULL;
    size_t total = count * size;
    // HEAP_ZERO_MEMORY. Reserve a distinct allocation even for an empty request.
    return HeapAlloc(GetProcessHeap(), 8, total ? total : 1);
}

void free(void *block) {
    if (block) (void)HeapFree(GetProcessHeap(), 0, block);
}

size_t fwrite(const void *bytes, size_t size, size_t count, FILE *stream) {
    if (size == 0 || count == 0) return 0;
    if (count > SIZE_MAX / size) {
        stream->failed = 1;
        return 0;
    }
    HANDLE handle = GetStdHandle(stream->selector);
    const unsigned char *source = bytes;
    size_t total = size * count;
    size_t written = 0;
    mk_console_begin();
    while (written < total) {
        size_t remaining = total - written;
        DWORD chunk = remaining > 0xffffffffUL ? 0xffffffffUL : (DWORD)remaining;
        DWORD progress;
        if (!WriteFile(handle, source + written, chunk, &progress, NULL) || progress == 0 || progress > chunk) {
            stream->failed = 1;
            break;
        }
        written += progress;
    }
    mk_console_end();
    return written / size;
}

int fputs(const char *text, FILE *stream) {
    size_t size = 0;
    while (text[size] != '\0') ++size;
    return fwrite(text, 1, size, stream) == size ? 0 : EOF;
}

int fflush(FILE *stream) {
    // WriteFile consumes the bytes before returning. No user-space buffer remains.
    return stream && stream->failed ? EOF : 0;
}

int fgetc(FILE *stream) {
    unsigned char byte;
    DWORD count;
    mk_console_begin();
    if (ReadFile(GetStdHandle(stream->selector), &byte, 1, &count, NULL)) {
        mk_console_end();
        return count == 1 ? byte : EOF;
    }
    DWORD error = GetLastError();
    mk_console_end();
    // A completed pipe and an explicit end-of-file are ordinary EOF.
    if (error != 109 && error != 38) stream->failed = 1;
    return EOF;
}

int ferror(FILE *stream) {
    return stream->failed;
}

void *memcpy(void *restrict destination, const void *restrict source, size_t length) {
    unsigned char *target = destination;
    const unsigned char *input_bytes = source;
    for (size_t i = 0; i < length; ++i) target[i] = input_bytes[i];
    return destination;
}

void *memmove(void *destination, const void *source, size_t length) {
    unsigned char *target = destination;
    const unsigned char *input_bytes = source;
    uintptr_t target_address = (uintptr_t)target;
    uintptr_t input_address = (uintptr_t)input_bytes;
    if (target_address > input_address && target_address - input_address < length) {
        while (length != 0) {
            --length;
            target[length] = input_bytes[length];
        }
    } else {
        for (size_t i = 0; i < length; ++i) target[i] = input_bytes[i];
    }
    return destination;
}

void *memset(void *destination, int byte, size_t length) {
    unsigned char *target = destination;
    for (size_t i = 0; i < length; ++i) target[i] = (unsigned char)byte;
    return destination;
}

int memcmp(const void *left, const void *right, size_t length) {
    const unsigned char *a = left;
    const unsigned char *b = right;
    for (size_t i = 0; i < length; ++i) {
        if (a[i] != b[i]) return (int)a[i] - (int)b[i];
    }
    return 0;
}

#if defined(MAKOTO_HARNESS)
extern int makoto_main(int argc, char **argv);

static int blank(WCHAR character) {
    return character == ' ' || character == '\t';
}

// The checked native harness accepts precisely one decimal selector. Windows
// quotes the executable's path separately if it contains spaces.
static int read_selector(char selector[21]) {
    const WCHAR *line = GetCommandLineW();
    if (!line) return 0;
    if (*line == '"') {
        ++line;
        while (*line != 0 && *line != '"') ++line;
        if (*line != '"') return 0;
        ++line;
    } else {
        while (*line != 0 && !blank(*line)) ++line;
    }
    if (!blank(*line)) return 0;
    while (blank(*line)) ++line;
    int quoted = *line == '"';
    if (quoted) ++line;
    size_t size = 0;
    while (*line >= '0' && *line <= '9' && size < 20) selector[size++] = (char)*line++;
    if (quoted && *line++ != '"') return 0;
    while (blank(*line)) ++line;
    if (size == 0 || *line != 0) return 0;
    selector[size] = '\0';
    return 1;
}

_Noreturn void makoto_entry(void) {
    char program[] = "makoto";
    char selector[21];
    char *argv[] = { program, selector, NULL };
    if (!read_selector(selector)) exit(2);
    exit(makoto_main(2, argv));
}
#elif !defined(MAKOTO_SERVICES)
extern int makoto_main(void);

_Noreturn void makoto_entry(void) {
    exit(makoto_main());
}
#endif
