#ifndef MAKOTO_WINDOWS_STDIO_H
#define MAKOTO_WINDOWS_STDIO_H
#include <stddef.h>
typedef struct MakotoStream FILE;
extern FILE *const stdin;
extern FILE *const stdout;
extern FILE *const stderr;
#define EOF (-1)
size_t fwrite(const void *bytes, size_t size, size_t count, FILE *stream);
int fputs(const char *text, FILE *stream);
int fflush(FILE *stream);
int fgetc(FILE *stream);
int ferror(FILE *stream);
#endif
