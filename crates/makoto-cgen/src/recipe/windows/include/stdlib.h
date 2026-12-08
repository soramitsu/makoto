#ifndef MAKOTO_WINDOWS_STDLIB_H
#define MAKOTO_WINDOWS_STDLIB_H
#include <stddef.h>
#define EXIT_FAILURE 1
void *calloc(size_t count, size_t size);
void free(void *bytes);
_Noreturn void exit(int status);
#endif
