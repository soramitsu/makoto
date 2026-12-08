#ifndef MAKOTO_WINDOWS_STRING_H
#define MAKOTO_WINDOWS_STRING_H
#include <stddef.h>
void *memcpy(void *restrict destination, const void *restrict source, size_t length);
void *memmove(void *destination, const void *source, size_t length);
void *memset(void *destination, int byte, size_t length);
int memcmp(const void *left, const void *right, size_t length);
#endif
