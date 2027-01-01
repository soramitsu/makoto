// See posix.h. posix.c itself needs what Windows has under this name.
#ifdef MAKOTO_WINDOWS_CALLS
#include_next <fcntl.h>
#else
#include <posix.h>
#endif
