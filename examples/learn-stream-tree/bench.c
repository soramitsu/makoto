// The shared batch driver receives one expected row count per tree.
// For this example the requested count is exactly that value. Pass it
// through to both stream entry points before checking each returned vector.
#define TEACHER(node) STREAM_REFERENCE((node), rows[k])
#define PREVIEW(node) STREAM_FITTED((node), rows[k])
#include "../learn-length-tree/bench.c"
