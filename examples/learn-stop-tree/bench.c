// The first half of rows contains independent expected lengths, indexed
// by the shared driver. The second half carries the step limits supplied
// by the caller. No expected values reach either model.
#define TEACHER(node) STOP_REFERENCE((node), rows[cases + k])
#define PREVIEW(node) STOP_FITTED((node), rows[cases + k])
#include "../learn-length-tree/bench.c"
