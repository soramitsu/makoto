// The single-threaded loader calls each library once before timing. Its
// private cache holds the 640D rows and an initialization word.
#ifdef MAKOTO_REPLAY
#define main makoto_entry
#include <generated.c>
#undef main

__attribute__((visibility("default"))) uint64_t time_replay(void) {
    static m_u64 cache[2 * 5 * 256 + 1];
    return MAKOTO_REPLAY((m_mut){cache, sizeof cache / sizeof cache[0]});
}
#else
// The Makoto planner supplies the load order followed by the call orders.
#include <dlfcn.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

typedef uint64_t (*measure)(void);
static const char *names[] = {"prior", "previous", "current"};

int main(void) {
    measure fn[3] = {0};
    char line[128], word[3][16], extra;
    int load = 1;
    while (fgets(line, sizeof line, stdin)) {
        if (sscanf(line, "%15s %15s %15s %c", word[0], word[1], word[2], &extra) != 3)
            return 1;
        uint64_t times[3] = {0};
        unsigned seen = 0;
        for (unsigned k = 0; k < 3; k++) {
            int i = 0;
            while (i < 3 && strcmp(word[k], names[i])) i++;
            if (i == 3 || (seen & (1u << i))) return 1;
            seen |= 1u << i;
            if (load) {
                char path[64];
                snprintf(path, sizeof path, "./%s/isolate.so", names[i]);
                void *lib = dlopen(path, RTLD_NOW | RTLD_LOCAL);
                if (!lib || !(fn[i] = (measure)dlsym(lib, "time_replay"))) {
                    fprintf(stderr, "%s\n", dlerror());
                    return 1;
                }
            } else {
                times[i] = fn[i]();
                if (!times[i]) return 1;
            }
        }
        if (load) {
            for (int i = 0; i < 3; i++) if (!fn[i]()) return 1;
            puts("order,prior,previous,current");
            load = 0;
        } else {
            printf("%s %s %s,%" PRIu64 ",%" PRIu64 ",%" PRIu64 "\n",
                   word[0], word[1], word[2], times[0], times[1], times[2]);
        }
    }
    return load || ferror(stdin) || fflush(stdout) != 0;
}
#endif
