#!/bin/sh
# Check `kamotsu learn --synthesize`, `--superoptimize` and refinements with
# rows against recorded answers.
#   command_check.sh KAMOTSU [search refine options packages measured]
# KAMOTSU is the package program with the programs that it starts beside it.
# recorded/GROUP.txt has the packages, the commands and what kamotsu at
# revision 48cecfbf answered: the status, both outputs and every file that it
# wrote. ../compare_command/command_check.sh reads and compares them.
#   search     rearranged bodies, observed updates and superoptimization
#   refine     repairs of a body that does not meet its policy
#   options    requests that are refused before a search
#   packages   refine_search.rs, semantic_state.rs and cases/published.rs: the
#              tests that search, with their replays
#   measured   refine_search.rs: the two tests that run the compiled programs
# The compiler is a stand-in that makes no program but one that prints fixed
# times, so every ratio is 1 and the order of the attempts decides. Only for
# `measured` it is the real one, and the programs read a made-up clock. What the
# system or the caller's C text changes is masked in each place: `arch`, `os`,
# `clang`, `clock`, `flags` and `caller_digest`. synthesis.json and latency.json
# are long, so their SHA-256 is recorded, without these. KEEP=DIRECTORY keeps
# the files. Superoptimization's target is checked against the host before
# comparing the report with the arm64 recording.
set -eu
if [ "$#" -lt 1 ]; then echo "usage: command_check.sh KAMOTSU [GROUP ...]" >&2; exit 2; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
real=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
shift
if [ "$#" = 0 ]; then set -- search refine options packages measured; fi
keep=${KEEP:-}
if [ -n "$keep" ]; then mkdir "$keep"; keep=$(CDPATH='' cd "$keep" && pwd -P); fi
stand=$(mktemp -d "${TMPDIR:-/tmp}/learn-search.XXXXXXXX")
trap 'rm -rf "$stand"' EXIT
trap 'exit 1' HUP INT TERM
compiler=$(command -v clang) || { echo "command_check.sh: no clang" >&2; exit 2; }
arch=$(uname -m)
case $arch in arm64) arch=aarch64 ;; esac
mkdir "$stand/bin" "$stand/clock" "$stand/check" "$stand/home"
# One request needs the Lean checker and is refused without an installation.
export HOME="$stand/home"
unset ELAN_HOME || true
cat > "$stand/bin/clang" <<'X'
#!/bin/sh
out='' in=''
while [ "$#" -gt 0 ]; do case $1 in -o) out=$2; shift 2 ;; *.c) in=$1; shift ;; *) shift ;; esac; done
if [ "$in" = library.c ]; then echo library > "$out"; exit 0; fi
cat > "$out" <<'Y'
#!/bin/sh
echo "1024 17 0 0"
i=0; while [ "$i" -lt 16 ]; do echo "2000000 2000000"; i=$((i+1)); done
Y
chmod 755 "$out"
X
cat > "$stand/clock/clock.h" <<'X'
/* Every reading is later than the last one by a fixed, uneven step. */
#include <stdint.h>
#include <time.h>
#ifdef __APPLE__
#include <mach/mach_time.h>
#endif
static uint64_t made_up_now = 1000000, made_up_state = 12345;
/* Only the single-call runner queries resolution. Its recording used
   125/3 ns ticks and rounded each elapsed interval up to whole ns.
   The POSIX runner reads nanoseconds directly. Batch timing is unchanged. */
static int individual_calls;
static int made_up_getres(clockid_t c, struct timespec *t) {
    (void)c;
    individual_calls = 1;
    t->tv_sec = 0;
    t->tv_nsec = 42;
    return 0;
}
static uint64_t made_up_clock(void) {
    made_up_state = (made_up_state * 1103515245u + 12345u) & 0x7fffffffu;
    uint64_t step = 2000000 + (made_up_state >> 8) % 1000000;
    made_up_now += individual_calls ? (step * 125 + 2) / 3 : step;
    return made_up_now;
}
static int made_up_gettime(clockid_t c, struct timespec *t) {
    uint64_t n = made_up_clock();
    (void)c;
    t->tv_sec = (time_t)(n / 1000000000u);
    t->tv_nsec = (long)(n % 1000000000u);
    return 0;
}
#define clock_gettime made_up_gettime
#define clock_getres made_up_getres
#define mach_absolute_time made_up_clock
X
cat > "$stand/clock/clang" <<X
#!/bin/sh
for a do case \$a in bench.c|caller.c) exec "$compiler" -include "$stand/clock/clock.h" "\$@" ;; esac; done
exec "$compiler" "\$@"
X
# The flags are an array on one line or on several.
cat > "$stand/mask.awk" <<'X'
/^  "selection_rule": \{$/ { rule = 1 }
/^  \},?$/ { rule = 0 }
rule && /^    "target": / {
    if ($0 != "    \"target\": \"" arch "\",") {
        print "expected selection_rule.target " arch ", got " $0 > "/dev/stderr"
        exit 1
    }
    $0 = "    \"target\": \"aarch64\","
}
/"flags": \[$/ { print "@flags"; inside = 1; next }
inside { if ($0 ~ /^ *\],?$/) inside = 0; next }
{
    gsub(/"flags": ?\[[^]]*\]/,"@flags")
    gsub(/"(arch|os|clang|clock|caller_digest)": ?"[^"]*"/,"@machine")
    print
}
X
cat > "$stand/bin/kamotsu" <<X
#!/bin/sh
code=0
PATH="$stand/\$(cat "$stand/mode"):/usr/bin:/bin" "$real" "\$@" || code=\$?
for f in ../*/synthesis.json ../*/latency.json; do
    [ -f "\$f" ] || continue
    awk -v arch="$arch" -f "$stand/mask.awk" "\$f" > "$stand/masked" || exit 1
    if [ -n "$keep" ]; then cp "$stand/masked" "$keep/\$(ls "$keep" | wc -l | tr -d ' ')"; fi
    if command -v sha256sum > /dev/null 2>&1; then hash=\$(sha256sum < "$stand/masked"); else hash=\$(shasum -a 256 < "$stand/masked"); fi
    echo "\${hash%% *}" > "\$f.sum"
    rm "\$f"
done
exit "\$code"
X
chmod 755 "$stand/bin/clang" "$stand/clock/clang" "$stand/bin/kamotsu"
cp "$here/../compare_command/command_check.sh" "$here/../compare_command/recorded.awk" "$stand/check/"
ln -s "$here/recorded" "$stand/check/recorded"
status=0
for group do
    case $group in measured) echo clock ;; *) echo bin ;; esac > "$stand/mode"
    echo "== $group"
    sh "$stand/check/command_check.sh" "$stand/bin/kamotsu" "$group" || status=1
done
exit "$status"
