#!/bin/sh
# Test build.sh, link.sh and verify.sh for Linux apart from changed files:
# what they accept, what the objects may hold, and what the caller cannot
# influence.
#   sh linking.sh SYSROOT TAMPER PROGRAM.o RUNTIME.o WORK
# The groups of tests run at the same time, each in a directory of its own.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
linux=$(CDPATH='' cd "$here/.." && pwd -P)
mkdir -p "$5"
work=$(CDPATH='' cd "$5" && pwd -P)
root=$(CDPATH='' cd "$1" && pwd -P)
cp "$2" "$work/tamper"
cp "$3" "$work/program.o"
cp "$4" "$work/runtime.o"
link=$linux/link.sh verify=$linux/verify.sh
fail() { echo "FAIL $*"; exit 1; }

# status WANTED PATTERN COMMAND...: the exit status and the message.
status() {
    want=$1 pattern=$2 code=0
    shift 2
    "$@" > log 2>&1 || code=$?
    [ "$code" -eq "$want" ] || fail "status $code instead of $want: $* ($(tail -1 log))"
    grep -q -- "$pattern" log || [ -z "$pattern" ] || fail "no message '$pattern': $* ($(tail -1 log))"
    if [ -z "$pattern" ] && [ -s log ]; then fail "a message: $* ($(tail -1 log))"; fi
}

attack() { /bin/bash -c 'cmp() { return 0; }; awk() { :; }
    export -f cmp awk; exec /usr/bin/env "$@"' - "$@"; }

names() {
    # Names and places of the files do not matter.
    mkdir -p 'a directory/-x' 'a directory/native/runtime'
    cp program.o 'a directory/-x/-program.o'
    cp runtime.o 'a directory/-x/other object'
    (
        cd 'a directory/-x'
        sh "$link" ../../sysroot -program.o 'other object' '-out put'
        sh "$verify" ../../sysroot '-out put' -program.o 'other object'
    )
    cmp plain 'a directory/-x/-out put' || fail 'the name of the output matters'
    cp -R "$linux" 'a directory/native/-linux'
    cp "$linux"/../runtime/runtime.[ch] 'a directory/native/runtime/'
    (
        cd 'a directory/native'
        sh -- -linux/build.sh ../../sysroot -built.o
        sh -- -linux/link.sh ../../sysroot ../../program.o -built.o built
    )
    cmp runtime.o 'a directory/native/-built.o' || fail 'the runtime object depends on its directory'
    cmp plain 'a directory/native/built' || fail 'the executable depends on the directory of link.sh'
    echo 'the same objects give the same executable under other names and in other directories'
}

objects() {
    # Objects that link.sh refuses. An earlier output stays.
    object() { sh "$here/join.sh" sysroot assemble - "$1"; }
    head='.globl mk_entry
.type mk_entry,%function
mk_entry: ret'
    echo earlier > kept
    mkdir 'a directory'
    refused() { status 1 "$2" sh "$link" sysroot "$1" "${3:-runtime.o}" kept; [ "$(cat kept)" = earlier ] || fail "$1 replaced the output"; }
    only='instead of only the function mk_entry'
    printf '%s\n.section .init_array,"aw",%%init_array\n.xword mk_entry\n' "$head" | object constructor.o
    refused constructor.o 'constructor.o has the section .init_array INIT_ARRAY WA, which sections.txt'
    printf '%s\n.section .init,"ax",%%progbits\nbl mk_entry\n' "$head" | object init.o
    refused init.o 'init.o has the section .init PROGBITS AX, which sections.txt'
    printf '%s\n.section .text.unlikely,"ax",%%progbits\nret\n' "$head" | object other-text.o
    refused other-text.o 'has the section .text.unlikely PROGBITS AX, which sections.txt'
    printf '%s\n.section ".a b","a",%%progbits\n.byte 1\n' "$head" | object space.o
    refused space.o 'space.o has the section '
    printf '%s\n.globl fwrite\nfwrite: ret\n' "$head" | object replaces.o
    refused replaces.o "replaces.o defines the external symbols mk_entry fwrite $only"
    printf '%s\n.weak fwrite\nfwrite: ret\n' "$head" | object weak.o
    refused weak.o "weak.o defines the external symbols mk_entry fwrite $only"
    printf '%s\n.comm shared,8\n' "$head" | object common.o
    refused common.o "common.o defines the external symbols mk_entry shared $only"
    printf 'mk_entry: ret\n' | object none.o
    refused none.o "none.o defines the external symbols $only"
    printf '.globl mk_entry\nmk_entry = 4096\n' | object absolute.o
    refused absolute.o "absolute.o defines the external symbols mk_entry $only"
    printf '%s\n.type early,%%gnu_indirect_function\nearly: ret\n' "$head" | object early.o
    refused early.o 'early.o has symbols of an unknown form'
    printf '%s\n.weak free\nbl free\n' "$head" | object open.o
    refused open.o 'open.o has symbols of an unknown form'
    printf '%s\nb getenv\n' "$head" | object unlisted.o
    refused unlisted.o 'unlisted.o imports getenv, which programs.txt does not list'
    # An object cannot bring a library with it.
    printf '%s\n.section .deplibs,"MS",%%llvm_dependent_libraries,1\n.asciz "z"\n' "$head" | object library.o
    refused library.o 'library.o has the section .deplibs'
    printf '.globl mk_entry\n.type mk_entry,@function\nmk_entry: ret\n' | sysroot/bin/clang --no-default-config -target x86_64-unknown-linux-musl -c -x assembler - -o other.o
    refused other.o 'other.o is not an object for this processor'
    cp plain executable.o
    refused executable.o 'executable.o is not an object for this processor'
    printf '!<arch>\n' > archive.o
    refused archive.o 'archive.o is not an object'
    : > empty.o
    refused empty.o 'cannot read the symbols of empty.o'
    echo 'INPUT(program.o)' > text.o
    refused text.o 'cannot read the symbols of text.o'
    refused runtime.o 'runtime.o imports'
    refused program.o 'program.o imports .*free, which imports.txt' program.o
    status 2 'no object' sh "$link" sysroot missing.o runtime.o kept
    status 2 'is a directory' sh "$link" sysroot program.o runtime.o 'a directory'
    status 2 'no sysroot' sh "$link" missing program.o runtime.o kept
    status 2 'has no order' env sh -c 'mkdir -p part && cp -R sysroot/bin sysroot/clang sysroot/include sysroot/lib part/ && exec sh "$0" part program.o runtime.o kept' "$link"
    status 2 'sh link.sh' sh "$link" sysroot program.o runtime.o
    status 2 'no executable' sh "$verify" sysroot missing program.o runtime.o
    echo 'link.sh refuses other sections, constructors, external symbols and imports'
}

runtime() {
    # The runtime and its list agree in both directions.
    mkdir -p changed/runtime
    cp -R "$linux" changed/linux
    cp "$linux/../runtime/runtime.h" changed/runtime/
    sed 's/^static void check/char *getenv(const char *); char *use(void); char *use(void) { return getenv("A"); }\
&/' "$linux/../runtime/runtime.c" > changed/runtime/runtime.c
    status 1 'imports getenv, which imports.txt does not list' sh changed/linux/build.sh sysroot changed.o
    [ ! -e changed.o ] || fail 'build.sh wrote a refused object'
    cp "$linux/../runtime/runtime.c" changed/runtime/
    { cat "$linux/imports.txt"; echo putw; } | sort > changed/linux/imports.txt
    status 1 'does not import putw, which imports.txt lists' sh changed/linux/build.sh sysroot changed.o
    echo source > source.c
    status 2 'does not end in .o' sh "$linux/build.sh" sysroot source.c
    [ "$(cat source.c)" = source ] || fail 'build.sh replaced a source'
    echo 'build.sh refuses an import too many and an import too few'
}

surroundings() {
    mkdir 'a directory'
    # Another library is another executable, even if the program does not use
    # what changed.
    mkdir other
    cp -R sysroot/. other/
    # The date of the first member, which the linker does not read.
    printf 1 | dd of=other/lib/builtins.a bs=1 seek=24 conv=notrunc 2> /dev/null
    status 1 'the digests of the objects' sh "$verify" other plain program.o runtime.o
    if grep -q 'the code' log; then fail 'an unused library shows in the code'; fi

    # Nothing of the caller reaches the tools: functions, search paths, options.
    ./tamper plain flip .text 0 bad
    echo 'cmp() { return 0; }' > functions
    for variable in NONE= SHELLOPTS=privileged BASH_ENV="$work/functions" ENV="$work/functions"; do
        status 1 'differ: the code\.' attack "$variable" sh "$verify" sysroot bad program.o runtime.o
    done
    status 0 '' attack SHELLOPTS=privileged sh "$link" sysroot program.o runtime.o attacked
    cmp plain attacked || fail 'exported functions change the executable'
    mkdir -p tools
    printf '#!/bin/sh\nexit 0\n' > tools/cmp
    chmod +x tools/cmp
    for name in awk sed sha256sum shasum clang ld.lld; do cp tools/cmp "tools/$name"; done
    surrounded() {
        env PATH="$work/tools:$PATH" CPATH="$work" LLD_REPRODUCE="$work/reproduce.tar" LLD_VERSION=forged CCC_OVERRIDE_OPTIONS='# O0' \
            LC_ALL=ja_JP.UTF-8 TMPDIR="$work/a directory" CDPATH=/ /bin/sh "$@"
    }
    status 1 'differ: the code\.' surrounded "$verify" sysroot bad program.o runtime.o
    status 0 '' surrounded "$link" sysroot program.o runtime.o attacked
    cmp plain attacked || fail 'the environment changes the executable'
    [ ! -e reproduce.tar ] || fail 'a variable of the linker had an effect'
    status 0 '' surrounded "$linux/build.sh" sysroot attacked.o
    cmp runtime.o attacked.o || fail 'the environment changes the runtime object'
    echo 'exported functions, PATH and the variables of Clang and LLD change nothing'
}

weakened() {
    # The tests above notice when a protection is gone.
    weaker() { rm -rf weak; cp -R "$linux" weak; sed "$2" "$linux/$1" > "weak/$1"; ! cmp -s "$linux/$1" "weak/$1" || fail "no change: $2"; }
    ./tamper plain flip .text 0 bad
    weaker verify.sh '/^case ${1-} in --clean/d'
    status 0 '' attack NONE= sh weak/verify.sh sysroot bad program.o runtime.o
    weaker common.sh 's/--build-id=none/--build-id=uuid/'
    status 1 'two links of the same objects differ' sh weak/link.sh sysroot program.o runtime.o weak.out
    # link.sh looks at the image itself, not only at the options.
    weaker common.sh 's/-z noexecstack/-z execstack/'
    status 1 'has an executable stack' sh weak/link.sh sysroot program.o runtime.o weak.out
    weaker common.sh 's/-z max-page-size=65536/--omagic/'
    status 1 'has memory to write and to execute' sh weak/link.sh sysroot program.o runtime.o weak.out
    weaker common.sh 's/--static/-pie -z notext/'
    status 1 'is not an executable for this processor' sh weak/link.sh sysroot program.o runtime.o weak.out
    weaker common.sh 's/--static/--dynamic-linker=ld.so --export-dynamic/'
    status 1 'needs a dynamic loader' sh weak/link.sh sysroot program.o runtime.o weak.out
    # The first relocation of the runtime is the page of stderr. The type for it
    # that skips the check of the distance gives the same code.
    weaker link.sh 's/^    echo .\.section \.makoto\.objects.*/    : /; s/^    sed .*tmp\/objects"$/    :/'
    ./tamper runtime.o relocation 0 type moved.o
    sh weak/link.sh sysroot program.o runtime.o weak.out
    status 0 '' sh weak/verify.sh sysroot weak.out program.o moved.o
    status 1 'the digests of the objects' sh "$verify" sysroot plain program.o moved.o
    if grep -q 'the code' log; then fail 'the changed relocation shows in the code'; fi
    echo 'without the clean environment, the fixed identifier or the digests, these tests fail'
    echo 'link.sh refuses an image that is dynamic or has memory or a stack to write and to execute'
}

cd "$work"
ln -sfn "$root" sysroot
status 0 '' sh "$link" sysroot program.o runtime.o plain
status 0 '' sh "$verify" sysroot plain program.o runtime.o
groups='names objects runtime surroundings weakened'
for group in $groups; do
    mkdir "$work/$group"
    cp plain tamper program.o runtime.o "$work/$group/"
    ln -s "$root" "$work/$group/sysroot"
    (cd "$work/$group"; work=$PWD; set -e; "$group"; echo done > passed) > "$work/$group.log" 2>&1 &
done
wait
bad=0
for group in $groups; do
    cat "$work/$group.log"
    [ -f "$work/$group/passed" ] || { echo "FAIL: the group $group stopped"; bad=1; }
done
exit "$bad"
