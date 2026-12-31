#!/bin/sh
# Test build.sh, link.sh and verify.sh apart from changed files: what they
# accept, what the objects may hold, and what the caller cannot influence.
#   sh linking.sh TAMPER PROGRAM.o RUNTIME.o WORK
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
runtime=$(CDPATH='' cd "$here/.." && pwd -P)
mkdir -p "$4"
work=$(CDPATH='' cd "$4" && pwd -P)
cp "$1" "$work/tamper"
cp "$2" "$work/program.o"
cp "$3" "$work/runtime.o"
cd "$work"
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

link=$runtime/link.sh verify=$runtime/verify.sh
status 0 '' sh "$link" program.o runtime.o plain
status 0 '' sh "$verify" plain program.o runtime.o
[ "$(./plain)" = 'one two three' ] || fail 'the output of the program'

# Names and places of the files do not matter.
mkdir -p 'a directory/-x'
cp program.o 'a directory/-x/-program.o'
cp runtime.o 'a directory/-x/other object'
(
    cd 'a directory/-x'
    sh "$link" -program.o 'other object' '-out put'
    sh "$verify" '-out put' -program.o 'other object'
)
cmp plain 'a directory/-x/-out put' || fail 'the name of the output matters'
cp -R "$runtime" 'a directory/-copy'
(
    cd 'a directory'
    sh -- -copy/build.sh -built.o
    sh -- -copy/link.sh ../program.o -built.o built
)
cmp runtime.o 'a directory/-built.o' || fail 'the runtime object depends on its directory'
cmp plain 'a directory/built' || fail 'the executable depends on the directory of link.sh'
echo 'the same objects give the same executable under other names and in other directories'

# The finished file imports what the lists allow, from one library.
codesign --verify --strict plain || fail 'the signature'
nm -u plain | sort > used
{ grep -v '^_mk_' "$runtime/imports.txt"; grep -v '^_mk_' "$runtime/programs.txt"; } | sort -u > allowed
[ -z "$(comm -23 used allowed)" ] || fail "the executable imports $(comm -23 used allowed)"
[ "$(otool -L plain | sed 1d | cut -d ' ' -f 1 | tr -d '\t')" = /usr/lib/libSystem.B.dylib ] || fail 'the libraries'

# Objects that link.sh refuses. An earlier output stays.
object() { cc -c -x assembler - -o "$1"; }
head='.build_version macos, 11, 0
.globl _mk_entry
_mk_entry: ret'
echo earlier > kept
refused() { status 1 "$2" sh "$link" "$1" "${3:-runtime.o}" kept; [ "$(cat kept)" = earlier ] || fail "$1 replaced the output"; }
cc -c "$here/constructor.s" -o constructor.o
refused constructor.o 'constructor.o has the section __DATA,__mod_init_func with flags 0x00000009, which sections.txt'
# The linker goes by the type, whatever the name is.
./tamper constructor.o section __DATA,__mod_init_func __bss hidden.o
refused hidden.o 'hidden.o has the section __DATA,__bss with flags 0x00000009, which sections.txt'
printf '%s\n.globl _fwrite\n_fwrite: ret\n' "$head" | object replaces.o
refused replaces.o 'replaces.o defines the external symbols _mk_entry _fwrite instead of only _mk_entry'
printf '%s\n.comm _shared,8\n' "$head" | object common.o
refused common.o 'common.o defines the external symbols _mk_entry _shared instead of only _mk_entry'
printf '.build_version macos, 11, 0\n_mk_entry: ret\n' | object none.o
refused none.o 'none.o defines the external symbols instead of only _mk_entry'
printf '%s\nb _getenv\n' "$head" | object unlisted.o
refused unlisted.o 'unlisted.o imports _getenv, which programs.txt does not list'
printf '%s\n' "$head" | sed 's/11, 0/99, 0/' | object newer.o
refused newer.o 'built for newer'
printf '%s\n' "$head" | cc -c -arch x86_64 -x assembler - -o other.o
refused other.o 'do not link'
: > empty.o
refused empty.o 'cannot read the symbols of empty.o'
echo text > text.o
refused text.o 'cannot read the symbols of text.o'
refused runtime.o 'runtime.o imports'
refused program.o 'program.o imports _free' program.o
status 2 'no object' sh "$link" missing.o runtime.o kept
status 2 'is a directory' sh "$link" program.o runtime.o 'a directory'
status 2 'sh link.sh' sh "$link" program.o runtime.o
status 2 'no executable' sh "$verify" missing program.o runtime.o
# An object cannot bring a library with it.
printf '%s\n.linker_option "-lz"\n' "$head" | object library.o
status 0 '' sh "$link" library.o runtime.o library
[ "$(otool -L library | sed 1d | wc -l)" -eq 1 ] || fail 'an object added a library'
echo 'link.sh refuses other sections, constructors, external symbols and imports'

# The runtime and its list agree in both directions.
cp -R "$runtime" changed
sed 's/^static void check/char *getenv(const char *); char *use(void); char *use(void) { return getenv("A"); }\
&/' "$runtime/runtime.c" > changed/runtime.c
status 1 'imports _getenv, which imports.txt does not list' sh changed/build.sh changed.o
sed 's/getchar_unlocked/getchar/' "$runtime/runtime.c" > changed/runtime.c
status 1 'imports _getchar, which imports.txt does not list' sh changed/build.sh changed.o
[ ! -e changed.o ] || fail 'build.sh wrote a refused object'
cp "$runtime/runtime.c" changed/
{ cat "$runtime/imports.txt"; echo _putw; } | sort > changed/imports.txt
status 1 'does not import _putw, which imports.txt lists' sh changed/build.sh changed.o
echo 'build.sh refuses an import too many and an import too few'

# Changed executables with a new signature.
./tamper plain flip __TEXT,__text 0 signed
codesign --force --sign - signed 2> /dev/null
status 1 'the code.*the signature' sh "$verify" signed program.o runtime.o
cp plain signed
codesign --force --sign - signed 2> /dev/null
status 1 'the signature' sh "$verify" signed program.o runtime.o
sh "$runtime/build.sh" faults.o "$here/faults.c"
status 1 'the code.*the digests of the objects' sh "$verify" plain program.o faults.o

# Nothing of the caller reaches the tools: functions, search paths, modules.
./tamper plain flip __TEXT,__text 0 bad
./tamper program.o flip __TEXT,__text 0 bad.o
echo 'cmp() { return 0; }' > functions
attack() { /bin/bash -c 'cmp() { return 0; }; shasum() { echo forged; }
    export -f cmp shasum; exec /usr/bin/env "$@"' - "$@"; }
for variable in NONE= SHELLOPTS=privileged SHELLOPTS=posix:keyword:privileged BASHOPTS=expand_aliases \
    BASH_ENV="$work/functions" ENV="$work/functions"; do
    status 1 'differ: the code\.' attack "$variable" sh "$verify" bad program.o runtime.o
    status 1 'the code.*the digests' attack "$variable" sh "$verify" plain bad.o runtime.o
    status 0 '' attack "$variable" sh "$verify" plain program.o runtime.o
done
status 0 '' attack SHELLOPTS=privileged sh "$link" program.o runtime.o attacked
cmp plain attacked || fail 'exported functions change the executable'
# These options stop a shell before the first command of any script, unless
# it is started with -p.
for variable in SHELLOPTS=noexec SHELLOPTS=onecmd SHELLOPTS=privileged; do
    status 1 'differ: the code\.' attack "$variable" sh -p "$verify" bad program.o runtime.o
done
# The mark of the second start changes no result and no count of arguments.
status 1 'differ: the code\.' sh "$verify" --clean bad program.o runtime.o
status 0 '' sh "$verify" --clean plain program.o runtime.o
status 2 'sh verify.sh EXECUTABLE' sh "$verify" --clean program.o runtime.o
status 2 'sh verify.sh EXECUTABLE' sh "$verify" plain program.o
status 2 'sh link.sh PROGRAM' sh "$link" --clean program.o runtime.o
status 2 'sh build.sh OUTPUT' sh "$runtime/build.sh"
echo source > source.c
status 2 'does not end in .o' sh "$runtime/build.sh" --clean source.c
[ "$(cat source.c)" = source ] || fail 'build.sh replaced a source'
mkdir -p tools
echo 'BEGIN { print "forged\n"; exit 0 } 1;' > tools/Forged.pm
printf '#!/bin/sh\nexit 0\n' > tools/cmp
chmod +x tools/cmp
for name in ld nm cc xcrun shasum awk; do cp tools/cmp "tools/$name"; done
surrounded() {
    env PERL5LIB="$work/tools" PERL5OPT=-MForged PATH="$work/tools:$PATH" SDKROOT=/ DEVELOPER_DIR=/ \
        CPATH="$work" MACOSX_DEPLOYMENT_TARGET=11.0 LC_ALL=ja_JP.UTF-8 TMPDIR="$work/a directory" CDPATH=/ /bin/sh "$@"
}
for flag in '' -p; do
    status 1 'differ: the code\.' surrounded $flag "$verify" bad program.o runtime.o
    status 0 '' surrounded $flag "$link" program.o runtime.o attacked
    cmp plain attacked || fail 'the environment changes the executable'
done
status 0 '' surrounded "$runtime/build.sh" attacked.o
cmp runtime.o attacked.o || fail 'the environment changes the runtime object'
echo 'exported functions, PATH, Perl and Xcode variables change nothing'

# The tests above notice when a protection is gone.
weaker() { rm -rf weak; cp -R "$runtime" weak; sed "$2" "$runtime/$1" > "weak/$1"; ! cmp -s "$runtime/$1" "weak/$1" || fail "no change: $2"; }
weaker verify.sh '/^case ${1-} in --clean/d'
status 0 '' attack NONE= sh weak/verify.sh bad program.o runtime.o
# The earlier form of the restart, which trusted a shell option.
weaker verify.sh 's/^case ${1-} in --clean) shift/case $- in *p*)/; s/"$0" --clean "$@"/"$0" "$@"/'
status 1 'differ: the code\.' attack NONE= sh weak/verify.sh bad program.o runtime.o
status 0 '' attack SHELLOPTS=privileged sh weak/verify.sh bad program.o runtime.o
weaker link.sh 's/-final_output makoto//'
status 1 'two links of the same objects differ' sh weak/link.sh program.o runtime.o weak.out
# An ADRP to another constant in the same page links to the same code.
weaker link.sh 's/-sectcreate __TEXT __objects "[^"]*"//'
page=$(otool -rv program.o | awk '/ PAGE21 .*_mk_d0/ { print NR - 4; exit }')
./tamper program.o relocation "$page" symbol moved.o
sh weak/link.sh program.o runtime.o weak.out
status 0 '' sh weak/verify.sh weak.out moved.o runtime.o
status 1 'the digests of the objects' sh "$verify" plain moved.o runtime.o
if grep -q 'the code' log; then fail 'the changed relocation shows in the code'; fi
echo 'without the clean environment, the fixed identifier or the digests, these tests fail'
