#!/bin/sh
# A small generated-model fragment and both runtime transcripts. No Arm object required.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin="$dir/target/debug/runtime_evidence"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
reject() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1 && test ! -s out && test -s err || exit 1
}
"$bin" readers "$here/readers.json" "$here/.." >issued
grep -q '"runtime_replay_pending.py"' issued
reject readers "$here/readers.json" .
cat >sysregs.sail <<'EOF'
    if (Slice(op0, 0, 2) == 0b01 | Slice(op0, 0, 2) == 0b11) & (Slice(crn, 0, 4) == 0b1011 | Slice(crn, 0, 4) == 0b1111) then {
        throw(Error_ImplementationDefined(""))
    };
EOF
cat >fetch.sail <<'EOF'
        e => throw(e) // Pass through other exceptions
EOF
cat >elfmain.sail <<'EOF'
function step_model() = {
  SEE = -1;
  __TopLevel();
  __CycleEnd();
  ()
}
    Error_ImplementationDefined(s) => {
      print(concat_str("Unsupported implementation defined behaviour: ", s));
    }
EOF
"$bin" plan . >instructions
test "$(shasum -a 256 instructions | cut -d' ' -f1)" = 26a092833620561c5ca88f51fcaeeb6f4be0b91006aa3fee0a8212f3839b5ddb
printf '\163\377\057\325' >little
"$bin" word >encoded
cmp encoded little
cp fetch.sail duplicate
cat duplicate >>fetch.sail
reject plan .
cat >model <<'EOF'
enum kind_zexception { Kind_zError_ImplementationDefined, Kind_zError_See, Kind_zExtra };
struct zexception { enum kind_zexception kind; struct { char *zError_ImplementationDefined, *zError_See; } variants; };

static void CREATE(zexception)
EOF
printf 'static unsigned step;' >header
c=$here/../runtime_replay_pending.c
"$bin" program "$c" header model >probe.c
test "$(shasum -a 256 probe.c | cut -d' ' -f1)" = ddabd6d577ec95ad1248317846738597607893cd2ddb21a13a434e6b8d708ad8
sed 's/Kind_zExtra/Kind_zSee/' model >repeated
reject program "$c" header repeated
reject program "$c" model model
cat >sail.c <<'EOF'
void COPY(sail_string)(sail_string *str1, const char *str2) {
  size_t len = strlen(str2);
  *str1 = (sail_string)realloc(*str1, len + 1);
}
EOF
"$bin" trace sail.c >traced
grep -Fq 'if (str1 == throw_location) fprintf(stderr, "throw %s\n", str2);' traced
cat sail.c sail.c >twice
reject trace twice

mkdir original
suffix='1 ImplementationDefined src/fetch.sail:376.13-376.21 [] pc 0'
echo "9546 d52fff73 67facd7cff0b4591 $suffix" >original/scan
echo 'scanned 16000' >>original/scan
echo "0 d52fff73 0 $suffix" >original/zero
echo "0 d52fff73 67facd7cff0b4591 $suffix" >original/seeded
cat >original/throws <<'EOF'
throw src/sysregs.sail:934.8-934.46
diagnostic
throw src/fetch.sail:261.15-261.25
throw src/fetch.sail:376.13-376.21
EOF
printf 0 >original/status
: >original/stderr
echo 'Unsupported implementation defined behaviour:' >original/stdout
while IFS= read -r w; do
    case "$w" in
        ????[bf]???) echo "0 $w 0 $suffix" ;;
        *) echo "0 $w 0 0 -" ;;
    esac
done <instructions >original/sweep
cp -R original candidate
"$bin" observe original candidate >observed
"$bin" settle observed >answer
test "$(cat answer)" = ok
echo extra >>candidate/stderr
reject observe original candidate
sed 's/9546/9547/g' observed >changed
reject settle changed
sed 's/\[1,7,15\]/[1,7,14]/g' observed >changed
reject settle changed
sed 's/src\/fetch/src\/other/g' observed >changed
reject settle changed
sed 's/Unsupported/Unexpected/g' observed >changed
reject settle changed
printf 1 >original/status
reject observe original original
printf 0 >original/status
echo '0 0 0 0 -' >>original/sweep
reject observe original original
