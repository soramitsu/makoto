# The environment snapshot of std::env as native code: the capability, a
# verified release that sees only the environment it is given, its rebuild
# from the lock, and the examples in every native mode.
. "$here/lib.sh"
grown
# The order of the accepted goals is part of the text.
export KAMOTSU_JOBS=1
name=s2_18b_env_snapshot
note 'The import grants nothing'
copy "$fixtures/services/$name" denied
once denied/Kamotsu.toml 'env = true' 'env = false'
run --package denied check

note 'A release that prints what it read'
copy "$fixtures/services/$name" read
once read/Kamotsu.toml 'env = true' 'env = true
io = true'
source=read/src/main.mkt
once $source '    uses env, alloc
' '    uses env, alloc, io
'
once $source 'let mut a: [u8; 16] = [0u8; 16];' 'let mut a: [u8; 2] = [46u8; 2];'
once $source 'assert n1 == n2;' 'assert n1 == n2; print_int(n1); print_bytes(&a);'
policy read/verifier-policy.toml alloc env io
cd read
json build --release --unreviewed
brief
release_files "$name"
json verify --unreviewed --policy verifier-policy.toml "$release_certificate" "$release_artifact"
brief
# Git Bash expands HOME to an absolute path for a native program. Set the
# entries in the Windows child process so the test receives the given bytes.
# Windows PowerShell exposes the child environment through EnvironmentVariables.
snapshot_child() { # [ENTRY]
    case "$tool" in
        *.exe)
            snapshot_exe=$(cygpath -am -- "$release_artifact") || return 1
            SNAPSHOT_PROGRAM=$snapshot_exe SNAPSHOT_ENTRY=${1-} powershell.exe -NoProfile -NonInteractive -Command '
                $ErrorActionPreference = "Stop"
                $start = [Diagnostics.ProcessStartInfo]::new($env:SNAPSHOT_PROGRAM)
                $start.UseShellExecute = $false
                $entries = $start.EnvironmentVariables
                $entries.Clear()
                $entries["HOME2"] = "other"
                if ($env:SNAPSHOT_ENTRY) {
                    $name, $value = $env:SNAPSHOT_ENTRY -split "=", 2
                    $entries[$name] = $value
                }
                $child = [Diagnostics.Process]::Start($start)
                $child.WaitForExit()
                exit $child.ExitCode
            ' ;;
        *) env -i HOME2=other "$@" "$release_artifact" ;;
    esac
}
# The value, the length and what was written of it.
child() { # EXPECTED [ENTRY]
    status=0
    snapshot_child ${2+"$2"} > "$log/child" 2>&1 || status=$?
    [ "$status:$(cat "$log/child")" = "0:$1" ] || { echo "$0: ${2:-no entry}: $status:$(cat "$log/child")" >&2; exit 1; }
    note "${2:-no entry} gives $1"
}
child 5am HOME=amber
child 3a= HOME=a=b
child 0.. HOME=
child -2..
mkdir ../first
cp Kamotsu.lock "$release_artifact" "$release_certificate" ../first/
rm -rf target
run build --release --unreviewed --locked
release_files "$name"
for path in Kamotsu.lock "$release_artifact" "$release_certificate"; do must cmp "$path" "../first/${path##*/}"; done
note 'The rebuilt program, certificate and lock are the same'
cd ..

note 'The examples in the interpreter and in native code'
copy "$fixtures/services/$name" examples
cd examples
# On Windows also what the calls give for an argument of the test program and
# for a variable of the process. The interpreter has neither as an input.
windows=
case "$(uname -s)" in MINGW*|MSYS*|CYGWIN*) windows=yes ;; esac
if [ -n "$windows" ]; then
    once Kamotsu.toml 'env = true' 'env = true
io = true'
    cat >> src/main.mkt << 'END'

#[test]
fn process_inputs() uses env, io {
    let mut bytes: [u8; 16] = [0u8; 16];
    let a = os_arg(1, &mut bytes);
    let b = os_env_get(b"PROCESSOR_ARCHITECTURE", &mut bytes);
    print_int(a);
    println();
    print_int(b);
    print_bytes(&bytes);
}
END
fi
if [ "$(uname -sm)" = 'Darwin arm64' ]; then json test --native --sanitize; else json test --native; fi
brief
if [ -n "$windows" ]; then
    must test "$status" = 0
    must grep -qxF 'test native main::process_inputs passed' "$log/$step.out"
    grep -v '^test [a-z]* main::process_inputs ' "$log/$step.out" > "$log/kept" || :
    mv "$log/kept" "$log/$step.out"
fi
# Every mode runs the same examples, and none is skipped or fails. The
# transcript keeps the names of one mode, because not every host has all.
for mode in interpreter native asan tsan; do
    sed -n "s/^example $mode \\(.*\\) passed\$/\\1/p" "$log/$step.out" | sort > "$log/$mode"
done
# The transcript leaves out the examples of the library, which grows.
last=0
while [ $last -lt 10 ] && grep -qxF "env::@example$((last+1))" "$log/interpreter"; do last=$((last+1)); done
note "env::@example1 to $last pass"
must cmp "$log/interpreter" "$log/native"
if [ "$(uname -sm)" = 'Darwin arm64' ]; then
    must cmp "$log/interpreter" "$log/asan"
    must cmp "$log/interpreter" "$log/tsan"
fi
must test "$(grep -c '^example' "$log/$step.out")" = "$(grep -c '^example.* passed$' "$log/$step.out")"
grep -Ev '^(example|test) [at]san ' "$log/$step.out" > "$log/kept"
mv "$log/kept" "$log/$step.out"
