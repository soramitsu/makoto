#!/bin/sh
# Compare the retry reader with the independent Lean model and C adapter.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
models=$(dirname "$here")
root=$(CDPATH='' cd -- "$here/../../../.." && pwd)
headers=$root/crates/makoto-cgen/src/recipe/windows
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/tls_cases
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
refuse() {
    rc=0
    "$bin" "$@" >partial 2>error || rc=$?
    test "$rc" = 1
    test ! -s partial
    test -s error
}
# Independent framing for fixture locks and expected reports.
digest() {
    { printf 'makoto.tool.v1\000'; cat "$1"; } | shasum -a 256 | cut -d' ' -f1
}
printf 'prefixorg.openssl.winstore:\000suffix' >uri
printf 'prefixorg.openssl.winstorX:\000suffix' >altered
"$bin" changed uri | cmp - altered
refuse changed altered
cat uri uri >both
refuse changed both
: >empty
refuse changed empty

"$bin" expected >traces
test "$(wc -c <traces)" -eq 47616
cc -std=c11 -O2 -Wall -Werror -I "$headers" "$here/fixtures/admit.c" -o decisions
./decisions >bits
test "$(wc -c <bits)" -eq 256
"$bin" histories "$models/Tls.lean" bits >Tls.lean
tr '01' '10' <bits >wrong
refuse histories "$models/Tls.lean" wrong
refuse histories "$models/Tls.lean" empty
"$bin" retry "$models/TlsRetry.lean" >TlsRetry.lean
"$bin" machine "$models/TlsMachine.lean" >TlsMachine.lean

for arch in aarch64 x86_64; do
    # Independent COMDAT fixtures with five relocations. The second
    # object also has a 48-byte placeholder symbol in the string table.
    xxd -r -p "$here/fixtures/$arch.obj.hex" >obj
    xxd -r -p "$here/fixtures/$arch.extra.hex" >extra
    case $arch in
        aarch64) mutations=119; offset=553; other=x86_64 ;;
        x86_64) mutations=105; offset=571; other=aarch64 ;;
    esac
    test "$("$bin" check "$arch" obj)" = ok
    test "$("$bin" check "$arch" extra)" = ok
    test "$("$bin" controls "$arch" obj)" = "$mutations"
    refuse check "$other" obj
    dd if=obj of=short bs=1 count=59 2>/dev/null
    refuse check "$arch" short
    dd if=obj of=short bs=1 count=$(( $(wc -c <obj) - 1 )) 2>/dev/null
    refuse check "$arch" short
    for symbol in _dupenv_s __imp_GetEnvironmentVariableW SSL_CTX_load_verify_locations \
                  SSL_CTX_set_default_verify_paths SSL_CTX_load_verify_file SSL_accept; do
        cp extra bad
        printf '%s\000' "$symbol" | dd of=bad bs=1 seek="$offset" conv=notrunc 2>/dev/null
        refuse check "$arch" bad
    done
    for symbol in SSL_CTX_load_verify_store mk_tls_handshake; do
        LC_ALL=C sed "s/$symbol/X${symbol#?}/" obj >bad
        refuse check "$arch" bad
    done

    pin=sha256:$(digest obj)
    {
        printf 'makoto.windows-provider.v1\n%s-pc-windows-msvc\n' "$arch"
        printf 'tls.c sha256:%s\n' "$(digest "$headers/tls.c")"
        printf 'tls.h sha256:%s\n' "$(digest "$headers/tls.h")"
        printf 'lib/tls.obj %s\n' "$pin"
    } >lock
    set -- "$headers/tls.c" "$headers/tls.h"
    "$bin" layout "$arch" lock "$@" obj >structure
    sed -n '/^struct mk_tls {/,/^};/p' "$headers/tls.c" | cmp - structure
    refuse layout "$arch" lock "$@" extra
    "$bin" report "$arch" lock "$@" traces >report.json
    printf '{"arch": "%s", "object": "%s", "provider": "sha256:%s", "schema": "makoto.windows.tls-traces.v1", "traces": "%s"}' \
        "$arch" "$pin" "$(digest lock)" "$(cat traces)" >reference
    cmp reference report.json
    "$bin" verify "$arch" lock "$@" reference | cmp - report.json
    sed 's/"object"/"other"/' reference >bad
    refuse verify "$arch" lock "$@" bad
    sed 's/"traces": "/"traces": "!", "traces": "/' reference >bad
    refuse verify "$arch" lock "$@" bad

    # Stage both link inputs without loading the fixture as a program.
    # The short COFF fixture needs the URI literal from the full object.
    cat obj uri >with-uri
    cat obj altered >edited
    sed "s/$pin/sha256:$(digest with-uri)/" lock >live
    mkdir "$arch"
    refuse probe "$arch" lock "$@" obj "$arch" headers include tls_probe.c
    refuse probe "$arch" live "$@" extra "$arch" headers include tls_probe.c
    "$bin" probe "$arch" live "$@" with-uri "$arch" 'source dir' 'vendor\include' tls_probe.c >plan
    cmp "$arch/tls.obj" with-uri
    cmp "$arch/changed.obj" edited
    cmp "$arch/probe_layout.h" structure
    refuse probe "$arch" live "$@" with-uri "$arch" headers include tls_probe.c
    jq -e '.compile[-3:] == ["/Isource dir","/Ivendor\\include","tls_probe.c"] and
        .tls[3:7] == ["/out:tls.exe","tls_probe.obj","tls.obj","ws2_32.lib"] and
        .changed[3:7] == ["/out:changed.exe","tls_probe.obj","changed.obj","ws2_32.lib"] and
        .tls[7:] == .changed[7:] and (.tls | length) == 25' plan >/dev/null

    printf 'unexpected Windows ROOT URI\r\n' >reason
    result="$arch/tls-trace.json"
    refuse publish "$arch" live "$@" traces empty reason 0 "$result"
    refuse publish "$arch" live "$@" traces bits reason 2 "$result"
    refuse publish "$arch" live "$@" traces empty bits 2 "$result"
    refuse publish "$arch" live "$@" bits empty reason 2 "$result"
    test ! -e "$result"
    "$bin" publish "$arch" live "$@" traces empty reason 2 "$result" >published
    "$bin" report "$arch" live "$@" traces | cmp - published
    refuse publish "$arch" live "$@" traces empty reason 2 "$result"
    cmp "$result" published
    refuse report "$other" lock "$@" traces
    refuse report "$arch" lock "$headers/tls.h" "$headers/tls.c" traces
    sed 's/sha256:/sha256:0/' lock >bad
    refuse report "$arch" bad "$@" traces
    { cat lock; tail -1 lock; } >bad
    refuse report "$arch" bad "$@" traces
    sed 's/C/T/' traces >bad
    refuse report "$arch" lock "$@" bad
    tail -c 47615 traces >bad
    refuse report "$arch" lock "$@" bad
    second_pin=sha256:$(digest extra)
    test "$second_pin" != "$pin"
    sed "s/$pin/$second_pin/" lock >second
    "$bin" report "$arch" second "$@" traces >report.json
    sed "s/$pin/$second_pin/;s/$(digest lock)/$(digest second)/" reference | cmp - report.json
done

cp "$root/formal/lean/lean-toolchain" .
version=$(sed 's|^leanprover/lean4:v||' lean-toolchain)
case $(lean --version) in "Lean (version $version,"*) ;; *) echo 'wrong Lean version' >&2; exit 1 ;; esac
export LEAN_PATH="$work"
for name in Tls TlsRetry Windows X86 Arm64 TlsMachine; do
    if [ ! -e "$name.lean" ]; then cp "$models/$name.lean" .; fi
    lean -s 131072 -j 2 -o "$name.olean" "$name.lean" >log 2>&1 || { cat log >&2; exit 1; }
    if [ -e "$here/fixtures/$name.expected" ]; then
        cmp "$here/fixtures/$name.expected" log
    else
        test ! -s log
    fi
    leanchecker "$name"
done
echo 'Checked 256 admissions, 47,616 terminal histories, two object models, 224 edits and six Lean modules.'
