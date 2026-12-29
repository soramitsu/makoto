#!/bin/sh
# Each fit starts from the unchanged source. The merged package supplies
# both a public C library and a directly linked Makoto release.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd)
. "$root/tools/bench/run.sh"
family=$1
shift
here=$root/examples/learn-$family
case $family in
    geometry) modules='diagonal stripe tilt slope band'; probes=24; policy=projected-cuts-v1; weak=diagonal ;;
    conic) modules='disk ellipse rotated saddle'; probes=48; policy=conic-v1; weak=disk ;;
    radial) modules='ring quartic frame shells'; probes=96; policy=radial-v3; weak=quartic ;;
    *) exit 2 ;;
esac
bench_flags=--probes
bench_init 0 "$@"

fit() {
    "$kamotsu" --package "$here" learn --item "$1::classify" --as "$1::preview" \
        --architecture "$family" --selection static --max-error 0 --probes "$2" --out "$tmp/$3"
}

mkdir "$tmp/library"
cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/library/"
for name in $modules; do
    fit "$name" "$probes" "$name"
    body=src/$name.mkt
    jq -ec --arg family "$family" --arg policy "$policy" --arg name "$name" \
        --arg budget "$probes" --rawfile source "$tmp/$name/$body" --rawfile original "$here/$body" '
        .validation as $v | $v.inputs as $n | $v.probes as $p |
        ($source | split("pub fn preview(")) as $parts |
        select(($parts|length) == 2 and $parts[0] == ($original|split("pub fn preview(")[0])
            and ($parts[1]|contains("classify")|not) and $source != $original) |
        select(.model.family == $family and .proof.obligations > 0 and .proof.assumptions == 0
            and $n >= 2 and $n <= ($budget|tonumber) and $p.budget == ($budget|tonumber)
            and $p.policy == $policy and ($family == "geometry" or $p.pool_size == 65536)
            and ($p.indices|length) == $n and ($p.indices|unique|length) == $n
            and all($p.indices[]; . >= 0 and . < 65536)
            and $v.exact == $n and $v.max_error == 0 and $v.exhaustive == false) |
        {module:$name,budget:$p.budget,labels:$n,source:$source,model,validation,proof}
        + (if $family == "geometry" then {} else {unmeasured:(65536-$n)} end)
    ' "$tmp/$name/learn.json" >> "$tmp/records"
    cp "$tmp/$name/$body" "$tmp/library/$body"
done

# Keep the caller in its own translation unit. Resolving the exports from
# a shared library also checks their public names and visibility.
"$makotoc" emit-c --library --release "$tmp/library" > "$tmp/library.c"
case $(uname -s) in
    Darwin) lib=$tmp/shapes.dylib; shared=-dynamiclib ;;
    *) lib=$tmp/shapes.so; shared=-shared ;;
esac
clang -std=c11 -O3 -fPIC "$shared" "$tmp/library.c" -o "$lib"
symbols=''
for name in $modules; do
    prefix=makoto_${#family}${family}_${#name}${name}
    symbols="$symbols ${prefix}_classify ${prefix}_preview"
done
{
    echo '#include <stdint.h>'
    echo '#include <stdio.h>'
    for sym in $symbols; do
        printf 'extern uint8_t %s(uint8_t, uint8_t);\n' "$sym"
    done
    echo 'static uint8_t (*const functions[])(uint8_t, uint8_t) = {'
    for sym in $symbols; do printf '    %s,\n' "$sym"; done
    cat <<'C'
};
int main(void) {
    for (unsigned a = 0; a < 256; ++a)
        for (unsigned b = 0; b < 256; ++b)
            for (size_t i = 0; i < sizeof functions / sizeof functions[0]; ++i)
                if (putchar(functions[i](a, b)) == EOF) return 1;
    return fflush(stdout) != 0;
}
C
} > "$tmp/bridge.c"
clang -std=c11 -O3 "$tmp/bridge.c" "$lib" -o "$tmp/bridge"
"$tmp/bridge" > "$tmp/public.bin"
bench_build "$here/bench/src" "$tmp/library"
"$driver" "$tmp/public.bin" > "$tmp/checked"
status=0
fit "$weak" 2 underfit > "$tmp/diagnostic" 2>&1 || status=$?
if [ "$status" != 1 ] || [ -e "$tmp/underfit" ] || ! grep -Eq 'K0201|K0603' "$tmp/diagnostic"; then
    cat "$tmp/diagnostic" >&2
    exit 1
fi
jq -es --arg weak "$weak" --rawfile diagnostic "$tmp/diagnostic" --slurpfile counts "$tmp/checked" '
    select($counts == [65536]) |
    {fits:map(. + {full_domain:{inputs:$counts[0],classify_exact:$counts[0],preview_exact:$counts[0]}}),
     control:{module:$weak,budget:2,published:false,diagnostic:($diagnostic|rtrimstr("\n"))}}
' "$tmp/records" > "$tmp/result"
jq -r '.fits[] | "\(.module) used \(.labels) labels and matched all \(.full_domain.inputs) pairs."' "$tmp/result"
echo "Two probes were insufficient. No package was published."
if [ -n "$report" ]; then cp "$tmp/result" "$report"; fi
