#!/bin/sh
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd -- "$tmp" && pwd)
if [ "$#" -gt 0 ]; then
    bin=$1
else
    mkdir "$tmp/package"
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/package/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/package" build >&2
    bin=$tmp/package/target/debug/text_object
fi
reject() {
    if "$bin" "$@" > "$tmp/answer" 2> "$tmp/error"; then
        echo "Accepted changed Text input $*" >&2
        exit 1
    else
        test "$?" = 1
    fi
    test ! -s "$tmp/answer"
    test -s "$tmp/error"
}
model=$here/../TextObject.lean.inc
cases=$here/../release/controls/word_cases.json
for layout in checked optimized; do
    if [ "$layout" = checked ]; then
        mode=linked key=text_object count=34 changed=16
    else
        mode=optimized key=text_object-release count=40 changed=18
    fi
    for piece in selected linkage slots; do
        jq -c ".$piece" "$here/$layout.json" > "$tmp/$piece"
    done
    test "$("$bin" bind "$tmp/selected")" = 65544
    set -- "$tmp/linkage" "$tmp/slots" "$model"
    "$bin" "$mode" "$tmp/selected" "$@" > "$tmp/report"
    head -n 1 "$tmp/report" | jq -e --argjson n "$count" \
        '. == {"text::empty":53,"text::assign":$n}' > /dev/null
    tail -n +2 "$tmp/report" > "$tmp/TextObjectCandidate.lean"
    hash=$(shasum -a 256 < "$tmp/TextObjectCandidate.lean" | cut -d ' ' -f 1)
    test "$hash" = 63272876c173f57fd020e66cedfc58dcbda1e71f264cf9e79cecba7aae0c32d9
    for change in '.digest="changed"' '.entries["simdutf8::valid_utf8"].base+=4' \
                  '.entries["text::empty"].code[24]=.entries["text::empty"].code[23]'; do
        jq -c "$change" "$tmp/selected" > "$tmp/edit"
        reject "$mode" "$tmp/edit" "$@"
    done
    for change in '.probes=[]' '.imports |= map(select(.[1]!="_memcpy"))'; do
        jq -c "$change" "$tmp/linkage" > "$tmp/edit"
        reject "$mode" "$tmp/selected" "$tmp/edit" "$tmp/slots" "$model"
    done
    for change in '(.bindings[]|select(.[1]=="___chkstk_darwin"))[2]=2' \
                  '(.bindings[]|select(.[1]=="___stack_chk_guard"))[3]=8'; do
        jq -c "$change" "$tmp/slots" > "$tmp/edit"
        reject "$mode" "$tmp/selected" "$tmp/linkage" "$tmp/edit" "$model"
    done
    jq -r --arg k "$key" '.[$k][] | [.caller,.offset/4,.mask] | @tsv' "$cases" > "$tmp/cases"
    n=0
    while read -r name pc mask; do
        word=$(jq -r --arg k "$name" --argjson i "$pc" '.entries[$k].code[$i]' "$tmp/selected")
        jq -c --arg k "$name" --argjson i "$pc" --argjson word "$((word ^ mask))" \
            '.entries[$k].code[$i]=$word' "$tmp/selected" > "$tmp/edit"
        reject "$mode" "$tmp/edit" "$@"
        n=$((n+1))
    done < "$tmp/cases"
    test "$n" = "$changed"
    echo "Matched $layout Text proof with 53 constructor and $count assignment words. Rejected $n instruction edits and seven binding and store edits."
done
if [ "${TEXT_CHECK_LEAN:-0}" = 1 ]; then
    cd "$here/../../lean"
    export LEAN_PATH="$tmp:$PWD/.lake/build/lib/lean"
    for module in TextCopy TextObject TextObjectCandidate; do
        dir=$here/..
        if [ "$module" = TextObjectCandidate ]; then dir=$tmp; fi
        lake env lean -DwarningAsError=true -R "$dir" -o "$tmp/$module.olean" "$dir/$module.lean"
    done
    lake env leanchecker TextObjectCandidate
    echo 'Replayed the common coverage and assignment theorems.'
fi
