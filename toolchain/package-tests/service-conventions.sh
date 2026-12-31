# The packages of examples/0.2 and the fixtures of the services profile as
# sources: what kotowari/05 section 5, 06 section 4 and 09 section 4 ask of
# them. The tool takes no part.
. "$here/lib.sh"
examples=$root/examples/0.2
packages='amount split sorted router kvstore fees echo'

note 'Each public function in a contract file has an example of either kind'
functions=0
for package in $packages net; do
    for specification in "$examples/$package"/src/*.spec.mkt; do
        [ -e "$specification" ] || continue
        # An example can go over several lines. The function is the last name
        # before the first bracket.
        awk '
            { t = $0; gsub(/^[ \t]+|[ \t]+$/, "", t) }
            !open && t ~ /^example / { open = 1; whole = "" }
            open { whole = whole t " "; if (t ~ /;$/) { open = 0
                call = substr(whole, 9); sub(/\(.*/, "", call); sub(/.*::/, "", call); gsub(/ /, "", call)
                if (whole ~ / != / || whole ~ / forbids /) no[call]++; else yes[call]++ } }
            t ~ /^pub fn / { f = substr(t, 8); sub(/[^A-Za-z0-9_].*/, "", f); name[++n] = f }
            END { for (i = 1; i <= n; i++) print name[i], yes[name[i]] + 0, no[name[i]] + 0 }' "$specification" > counts
        while read -r name positive negative; do
            must test "$positive" -ge 1
            must test "$negative" -ge 1
            note "$package $name $positive $negative"
            functions=$((functions+1))
        done < counts
    done
done
must test $functions -ge 20

note 'The manifest, the harness and the policy of each package'
has() { grep -qF -- "$2" "$1"; }
for package in $packages; do
    cd "$examples/$package"
    for text in 'makoto = "0.2.0"' 'proof_profile = "makoto-linear/4"' 'allow_unproven_assumptions = false' \
        'functional_correctness = "required"' "name = \"$package\""; do must has Kamotsu.toml "$text"; done
    must has src/main.mkt 'fn main()'
    must test "$(grep -c '#\[test\]' src/main.mkt)" -ge 2
    granted=$(awk '/^\[/ { on = $0 == "[capabilities]"; next } on && / *= *true *$/ { print $1 }' Kamotsu.toml | LC_ALL=C sort | tr '\n' ' ')
    allowed=$(sed -n 's/^allow = \[\(.*\)\]$/\1/p' Kotowari.toml | tr -d '" ' | tr ',' '\n' | grep . | LC_ALL=C sort | tr '\n' ' ') || allowed=
    must test "$granted" = "$allowed"
    # Only the server need not end.
    partial=no entry=no
    if has Kotowari.toml 'allow_partial = true'; then partial=yes; fi
    if has src/main.mkt 'partial fn main'; then entry=yes; fi
    if [ "$package" = echo ]; then must test "$partial $entry" = 'yes yes'; else must test "$partial $entry" = 'no no'; fi
    note "$package may use: $granted"
done
cd "$work"

note 'Each fixture says what its program has to show'
count=0
for fixture in "$fixtures"/services/*/; do
    fixture=${fixture%/}
    name=${fixture##*/}
    language=0.2.0
    case $name in s2_30_*) language=0.1.0 ;; esac
    documented=0
    for manifest in "$fixture/Kamotsu.toml" "$fixture"/*/Kamotsu.toml; do
        [ -f "$manifest" ] || continue
        must has "$manifest" "makoto = \"$language\""
        for source in "${manifest%/*}"/src/*; do
            case $(head -1 "$source") in
            '// Soundness fixture S2-'* | '// Proposed soundness fixture S2-'*) ;;
            *) continue ;;
            esac
            must has "$source" kotowari/09-services.md
            must has "$source" Required:
            must grep -Eq 'An unsound |An implementation ' "$source"
            documented=1
        done
    done
    must test $documented = 1
    # A part of this directory runs it.
    must grep -qF "$name" "$here"/service-*.sh
    note "$name"
    count=$((count+1))
done
must test $count -ge 45
