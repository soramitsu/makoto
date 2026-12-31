#!/bin/sh
# From the repository root, pass the absolute Lean bin directory for a
# real dependency audit and the eight original false claims.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
if [ "${1:-}" = --checker ]; then
    checker=$(CDPATH='' cd -- "$(dirname "$2")" && pwd)/$(basename "$2")
    shift 2
else
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/operand_audit
fi
cd "$tmp"
reject() {
    if "$checker" "$@" > out 2> error || [ -s out ]; then
        echo "unexpected verdict for $*" >&2
        exit 1
    fi
    grep -q 'invalid operand proof' error
}
cat > src.lean <<'EOF'
namespace NiuePay.Example
#print axioms test1
#print axioms case_2
end NiuePay.Example
EOF
cat > log <<'EOF'
'NiuePay.Example.test1' depends on axioms: [Classical.choice, propext, Quot.sound]
'NiuePay.Example.case_2' does not depend on any axioms
EOF
[ "$("$checker" audit src.lean log)" = 2 ]
for edit in '1d' '2d' 's/propext/sorryAx/' 's/Quot.sound/ofReduceBool/' \
            's/Example/Other/' 's/case_2/test1/' 's/, /,/' 's/axioms/axiom/'; do
    sed "$edit" log > bad
    reject audit src.lean bad
done
cat log log > bad
reject audit src.lean bad
cat src.lean src.lean > bad
reject audit bad log
printf 'import Init\nopen Nat' > imports
printf '0 = 1\n2 = 3\n' > claims
printf '2\nimport Init\nopen Nat\nexample : 0 = 1 := by decide\nexample : 2 = 3 := by decide\n' > expected
"$checker" examples imports claims > generated
cmp expected generated
printf '2 2' > request
printf 'False.lean:4:2: error: test\nis false\nFalse.lean:3:1: error: test\nis false\n' > log
[ "$("$checker" diagnostics request log)" = 2 ]
for edit in 's/:4:/:3:/' 's/:3:/:2:/' 's/false/true/' 's/error/warning/' \
            's/False.lean/Other.lean/' '1d' '4d' 's/:4:2:/:4:x:/'; do
    sed "$edit" log > bad
    reject diagnostics request bad
done
printf 'False.lean:4:2: error\nFalse.lean:3:1: error\nis false\nis false\n' > bad
reject diagnostics request bad
echo 'Checked names, order, allowed dependencies and false-claim locations.'

# Shared declarations can be inherited twice only with the same digest.
pin=$(printf 'source' | shasum -a 256 | cut -d ' ' -f 1)
printf 'Shared %s\nShared %s\n\nLocal %s\n' "$pin" "$pin" "$pin" > rows
for name in realized chain completion entry closure; do
    printf '%s' "$name" > stage
    [ "$("$checker" combine stage rows)" = 101 ]
    sed '2s/ .*/ 0000000000000000000000000000000000000000000000000000000000000000/' rows > bad
    reject combine stage bad
    sed 's/Local/Shared/' rows > bad
    reject combine stage bad
done
printf 'execution' > stage
reject combine stage rows

# The expected digest was captured from the independent 3,909-row generator.
awk 'BEGIN {for(i=2508;i>=0;i--) printf "z%04d\n",i}' > targets
awk 'BEGIN {for(i=0;i<3909;i++) {
    if(i<64) print "unseen 3"
    else printf "z%04d %d\n",i%2509,(i<3433?3:2)
}}' > headers
template=$here/EffectLookupRows.lean.in
"$checker" lookup targets headers "$template" > generated
[ "$(shasum -a 256 generated | cut -d ' ' -f1)" = d15fa376a35ac3b8ce85051979615cdd9fa4a181ca929fd6050ee636683817e6 ]
sed '1d' targets > bad
reject lookup bad headers "$template"
sed '1s/z2508/z2507/' targets > bad
reject lookup bad headers "$template"
for edit in '1d' '1s/unseen/z0000/' '65s/ 3/ 2/'; do
    sed "$edit" headers > bad
    reject lookup targets bad "$template"
done
# Original reader results for 11,235 bindings, 25 selected operands,
# twenty complete extension programs and all four actual feature queries.
awk 'BEGIN {
    for (n=0;n<11235;n++) {
        if (n%96==0) printf "def chunk%d : List (Option Binding) := [",n
        else printf ","
        if (n>=1161 && n<1166) printf "some ⟨\"zdecode_DUPQ_Z_Zi__\",%d,target4,%d⟩",n-1161,n-1161+696
        else if (n>=8867 && n<8887) printf "some ⟨\"zdecode_XAR_Z_ZZI__\",%d,target20,%d⟩",n-8867,n-8867+3999
        else printf "none"
        if (n%96==95 || n==11234) print "]"
    }
}' > bindings
"$checker" selectors bindings > out
test "$(shasum -a 256 out | cut -d' ' -f1)" = 807bd13403fdeda1e5489044b48f05b936e5e0e002d65b58963fa783b7da5496
for edit in 's/target4,696/target4,697/' 's/target20,4018/target20,4017/' 's/chunk0 :/chunk1 :/' \
    '1s/none,none/none/' '1s/none,none/none,none,/' '1s/none/none2/'; do
    sed "$edit" bindings > wrong
    reject selectors wrong
done
jq -n 'def family: "fam"+tostring;
    {rows:([range(4)|{source:"extend",target:family}]+[{source:"other",target:"skip"}]),
     calls:([range(20)|[.,"slot",0,(.%4|family),.,17,7,true]]+[[1,"slot",0,"skip",1,1,1,false]])}' > scope
"$checker" extension scope > out
test "$(shasum -a 256 out | cut -d' ' -f1)" = f1261bfd985e87c5bd9b6de9e8d94da28722b8713f6df3562fffbfcd041e5023
for edit in 'del(.rows[0])' '.calls[0][6]=6' '.calls[0][4]=1' '.calls[0][7]=false' 'del(.calls[10])'; do
    jq "$edit" scope > wrong
    reject extension wrong
done
jq -n '[range(258)|"FEAT_"+tostring] | .[81]="FEAT_SVE" | .[233]="FEAT_SME"
    | .[117]="FEAT_SEL2" | .[54]="FEAT_VHE"' > features
"$checker" features "$here/../InnerSelected.lean" features > out
jq -e '.=={sve:81,sme:233,sel2:117,vhe:54}' out >/dev/null
for slot in 81 233 117 54; do
    jq ".[$slot] = \"wrong\"" features > wrong
    reject features "$here/../InnerSelected.lean" wrong
done
echo 'Matched extension, selector and feature checks, including 15 changed inputs.'
echo 'Matched 3,909 lookup rows and checked parent ownership and call counts.'
if [ "$#" -ne 1 ]; then finished=yes; exit 0; fi
host=$here/../operand_proofs.sh
sh "$host" --interaction --out "$tmp/proof" --lean-bin "$1"
sh "$host" --interaction --archive "$tmp/proof"
# Replace each program by one that ends with status 0 and prints nothing.
# No such run may succeed or leave an archive.
printf '#!/bin/sh\nexit 0\n' > silent
chmod +x silent
mkdir readers lean
for name in "${PROOF_READERS:-$tmp/none}"/*; do [ ! -x "$name" ] || ln -s "$name" readers/; done
for name in "$1"/*; do ln -s "$name" lean/; done
silenced() {
    shell=$1
    program=$2
    shift 2
    if PROOF_READERS=$tmp/readers "$shell" "$host" --interaction "$@" > out 2> error; then
        echo "Accepted a silent $program" >&2
        exit 1
    fi
    [ -s error ] && [ ! -e fresh ] || { echo "Silent $program left an archive or no reason" >&2; exit 1; }
}
quiet=0
for program in operand_stages proof_archive operand_audit kernel_bundle; do
    rm -f "readers/$program"
    cp silent "readers/$program"
    for shell in sh bash; do
        silenced "$shell" "$program" --out "$tmp/fresh" --lean-bin "$tmp/lean"
        # A replay of an archive has no modules to order.
        [ "$program" = kernel_bundle ] || silenced "$shell" "$program" --archive "$tmp/proof"
    done
    quiet=$((quiet + 1))
    rm "readers/$program"
    [ ! -x "${PROOF_READERS:-$tmp/none}/$program" ] || ln -s "$PROOF_READERS/$program" readers/
done
# Lean must name its version and refuse the false claims. The second stub
# compiles nothing and says nothing.
rm lean/lean
cp silent lean/lean
for shell in sh bash; do silenced "$shell" lean --out "$tmp/fresh" --lean-bin "$tmp/lean"; done
printf '#!/bin/sh\n[ "$1" != --version ] || exec "%s" --version\n' "$1/lean" > lean/lean
for shell in sh bash; do silenced "$shell" lean --out "$tmp/fresh" --lean-bin "$tmp/lean"; done
echo "Refused $quiet silent readers and a silent Lean."
echo '-- altered' >> proof/ConcreteContexts.lean
if sh "$host" --interaction --archive "$tmp/proof" > out 2> error; then
    echo 'Altered archive accepted' >&2
    exit 1
fi
grep -q 'changed ConcreteContexts.lean' error
echo 'Reproduced interaction report and rejected altered source.'
finished=yes
