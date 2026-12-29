# Sourced by check.sh. Exercise the interrupted build at its actual size,
# using synthetic source and object digests independent of the signed run.
mkdir src
jq -n --slurpfile recognition "$here/recognize.json" '
    def number: ("00"+tostring)[-3:];
    ([range(387) | "Base.P"+number] + ["BorrowCertStartGoal13"] +
     [range(191) | "Base.R"+number] + $recognition[0].modules) as $names |
    [range(586) as $i |
        [$names[$i], "src/"+$names[$i],
          ([if $i>0 then $names[$i-1] else empty end] +
           [if $i>1 and $i<465 then $names[$i-2] else empty end])]]' > files
jq -r '.[]|[.[1], (.[2]|join(" "))]|@tsv' files |
while read -r path deps; do
    {
        echo 'import Init'
        echo 'import Lean.Elab'
        echo 'import Std'
        for name in $deps; do printf 'import  %s  \n' "$name"; done
    } > "$path"
done
shasum -a 256 src/* | jq -Rs '
    split("\n")|map(select(length>0)|{key:.[70:],value:.[0:64]})|from_entries' > sources
jq -S --slurpfile src sources --slurpfile config "$here/resumed.json" '
    def table($entries):
      $entries|map(.[0] as $name|{key:$name,value:$src[0][$name]})|from_entries;
    {files:sort, inputs:{imports:table(.[:579]),proof:table(.[579:])},
     objects:$src[0], drivers:$config[0].drivers}' files > metadata
jq -S --slurpfile src sources '
    .[:387]|map(.[0] as $name|{key:$name,value:$src[0][$name]})|from_entries' files > prior
jq -S '.[387:579]|map({key:.[0],value:[]})|from_entries' files > later
jq 'to_entries|map([.key,.value,"",""])' prior > checked
{ echo '579 parents and 7 new modules.'; jq -r '.[:388][]|"Checking "+.[0]' files; } > fresh
{ echo 'Rechecked prior 387'; jq -r 'keys[]|"Rechecked "+.' prior; } > rechecked
{ echo 'completed parent compilation and kernel replay 192'; jq -r 'keys[]|"Checking "+.' later; } > resumed
echo 'historical fixture' > driver
echo '{}' > acceptance
hash() {
    shasum -a 256 "$1" | cut -d' ' -f1
}
jq -S --arg driver "$(hash driver)" --arg fresh "$(hash fresh)" --arg prior "$(hash prior)" \
    --arg later "$(hash later)" --arg accepted "$(hash acceptance)" \
    '.resume=$driver|.start=$fresh|.prior=$prior|.later=$later|.acceptance=$accepted' \
    "$here/resumed.json" > plan
set -- driver fresh rechecked resumed checked prior later acceptance
"$exe" resume plan metadata "$@" > report
jq -e --slurpfile f files --slurpfile src sources '
    .source==$src[0] and .objects==$src[0] and
    .imports==($f[0]|map({key:.[0],value:.[2]})|from_entries) and
    ([.imports[]|length]|add)==1048 and (.records|length)==8 and
    (.kernel|to_entries|group_by(.value)|map(length))==[7,387,192] and
    .kernel.BorrowCertStartGoal13=="resumed"' report > /dev/null
for edit in 'del(.objects["Base.P000"])' '.files[1][2]=[]' '.drivers["loan_machine.py"]="altered"' \
    '.objects["Base.P000"]=("0"*64)' '.objects.LoanRecognizeRefuse=("G"*64)'; do
    jq -S "$edit" metadata > bad
    reject resume plan bad "$@"
done
echo 'Checking BorrowCertStartGoal13' >> resumed
reject resume plan metadata "$@"
sed -i.bak '$d' resumed
echo 'Rechecked prior 387' >> rechecked
reject resume plan metadata "$@"
sed -i.bak '$d' rechecked
jq '.[0][2]="warning"' checked > changed
reject resume plan metadata driver fresh rechecked resumed changed prior later acceptance
# Change both the regenerated source digest and the independent scan,
# so only the graph checks can detect the cycle or cross-stage edge.
for dependency in Base.P001 BorrowCertStartGoal13 Unknown; do
    echo "import $dependency" > src/Base.P000
    jq -S --arg tag "$(hash src/Base.P000)" --arg dep "$dependency" \
        '.inputs.imports["Base.P000"]=$tag | .files[0][2]=[$dep]' metadata > bad
    reject resume plan bad "$@"
done
echo 'Matched all 586 synthetic replay modules and 1,048 imports. Rejected changed stages and records.'
