#!/bin/sh
# Build one of the observers of this directory against the production modules
# of a source tree. They print what those modules do, or compare it with rows
# that the Lean programs wrote.
#   build.sh COMPILER NEW_PROGRAM validator|runs|production|goals|drops|programs [TREE]
# TREE is another checkout, whose modules and build script then take part
# instead of those of this one.
set -eu
usage() { echo "usage: build.sh COMPILER NEW_PROGRAM validator|runs|production|goals|drops|programs [TREE]" >&2; exit 2; }
[ "$#" = 3 ] || [ "$#" = 4 ] || usage
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
case $1 in /*) compiler=$1 ;; *) compiler=$PWD/$1 ;; esac
case $2 in /*) out=$2 ;; *) out=$PWD/$2 ;; esac
interp="big heap types code eval body sched world state builtin exec run admit"
case $3 in
    validator) own="rows graphs flow" interp= ;;
    runs) own="rows vm" ;;
    production) own="rows package terms" ;;
    goals) own="rows lines set" ;;
    programs) own="rows lines set build random owners speech" ;;
    drops) own= interp= ;;
    *) usage ;;
esac
cd "${4:-$here/../../../../..}"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/s1-observer.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
modules() { dir=$1 head=$2; shift 2; for m do printf 'toolchain/%s/%s%s ' "$dir" "$head" "$m"; done; }

body=toolchain/validate/val_body
if [ "$3" = validator ]; then
    body=$tmp/val_body
    # The states of the validator are private. This copy of the module opens the
    # reading of one operand and keeps the state after each nested statement of
    # the pass that reports errors. The outer statements and every rule stay as
    # they are. Each place must occur once.
awk '
/^fn operand\(p: &Image, / { $0 = "pub " $0; open++ }
$0 == "    cap: usize," { print; print "    pub level: u64, pub kept: Store, pub rows: Vec<u64>,"; field++; next }
/^    let mut b = Body \{ func: func, .*, cap: 0 \};$/ {
    print "    let kept = new_store();"
    sub(/cap: 0 \};$/,"cap: 0, level: 0, kept: kept, rows: vec_new() };")
    made++
}
$0 == "        let s = item(&p,at,i);" { print; print "        b.level += 1;"; begun++; next }
$0 == "        } else { simple(&p,&mut v,&mut b,s,k,d,&mut st,fuel-1); }" {
    print; print "        observed(&mut b,v.quiet,get(&p,s,image_site()),&st);"; ended++; next }
{ print }
END {
    print ""
    print "fn image_site() -> usize { core_ids::STMT_SITE }"
    print "fn observed(b: &mut Body, quiet: bool, site: u64, st: &State) uses alloc {"
    print "    b.level -= 1;"
    print "    let level = b.level;"
    print "    if quiet || level == 0 { return; }"
    print "    let at = save(&mut b.kept,&st);"
    print "    append(&mut b.rows,level);"
    print "    append(&mut b.rows,site);"
    print "    append(&mut b.rows,at as u64);"
    print "}"
    if (open != 1 || field != 1 || made != 1 || begun != 1 || ended != 1) exit 1
}' toolchain/validate/val_body.mkt > "$tmp/val_body.mkt" || {
    echo "build.sh: val_body.mkt is not in the form that the observer knows" >&2; exit 1; }
fi

# These programs are written in the notation of the validator's own tests. The
# random ones take their numbers from the generator of the search tests.
notation=
if [ "$3" = drops ] || [ "$3" = programs ]; then notation=$(modules validate val_ asm); fi
if [ "$3" = programs ]; then notation="$notation formal/search/observers/so_random"; fi

# The generator of the obligations runs the closed tests of a program. A program
# that starts from source also needs the front end.
source= embed=
if [ "$3" = production ] || [ "$3" = goals ] || [ "$3" = programs ]; then
    interp="$interp cases contract model normal"
    source="$(modules obligations ob_ term class names world render spec linked defs state wd same host init place call exec profile \
            ledger items goals report contract closed)
        $(modules nativeproof np_ map)"
fi
if [ "$3" = production ]; then
    embed="--embed std/intrinsics.spec.mkt"
    source="toolchain/base/diag
        $(modules syntax syn_ unicode codes ast lex check parse profile debug)
        $(modules front fr_ codes state big core body flow init calls gate derives fnvalues load env sema declare checks value pat spec \
            exec_val exec_synth exec_match exec_loans exec exec_drops exec_alloc bodies items records final intrinsics facts program)
        $source"
fi
# The module names have no spaces.
# shellcheck disable=SC2046,SC2086
sh toolchain/build-tool.sh "$compiler" "$here/$3.mkt" "$out" $embed \
    --std "bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object json_text
        byte_index file_args file_buffer file_snapshot path directory fs" -- \
    $(modules core '' wire declarations execution specs) $(modules image '' image core_ids core_types) \
    $(modules validate val_ print diag types spec flow profile) "$body" \
    $(modules validate val_ records graph items) $(modules interp int_ $interp) $notation $source \
    $(for m in $own; do printf '%s/s1_%s ' "$here" "$m"; done)
