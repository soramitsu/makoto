#!/bin/sh
# Build learn-wide, the test program of the modules here.
#   build.sh COMPILER NEW_PROGRAM [NEW_TESTS]
#   build.sh --modules NEW_DIRECTORY
# NEW_TESTS runs the #[test] functions of all modules. The second form writes
# only the copies of the learners into NEW_DIRECTORY and prints their paths in
# the order of their dependencies, followed by the modules here. A command
# that links them needs the modules in `needed` below.
#
# The learners of toolchain/learn have short names, such as model and render,
# and ask a fixed oracle. The copies have names of their own and ask the
# checked function of the package. With MAKOTO_TOOL_SOURCES=FILE nothing is
# built. The paths of the sources are added to FILE.
set -eu
usage() { echo "usage: build.sh COMPILER NEW_PROGRAM [NEW_TESTS] | --modules NEW_DIRECTORY" >&2; exit 2; }
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then usage; fi
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
here=toolchain/learn/wide_command
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
if [ "$1" = --modules ]; then
    [ "$#" = 2 ] || usage
    copies=$(absolute "$2")
    mkdir "$copies"
else
    compiler=$(absolute "$1")
    program=$(absolute "$2")
    tests=
    [ "$#" = 2 ] || tests=$(absolute "$3")
    copies=$(mktemp -d "${TMPDIR:-/tmp}/makoto-wide.XXXXXXXX")
    trap 'rm -rf "$copies"' EXIT
    trap 'exit 1' HUP INT TERM
fi
cd "$root"

origins=
linked=
# take FROM NAME [OLD=NEW ...]: a copy with other module names. With `asking`
# set it asks a function of the program `core` in place of an oracle. With
# `untested` set the copy ends before the tests of the origin.
asking=
untested=
take() {
    from=toolchain/learn/$1.mkt name=$2
    shift 2
    count=$#
    for pair do set -- "$@" -e "s/\\([^A-Za-z_0-9:]\\)${pair%=*}::/\\1${pair#*=}::/g"; done
    shift "$count"
    if [ -n "$asking" ]; then
        set -- "$@" -e 's/^use oracle::Teacher;$/use lwide_teacher::Teacher;/' -e 's/oracle::query(/lwide_teacher::query(/g' \
            -e 's/\([ (]\)t: &mut Teacher/\1core: \&image::Image, t: \&mut Teacher/' -e 's/&mut t\([,)]\)/\&core,\&mut t\1/g' \
            -e 's/uses alloc\([ {]\)/uses alloc,io\1/g' -e 's/uses alloc$/uses alloc,io/'
    fi
    if [ -n "$untested" ]; then set -- "$@" -e '/^#\[test\]$/,$d'; fi
    sed -e '' "$@" "$from" > "$copies/$name.mkt"
    origins="$origins $from"
    linked="$linked $copies/$name"
}
# patch NAME: each line of the input has a text that is there once, `=>` and
# the text for its place. `stop WORDS` says why the learner ends there. With
# `*N ` before it the text is there N times.
patch() {
    awk '
        FNR == NR {
            want[++n] = 1
            if ($0 ~ /^\*[0-9]+ /) { want[n] = substr($1,2)+0; $0 = substr($0,length($1)+2) }
            at = index($0," => "); old[n] = substr($0,1,at-1); new[n] = substr($0,at+4)
            if (new[n] ~ /^stop /) {
                words = substr(new[n],6); new[n] = "if " old[n] " { lwide_teacher::stop(\&mut t,b\"" words "\"); return None; }"
                old[n] = "if " old[n] " { return None; }"
            }
            next
        }
        { for (i = 1; i <= n; i++) if (at = index($0,old[i])) { found[i]++; $0 = substr($0,1,at-1) new[i] substr($0,at+length(old[i])) } print }
        END { for (i = 1; i <= n; i++) if (found[i] != want[i]) { print "build.sh: the origin of a copy has changed: " old[i] > "/dev/stderr"; exit 1 } }
    ' - "$copies/$1.mkt" > "$copies/next"
    mv "$copies/next" "$copies/$1.mkt"
}

# Every report takes the columns from the layout.
linked="$linked $here/lwide_layout $here/lwide_rows $here/lwide_teacher"
# Bit trees and the search over all families.
take bit_tree/forest lwide_forest
take bit_tree/render lwide_forest_text forest=lwide_forest
take bit_tree/report lwide_forest_report forest=lwide_forest data=lwide_layout
take general/fit lwide_general_fit
take general/network lwide_general_network fit=lwide_general_fit
take general/tree lwide_general_tree
take general/bounded lwide_general_bounded tree=lwide_general_tree
take general/boosted lwide_general_boosted tree=lwide_general_tree
take general/general_search lwide_search fit=lwide_general_fit network=lwide_general_network tree=lwide_general_tree bounded=lwide_general_bounded boosted=lwide_general_boosted
take wide/numeric lwide_numeric forest=lwide_forest general_search=lwide_search fit=lwide_general_fit
linked="$linked $here/lwide_measure"
take wide/selection lwide_selection forest=lwide_forest render=lwide_forest_text general_search=lwide_search numeric=lwide_numeric
patch lwide_selection <<'END'
let nums = lwide_numeric::diagnosed( => let mut nums = lwide_numeric::diagnosed(
let mut sample = lwide_forest::empty(); => lwide_measure::again(&mut nums,&rows,&labels); let mut sample = lwide_forest::empty();
END
# Networks of local maps.
take discover/support lwide_support forest=lwide_forest
take discover/factor lwide_factor forest=lwide_forest
take discover/graph lwide_graph forest=lwide_forest support=lwide_support factor=lwide_factor
take discover/render lwide_graph_text graph=lwide_graph
take discover/report lwide_graph_report graph=lwide_graph forest=lwide_forest data=lwide_layout
# Numerical expansions.
take representation/model lwide_expand_model
asking=yes
take representation/probes lwide_expand_probes model=lwide_expand_model
take representation/places lwide_expand_places model=lwide_expand_model probes=lwide_expand_probes
take representation/expansion lwide_expand model=lwide_expand_model probes=lwide_expand_probes places=lwide_expand_places
asking=
patch lwide_expand_probes <<'END'
log.index >= log.answers.len() => stop numeric model disagrees with a training intervention
y != log.answers[log.index] => stop numeric model disagrees with a training intervention
log.answers.len() >= 65536 || !vec_try_reserve(&mut log.answers,1) => stop numeric discovery exceeded the additional teacher query budget
value > lwide_expand_model::limit(frozen.output) => stop intervention exceeded the result type
active[lo] != 0 || rows[start+lo] == 0 => stop inconsistent scalar intervention
END
patch lwide_expand <<'END'
n == 0 || seen(&terms,&saved,&factors[0..n]) => stop residual is not multilinear in the learned coordinates
coefficient == 0 => stop unit intervention cannot explain the observed residual
tape.index != tape.answers.len() || !lwide_expand_model::same(&m,&again) => stop numeric intervention trace changed during replay
END
take representation/render lwide_expand_text model=lwide_expand_model
take representation/report lwide_expand_report model=lwide_expand_model data=lwide_layout
# Response memories.
take memory/model lwide_memory_model
take memory/dictionary lwide_memory_dictionary model=lwide_memory_model
asking=yes
take memory/cache lwide_memory_cache model=lwide_memory_model
take memory/regions lwide_memory_regions model=lwide_memory_model cache=lwide_memory_cache dictionary=lwide_memory_dictionary
take memory/memory lwide_memory model=lwide_memory_model cache=lwide_memory_cache regions=lwide_memory_regions
asking=
take memory/pack lwide_memory_pack model=lwide_memory_model
take memory/render lwide_memory_text model=lwide_memory_model pack=lwide_memory_pack
take memory/report lwide_memory_report model=lwide_memory_model
# Programs. The originals hold three fields and 512 witnesses, or four fields
# with 256 observations in `checked`. The copies grow with the record, keep
# the size of every round and ask the teacher themselves.
untested=yes
take induction/program lwide_i_program
take induction/costs lwide_i_costs program=lwide_i_program
take induction/grammar lwide_i_grammar program=lwide_i_program costs=lwide_i_costs
take induction/bank lwide_i_bank program=lwide_i_program
patch lwide_i_bank <<'END'
pub labels: [u64;512], => pub labels: Vec<u64>,
pub query: [u64;520], => pub query: Vec<u64>,
fields: [u64;1536], => fields: Vec<u64>,
labels: [0u64;512], => labels: vec_new(),
query: [0u64;520], fields: [0u64;1536], slots: vec_new() }; => query: vec_new(), fields: vec_new(), slots: vec_new() }; if !room(&mut b,width) { b.status = SPACE; return b; }
pub fn begin( => fn zeros(v: &mut Vec<u64>, n: usize) -> bool uses alloc { if !vec_try_reserve(&mut v,n) { return false; } for i in 0usize..n { vec_push(&mut v,0u64); } true } fn room(b: &mut Bank, width: usize) -> bool uses alloc { let n = b.n; let m = b.stride; zeros(&mut b.labels,n) && zeros(&mut b.query,m) && zeros(&mut b.fields,width*n) } pub fn begin(
END
take induction/search lwide_i_search program=lwide_i_program bank=lwide_i_bank grammar=lwide_i_grammar costs=lwide_i_costs
patch lwide_i_search <<'END'
pub const MAX_ROWS: usize = 131328; => pub const MAX_ROWS: usize = 196608;
pub fallbacks: usize, => pub fallbacks: usize, pub classes: usize, pub tried: usize,
rounds: 0, fallbacks: 0 } => rounds: 0, fallbacks: 0, classes: 0, tried: 0 }
if witnesses.len() > 512 { return lwide_i_bank::SPACE; } => // Every distinct observation can be a witness.
if witnesses.len() == 0 || widths.len() > 3 => if witnesses.len() == 0
stats.rounds += 1; => stats.rounds += 1; stats.classes = b.count; stats.tried = b.candidates;
END
take induction/schedule lwide_i_schedule program=lwide_i_program bank=lwide_i_bank search=lwide_i_search
patch lwide_i_schedule <<'END'
witnesses: [usize;512], => witnesses: Vec<usize>, log: Vec<usize>,
witnesses: [0usize;512], => witnesses: vec_new(), log: vec_new(),
while t.rounds < y.len() { => if t.witnesses.len() == 0 { if !vec_try_reserve(&mut t.witnesses,1) { return SPACE; } vec_push(&mut t.witnesses,0usize); } while t.rounds < y.len() {
fuel -= spent; => fuel -= spent; if !note(&mut t,stats.tried,stats.classes,trial.len()) { return SPACE; }
if !vec_try_reserve(&mut code,trial.len()) { return SPACE; } => if !vec_try_reserve(&mut code,trial.len()) || !vec_try_reserve(&mut rounds,t.log.len()) { return SPACE; } while rounds.len() > 0 { let end = rounds.len()-1; let _gone = vec_remove(&mut rounds,end); } for j in 0usize..t.log.len() { vec_push(&mut rounds,t.log[j]); }
if t.rounds+1 == t.witnesses.len() { return SPACE; } => if !vec_try_reserve(&mut t.witnesses,1) { return SPACE; }
t.witnesses[t.rounds] = failure; => vec_push(&mut t.witnesses,failure);
fn advance( => fn note(t: &mut Track, candidates: usize, classes: usize, instructions: usize) -> bool uses alloc { let shown = t.rounds+1; if !vec_try_reserve(&mut t.log,4) { return false; } vec_push(&mut t.log,shown); vec_push(&mut t.log,candidates); vec_push(&mut t.log,classes); vec_push(&mut t.log,instructions); true } fn advance(
|| widths.len() > 3 || x.len() != => || x.len() !=
*3 code: &mut Vec<Step>) => rounds: &mut Vec<usize>, code: &mut Vec<Step>)
*9 &mut stats,&mut code) => &mut stats,&mut rounds,&mut code)
END
take induction/ledger lwide_i_ledger program=lwide_i_program search=lwide_i_search
patch lwide_i_ledger <<'END'
widths: [usize;4], => widths: Vec<usize>,
widths: [0usize;4], => widths: vec_new(),
widths.len() > 4 { return book; } => !vec_try_reserve(&mut book.widths,widths.len()) { return book; }
book.widths[j] = widths[j]; => vec_push(&mut book.widths,widths[j]);
END
take induction/patches lwide_i_patches program=lwide_i_program
take induction/panels lwide_i_panels program=lwide_i_program
patch lwide_i_panels <<'END'
widths: [usize;16], => // The caller gives the same widths each time.
kind: kind, widths: [0usize;16], => kind: kind,
|| n > 16 || length%n => || length%n
s.widths[j] = widths[j]; => // Nothing to keep.
if s.left == 0 { return s; } => if s.left == 0 || widths.len() > 16 { s.left = 0; return s; }
fn edges(s: &mut Stream, => fn edges(s: &mut Stream, widths: &[usize],
fn relation(s: &mut Stream, => fn relation(s: &mut Stream, widths: &[usize],
edges(&mut s,&rows => edges(&mut s,&widths,&rows
relation(&mut s,&rows => relation(&mut s,&widths,&rows
for j in 0usize..s.fields { if widths[j] != s.widths[j] { return false; } } => // Nothing to compare.
*6 s.widths[ => widths[
END
take induction/hints lwide_i_hints
take induction/exploration lwide_i_exploration program=lwide_i_program bank=lwide_i_bank
take induction/intervals lwide_i_intervals program=lwide_i_program bank=lwide_i_bank
take induction/ordered lwide_i_ordered program=lwide_i_program bank=lwide_i_bank
take induction/cuts lwide_i_cuts
take induction/bit_spacing lwide_i_bit_spacing cuts=lwide_i_cuts
take induction/bit_coarse lwide_i_bit_coarse cuts=lwide_i_cuts bit_spacing=lwide_i_bit_spacing
take induction/bit_detail lwide_i_bit_detail cuts=lwide_i_cuts bit_spacing=lwide_i_bit_spacing
take induction/bit_axis lwide_i_bit_axis cuts=lwide_i_cuts bit_spacing=lwide_i_bit_spacing bit_coarse=lwide_i_bit_coarse bit_detail=lwide_i_bit_detail bank=lwide_i_bank
take induction/bit_probe lwide_i_bit_probe cuts=lwide_i_cuts bit_spacing=lwide_i_bit_spacing bit_axis=lwide_i_bit_axis bank=lwide_i_bank program=lwide_i_program
take induction/operands lwide_i_operands program=lwide_i_program
take induction/shifted lwide_i_shifted program=lwide_i_program bank=lwide_i_bank ledger=lwide_i_ledger
take induction/refinement lwide_i_refinement program=lwide_i_program bank=lwide_i_bank ledger=lwide_i_ledger patches=lwide_i_patches schedule=lwide_i_schedule search=lwide_i_search
patch lwide_i_refinement <<'END'
pub struct Coverage { => #[derive(Copy)] pub struct Coverage {
use lwide_i_ledger::Ledger; => use lwide_i_ledger::Ledger; pub const MEMORY: usize = 7; pub const UNREPAIRED: usize = 8;
if n > 3 { return lwide_i_bank::SPACE; } => if n > 33554432/(labels.len()+book.labels.len()-initial) { return MEMORY; }
&mut ids[0..found],&mut code) { return lwide_i_bank::INVALID; } => &mut ids[0..found],&mut code) { return UNREPAIRED; }
stats: &mut Stats, code: &mut Vec<Step>) => stats: &mut Stats, rounds: &mut Vec<usize>, code: &mut Vec<Step>)
&mut stats,&mut code); => &mut stats,&mut rounds,&mut code);
code: &mut Vec<Step>, revised: &mut Vec<Step>) => rounds: &mut Vec<usize>, code: &mut Vec<Step>, revised: &mut Vec<Step>)
&mut stats,&mut revised) => &mut stats,&mut rounds,&mut revised)
END
linked="$linked $here/lwide_induce"
take induction/checked lwide_i_checked program=lwide_i_program bank=lwide_i_bank costs=lwide_i_costs search=lwide_i_search panels=lwide_i_panels ledger=lwide_i_ledger refinement=lwide_i_refinement hints=lwide_i_hints exploration=lwide_i_exploration intervals=lwide_i_intervals ordered=lwide_i_ordered bit_probe=lwide_i_bit_probe operands=lwide_i_operands shifted=lwide_i_shifted interventions=lwide_induce
patch lwide_i_checked <<'END'
pub error: Vec<u8>, => pub error: Vec<u8>, pub rounds: Vec<usize>,
request: [u64;4], => request: Vec<u64>,
points: [u64;20], => points: Vec<u64>,
error: vec_new(), => error: vec_new(), rounds: vec_new(),
request: [0u64;4], => request: vec_new(),
points: [0u64;20], => points: vec_new(),
|| n == 0 || n > 4 || labels.len() < 2 || labels.len() > 256 || => || n == 0 || labels.len() < 2 || labels.len() > 65536 ||
|| (s.ranking == 2 && n > 3) => // Every ranking takes all fields.
|| !vec_try_reserve(&mut s.shifts,64) { => || !vec_try_reserve(&mut s.shifts,64) || !vec_try_reserve(&mut s.request,n) || !vec_try_reserve(&mut s.points,5*n) {
for j in 0usize..n { vec_push(&mut s.widths,widths[j]); } => for j in 0usize..n { vec_push(&mut s.widths,widths[j]); vec_push(&mut s.request,0u64); } for j in 0usize..5*n { vec_push(&mut s.points,0u64); } if s.limit > 16777216/n { s.limit = 16777216/n; }
let mut clear = 0usize; => // An absent payload is zero in any order of the pairs.
clear = clear | (1usize << (j as u32)); => row[j] = 0;
for j in 0usize..row.len() { => for j in 0usize..0 {
if (clear & (1usize << (j as u32))) != 0 { row[j] = 0; } => row[j] = 0;
s.labels.len() < 2 || s.widths.len() < 2 { => s.labels.len() < 2 || s.widths.len() < 2 || s.widths.len() > 6 {
fn failure(s: &mut Session, status: usize) -> usize uses alloc { => fn failure(s: &mut Session, status: usize) -> usize uses alloc { if status == lwide_i_refinement::MEMORY { return stop(&mut s,lwide_i_bank::INVALID,b"counterexample refinement exceeded the observation memory budget"); } if status == lwide_i_refinement::UNREPAIRED { return stop(&mut s,lwide_i_bank::INVALID,b"counterexample correction failed verification"); }
program induction exceeded its storage limit => program induction exceeded its class storage budget
invalid unsigned program observations => inconsistent whole-value observations
fn propose(s: &mut Session) -> bool uses alloc { => fn propose(core: &image::Image, t: &mut lwide_teacher::Teacher, s: &mut Session) -> bool uses alloc,io {
let status = lwide_induce::resume_ranked(&s.rows, => let memory = if s.policy == FEEDBACK { lwide_induce::TRACES } else if s.policy == BIT { lwide_induce::SILENCE } else { lwide_induce::ANSWERS }; let status = lwide_induce::learn(&core,&mut t,&s.rows,
s.budget,&s.table,&s.replies,&mut s.trace,&mut s.stats,&mut code); => s.budget,&s.table,memory,&mut s.book,&mut s.signals,s.limit,&mut s.stats,&mut s.rounds,&mut code); s.calls = s.stats.queries;
*7 &mut s.request[0..n] => &mut s.request
&mut code,&mut revised); => &mut s.rounds,&mut code,&mut revised);
pub fn next(s: &mut Session, row: &mut [u64]) -> usize uses alloc { => pub fn next(core: &image::Image, t: &mut lwide_teacher::Teacher, s: &mut Session, row: &mut [u64]) -> usize uses alloc,io {
while propose(&mut s) { => while propose(&core,&mut t,&mut s) {
END
# The cost table of the operators, from the solutions of a fixed corpus.
take induction/fixtures lwide_i_fixtures
take induction/interventions lwide_i_interventions program=lwide_i_program bank=lwide_i_bank costs=lwide_i_costs search=lwide_i_search schedule=lwide_i_schedule fixtures=lwide_i_fixtures
patch lwide_i_interventions <<'END'
let status = lwide_i_schedule::fit( => let mut rounds: Vec<usize> = vec_new(); let status = lwide_i_schedule::fit(
mode,budget,&table,&mut stats,&mut code); => mode,budget,&table,&mut stats,&mut rounds,&mut code);
END
take induction/corpus lwide_i_corpus program=lwide_i_program bank=lwide_i_bank costs=lwide_i_costs search=lwide_i_search fixtures=lwide_i_fixtures interventions=lwide_i_interventions
untested=
# The values of --probe-values, read as the keys of a lookup.
take lookup_command/llook_keys lwide_values
patch lwide_values <<'END'
MAX_BYTES: usize = 1048576; => MAX_BYTES: usize = 4096;
MAX_KEYS: usize = 65535; => MAX_KEYS: usize = 64;
const LARGEST: u64 = 4294967295; => const LARGEST: u128 = 18446744073709551615;
end-from > 10 || => end-from > 20 ||
let mut n = 0u64; => let mut wide = 0u128;
n = n*10+((s[i]-48) as u64); => wide = wide*10+((s[i]-48) as u128);
if n > LARGEST { return from; } => if wide > LARGEST { return from; }
core_types::append(&mut values,n); => core_types::append(&mut values,wide as u64);
misplaced(&s,at,b"u32", => misplaced(&s,at,b"u64",
--keys exceeds 1 MiB => --probe-values exceeds 4 KiB
cannot read {}: {} => cannot read --probe-values {}: {}
--keys requires a JSON array of u32 values: => --probe-values requires a JSON array of u64 values:
--keys requires 1 to 65535 non-decreasing u32 keys => --probe-values requires 1 to 64 distinct u64 values
if values[i-1] > values[i] { return false; } => for j in 0usize..i { if values[j] == values[i] { return false; } }
END
linked="$linked $here/lwide_program"
for name in texts model report validate fit; do linked="$linked $here/lwide_$name"; done

if [ "$1" = --modules ]; then printf '%s\n' $linked; exit 0; fi

needed=
add() { # DIRECTORY PREFIX NAME ...
    directory=toolchain/$1 prefix=$2
    shift 2
    for name do needed="$needed $directory/$prefix$name"; done
}
add base '' diag
add syntax syn_ ast check codes lex parse unicode format
add certify cert_ text number value json digest
add core '' wire declarations execution specs
add image '' image core_ids core_types
add validate val_ print diag types spec flow profile body records graph items
add interp int_ big heap types code eval sched body world state builtin exec run report show admit
add prove '' pv_pretty
add learn '' real
add learn/extrema '' heap
add learn/general '' model write parameters
add learn/memory '' panels
add learn/evaluate_command leval_ types json pure
add learn/benchmark_command lbench_ types json
add learn/minimize_command lmin_ json shape
add learn/package lpkg_ options
add learn/numeric_command lnum_ shape
add learn/structured_command lstr_ body model
standard='bytes byte_index byte_writer binary64 decimal float_shortest little_endian hex json json_object json_string json_text json_value
    makoto_digest file_args file_buffer file_snapshot path fs directory sha256 unicode utf8'
if [ -n "${MAKOTO_TOOL_SOURCES:-}" ]; then
    # shellcheck disable=SC2086
    printf '%s\n' $origins "$here/build.sh" >> "$MAKOTO_TOOL_SOURCES"
fi
# The paths have no blanks.
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$compiler" "$here/lwide_main.mkt" "$program" ${tests:+--tests "$tests"} --host --std "$standard" -- $needed $linked
