# Sourced by compare.sh. Override any individual timing archive while
# keeping the full ten historical versions as independent cost references.
: "${here:?}" "${tmp:?}" "${driver:?}"
file=''
archives=$here
if [ -d "$here/archives" ]; then archives=$here/archives; fi
paired=$archives/paired.csv.gz
weierstrass_serial=$archives/weierstrass-serial.csv.gz
weierstrass=$archives/weierstrass.csv.gz
validation=$archives/validation.csv.gz
holdout=$archives/holdout.csv.gz
audit=$archives/audit.csv.gz
replay_times=$archives/replay-times.csv.gz
fresh=$archives/fresh.csv.gz
fresh_fixed=$archives/fresh-fixed.csv.gz
short=$archives/short.csv.gz
short_repeat=$archives/short-repeat.csv.gz
sphere=$archives/sphere.csv.gz
sphere_repeat=$archives/sphere-repeat.csv.gz
runtime_short=$archives/runtime-short.csv.gz
runtime_short_repeat=$archives/runtime-short-repeat.csv.gz
runtime_sphere=$archives/runtime-sphere.csv.gz
runtime_sphere_repeat=$archives/runtime-sphere-repeat.csv.gz
overhead=$archives/overhead.csv
overhead_repeat=$archives/overhead-repeat.csv
overhead_short=$archives/overhead-short.csv
while [ "$#" -gt 0 ]; do
    [ "$#" -ge 2 ] || usage 2 >&2
    case $1 in
        --paired) paired=$2 ;;
        --weierstrass-serial) weierstrass_serial=$2 ;;
        --weierstrass) weierstrass=$2 ;;
        --validation) validation=$2 ;;
        --holdout) holdout=$2 ;;
        --audit) audit=$2 ;;
        --replay-times) replay_times=$2 ;;
        --fresh) fresh=$2 ;;
        --fresh-fixed) fresh_fixed=$2 ;;
        --short) short=$2 ;;
        --short-repeat) short_repeat=$2 ;;
        --sphere) sphere=$2 ;;
        --sphere-repeat) sphere_repeat=$2 ;;
        --runtime-short) runtime_short=$2 ;;
        --runtime-short-repeat) runtime_short_repeat=$2 ;;
        --runtime-sphere) runtime_sphere=$2 ;;
        --runtime-sphere-repeat) runtime_sphere_repeat=$2 ;;
        --overhead) overhead=$2 ;;
        --overhead-repeat) overhead_repeat=$2 ;;
        --overhead-short) overhead_short=$2 ;;
        *) usage 2 >&2 ;;
    esac
    shift 2
done

versions() {
    plan=$1
    archive=$2
    shift 2
    for dir in baseline blocks adaptive walsh ray projected recovery blended retraced .; do
        plain "$archives/$dir/$archive.csv.gz" "$dir-$archive"
        set -- "$@" "$file"
    done
    "$driver" 15 "$plan" "$@"
}
echo Fixed
versions 0 trials
echo Scaled
versions 1 scaled
echo 'Paired fixed times, stop50 charges misses in full, us fields use shared hits'
echo 'field group cases median_current/previous faster previous_mean_ms current_mean_ms'
plain "$paired" full
"$driver" 4 "$file" 6 1024 20,40,80,160,320,640 1-24 11-15 "$tmp/retraced-trials" "$tmp/.-trials"
echo 'Single-worker repeat, 320D and 640D Weierstrass instances 11–15'
plain "$weierstrass_serial" serial
"$driver" 13 "$file" 16 1024 320,640 16 11-15 "$tmp/retraced-trials" "$tmp/.-trials"

# Reuse the same decompressed development and validation sets for totals.
plain "$weierstrass" weierstrass; weierstrass=$file
plain "$validation" validation; validation=$file
plain "$holdout" holdout; holdout=$file
plain "$audit" audit; audit=$file
plain "$fresh" fresh; fresh=$file
echo 'Weierstrass development cases, instances 1-65'
"$driver" 7 "$weierstrass" 2 0 320,640 16 1-65
echo 'Three-family regression set 66-85'
"$driver" 8 "$validation" 2 0 320,640 16,19,24 66-85
echo 'Weierstrass regression 86-135 scaled'
"$driver" 9 "$holdout" 2 0 320,640 16 86-135
echo 'Previous fixed misses, 24 repeats, D f instance previous_ms current_ms'
plain "$replay_times" replay
"$driver" 11 "$file" 24 1024 640 16 400,416
echo 'Weierstrass pilot 136-485'
"$driver" 10 "$audit" 2 0 320,640 16 136-485
"$driver" 16 "$weierstrass" "$validation" "$holdout" "$audit" "$fresh"
echo 'Weierstrass holdout 1001-1050 scaled'
"$driver" 14 "$fresh" 2 0 320,640 16 1001-1050
echo 'Weierstrass holdout 1001-1050 fixed'
plain "$fresh_fixed" fixed
"$driver" 14 "$file" 4 1024 320,640 16 1001-1050

short_pair() {
    fn=$1
    shift
    i=0
    for raw in "$@"; do
        shift
        i=$((i+1))
        plain "$raw" "short-$i"
        echo "128-call comparison on instances 1001-1050, function $fn ${raw##*/}"
        "$driver" 12 "$file" 24 128 320,640 "$fn" 1001-1050
        set -- "$@" "$file" "${raw##*/}"
    done
    "$driver" 2 0 0 2 "$@"
}
echo 'Matched adapters'
short_pair 16 "$short" "$short_repeat"
short_pair 1 "$sphere" "$sphere_repeat"
echo 'Previous and current Python recorders'
short_pair 16 "$runtime_short" "$runtime_short_repeat"
short_pair 1 "$runtime_sphere" "$runtime_sphere_repeat"
echo 'Native workload D calls previous_us current_us median_ratio'
echo "Timing ${overhead##*/}"
pool 1 "$overhead"
echo "Timing ${overhead_repeat##*/}"
pool 1 "$overhead_repeat"
echo "Timing ${overhead##*/} ${overhead_repeat##*/}"
pool 1 "$overhead" "$overhead_repeat"
echo "Timing ${overhead_short##*/} five searches per sample"
pool 1 --batch-size 5 "$overhead_short"
