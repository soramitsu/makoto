# Collect reproducible releases and check their authenticated exports.
# These archives are separate from the unreviewed console refinement inputs.
# The producer has already run the verifier twice. A manifest signature
# authenticates the producing workflow, never a specification reviewer.
# Loaded after common.sh, receipt.sh and approval.sh.
# shellcheck shell=sh disable=SC2016,SC2034,SC2154
recipes=$root/crates/makoto-cgen/src/recipe/windows
services='gate:8 files:16 echo:233'
providers='crypto:43 tls:119'

# Every reviewed package and provider with its obligation count.
release_counts() {
    fixture_counts
    for row in $services $providers; do echo "${row%:*} ${row#*:}"; done
}
counts_json() { jq -acRn '[inputs|split(" ")|{key:.[0],value:(.[1]|tonumber)}]|from_entries'; }
require_group() {
    case $1 in reviewed|provider) ;; *) refuse_usage "argument group: invalid choice: '$1' (choose from reviewed, provider)" ;; esac
}
group_names() {
    case $1 in
        provider) for row in $providers; do echo "${row%:*}"; done ;;
        reviewed) { fixture_counts | cut -d ' ' -f1; for row in $services; do echo "${row%:*}"; done; } ;;
    esac | LC_ALL=C sort
}

# export_release DESTINATION PACKAGE GENERATION VERDICT SUBJECT REVIEWS PROVIDER
# publishes one canonical ZIP and never replaces an earlier release. Empty
# SUBJECT, REVIEWS or PROVIDER arguments leave those members out.
export_release() (
    mkdir -p "$1"
    name=${2##*/}
    scratch=$(mktemp -d "$work/export.XXXXXXXX")
    : >"$scratch/empty"
    subject=${5:-$scratch/empty} provider=${7:-$scratch/empty}
    encode -n --arg package "$(host_path "$2")" --arg generation "$(host_path "$3")" \
        --arg destination "$(host_path "$1/$name.zip")" --arg provider "$7" \
        --arg signatures "$(if [ -n "$6" ]; then host_path "$6"; fi)" --argjson windows "$windows" \
        '{package:$package,generation:$generation,destination:$destination,provider:($provider!=""),
          signatures:$signatures,unix:($windows|not)}' >"$scratch/request"
    # Preserve the member order and spacing of the existing verifier record.
    embed "$4" >"$scratch/record"
    jq -j 'def text: tojson|if explode|all(.[];.<127) then . else error("non-ASCII verdict") end;
        def spaced: if type=="object" then "{"+([to_entries|sort_by(.key)[]|(.key|text)+": "+(.value|spaced)]|join(", "))+"}"
            elif type=="array" then "["+(map(spaced)|join(", "))+"]" else text end; spaced' \
        "$scratch/record" >"$scratch/verdict"
    attempt "$scratch/result" bundle_zip "$scratch/request" "$scratch/verdict" "$subject" "$provider" || {
        cat "$scratch/result.log" >&2
        die "Windows archive production failed for $name"
    }
    [ "$(cat "$scratch/result")" = ok ] || die "Windows archive production failed for $name"
    rm -rf "$scratch"
)

# checked_members ARCHIVE DIRECTORY requires the native decoder and the
# separate ZIP reader to agree in order. DIRECTORY receives the snapshot,
# the member names and one numbered file for each member. Every step here
# and in verified_release ends the command by itself when it fails.
checked_members() {
    { mkdir "$2" && cp "$1" "$2/archive.zip"; } || exit 1
    check "$2/manifest" bundle_reader "$2/archive.zip"
    jq -r '.[][0]' "$2/manifest" >"$2/names" || exit 1
    LC_ALL=C sort -u "$2/names" >"$2/unique" || exit 1
    [ "$(wc -l <"$2/unique")" = "$(wc -l <"$2/names")" ] || die 'mismatched or duplicated Windows ZIP member'
    unzip -Z1 "$2/archive.zip" >"$2/listed" || die 'mismatched or duplicated Windows ZIP member'
    cmp -s "$2/names" "$2/listed" || die 'mismatched or duplicated Windows ZIP member'
    jq -r '.[]|"\(.[2]) \(.[1]) \(.[0])"' "$2/manifest" >"$2/rows" || exit 1
    member=0
    while read -r pin length name; do
        # No path from an archive is ever created on disk. The name selects
        # one literal member, and any other pattern fails the comparison.
        unzip -p "$2/archive.zip" "$(printf '%s' "$name" | sed 's/[][*?\\]/\\&/g')" >"$2/$member" </dev/null ||
            die 'mismatched or duplicated Windows ZIP member'
        if [ "$(sha256 "$2/$member")" != "$pin" ] || [ "$(($(wc -c <"$2/$member")))" != "$length" ]; then
            die 'mismatched or duplicated Windows ZIP member'
        fi
        member=$((member+1))
    done <"$2/rows"
    [ "$member" = "$(jq length "$2/manifest")" ] || die 'mismatched or duplicated Windows ZIP member'
}
# Set member_path to the file holding one named member.
find_member() {
    member=$(awk -v name="$2" '$0==name {print NR-1; exit}' "$1/names")
    if [ -z "$member" ]; then die "missing Windows ZIP member $2"; fi
    member_path=$1/$member
}

# verified_release ARCHIVE ARCH NAME DIRECTORY leaves the witness count in
# DIRECTORY/count. The checker reads the original text of the signature
# file and refuses repeated names in it.
verified_release() (
    checked_members "$1" "$4" || exit 1
    manifest=$(fixture_file "$3") || exit 1
    encode --arg name "$3" --arg arch "$2" '{name:$name,arch:$arch,files:map(.[0])}' "$4/manifest" |
        attach fixture "$manifest" >"$4/request" || exit 1
    locate review_policy
    # Short relative names keep large evidence lists within argument limits.
    (
        cd "$4" || exit 1
        set -- "$(wc -l <names)"
        total=$(($1)) member=0
        set --
        while [ "$member" -lt "$total" ]; do set -- "$@" "$member"; member=$((member+1)); done
        check count review_policy bundle request "$@"
    ) || exit 1
    find_member "$4" subject.json
    encode --arg name "$3" '{(.reviewer):.approvals[$name].signature}' "$manifest" >"$4/signature" || exit 1
    check_signatures "$4/review" fixture "$member_path" "$reviews/policies/$(policy_name "$3").toml" \
        "$4/signature" || exit 1
)

# check_group DIRECTORY ARCH GROUP SIGNED OPERATOR OUTPUT checks a complete
# export and keeps each reviewed subject and Ofuda in OUTPUT.
check_group() {
    mkdir "$6"
    encode -n --arg group "$3" --argjson signed "$4" --argjson operator "$5" \
        '{group:$group,signed:$signed,operator:$operator}' >"$6/request"
    check "$6/inventory" review_policy inventory "$6/request" "$1"
    if $5; then operator_inputs "$6/operator"; fi
    jq -r '.[]' "$6/inventory" >"$6/selected"
    : >"$6/records"
    while IFS= read -r name <&4; do
        verified_release "$1/$name.zip" "$2" "$name" "$6/$name"
        count=$(cat "$6/$name/count")
        case $count in ''|*[!0-9]*) die "invalid witness count $count" ;; esac
        find_member "$6/$name" subject.json
        cp "$member_path" "$6/$name.subject"
        if $5; then
            approval_record "$6/record" "$name" "$member_path" "$6/operator"
            jq -c --arg name "$name" '{($name):.}' "$6/record" >>"$6/records"
        fi
        find_member "$6/$name" "$name.ofuda"
        cp "$member_path" "$6/$name.ofuda"
        if [ "$3" = provider ]; then
            find_member "$6/$name" provider.lock
            if [ -f "$6/provider.lock" ]; then
                check_as 'different provider for TLS and crypto' "$6/same" comparison source "$6/provider.lock" "$member_path"
            fi
            cp "$member_path" "$6/provider.lock"
        fi
        echo "$2 $3 $name checked $count witnesses"
    done 4<"$6/selected"
    if [ "$3" = provider ]; then
        present "$1/tls-trace.json"
        check_as 'wrong TLS trace binding' "$6/trace" tls_cases verify "$2" "$6/provider.lock" \
            "$recipes/tls.c" "$recipes/tls.h" "$1/tls-trace.json"
    fi
    if $5; then
        jq -acsSj add "$6/records" >"$6/approved"
        check "$6/marker" review_policy marker "$1/operator.json" "$6/approved"
        echo "$2 $3 verified $(jq length "$6/approved") independent operator approvals"
    fi
}
# source_claims OUTPUT GROUP NAME INPUTS passes the reviewed bytes that
# check_group verified and, for console releases, the independent machine
# inputs. GROUP is the directory written by check_group.
source_claims() {
    set -- "$1" "$2" "$3" "$4" "$2/$3.ofuda" "$2/$3.subject"
    case $3 in
        crypto|tls) kind=provider ;;
        gate|files|echo) kind=service ;;
        *)  kind=console
            check_seals "$3" "$5"
            find_member "$2/$3" "$3.exe"
            present "$4/$3.exe"
            present "$4/$3.ofuda"
            set -- "$@" "$member_path" "$4/$3.exe" "$4/$3.ofuda" ;;
    esac
    claims=$1
    shift 4
    check "$claims" qualification source "$kind" "$@"
}
