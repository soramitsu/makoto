# Archive and Windows Core replays for Gate and the constructor extension.
# The comparison logic lives in the Makoto service planner.

reviewed_input() (
    name=$1
    case $name in
        crypto|tls) archive=$(need provider);;
        *) archive=$(need reviewed);;
    esac
    if [ ! -f "$tmp/$name.ofuda" ]; then
        unzip -Z1 "$archive/$name.zip" > "$tmp/list"
        [ "$(grep -Fxc "$name.ofuda" "$tmp/list")" = 1 ] || die "$name: missing or ambiguous Ofuda"
        unzip -p "$archive/$name.zip" "$name.ofuda" > "$tmp/$name.ofuda"
        "$driver" release "$audit" "$name" "$2" "$3" "$tmp/$name.ofuda" > "$tmp/identity"
        if [ -f "$tmp/build" ]; then
            cmp -s "$tmp/build" "$tmp/identity" || die 'mixed Windows targets or toolchains'
        else
            cp "$tmp/identity" "$tmp/build"
        fi
    fi
)

archive_pins() (
    root=$here/../../../../libraries
    for path in "$root/export-sources.toml" "$root/sources.toml"; do
        [ -f "$path" ] && [ ! -L "$path" ] || die "expected regular pin table $path"
    done
    LC_ALL=C awk -f service/pins.awk "$root/export-sources.toml" "$root/sources.toml" > "$tmp/pins"
    : > "$tmp/links"
    while read -r kind name digest; do
        if [ "$kind" = patch ]; then
            file=$root/patches/$name
            [ -f "$file" ] && [ ! -L "$file" ] || die "missing release patch $name"
            [ "$(shasum -a 256 "$file" | cut -d ' ' -f 1)" = "$digest" ] || die "release patch changed for $name"
        else
            echo "$name $digest" >> "$tmp/links"
        fi
    done < "$tmp/pins"
    jq -Rn '[inputs | split(" ") | {key:.[0],value:.[1]}] | from_entries' < "$tmp/links" > "$tmp/libraries"
    cp "$archive_dir/../report.json" "$tmp/archive"
    "$driver" archive "$tmp/archive" "$tmp/libraries"
)

corpus_args() {
    inputs=$(need inputs)
    archive_dir=
    reviewed=
    if [ "$audit" = gate_bundle ] || [ -s "$tmp/arg.archive" ]; then archive_dir=$(need archive); fi
    if [ "$audit" = gate_bundle ] || [ -s "$tmp/arg.reviewed" ]; then reviewed=$(need reviewed); fi
    if [ "$audit" = gate_bundle ] || [ -s "$tmp/arg.provider" ]; then need provider > /dev/null; fi
    if [ "$audit" = gate_bundle ]; then
        "$driver" suite windows-release > "$tmp/selected"
    elif [ -s "$tmp/arg.names" ]; then
        need names > "$tmp/selected"
    else
        for inventory in "$inputs"/*.ukehi; do
            [ -f "$inventory" ] || die 'missing input packages'
            basename "$inventory" .ukehi
        done | LC_ALL=C sort > "$tmp/selected"
    fi
    [ -s "$tmp/selected" ] || die 'missing input packages'
    LC_ALL=C sort "$tmp/selected" | uniq -d > "$tmp/repeated"
    [ ! -s "$tmp/repeated" ] || die 'duplicate package name'
}

corpus_inputs() {
    if [ "$audit" = stats_constructor ]; then mkdir "$work/inputs"; fi
    : > "$tmp/ordered"
    : > "$tmp/controls"
    sed 's/^/input /' "$tmp/selected" > "$tmp/selection"
    if [ -n "$archive_dir" ]; then
        archive_pins
        "$driver" suite archive > "$tmp/linked"
        sed 's/^/archive /' "$tmp/linked" >> "$tmp/selection"
    else
        echo null > "$tmp/libraries"
    fi
    while read -r group name; do
        case $name in ''|*[!A-Za-z0-9._-]*) die "invalid package name $name";; esac
        if [ "$group" = input ]; then folder=$inputs; else folder=$archive_dir; fi
        stem=$group-$name
        core=$folder/$name.json
        inventory=$tmp/$stem.ukehi
        cp "$folder/$name.ukehi" "$inventory"
        if [ "$audit" = stats_constructor ]; then
            cp "$core" "$work/inputs/$stem.json"
            core=$work/inputs/$stem.json
        elif [ "$group" = archive ] && [ "$core" -ef "$inputs/$name.json" ]; then
            die "repeated input $core"
        fi
        if [ "$group" = archive ]; then
            jq -e --arg name "$name" --slurpfile obs "$inventory" \
                '.packages[$name].core == $obs[0].core' "$tmp/archive" > /dev/null || die "$name archive identity"
        elif [ -n "$reviewed" ]; then
            reviewed_input "$name" "$core" "$inventory"
        fi
        printf '%s %s %s\n' "$group" "$name" "$core" >> "$tmp/ordered"
    done < "$tmp/selection"
    if [ "$audit" = stats_constructor ] && [ -n "$reviewed" ] && [ -e "$work/inputs/input-echo.json" ]; then
        for change in order post predicate clause width; do
            path=$work/inputs/control-$change.json
            "$driver" control "$change" "$work/inputs/input-echo.json" > "$path"
            echo "$change" >> "$tmp/controls"
            printf 'control %s %s\n' "$change" "$path" >> "$tmp/ordered"
        done
    fi
}

corpus_run() {
    if [ "$audit" = gate_bundle ]; then
        set -- "$here/DataScalarCorpus.lean"
    else
        set -- StatsConstructorObserve.lean
    fi
    while read -r group name path; do set -- "$@" "$path"; done < "$tmp/ordered"
    if ! (cd "$tree" && lean -j1 -s131072 -M6800 -DwarningAsError=true --run "$@" </dev/null) \
        > "$tmp/observed" 2>&1; then cat "$tmp/observed" >&2; exit 1; fi
    : > "$tmp/results"
    {
        while read -r group name path; do
            if ! IFS= read -r line <&3 && [ -z "$line" ]; then die "missing observation for $name"; fi
            printf '%s\n' "$line" > "$tmp/one"
            if [ "$group" = control ]; then "$driver" changed "$name" "$tmp/one"; continue; fi
            stem=$group-$name
            mode=scalar
            if [ "$audit" = stats_constructor ]; then
                if [ -n "$reviewed" ]; then mode=reviewed; else mode=constructor; fi
            fi
            "$driver" "$mode" "$name" "$path" "$tmp/$stem.ukehi" "$tmp/one" > "$tmp/result"
            if [ "$mode" = scalar ]; then
                if [ "$group" = input ]; then group=windows-release; fi
                jq -c --arg suite "$group" '. + {suite:$suite}' "$tmp/result" >> "$tmp/results"
            else
                jq -c --arg group "$group" '. + {group:$group}' "$tmp/result" >> "$tmp/results"
                jq -r --arg group "$group" '"\($group) \(.name) \(.bodies) bodies, \(.matched|length) constructor questions"' "$tmp/result"
                # Fold pretty JSON without altering whitespace inside strings.
                jq -aS . "$tmp/one" > "$tmp/pretty"
                awk '{sub(/^[ ]+/,""); printf "%s%s",sep,$0; sep=($0~/,$/ ? " " : "")} END {print ""}' \
                    "$tmp/pretty" > "$work/inputs/$stem.constructor.json"
            fi
        done < "$tmp/ordered"
        if IFS= read -r line <&3 || [ -n "$line" ]; then die 'extra corpus observation'; fi
    } 3< "$tmp/observed"
    if [ "$audit" = gate_bundle ]; then
        jq -as . "$tmp/results" > "$work/report.json"
        for suite in windows-release archive; do
            jq -r --arg suite "$suite" 'map(select(.suite==$suite)) |
                "\($suite) \(map(.bodies)|add) bodies, \(map(.accepted|length)|add) closed by scalar replay, \(map(.matched|length)|add) questions"' \
                "$work/report.json"
        done
    else
        constructor_report
    fi
}

constructor_report() {
    if [ -s "$tmp/controls" ]; then echo 'Echo controls found two false claims and refused three altered shapes.'; fi
    if [ -s "$tmp/build" ]; then
        read -r target build < "$tmp/build"
        jq -n --arg target "$target" --argjson build "$build" '[$target,$build]' > "$tmp/version"
    else
        echo null > "$tmp/version"
    fi
    awk '$1=="build" {print $2, $5}' "$tmp/plan" > "$tmp/modules"
    jq -aSRn --slurpfile rows "$tmp/results" --slurpfile libs "$tmp/libraries" \
        --slurpfile build "$tmp/version" --rawfile labels "$tmp/controls" \
        '{packages:$rows, sources:([inputs | split(" ") | {key:.[0], value:.[1]}] | from_entries),
          reviewed_build:$build[0], controls:($labels|split("\n")|map(select(length>0))), archive_digests:$libs[0]}' \
        < "$tmp/modules" > "$work/report.json"
    echo 'Constructor extension only. Main Goal.walk coverage unchanged.'
}

finite_inputs() {
    inputs=$(need inputs)
    reviewed=$(need reviewed)
    need provider > /dev/null
    escape=$(need escape)
    "$driver" suite windows-release > "$tmp/windows"
    while IFS= read -r pkg; do
        reviewed_input "$pkg" "$inputs/$pkg.json" "$inputs/$pkg.ukehi"
    done < "$tmp/windows"
    S1_SERVICE_DRIVER="$driver" S1_PACKAGE_OFUDA="$tmp/octet.ofuda" \
        sh "$here/service/package.sh" octet "$reviewed/octet.zip" OctetData.lean OctetEvidence.lean > /dev/null
    "$driver" reader "$escape" EscapeComplete.lean > /dev/null
    echo 'Matched Windows octet and escape inputs.'
}

finite_rows() {
    S1_SERVICE_DRIVER="$driver" S1_PACKAGE_OFUDA="$tmp/transfer.ofuda" \
        sh "$here/service/package.sh" transfer "$reviewed/transfer.zip" "$inputs/transfer.json" "$work/transfer" > /dev/null
}
