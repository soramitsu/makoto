#!/bin/sh
# Print examples with inputs that no request trains on, for the module of the
# new function that the request NAME of cases/requests.txt published.
#   unseen.sh NAME
# The expected values are those of the tests before the port.
set -eu
[ "$#" -eq 1 ] || { echo "usage: unseen.sh NAME" >&2; exit 2; }
# COUNT copies of VALUE in brackets. Further words INDEX=VALUE replace some.
row() {
    awk 'BEGIN { n = ARGV[1]; printf "["
        for (i = 0; i < n; i++) v[i] = ARGV[2]
        for (i = 3; i < ARGC; i++) { split(ARGV[i],p,"="); v[p[1]] = p[2] }
        for (i = 0; i < n; i++) printf "%s%s",i ? ", " : "",v[i]
        print "]" }' "$@"
}
says() { printf 'example %s(%s) admits %s;\n' "$1" "$2" "$3"; }
preview() { says preview "$1" "$2"; }
case "$1" in
    out-at) preview '[245, 0, 0, 4], [203, 0, 0, 8], [0, 1], [1, 2], [14, 9], [2, 3], 2' '[255, 208]' ;;
    out-nodes)
        says all '[245, 0, 0, 4], [203, 0, 0, 8], [0, 1], [1, 2], [14, 9], [2, 3]' \
            "Totals { have: $(row 64 0 1=14 2=255), want: $(row 64 0 1=2 2=208) }" ;;
    out-incoming) says amounts '[245, 0, 0, 4], [0, 1], [1, 2]' "$(row 64 0 1=245)" ;;
    vg-nodes|vg-incoming)
        for n in 1 4 64 65 4096; do
            to=1
            if [ "$n" = 1 ]; then to=0; fi
            a=$(row "$n" 0 0=242)
            if [ "$1" = vg-incoming ]; then says amounts "$a, [0, 0], [$to, $to]" "$(row "$n" 0 "$to=255")"; continue; fi
            # Two edges from vertex 0 with the labels 3, 4 and 8, 2.
            if [ "$n" = 1 ]; then rows='[[255, 30]]'; else rows=$(row "$n" '[0, 0]' '1=[11, 6]'); fi
            says all "$a, $(row "$n" 3), [0, 0], [$to, $to], [3, 8], [4, 2]" "$rows"
        done ;;
    fallible) preview '[4, 7], [], []' 'Ok([4, 7])' ;;
    sh-energy)
        for n in 0 1 23 97 4096; do preview "$(row "$n" 7)" "$((23*n))"; done
        preview "$(row 4097 7)" 0 ;;
    sh-influence)
        preview '[3, 11, 31], [0, 0, 1, 1], [1, 1, 0, 1], 1' 41
        preview '[3, 11, 31], [0, 0, 1, 1], [1, 1, 0, 1], 2' 62
        preview '[], [], [], 0' 0
        preview '[9], [0], [], 0' 0
        preview '[9], [0], [1], 0' 0
        preview '[9], [1], [0], 0' 0
        preview '[9], [], [], 1' 0
        preview "[9], $(row 4097 0), $(row 4097 0), 0" 0 ;;
    rc-drift)
        preview '[]' 0
        preview '[-124]' 0
        preview '[-128, 0, 127]' 255
        preview '[127, 3, 2, -128]' -255 ;;
    gr-two)
        preview '[114, 5, 7, 69], [0, 1], [1, 2], 2' 87
        preview '[114, 5, 7, 69], [3, 1], [1, 2], 2' 42
        preview '[114, 5, 7, 69], [3, 1, 1], [1, 2, 2], 2' 84
        preview '[0, 255, 0], [1, 1, 0], [0, 0, 2], 2' 255
        # A root without edges in a larger workspace, then one whose only
        # edge is the last one, and an invalid edge after it.
        preview "$(row 65 40), [1, 2], [2, 3], 64" 0
        preview "$(row 65 40), [1, 2], [2, 64], 64" 48
        preview "$(row 65 40), [2, 65], [64, 3], 64" 0
        preview '[114, 5, 7], [4], [1], 2' 0
        preview '[], [], [], 0' 0
        preview '[9], [0], [], 0' 0 ;;
    relay-4)
        preview '[8, 33, 67, 1, 4, 9], [5, 4, 3, 2, 1], [4, 3, 2, 1, 0], 0' 4
        preview '[1, 13, 2], [0, 1, 2], [1, 2, 0], 2' 13 ;;
    fold-static)
        awk 'function node(v,l,r) { return "Tree { value: " v ", left: " l ", right: " r " }" }
            function some(x) { return "Some(" x ")" }
            BEGIN { leaf = some(node(2,"None","None")); t = node(1,"None","None")
                for (i = 0; i < 24; i++) t = i%2 ? node(1,leaf,some(t)) : node(1,some(t),leaf)
                print "example preview(" t ") admits 73;"
                print "example preview(" node(200,some(t),"None") ") admits 255;" }' ;;
    *) exit 1 ;;
esac
