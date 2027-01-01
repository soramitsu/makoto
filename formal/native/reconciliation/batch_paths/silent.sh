# Shared by the tests of the hosts. The caller sets dir. A program that
# ends with status 0 but prints nothing has not answered, and no host may
# succeed after such a call.
#
# quiet NAME PROGRAM writes the wrapper $dir/quiet/NAME. A call is named by
# the program, its request and the number of equal calls. The wrapper gives
# no answer to the call in SILENT and passes any other call on. With ENDING
# this call ends by that signal, as after a time limit.
quiet() {
    mkdir -p "$dir/quiet"
    cat >"$dir/quiet/$1" <<S
#!/bin/sh
request=\${1:-}
n=1
while [ -e "$dir/calls/$1 \${request##*/} \$n" ] || ! mkdir "$dir/calls/$1 \${request##*/} \$n" 2>/dev/null; do
    n=\$((n+1))
    [ "\$n" -lt 1000 ] || exit 1
done
if [ "$1 \${request##*/} \$n" = "\$SILENT" ]; then
    [ -z "\${ENDING:-}" ] || kill -s "\$ENDING" "\$\$"
    exit 0
fi
exec "$2" "\$@"
S
    chmod +x "$dir/quiet/$1"
}
# silent SHELLS PATTERN COMMAND... runs a host once with every answer. Then
# it silences each call whose name fits the pattern, one at a time.
silent() {
    shells=$1 which=$2
    shift 2
    calls "${shells%% *}" '' "$@"
    [ "$code" = 0 ] && [ -s "$dir/out" ] || { echo "status $code without a silent call: $*" >&2; cat "$dir/reason" >&2; exit 1; }
    ls "$dir/calls" >"$dir/list"
    grep -E "$which" "$dir/list" >"$dir/chosen" || { echo "no call fits $which: $*" >&2; exit 1; }
    while IFS= read -r call <&3; do
        for shell in $shells; do
            calls "$shell" "$call" "$@"
            [ -d "$dir/calls/$call" ] || { echo "the call $call was not reached: $*" >&2; exit 1; }
            [ "$code" != 0 ] && [ ! -s "$dir/out" ] && [ -s "$dir/reason" ] ||
                { echo "$shell has status $code after a silent $call: $*" >&2; exit 1; }
            [ ! -e "$dir/published" ] || { echo "$shell published after a silent $call: $*" >&2; exit 1; }
        done
        echo "$call" >>"$dir/silenced"
    done 3<"$dir/chosen"
}
calls() {
    with=$1 SILENT=$2 code=0
    export SILENT
    shift 2
    rm -rf "$dir/calls" "$dir/published"
    mkdir "$dir/calls"
    "$with" "$@" >"$dir/out" 2>"$dir/reason" || code=$?
}
silenced() { echo "$(($(wc -l <"$dir/silenced")))"; }
