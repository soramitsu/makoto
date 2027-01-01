# Source this file and set ask_dir to a private folder.
# ask_checker PROGRAM ARGS... ; print the answer of a program and keep its
# status. A program that ends with 0 and prints nothing has failed, as in
# run_checker of core_binding.py. ask_verdict tells the cases apart:
#   answered  status 0 and an answer
#   refused   a status from 1 to 125 and a reason on standard error
#   failed    any other end, for example status 0 without an answer
ask_checker() {
    ask_verdict=failed
    ask_status=0
    ask_file=$(mktemp "${ask_dir:?}/answer.XXXXXXXX") || return 1
    { : >"$ask_file.why"; } || return 1
    "$@" >"$ask_file" 2>"$ask_file.why" || ask_status=$?
    if [ "$ask_status" = 0 ] && [ -s "$ask_file" ]; then
        ask_verdict=answered
        cat "$ask_file" || { ask_verdict=failed; ask_status=1; }
    elif [ -s "$ask_file.why" ]; then
        if [ "$ask_status" = 0 ]; then ask_status=1
        elif [ "$ask_status" -lt 126 ]; then ask_verdict=refused
        fi
        cat "$ask_file.why" >&2
    else
        if [ "$ask_status" = 0 ]; then ask_status=1; fi
        echo 'invalid Core inputs' >&2
    fi
    rm -f "$ask_file" "$ask_file.why"
    return "$ask_status"
}
