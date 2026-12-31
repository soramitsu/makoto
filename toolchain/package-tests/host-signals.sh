# examples/0.2/stop_signal: another process stops the program by its number.
# SIGTERM starts the graceful path, which runs out or is forced by a second
# signal, and SIGINT and SIGQUIT stop it at once.
. "$here/lib.sh"
copy "$root/examples/0.2/stop_signal" stop
json --package stop build
brief
json --package stop build --release --unreviewed
brief
# Send signals to one run. The words are a signal, or a line with _ for blanks
# that the program has to say next. It ends by itself after ten minutes
# without a signal. Between a line and the next signal no process starts,
# because the program waits two seconds for a second signal.
stops() { # PROGRAM WORD ...
    program_of=$1
    shift
    rm -f said
    mkfifo said
    # A shell starts background programs with SIGINT and SIGQUIT ignored,
    # which the handler of the program replaces.
    "$program_of" > said &
    child=$!
    exec 3< said
    heard=
    for word in "$ready" "$@"; do
        case "$word" in
            -*) kill "$word" "$child" 2> "$log/kill" || : ;;
            *)
                IFS= read -r answer <&3 || answer='(the end)'
                heard="$heard$answer, "
                case "$answer" in *' '*) answer=${answer%% *}_${answer#* } ;; esac
                [ "$answer" = "$word" ] || break ;;
        esac
    done
    if IFS= read -r answer <&3; then heard="$heard$answer, "; fi
    exec 3<&-
    status=0
    wait "$child" || status=$?
    heard=${heard#"ready ${ready#ready_}, "}
}
says() { # PROGRAM WORD ...
    stops "$@"
    # On a busy host the time can pass before the second signal comes.
    tries=1
    while [ "$heard" = 'signal 15, drained, ' ] && [ "$3" = signal_15 ] && [ "$#" -gt 4 ] && [ "$tries" -lt 20 ]; do
        stops "$@"
        tries=$((tries + 1))
    done
    shift
    note "$*: ${heard}ended with $status"
}
# ETIMEDOUT of this system: the handler is there, and no signal has come.
case "$(uname -s)" in Darwin) ready=ready_-60 ;; *) ready=ready_-110 ;; esac
for kind in debug release; do
    note "$kind"
    built=stop/target/$kind/stop_signal
    says $built -TERM signal_15 drained
    says $built -TERM signal_15 -INT forced_2
    says $built -INT signal_2
    says $built -QUIT signal_3
done
