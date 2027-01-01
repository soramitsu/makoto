#!/bin/sh
# Compare the C runtime with the runtime that the seed compiler writes.
#   sh behaviour.sh REFERENCE SUBJECT FAULTS WORK
# REFERENCE is entry.mkt built with the seed. SUBJECT and FAULTS are entry.c
# linked with runtime.o and with the test runtime. Standard output, standard
# error and the exit status must agree in every case.
set -eu
reference=$1 subject=$2 faults=$3 work=$4
mkdir -p "$work"
cd "$work"
count=0
fail() { echo "FAIL $*"; exit 1; }

# Run $program on the file in with one arrangement of its streams. The
# files out, err and status receive the results.
run() {
    rm -f out err status gone
    code=0
    : > out
    : > err
    case $1 in
        files) "$program" < in > out 2> err || code=$? ;;
        together) "$program" < in > out 2>&1 || code=$? ;;
        pipes) cat in | { "$program" 2> err || code=$?; echo "$code" > status; } | cat > out ;;
        output-closed) "$program" < in 2> err >&- || code=$? ;;
        output-read-only) "$program" < in 2> err 1< /dev/null || code=$? ;;
        error-closed) "$program" < in > out 2>&- || code=$? ;;
        input-closed) "$program" > out 2> err <&- || code=$? ;;
        input-write-only) "$program" > out 2> err 0> /dev/null || code=$? ;;
        input-directory) "$program" > out 2> err < / || code=$? ;;
        input-empty) "$program" > out 2> err < /dev/null || code=$? ;;
        appended) cp in both; "$program" < both > out 2>> both || code=$?; cp both err ;;
        # A file that may not grow, as on a full disk: write returns an error.
        full) (trap '' XFSZ; ulimit -f 8; exec "$program" < in > out 2> err) || code=$? ;;
        # The same limit with the signal that ends the process.
        limit) { (ulimit -f 8; exec "$program" < in > out 2> err) || code=$?; } 2> /dev/null ;;
        # Some shells write their message about a signal to the error stream
        # of the command, unless it replaces a shell.
        signal) { (exec "$program" < in > out 2> err) || code=$?; } 2> /dev/null ;;
        # The reader is gone before the program starts.
        pipe-closed) { until [ -e gone ]; do sleep 0.02; done
            (trap '' PIPE; exec "$program" < in 2> err) || code=$?
            echo "$code" > status; } | { exec 0<&-; : > gone; } ;;
        pipe-signal) { until [ -e gone ]; do sleep 0.02; done
            { (exec "$program" < in 2> err) || code=$?; } 2> /dev/null
            echo "$code" > status; } | { exec 0<&-; : > gone; } ;;
        *) fail "no arrangement $1" ;;
    esac
    case $1 in
        pipe*) [ -s status ] || fail "$1: no status" ;;
        *) echo "$code" > status ;;
    esac
}

# $1 is the arrangement, $2 the status and the rest the input for printf. A
# status of - only has to agree.
agree() {
    how=$1 want=$2
    shift 2
    printf "$@" > in
    for side in reference subject; do
        eval "program=\$$side"
        run "$how"
        for file in out err status; do mv "$file" "$side.$file"; done
    done
    name="$how, input $1"
    for file in out err status; do
        cmp "reference.$file" "subject.$file" || fail "$name: the runtimes differ in $file"
    done
    [ "$want" = - ] || [ "$(cat subject.status)" = "$want" ] || fail "$name: status $(cat subject.status) instead of $want"
    count=$((count + 1))
}

message='Makoto runtime check failed'
for how in files pipes together; do
    agree "$how" 0 n
    agree "$how" 7 t
    agree "$how" 0 'cab\000\377\n%%'
    agree "$how" 0 c
    agree "$how" 101 f
    agree "$how" 255 x
    agree "$how" 3 z
    agree "$how" 1 m
done
agree files 0 'cabc'
[ "$(cat subject.out)" = 'abc-1-1-1' ] || fail 'reading after the end of input'
agree appended 0 'aabc'
agree files 101 f
[ "$(cat subject.out)" = before ] || fail 'the output before a fault'
[ "$(cat subject.err)" = "warning
$message" ] || fail 'the message of a fault'

# Every failed write or read ends with the message and status 101.
failed() {
    agree "$1" 101 "$2"
    [ "$(cat subject.err)" = "${3:-$message}" ] || fail "$1: $(cat subject.err)"
}
for how in output-closed output-read-only pipe-closed; do
    failed "$how" n
    failed "$how" m
    failed "$how" f "warning
$message"
done
failed full m
# The unit of ulimit is 512 or 1024 bytes.
[ -s subject.out ] && [ "$(wc -c < subject.out)" -le 8192 ] || fail 'the output of a full disk'
# With nothing to write, a closed output is no error.
agree output-closed 255 x
for how in input-closed input-write-only input-directory; do failed "$how" ''; done
agree input-empty 3 ''
agree error-closed 0 n
agree error-closed 101 t
agree error-closed 101 f
agree limit - m
agree pipe-signal - m
echo "$count runs agree with the seed's runtime"

# The groups that only entry.c has.
alone() {
    program=$1 how=$2
    printf "$3" > in
    run "$how"
    [ "$(cat status)" = "$4" ] || fail "$3, $how: status $(cat status) instead of $4"
    [ "$(cat out)" = "$5" ] && [ "$(cat err)" = "$6" ] || fail "$3, $how: $(cat out err)"
}
alone "$subject" files d 0 204800 ''
alone "$subject" files l 101 '' "$message"
alone "$faults" files l 101 '' 'fault 4294967295 18446744073709551615'
alone "$faults" files f 101 before 'warning
fault 2 1234567890123'
alone "$faults" output-closed n 101 '' 'fault 0 0'
alone "$faults" input-directory '' 101 '' 'fault 0 0'
alone "$faults" files n 0 "$(printf n | "$reference")" ''
printf o > in
program=$subject
run signal
status=$(cat status)
[ "$status" -ge 128 ] && [ ! -s out ] && [ ! -s err ] || fail "endless recursion: status $status, $(cat out err)"
echo "200 MiB of stack are usable, and endless recursion stops with status $status"
echo 'the test runtime prints class and position'
