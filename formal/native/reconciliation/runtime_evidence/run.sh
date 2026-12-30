#!/bin/sh
# Internal launcher. The packet supplies a fresh directory and both checked runtimes.
set -eu
reader=$1 work=$2 gmp=$3 sail=$4
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
"$reader" plan "$sail" >"$work/words"
"$reader" program "$here/../runtime_replay_pending.c" "$work/header" "$work/model" >"$work/probe.c"
link() (
    dir=$work/$1-$name
    mkdir "$dir"
    cp "$work/input-$name/"* "$work/armv9.o" "$dir/"
    cp "$work/$2" "$dir/trial.c"
    cd "$dir"
    if [ "$1" = throw ]; then
        "$reader" trace "$work/input-$name/sail.c" >sail.c
    fi
    /usr/bin/clang -Wl,-reproducible -O0 -DHAVE_SETCONFIG -I "$gmp/include" \
        trial.c elf.c rts.c sail.c sail_failure.c sail_config.c cJSON.c armv9.o \
        -L "$gmp/lib" -lgmp -lz -o trial
)
for name in original candidate; do
    folder=$work/main-$name
    link pending probe.c
    link throw probe.c
    link main main.c
    (
        cd "$work/pending-$name"
        timeout 900 ./trial scan 16000 >"$folder/scan" 2>diagnostic
        test ! -s diagnostic
        timeout 900 ./trial zero d52fff73 >"$folder/zero" 2>diagnostic
        test ! -s diagnostic
        while IFS= read -r word; do
            timeout 900 ./trial zero "$word" </dev/null 2>diagnostic
            test ! -s diagnostic
        done <"$work/words" >"$folder/sweep"
    )
    "$work/throw-$name/trial" word d52fff73 67facd7cff0b4591 >"$folder/seeded" 2>"$folder/throws"
    (
        cd "$folder"
        "$reader" word >word.bin
        timeout 60 ./trial -b 0x0,word.bin -l 5 -v 0x3 >stdout 2>stderr
        printf 0 >status
    )
done
"$reader" observe "$work/main-original" "$work/main-candidate"
