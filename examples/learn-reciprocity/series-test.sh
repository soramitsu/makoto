#!/bin/sh
# An altered induction proof must fail without an acceptance report.
set -eu
work=$1
proof=$2
count=0
reject() {
    if cmp -s "$proof" "$work/bad"; then echo "Ineffective change $1" >&2; exit 1; fi
    code=0
    "$work/series" < "$work/bad" > "$work/out" 2> "$work/err" || code=$?
    if [ "$code" != 1 ] || [ -s "$work/out" ]; then
        echo "Expected series proof refusal for $1" >&2
        exit 1
    fi
    count=$((count+1))
}
mutate() {
    sed "$1" "$proof" > "$work/bad"
    reject "$1"
}
mutate '1s@series/1@series/9@'
mutate '2s/2\*x+2/2*x+3/'
mutate '3s/y/x/'
mutate '4s/+b/+I/'
mutate '4s/+a/+g/'
mutate '5s/+I,0,0,x,y,z/+I,0,0,x,y+1,z/'
mutate '9s/+g/+h/'
mutate '13s/+b/+d/'
mutate '17s/+d/-d/'
mutate '19s/=/z/'
mutate '20s/z+1/z/'
mutate '23s/-k,0,0,x,x,z/-k,0,0,x,x,z+1/'
mutate '24s/5\*x/4*x/'
mutate '27s/-l,x,/-l,0,/'
mutate '27s/-l,x,/-l,x*x*x,/'
mutate '27s/-l,x,/-l,9*9*9*9*9*9*9,/'
mutate '35s/+f/-f/'
mutate '37s/+m,0,0,z/+m,0,0,x/'
# Even terms that cancel must respect both scopes.
mutate '5s/$/ +I,0,0,x,y+1,z -I,0,0,x,y+1,z/'
mutate '37s/$/ +k,0,0,x,y,0 -k,0,0,x,y,0/'
mutate '$d'
cat "$proof" "$proof" > "$work/bad"
reject duplicate
# Permuting independent summands is a valid proof of the same goal.
sed '37s/+n,0,0,x,y,z +m,0,0,z,y,z/+m,0,0,z,y,z +n,0,0,x,y,z/' "$proof" > "$work/alternate"
! cmp -s "$proof" "$work/alternate" || exit 1
"$work/series" < "$work/alternate" > /dev/null
echo "Alternate series proof accepted, $count invalid requests rejected"
