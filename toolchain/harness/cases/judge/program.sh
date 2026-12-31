#!/bin/sh
# A stand-in for a compiled suite. Its argument is the position of a case.
# The environment must be empty and the directory the one that was given.
case $1 in
0) printf 'a\n#makoto-observations result=1' ;;
1) printf 'a\n#makoto-observations result=2' ;;
2) printf 'x'; printf 'warn\nm::f#s3.bounds src/m.mkt:1:4\n' >&2; exit 101 ;;
3) printf 'x'; printf 'warn\nm::f#s4.bounds src/m.mkt:1:4\n' >&2; exit 101 ;;
4) printf 'x'; printf 'warn\nm::f#s3.bounds src/m.mkt:1:4\n' >&2; exit 102 ;;
5) printf 'y"\377\t\302\205'; printf 'warn\nm::f#s3.bounds src/m.mkt:1:4\n' >&2; exit 101 ;;
6) printf 'x'; printf 'other\nm::f#s3.bounds src/m.mkt:1:4\n' >&2; exit 101 ;;
7) printf 'a\n#makoto-observations result=1'; printf "it's\n" >&2 ;;
8) printf 'a\n#makoto-observations result=1'; exit 1 ;;
9) printf 'a\n#makoto-observations result=1'; kill -9 $$ ;;
10) printf 'a\n#makoto-observations result=1'; exec /bin/sleep 60 ;;
11) exec /usr/bin/yes ;;
12) exit 0 ;;
13) test -z "${HOME+set}${TMPDIR+set}${USER+set}${ASAN_OPTIONS+set}" && test -f here && printf 'fresh' ;;
*) exit 2 ;;
esac
