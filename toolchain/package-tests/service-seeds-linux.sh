# The seeds of service-seeds.sh with the static musl build of a Linux host,
# which has another scheduler backend and another C library. The cases have to
# be those of the other hosts, so the two parts have one transcript.
. "$here/lib.sh"
[ "$(uname -s)" = Linux ] || skip 'because this host is not Linux'
. "$here/service-seeds.sh"
