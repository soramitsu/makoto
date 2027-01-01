# The packages of examples/0.2 but the store and the server, from `check` to a
# verified release.
. "$here/lib-package.sh"
for name in amount split sorted router fees; do whole $name; done
