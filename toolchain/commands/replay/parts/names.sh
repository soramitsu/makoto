# New packages, names, places and refusals.
if [ "${replay:-}" != part ]; then echo "$0: check.sh runs this part" >&2; exit 2; fi
. "$shared/lib.sh"
. "$parts/objects.lib"
long=a234567890123456789012345678901234567890123456789012345678901234
run new alpha
show alpha/Kamotsu.toml
show alpha/src/main.mkt
run new alpha
run --message-format json new alpha
run --message-format json new Beta-2_x
run new "$long"
run new "${long}5"
run new 9a
run new ''
run new -x
run new --name
run new a.b
run new a/b
run new ..
run new 'a b'
run new é
odd new "$(printf 'a\nb')"
run new "$(printf 'a\033[31m')"
run --message-format json new "$(printf 'a\033"\\\té\342\200\256')"
run new "$(printf 'a\302\205\330\234\342\200\217\342\201\251\342\200\247')"
run --classroom new 9a
mkdir -p sub/deep 'with space' closed
run --package sub new one
run --package sub/ new two
run --package ./sub/./deep/.. new three
run --package sub/deep/../../sub new one
run --package "$PWD/sub" new four
run --package "$PWD/sub/../sub/" new four
run --package 'with space' new five
run --package absent new six
run --package absent new six
run --package absent/more/../again new seven
run --package a --package sub new eight
run --package '' new nine
ln -s sub link
ln -s "$PWD/sub/deep" sub/away
ln -s nowhere dangling
run --package link new ten
run --package link/ new ten
run --package sub/away new eleven
run --package sub/away/.. new twelve
run --package "$PWD/link/later" new eighteen
run --package "$PWD/link/later" new eighteen
run --package link/later/more new nineteen
run --package far/. new twenty
run --package far/away/.. new twentyone
run --package "$PWD//far//off/" new twentytwo
printf x > file
ln -s file filelink
run --package sub/one/Kamotsu.toml new a
run new filelink
run new link
run new dangling
run new sub
run new file
run --package file new a
run --package file/ new a
run --package dangling new a
cd sub/deep
run --package .. new thirteen
run --package ../.. new fourteen
run new fifteen
cd "$work"
cd link
run new sixteen
run --package .. new seventeen
cd "$work"
chmod 500 closed
run --package closed new a
run --message-format json --package closed new a
chmod 700 closed
files .
