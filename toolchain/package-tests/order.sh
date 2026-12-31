# `a[1] = { print_bool(true); 0u8 };` with one element in `a`: the index is
# checked before the block runs (kotowari/06-bootstrap.md section 5). The
# compiler refuses the program, and its C faults without any output.
. "$here/lib.sh"
. "$here/lib-c.sh"
run new order
text='    let mut a: [u8; 1] = [0u8; 1];
    a[1] = {
        print_bool(true);
        0u8
    };
}'
file order/src/main.mkt "fn main()
    uses io
{
$text"
for command in check run build test 'build --release --unreviewed --native-proofs'; do
    # The options have no blanks.
    # shellcheck disable=SC2086
    json --package order $command
    brief
    brief_err
done
must test ! -e order/target/debug/order
unpublished order

note 'The same statements without a domain'
code outside io <<END
fn act()
    uses io
    requires false
{
$text
fn entry() -> u8 uses io requires false { act(); 0 }
fn main() {}
END
emit outside checked
at=$(awk '$2 == "fn_act" { sub(/mk_fn/, "", $3); print $3 }' outside.names)
"$makotoc" emit-core outside > core.json 2> "$log/core"
flat core.json | FUNCTION=".fns[$at].body[" awk 'index($1, ENVIRON["FUNCTION"]) == 1 {
        $1 = substr($1, length(ENVIRON["FUNCTION"]) + 1); number = $1 + 0; sub(/^[0-9]+\]\./, "", $1)
        if ($1 == "site") print "s" $2 " " kind[number]
        else if (match($1, /^kind\.[A-Za-z]+/)) kind[number] = substr($1, 6, RLENGTH - 5) }' | record 'the statements of Core'
link outside checked entry
runs ./outside.checked
faulted outside bounds 'a[1]'
