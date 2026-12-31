# The amount package at the limit of u128: the units alone do not fit, or
# only the final sum does not. bc computes the limits.
. "$here/lib.sh"
command -v bc > /dev/null || skip 'there is no bc'
copy "$root/examples/0.2/amount" amount
chmod -R u+w amount
echo '2^128-1
(2^128-1)/100
(2^128-1)%100' | bc > limits
{ read -r most; read -r units; read -r cents; } < limits
awk '/^fn main\(\)/ { exit } { print }' amount/src/main.mkt > main.mkt
{
    cat main.mkt
    cat <<END
fn read(text: &str) uses io {
    print_bytes(&text);
    match parse(&text) {
        Ok(m) => { print_str(": "); print_biguint(m as BigUint); println(); }
        Err(e) => { print_str(": error "); print_uint(e.code() as u64); println(); }
    }
}
fn write(m: u128, out: &mut [u8]) uses io
    requires 0 < m && 40 <= out.len()
{
    let n = format(m, &mut out);
    print_uint(n as u64); print_str(" "); print_bytes(&out); println();
}
// The smallest buffers, which need the width of the units.
fn tight() uses io {
    let mut small = [35u8; 4];
    let n = format(1, &mut small);
    print_uint(n as u64); print_str(" "); print_bytes(&small); println();
}
fn main() uses io {
    read("0.01"); read("0.9"); read("0.99");
    read("$units"); read("$units.$cents"); read("$units.$((cents+1))");
    read("$(echo "$units+1" | bc)"); read("${units}0");
    tight();
    let mut exact = [35u8; $((${#units}+3))];
    write($most, &mut exact);
    let mut wide = [35u8; $((${#units}+4))];
    write($most, &mut wide);
}
END
} > amount/src/main.mkt
note "the largest number is $most"
run --package amount run
must test "$status" = 0
cat > expected <<END
0.01: 1
0.9: 90
0.99: 99
$units: $(echo "$units*100" | bc)
$units.$cents: $most
$units.$((cents+1)): error 6
$(echo "$units+1" | bc): error 6
${units}0: error 6
4 0.01
$((${#units}+3)) $units.$cents
$((${#units}+3)) $units.$cents#
END
must cmp "$log/$step.out" expected
