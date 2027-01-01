# A linear TCP stream: the capability, what the interpreter says about it, the
# one way to close it on every path, and verified programs that receive from
# a peer on this host (kotowari/09 section 4, S2-25). They need the program nc.
. "$here/lib.sh"
grown
command -v nc > /dev/null || skip 'because this host has no nc for the other end of a connection'
free_port
client() { # DIRECTORY GRANT
    language=0.2.0 profile=makoto-linear/4
    package "$1" linear_tcp -
    printf '\n[verification]\nmemory_safety = "required"\narithmetic_safety = "required"\nfunctional_correctness = "required"\nconcurrency_safety = "required"\nverified_dependencies = true\nverified_codegen = false\nallow_unproven_assumptions = false\n\n[capabilities]\nnet = %s\n' "$2" >> "$1/Kamotsu.toml"
    file "$1/src/main.mkt" 'use std::net;

fn read_one() -> Result<u8, i64>
    uses net
{
    let host: [u8; 9] = [49u8, 50, 55, 46, 48, 46, 48, 46, 49];
    let s = net::connect(&host, '$port', 3000)?;
    let mut buf: [u8; 1] = [0u8; 1];
    let outcome = s.recv(&mut buf, u64::MAX);
    let closed: i64 = s.close();
    let n: usize = outcome?;
    if closed != 0 { Err(closed) } else if n == 1 { Ok(buf[0]) } else { Ok(0) }
}

fn main() -> u8
    uses net
{
    match read_one() {
        Ok(b) => b,
        Err(_) => 255,
    }
}'
}
note 'The import grants nothing'
client denied false
json --package denied check
brief
note 'The interpreter has no network'
client granted true
json --package granted check
brief
json --package granted test
brief
note 'A verified program closes the stream before it looks at an error'
cd granted
policy verifier-policy.toml net
release_twice linear_tcp
connect '\052' target/release/linear_tcp
connect '' target/release/linear_tcp
cd ..

stream=s2_25_stream_dropped_on_error_path
note 'A stream inside a result cannot be thrown away'
copy "$fixtures/services/$stream" thrown
file thrown/src/main.mkt 'use std::net;
fn main() uses net {
    match net::connect(b"127.0.0.1", 1321, 5000) {
        Ok(_) => {}
        Err(_) => {}
    }
}'
refused thrown
note 'Closed once on both paths'
copy "$fixtures/services/$stream" receiver
file receiver/src/main.mkt 'use std::net;
fn first_byte(s: net::TcpStream) -> Result<u8, i64> uses net {
    let mut buf: [u8; 1] = [0u8; 1];
    let received = s.recv(&mut buf, u64::MAX);
    let status = s.close();
    let count = received?;
    if count == 1 && status == 0 { Ok(buf[0]) } else { Err(status) }
}
fn main() -> u8 uses net {
    match net::connect(b"127.0.0.1", '$port', 5000) {
        Ok(s) => match first_byte(s) { Ok(byte) => byte, Err(e) => 252 },
        Err(e) => 253,
    }
}'
accepted receiver
cd receiver
policy verifier-policy.toml net
release_twice $stream
connect '\111' target/release/$stream
cd ..
note 'Closed twice'
pkg=receiver
change 'let count = received?;' 'let count = received?; s.close();'
# The port is another one in each run.
once receiver/src/main.mkt "$port" 1321
rm -rf receiver/target
refused receiver
