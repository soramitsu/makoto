# Examples whose arguments own memory, in checked native code. The source
# makes no heap call itself.
. "$here/lib.sh"
language=0.2.0 profile=makoto-linear/4
package vectors vector-examples -
printf '\n[capabilities]\nio = true\nalloc = true\n' >> vectors/Kamotsu.toml
file vectors/src/main.mkt 'mod service; fn main() {}'
file vectors/src/service.mkt 'pub fn check(req: Request) -> Result<Request, AllocError> { Ok(req) }'
file vectors/src/service.spec.mkt 'pub struct Request { pub method: u8, pub path: Vec<u8>, pub body: Vec<u8> }
pub fn check(req: Request) -> Result<Request, AllocError>
    ensures is_ok(result);
example check(Request { method: 1, path: [47, 120], body: [] })
    == Ok(Request { method: 1, path: [47, 120], body: [] });
example check(Request { method: 1, path: [47, 120], body: [] })
    != Err(AllocError);'
cd vectors
json test --native
brief
