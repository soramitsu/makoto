#!/bin/sh
# Closed, offline groups of unmodified pinned modules. Each group includes
# transitive source, specifications and proof companions. Call the APIs
# and run the library examples separately.
set -eu
regular=$1
checked=$2
catalog=$3
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-modules.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

fail() { echo "Pinned modules failed ($group $1)" >&2; exit 1; }
link() {
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -Werror=return-type "$@" "$tmp/program.c" -o "$tmp/program"
}
group_test() {
    group=$1
    count=$2
    shift 2
    {
        for name do printf 'mod %s;\n' "$name"; done
        cat
        for kind in file spec; do
            suffix=.mkt
            if [ "$kind" = spec ]; then suffix=.spec.mkt; fi
            for name do
                case "$name" in
                    tn_*) pkg=tonic ;;
                    hpack|huffman) pkg=h2 ;;
                    ws_*) pkg=websocket ;;
                    aw_*) pkg=actix_web ;;
                    h1_*) pkg=http1 ;;
                    kc_check|kc_snapshot) pkg=kasumi_client ;;
                    uuid) pkg=uuid ;;
                    biguint) pkg=num_bigint ;;
                    payload) pkg=norito ;;
                    simdutf8) pkg=simdutf8 ;;
                    kasumi_proto) pkg=kasumi_proto ;;
                    prost*) pkg=prost ;;
                    chain_label|quantity) pkg=iroha_primitives ;;
                    *_id_json|numeric_json) pkg=iroha_json ;;
                    json_*) pkg=serde_json ;;
                    serde_urlencoded|ue_*) pkg=serde_urlencoded ;;
                    url) pkg=url ;;
                    *) fail "unmapped module $name" ;;
                esac
                root="$catalog/$pkg/src"
                printf '\n#%s %s\n' "$kind" "$name"
                cat "$root/$name$suffix"
                if [ "$kind" = spec ] && [ -f "$root/$name.proof.mkt" ]; then
                    printf '\n#proof %s\n' "$name"
                    cat "$root/$name.proof.mkt"
                fi
            done
        done
    } > "$tmp/source"
    [ "$(grep -c '^example ' "$tmp/source")" -eq "$count" ] || fail "proposal inventory"
    for compiler in "$regular" "$checked"; do
        "$compiler" < "$tmp/source" > "$tmp/program.c" || fail "$compiler"
        link
        "$tmp/program" > "$tmp/out" || fail "execution"
    done
    [ "$(grep -c '^m_bool admitted=1;' "$tmp/program.c")" -eq "$count" ] || fail "runner coverage"
    link -DMAKOTO_TEST
    "$tmp/program" > "$tmp/out" || fail "proposals"
    echo "$group passed both clients and $count proposals"
}

group_test tonic 88 tn_status tn_call tn_meta hpack huffman tn_body <<'MKT'
fn main() uses alloc {
    let setup = tn_call::new_link();
    match setup {
        Some(link) => {
            assert link.inbuf.len() == tn_call::IN_CAP && link.out.len() == tn_call::OUT_CAP;
            assert link.fields.len() == tn_call::FIELDS_CAP && link.list.len() == tn_call::LIST_CAP;
            assert link.text.len() == tn_call::TEXT_CAP && link.inbuf[0] == 0 && link.text[1] == 0;
            assert !link.draining && !link.broken && link.have == 0;
        }
        None => { assert false; }
    }
    let mut assembly = tn_body::fresh();
    let mut body: Vec<u8> = vec_new();
    let start = tn_body::feed(&mut assembly, b"\x00\x00\x00", 0, 3, &mut body, 3);
    assert start == tn_body::FEED_OK && !assembly.done && assembly.have == 3;
    let done = tn_body::feed(&mut assembly, b"\x00\x02ok", 0, 4, &mut body, 3);
    assert done == tn_body::FEED_OK && assembly.done;
    assert body.len() == 2 && body[0] == 111 && body[1] == 107;
    assert tn_status::http_code(503) == 14;
    assert tn_meta::same(b"grpc-status", 0, 11, b"grpc-status");
}
MKT

group_test websocket 89 ws_conn ws_utf8 ws_frame ws_proto <<'MKT'
fn main() {
    let state = ws_conn::open(true, 100, 100, 3);
    assert state.end == 3 && state.event == 0;
    let mut masked: [u8; 5] = [0; 5];
    let mut restored: [u8; 5] = [0; 5];
    ws_frame::mask_round_trip(b"Hello", &mut masked, &mut restored, 55, 250, 33, 61);
    assert masked[0] == 127 && masked[4] == 88;
    assert restored == b"Hello";
}
MKT

group_test actix_web 199 aw_request h1_fields h1_bytes h1_target aw_route aw_response h1_writer h1_framing h1_cors aw_config aw_date <<'MKT'

use aw_request::RequestData;
#[linear]
pub struct Delivery { pub data: RequestData }

fn make_request(bytes: &[u8]) -> Option<RequestData> uses alloc {
    if bytes.len() != 59 { return None; }
    let mut head: Vec<u8> = vec_new();
    let space: bool = vec_try_reserve(&mut head, bytes.len());
    if !space { return None; }
    vec_extend_from_slice(&mut head, &bytes);
    let mut fields: Vec<usize> = vec_new();
    let room: bool = vec_try_reserve(&mut fields, 4);
    if !room { return None; }
    vec_push(&mut fields, 25);
    vec_push(&mut fields, 37);
    vec_push(&mut fields, 39);
    vec_push(&mut fields, 55);
    let mut path: Vec<u8> = vec_new();
    let path_room: bool = vec_try_reserve(&mut path, 4);
    if !path_room { return None; }
    vec_extend_from_slice(&mut path, &bytes[4..8]);
    Some(RequestData {
        head: head, fields: fields, count: 1, method_s: 0, method_e: 3,
        target_s: 4, target_e: 14, path_e: 8, minor: 1,
        path: path, route: 0, caps: vec_new(), body: vec_new(),
        framing: 0, declared: 0, body_read: true, keep_alive: true, origin: -1
    })
}
fn deliver(bytes: &[u8]) -> Option<Delivery> uses alloc {
    let packet: Option<RequestData> = make_request(&bytes);
    match packet {
        Some(d) => Some(Delivery { data: d }),
        None => None,
    }
}
#[derive(Copy)]
struct Route { status: u16 }
#[derive(Copy)]
struct Counter { served: usize }
fn process(route: &Route, count: &mut Counter, msg: Delivery, response: aw_response::Response, cfg: &aw_config::Settings) -> bool
    uses alloc
    ensures result ==> msg.data.count == 1 && count.served == old(count).served + 1
{
    let Delivery { data } = msg;
    if route.status != response.status || cfg.max_fields == 0 { return false; }
    assert response.body.len() == 2;
    count.served = count.served + 1;
    let mut span: [usize; 2] = [0usize; 2];
    let k: i64 = data.query(b"id", &mut span);
    assert k == 1 && span[0] == 12 && span[1] == 14;
    let i: i64 = data.header(b"content-type", &mut span);
    assert i == 0 && span[0] == 39 && span[1] == 55;
    assert data.method_is(b"GET") && !data.is_head();
    assert data.path_is(b"/who") && !data.path_is(b"/who/");
    data.content_type_json()
}
fn check_delivery(bytes: &[u8], expected: bool) uses alloc {
    let current: Option<Delivery> = deliver(&bytes);
    match current {
        Some(m) => {
            let route: Route = Route { status: 200 };
            let mut count: Counter = Counter { served: 0 };
            let reply: aw_response::Response = aw_response::text(200, b"OK");
            let settings = aw_config::defaults();
            let accepted: bool = process(&route, &mut count, m, reply, &settings);
            assert count.served == 1;
            assert accepted && expected;
        }
        None => { assert !expected; }
    }
}
fn main() uses alloc {
    check_delivery(b"GET /who?id=17 HTTP/1.1\r\nContent-Type: application/json\r\n\r\n", true);
    check_delivery(b"", false);
    let mut decoded: [u8; 4] = [0; 4];
    let written = aw_route::requote(b"/%61", 0, 4, &mut decoded);
    assert written == 2 && decoded[0] == 47 && decoded[1] == 97;
    let mut response = aw_response::text(200, b"OK");
    assert response.status == 200 && response.body.len() == 2;
    let added = response.append(b"!");
    assert added && response.body.len() == 3 && response.body[2] == 33;
    assert response.has_header(b"content-type");
    let defaults = aw_config::defaults();
    assert defaults.max_fields == 96;
}
MKT

group_test iroha_json 232 chain_id_json json_read json_scan chain_label json_write json_canon data_space_id_json numeric_json quantity biguint payload simdutf8 <<'MKT'
fn main() {
    let mut out: [u8; 4] = [0; 4];
    let span = json_scan::Span { start: 0, end: 5 };
    let parsed = chain_id_json::read(b"\"A-1\"", span, &mut out, 0);
    match parsed {
        Some(n) => { assert n == 3 && out[0] == 65 && out[2] == 49; }
        None => { assert false; }
    }
    let amount_span = json_scan::Span { start: 0, end: 10 };
    let amount = numeric_json::read_numeric(b"\"-1000000\"", amount_span);
    match amount {
        Some(v) => {
            assert v.negative && v.value.scale == 0;
            assert v.value.magnitude[0] == 64 && v.value.magnitude[2] == 15;
        }
        None => { assert false; }
    }
    let overflow = data_space_id_json::parse_decimal(b"18446744073709551616", 0, 20);
    match overflow {
        None => { assert true; }
        Some(_) => { assert false; }
    }
}
MKT

group_test serde_urlencoded 119 serde_urlencoded url ue_text ue_tables <<'MKT'
fn main() {
    let entry = serde_urlencoded::next_pair(b"a=1&&b", 4);
    assert entry.kind == serde_urlencoded::PAIR && entry.key_start == 5 && entry.value_start == 6;
    let valid = serde_urlencoded::parse_signed(b"%2D128", 0, 6, -128, 127);
    let invalid = serde_urlencoded::parse_signed(b"%2D129", 0, 6, -128, 127);
    assert valid.error == 0 && valid.value == -128;
    assert invalid.error == serde_urlencoded::ERR_TOO_SMALL;
    assert serde_urlencoded::parse_bool(b"fals%65", 0, 7) == 0;
}
MKT

group_test kasumi_client 424 kc_check prost prost_utf8 kasumi_proto prost_encode json_scan json_read kc_snapshot json_write json_canon uuid <<'MKT'
fn main() uses alloc {
    let limits = kc_snapshot::point_limits(9000);
    assert kc_snapshot::limits_ok(limits) == kc_snapshot::OK;
    assert kc_snapshot::admit(b"{}", limits) == kc_snapshot::OK;
    assert kc_snapshot::admit(b"{", limits) == kc_snapshot::DATA_LOSS;
    let small = kc_snapshot::point_limits(1);
    assert kc_snapshot::admit(b"{}", small) == kc_snapshot::EXHAUSTED;
    let mut data: Vec<u8> = vec_new();
    let status = kc_snapshot::point_request(b"a", b"b", limits, &mut data);
    assert status == kc_snapshot::OK && data.len() > 0 && data[0] == 123;
    let failed = kc_check::fail(2, 13, 0, true);
    assert !failed.ok && failed.grpc == 13 && failed.sent;
    let code = kc_check::database_code(b"{\"code\":\"CONFLICT\",\"message\":\"x\"}");
    assert code == 6 && kc_check::error_code(b"CONFLICT") == code;
    assert kc_check::database_code(b"{}") == 0;
}
MKT
