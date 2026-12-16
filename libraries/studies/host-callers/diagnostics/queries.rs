//! Execute all local query tests and examples on the linked client.
pub mod probe;
fn main() {
    let (mut program, peer) = probe::load();
    assert!(!peer);
    probe::run_examples(
        &mut program,
        &[
            "asset_query",
            "authority_query",
            "definition_query",
            "parameters_query",
            "query_envelope",
            "state_rows_query",
            "torii_http",
        ],
        (12, 60),
    );
}
