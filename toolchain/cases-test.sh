#!/bin/sh
# Recheck an eight-leaf unprepared cases proof and every signed matrix
# cell without taking a matrix or an observer as input.
set -eu
seed=${1:?expected bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixtures=$here/maintainer/boolean-cases
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-boolean-cases.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

sha() {
    if command -v sha256sum >/dev/null 2>&1; then
        result=$(sha256sum < "$1")
    else
        result=$(shasum -a 256 < "$1")
    fi
    printf '%s' "${result%% *}"
}
statement=$fixtures/statement
cert=$fixtures/certificate
[ "$(sha "$statement")" = 15adaf4f1e09650106f8963448d78932ed52515719c27c96ea16575c2a5e28a0 ]
[ "$(sha "$cert")" = 39fd3389cfbf6e208d9bc92c610697b95351f0125068209d0dfb47ca64869b9c ]

# Expose the private entry points in this disposable test module only.
set -- receipts intro focused observed projection selection countdown focus component ranges lower branches binding claim logic reduce statement variant witness bundle digest files
for name do
    cp "$here/tools/$name.mkt" "$work/"
    if [ -f "$here/tools/$name.spec.mkt" ]; then cp "$here/tools/$name.spec.mkt" "$work/"; fi
done
sed 's/^fn receipt_kind(/pub fn receipt_kind(/' "$here/tools/receipts.mkt" > "$work/receipts.mkt"
[ "$(tail -n 1 "$kernel")" = 'fn main() {}' ]
for module in branches focus; do sed '$d' "$kernel" >> "$work/$module.mkt"; done
cat >> "$work/focus.mkt" <<'MKT'
// Exercise the last full-width scratch row. A duplicate remains a
// duplicate at the limit. A fresh row must leave the obligation open.
pub fn class_limit(wide: bool) -> bool {
    let mut state: [u64; 65535] = [0; 65535];
    let mut cells: [u64; 65535] = [0; 65535];
    state[6] = 113;
    let mut limit: usize = 128;
    if wide { state[13] = 1; limit = 192; }
    let mut i: usize = 0;
    while i < limit {
        cells[339 * i + 3] = 1;
        cells[339 * i + 4] = (i + 1) as u64;
        if !class_keep(&mut state, &cells) { return false; }
        i += 1;
    }
    if state[5] != limit as u64 { return false; }
    cells[339 * limit + 3] = 1;
    cells[339 * limit + 4] = 1;
    if !class_keep(&mut state, &cells) || state[5] != limit as u64 { return false; }
    cells[339 * limit + 4] = (limit + 1) as u64;
    return !class_keep(&mut state, &cells) && state[5] == limit as u64;
}
pub fn scale_limit() -> bool {
    let mut d: [u64; 32768] = [0; 32768];
    let mut cells: [u64; 65535] = [0; 65535];
    let half = 4611686018427387904u64;
    let inf = 9223372036854775808u64;
    d[2] = half;
    d[3] = 18446744073709551615u64;
    d[4] = inf;
    cells[4] = 3;
    cells[6] = 1;
    cells[7] = 1;
    if split_scaled(false, &cells, 193, 3, &mut d) || split_scaled(false, &cells, 1, 114, &mut d) { return false; }
    if !split_scaled(false, &cells, 1, 3, &mut d) || d[4] != inf { return false; }
    d[3] = 7;
    if !split_scaled(false, &cells, 1, 3, &mut d) || d[4] != half || d[5] != 21 { return false; }
    cells[3] = 1;
    cells[6] = 0;
    d[256] = half;
    d[257] = 5;
    d[512] = inf;
    return split_scaled(false, &cells, 1, 3, &mut d) && d[512] == half && d[513] == 15;
}
pub fn paired_limit() -> bool {
    let mut d: [u64; 32768] = [0; 32768];
    let half = 4611686018427387904u64;
    let inf = 9223372036854775808u64;
    // Records for 3*x-y and z-3*w, with x-w at edge (3,1)
    // and the derived upper bound for y-z at edge (4,2).
    d[30200] = 1; d[30201] = 2; d[30202] = 3; d[30203] = 1;
    d[30204] = 3; d[30205] = 4; d[30206] = 3; d[30207] = 2;
    d[770] = half; d[771] = 18446744073709551615u64; d[1028] = inf;
    if paired_scales(&mut d, 193) || !paired_scales(&mut d, 2) || d[1028] != inf { return false; }
    d[771] = 5; d[30206] = 4;
    if !paired_scales(&mut d, 2) || d[1028] != inf { return false; }
    d[30206] = 3;
    if !paired_scales(&mut d, 2) || d[1028] != half || d[1029] != 15 { return false; }
    d[770] = half - 1; d[771] = 18446744073709551615u64;
    return paired_scales(&mut d, 2) && d[1028] == half-1 && d[1029] == 18446744073709551613u64;
}
MKT
for module do printf 'mod %s;\n' "$module"; done > "$work/main.mkt"
cat >> "$work/main.mkt" <<'MKT'
use receipts::receipt_kind;
use focused::boolean_case_graph;
use claim::matches_statement;
use branches::matrices;
use files::argument;
use files::read_file;
use files::bytes_equal;
fn main() -> u8 uses io, fs, alloc, env {
    let mut path: Vec<u8> = vec_new();
    let mut file: Vec<u8> = vec_new();
    let mut mode: Vec<u8> = vec_new();
    let mut s: Vec<u8> = vec_new();
    let mut evidence: Vec<u8> = vec_new();
    if !argument(1, &mut path) || !argument(2, &mut file) || !argument(3, &mut mode) { return 2; }
    if !read_file(&path, &mut s) || !read_file(&file, &mut evidence) { return 2; }
    if bytes_equal(&mode, b"mask") || bytes_equal(&mode, b"mask-old") || bytes_equal(&mode, b"mask-inner") {
        let released = b"sha256:be9ddd9994fd33945c73cfa50a579dd82dc4a172ce2e84c73d8995990dfd164e";
        let expected = b"sha256:24c9292aaddebaa0f0840ef014d9d48dcf7e6917893b9d9e9531c1a5d193abe2";
        let item = b"resolver::resolver_root#s205.bounds.1";
        if !bytes_equal(&mode, b"mask-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 62;
        if bytes_equal(&mode, b"mask-old") { version = 61; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"measure") || bytes_equal(&mode, b"measure-old") || bytes_equal(&mode, b"measure-inner") {
        let released = b"sha256:cb27a61f1f412504c3d4ec151edb91c4c84efb333b737e455ea34cdbe76c8713";
        let expected = b"sha256:6e38436dfd9b7b5872fcd60624f4bef56c1fa55ae968d0e54089c1ddaf32373c";
        let item = b"main::companion#s3.termination.1";
        if !bytes_equal(&mode, b"measure-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 61;
        if bytes_equal(&mode, b"measure-old") { version = 60; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"thin-overflow") || bytes_equal(&mode, b"thin-overflow-old") || bytes_equal(&mode, b"thin-overflow-inner") {
        let released = b"sha256:ce28b0cb2c95a8e0bec839c8d9e12f88b70084f2838aa7bc5b6a6441a972cd66";
        let expected = b"sha256:dd83e65c69c906e5995b9cc3e43594827bab0b77258f5de2c52d84e3a4287c15";
        let item = b"statements::scrutinee#s510.overflow.1";
        if !bytes_equal(&mode, b"thin-overflow-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 65;
        if bytes_equal(&mode, b"thin-overflow-old") { version = 64; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"capacity-slice") || bytes_equal(&mode, b"capacity-slice-old") || bytes_equal(&mode, b"capacity-slice-inner") {
        let released = b"sha256:a7afbbf4cb2890ebaf096e4f09cea3097efac1176d5514cd6cf5226458e1e54b";
        let expected = b"sha256:c5f6531135687fb9dade7bd1041229b47cd2a695740adf2c72c4a1d934146508";
        let item = b"statement::statement_stream#s26.precondition.1";
        if !bytes_equal(&mode, b"capacity-slice-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 68;
        if bytes_equal(&mode, b"capacity-slice-old") { version = 67; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"guarded-push") || bytes_equal(&mode, b"guarded-push-old") || bytes_equal(&mode, b"guarded-push-inner") {
        let released = b"sha256:758be69cf7ac5e4f2f95640fdd0d99b7010a5286fcb96f043321f78e08d7d8ab";
        let expected = b"sha256:7f32df674fcf8a1af50e37c9f6263da9c71722767db806cadcfe6787d33693c4";
        let item = b"examples::out_byte#s8.postcondition.1";
        if !bytes_equal(&mode, b"guarded-push-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 68;
        if bytes_equal(&mode, b"guarded-push-old") { version = 67; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"guarded-product") || bytes_equal(&mode, b"guarded-product-old") || bytes_equal(&mode, b"guarded-product-inner") {
        let released = b"sha256:a7afbbf4cb2890ebaf096e4f09cea3097efac1176d5514cd6cf5226458e1e54b";
        let expected = b"sha256:ee172909a4290ac3651f2e38327cfea7d792100f659ed5e77351f9014cad7428";
        let item = b"logic::combine_orders#s207.overflow.1";
        if !bytes_equal(&mode, b"guarded-product-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 69;
        if bytes_equal(&mode, b"guarded-product-old") { version = 68; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"control-product") || bytes_equal(&mode, b"control-product-old") || bytes_equal(&mode, b"control-product-inner") {
        let released = b"sha256:a7afbbf4cb2890ebaf096e4f09cea3097efac1176d5514cd6cf5226458e1e54b";
        let expected = b"sha256:409c5ae47e1845af3792e41844bc3ace826457fc7e2275dc16faf755c4cc6f41";
        let item = b"logic::arithmetic_edges#s254.overflow.1";
        if !bytes_equal(&mode, b"control-product-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 70;
        if bytes_equal(&mode, b"control-product-old") { version = 69; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"scaled-case") || bytes_equal(&mode, b"scaled-case-old") || bytes_equal(&mode, b"scaled-case-inner") {
        let released = b"sha256:34055338e5468b320814f8f1fc6d0d5c9520b620ae3676681b1735754c95a1a6";
        let expected = b"sha256:b9c6adc6e6e1f5f3d600240bd2d03621a2b63d46effcddbc56a34ba1758df1ef";
        let item = b"branches::settle#s163.bounds.1";
        if !bytes_equal(&mode, b"scaled-case-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 71;
        if bytes_equal(&mode, b"scaled-case-old") { version = 70; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"bounded-subtraction") || bytes_equal(&mode, b"bounded-subtraction-old") || bytes_equal(&mode, b"bounded-subtraction-inner") {
        let released = b"sha256:a7afbbf4cb2890ebaf096e4f09cea3097efac1176d5514cd6cf5226458e1e54b";
        let expected = b"sha256:db923d3781226f78d4912dec721b962fe5a57dd5b455d83b7a8ff21d67bff799";
        let item = b"branches::atom_start#s67.overflow.1";
        if !bytes_equal(&mode, b"bounded-subtraction-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 68;
        if bytes_equal(&mode, b"bounded-subtraction-old") { version = 67; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"alternative") || bytes_equal(&mode, b"alternative-old") || bytes_equal(&mode, b"alternative-inner") {
        let released = b"sha256:ce28b0cb2c95a8e0bec839c8d9e12f88b70084f2838aa7bc5b6a6441a972cd66";
        let expected = b"sha256:d7acd53991de5ff4fbd6867b9c9efbf5fe797f139f5810c7dceb105300ac3fa3";
        let item = b"symbols::type_code_in#s332.postcondition.1";
        if !bytes_equal(&mode, b"alternative-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 67;
        if bytes_equal(&mode, b"alternative-old") { version = 66; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"updated-length") || bytes_equal(&mode, b"updated-length-old") || bytes_equal(&mode, b"updated-length-inner") {
        let released = b"sha256:1746119e40b96e33952d587369e3dc3a4e114fdd68d235c1fcfe2e6e27e7ad22";
        let expected = b"sha256:3f73000c62854c16ff1830c82e8c65c2a0147fe9554df8f596e0b3dd5d805199";
        let item = b"branches::replay_constant#s67.bounds.2";
        if !bytes_equal(&mode, b"updated-length-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 66;
        if bytes_equal(&mode, b"updated-length-old") { version = 65; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"joined-reads") || bytes_equal(&mode, b"joined-reads-old") || bytes_equal(&mode, b"joined-reads-inner") {
        let released = b"sha256:a7afbbf4cb2890ebaf096e4f09cea3097efac1176d5514cd6cf5226458e1e54b";
        let expected = b"sha256:5d78b0c1ad3a9127c35464d573961c225132b505e3a72254f74b86fdabc5219a";
        let item = b"records::put_cell#s76.overflow.1";
        if !bytes_equal(&mode, b"joined-reads-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 64;
        if bytes_equal(&mode, b"joined-reads-old") { version = 63; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"masked-sum") || bytes_equal(&mode, b"masked-sum-old") || bytes_equal(&mode, b"masked-sum-inner") {
        let released = b"sha256:a7afbbf4cb2890ebaf096e4f09cea3097efac1176d5514cd6cf5226458e1e54b";
        let expected = b"sha256:f6435ea89fb2b78aeab4e61c2bb5e08fa725595fe4f42bce14d7d3b9e06c84ba";
        let item = b"branches::add_at#s17.overflow.1";
        if !bytes_equal(&mode, b"masked-sum-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 64;
        if bytes_equal(&mode, b"masked-sum-old") { version = 63; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"masked-index") || bytes_equal(&mode, b"masked-index-old") || bytes_equal(&mode, b"masked-index-inner") {
        let released = b"sha256:a7afbbf4cb2890ebaf096e4f09cea3097efac1176d5514cd6cf5226458e1e54b";
        let expected = b"sha256:a5e4b8e963c26baf4d430fcc5bc96de494a485a80a6044ea6bcbb4dce725655d";
        let item = b"search::add_digit#s16.bounds.1";
        if !bytes_equal(&mode, b"masked-index-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 64;
        if bytes_equal(&mode, b"masked-index-old") { version = 63; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"masked-branches") || bytes_equal(&mode, b"masked-branches-old") || bytes_equal(&mode, b"masked-branches-inner") {
        let released = b"sha256:a7afbbf4cb2890ebaf096e4f09cea3097efac1176d5514cd6cf5226458e1e54b";
        let expected = b"sha256:d0421fc6c2c6ec3b58707380d54724fbb38b17ceddc41d271fb02362004282d9";
        let item = b"search::combine#s50.bounds.1";
        if !bytes_equal(&mode, b"masked-branches-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 64;
        if bytes_equal(&mode, b"masked-branches-old") { version = 63; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"bounded-read") || bytes_equal(&mode, b"bounded-read-old") || bytes_equal(&mode, b"bounded-read-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:26bd0e8d2fe14f36e273d8b7bd9fde7902251ff817dffb1cc97628d66ead4455";
        let item = b"records::put_cell#s52.assert.1";
        if !bytes_equal(&mode, b"bounded-read-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 63;
        if bytes_equal(&mode, b"bounded-read-old") { version = 62; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"selected-consequent") || bytes_equal(&mode, b"selected-consequent-old") || bytes_equal(&mode, b"selected-consequent-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:47fc862a2befbed1ce69844c69f54a9515290ce7c4ae109e8ae2ab56efd76491";
        let item = b"branches::replay_constant#s70.postcondition.1";
        if !bytes_equal(&mode, b"selected-consequent-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 63;
        if bytes_equal(&mode, b"selected-consequent-old") { version = 62; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"word-carry") || bytes_equal(&mode, b"word-carry-old") || bytes_equal(&mode, b"word-carry-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:61b7a82786e945317830494238c4c6a2e5837b338a48935e317166d334f3ab9a";
        let item = b"records::put_cell#s50.invariant_preserved.3";
        if !bytes_equal(&mode, b"word-carry-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 60;
        if bytes_equal(&mode, b"word-carry-old") { version = 59; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"word-add") || bytes_equal(&mode, b"word-add-old") || bytes_equal(&mode, b"word-add-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:a4fa4207e4ec7b51d7dfa4017f589e4dbcf05410744744f6684ae2bd897efa86";
        let item = b"records::put_cell#s56.overflow.1";
        if !bytes_equal(&mode, b"word-add-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 60;
        if bytes_equal(&mode, b"word-add-old") { version = 59; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"scaled-limit") || bytes_equal(&mode, b"scaled-limit-old") || bytes_equal(&mode, b"scaled-limit-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:eafa126bdf391cc6961ed8e6939e450560d06cc5886fad02c8418d7dbf519c07";
        let item = b"logic::order_equalities#s116.overflow.1";
        if !bytes_equal(&mode, b"scaled-limit-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 60;
        if bytes_equal(&mode, b"scaled-limit-old") { version = 59; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"divided-index") || bytes_equal(&mode, b"divided-index-old") || bytes_equal(&mode, b"divided-index-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:48811824ee7b1c2d4cd423cf3d16623a09a5756b39c1a54346353785c50c34e5";
        let item = b"logic::order_equalities#s138.bounds.1";
        if !bytes_equal(&mode, b"divided-index-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 60;
        if bytes_equal(&mode, b"divided-index-old") { version = 59; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"expanded-quotient") || bytes_equal(&mode, b"expanded-quotient-old") || bytes_equal(&mode, b"expanded-quotient-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:5c1859dbf491c0ae9d4a32f78ddd654095df71973558deb9984646e54b9a89bd";
        let item = b"logic::class_slot#s5.postcondition.1";
        if !bytes_equal(&mode, b"expanded-quotient-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 59;
        if bytes_equal(&mode, b"expanded-quotient-old") { version = 58; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"array-reads") || bytes_equal(&mode, b"array-reads-old") || bytes_equal(&mode, b"array-reads-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:e0732d467c84710c529abb8cd02cb461d273e5a1e8a92f525345943840b91f48";
        let item = b"main::report#s155.overflow.1";
        if !bytes_equal(&mode, b"array-reads-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 58;
        if bytes_equal(&mode, b"array-reads-old") { version = 57; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"array-guards") || bytes_equal(&mode, b"array-guards-old") || bytes_equal(&mode, b"array-guards-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:eeea6b3861a153c82ca9927248e7cb6320bb89650552e21bb6540830982c53f2";
        let item = b"statement::statement_tree#s63.termination.1";
        if !bytes_equal(&mode, b"array-guards-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 58;
        if bytes_equal(&mode, b"array-guards-old") { version = 57; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"array-slices") || bytes_equal(&mode, b"array-slices-old") || bytes_equal(&mode, b"array-slices-inner") {
        let released = b"sha256:ff240532e0d88bab4a08e692006c615ddf10f09f0e5d063967932c67a4f85c2a";
        let expected = b"sha256:506c2a2676a9f141362db516ccd8ef6556eab8f62bbca9f5d8f57e9ef5070941";
        let item = b"main::regenerate#s28.termination.1";
        if !bytes_equal(&mode, b"array-slices-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 58;
        if bytes_equal(&mode, b"array-slices-old") { version = 57; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"control-bounds") || bytes_equal(&mode, b"control-bounds-old") || bytes_equal(&mode, b"control-bounds-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:d0484b989cd88c44f3bd2c677339cf09cb5e1a93a78b16e7b826b01d64bc6c5a";
        let item = b"logic::guarded_equalities#s117.overflow.1";
        if !bytes_equal(&mode, b"control-bounds-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 56;
        if bytes_equal(&mode, b"control-bounds-old") { version = 55; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"control-classes") || bytes_equal(&mode, b"control-classes-old") || bytes_equal(&mode, b"control-classes-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:a780237ccbd5ffea7c8c78be4a2b34db61c7dc9946dae0b112b4bda6a7d249dd";
        let item = b"logic::guarded_equalities#s133.overflow.1";
        if !bytes_equal(&mode, b"control-classes-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 56;
        if bytes_equal(&mode, b"control-classes-old") { version = 55; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"control-sparse") || bytes_equal(&mode, b"control-sparse-old") || bytes_equal(&mode, b"control-sparse-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:2a3c5ffe1bf53cbc284ca73f70fff9cc4a8d3203a1196aac79446de784190953";
        let item = b"main::audit_record#s171.bounds.2";
        if !bytes_equal(&mode, b"control-sparse-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 56;
        if bytes_equal(&mode, b"control-sparse-old") { version = 55; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"control-pair") || bytes_equal(&mode, b"control-pair-old") || bytes_equal(&mode, b"control-pair-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:c67adb079a3c6e269b5965207d1bb4738b2811fc5e91078fc6d249bd88cf39fe";
        let item = b"branches::negative_row#s107.bounds.1";
        if !bytes_equal(&mode, b"control-pair-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 56;
        if bytes_equal(&mode, b"control-pair-old") { version = 55; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"control-encoding") || bytes_equal(&mode, b"control-encoding-old") || bytes_equal(&mode, b"control-encoding-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:c3370605e00711035b35f6bdb2beb2e843c30af0af8e80784c4a7d492840bf92";
        let item = b"branches::negative_row#s90.overflow.1";
        if !bytes_equal(&mode, b"control-encoding-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 57;
        if bytes_equal(&mode, b"control-encoding-old") { version = 56; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"control-order") || bytes_equal(&mode, b"control-order-old") || bytes_equal(&mode, b"control-order-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:8952d352cb056f32ffc3e7386f03e29e64dd48736aeb98ee419b141cc6a9b0f1";
        let item = b"logic::combine_orders#s179.bounds.1";
        if !bytes_equal(&mode, b"control-order-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 56;
        if bytes_equal(&mode, b"control-order-old") { version = 55; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"root-orders") || bytes_equal(&mode, b"root-orders-old") || bytes_equal(&mode, b"root-orders-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:28b5836774975fcc40eef068a9fd51bb62209ef7803314d9a569ed3d7ed77ac2";
        let item = b"logic::difference_order#s172.precondition.1";
        if !bytes_equal(&mode, b"root-orders-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 55;
        if bytes_equal(&mode, b"root-orders-old") { version = 54; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"root-length") || bytes_equal(&mode, b"root-length-old") || bytes_equal(&mode, b"root-length-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:c67a68e4922e54725efdd98f5b4237f482aca4d0c2f747478f5cedeb549ebfc3";
        let item = b"logic::arithmetic_edges#s220.bounds.1";
        if !bytes_equal(&mode, b"root-length-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 55;
        if bytes_equal(&mode, b"root-length-old") { version = 54; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"root-chain") || bytes_equal(&mode, b"root-chain-old") || bytes_equal(&mode, b"root-chain-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:c7b62d7b7af821a6770b9b4cafe8e62843fa435b2de7a4199cde33b22975cf43";
        let item = b"statement::parse_term#s447.bounds.1";
        if !bytes_equal(&mode, b"root-chain-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 55;
        if bytes_equal(&mode, b"root-chain-old") { version = 54; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"root-read") || bytes_equal(&mode, b"root-read-old") || bytes_equal(&mode, b"root-read-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:6513b8dd4526f8cf9fa21cd01d9f6b52284a6982eb8825d6949ef1323eb035f5";
        let item = b"reduce::store_int#s19.postcondition.1";
        if !bytes_equal(&mode, b"root-read-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 55;
        if bytes_equal(&mode, b"root-read-old") { version = 54; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"root-stored") || bytes_equal(&mode, b"root-stored-old") || bytes_equal(&mode, b"root-stored-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:b2291de6fb8245b31540005a065908a759919e562a47423ed2995d860bbb4f12";
        let item = b"reduce::store_truth#s22.postcondition.1";
        if !bytes_equal(&mode, b"root-stored-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 55;
        if bytes_equal(&mode, b"root-stored-old") { version = 54; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"root-alias") || bytes_equal(&mode, b"root-alias-old") || bytes_equal(&mode, b"root-alias-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:a78aef0906a484e59233b958ae9023456357d2553fe0ff68e77341c7eca254d2";
        let item = b"reduce::reduce_node#s309.postcondition.1";
        if !bytes_equal(&mode, b"root-alias-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 55;
        if bytes_equal(&mode, b"root-alias-old") { version = 54; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }

    if bytes_equal(&mode, b"component-product") || bytes_equal(&mode, b"component-product-old") || bytes_equal(&mode, b"component-product-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:05f815fc7a771ec42428afa749889e808c2a5e23f4e82e9906c89ba16f9b774d";
        let item = b"branches::parse_graph#s53.overflow.1";
        if !bytes_equal(&mode, b"component-product-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 54;
        if bytes_equal(&mode, b"component-product-old") { version = 53; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"component-scale") || bytes_equal(&mode, b"component-scale-old") || bytes_equal(&mode, b"component-scale-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:f9abbaea51de3143ef0160b682d9bfb012f428c166a1b8fbcfa49fbdd9595863";
        let item = b"logic::intern_term#s100.overflow.1";
        if !bytes_equal(&mode, b"component-scale-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 54;
        if bytes_equal(&mode, b"component-scale-old") { version = 53; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"component-sub") || bytes_equal(&mode, b"component-sub-old") || bytes_equal(&mode, b"component-sub-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:8f56967f414f84f6f5caaa4b9be6c9c2b72584278a5d7b73315b582290c928c7";
        let item = b"logic::slice_bounds#s247.overflow.1";
        if !bytes_equal(&mode, b"component-sub-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 54;
        if bytes_equal(&mode, b"component-sub-old") { version = 53; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"component-ranges") || bytes_equal(&mode, b"component-ranges-old") || bytes_equal(&mode, b"component-ranges-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:6d51ee6723dfb9f01961f75b96e7d12425d65a3cd520494731de94ee00ea4a1d";
        let item = b"branches::@example7#d.example.1";
        if !bytes_equal(&mode, b"component-ranges-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 54;
        if bytes_equal(&mode, b"component-ranges-old") { version = 53; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"component-lists") || bytes_equal(&mode, b"component-lists-old") || bytes_equal(&mode, b"component-lists-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:9f738688e50bcaa73a8743c66df8151e289dc8f4090f62406ae5e0e69ab4c747";
        let item = b"statement::@example3#d.example.1";
        if !bytes_equal(&mode, b"component-lists-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 54;
        if bytes_equal(&mode, b"component-lists-old") { version = 53; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"component-abstract") || bytes_equal(&mode, b"component-abstract-old") || bytes_equal(&mode, b"component-abstract-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:a080624e2f1ce415cb810775405dfb1931c105e241d742880caea228a3b480b7";
        let item = b"logic::combine_orders#s199.overflow.1";
        if !bytes_equal(&mode, b"component-abstract-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 54;
        if bytes_equal(&mode, b"component-abstract-old") { version = 53; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }

    if bytes_equal(&mode, b"class-limit") {
        if !focus::class_limit(false) || !focus::class_limit(true) || !focus::scale_limit() { return 1; }
        if !focus::paired_limit() { return 1; }
        return 0;
    }
    if bytes_equal(&mode, b"paired") || bytes_equal(&mode, b"paired-old") || bytes_equal(&mode, b"paired-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:f553064378379dcbdbbaaf942ce007a4e9e4e922160d37c0675c6afe26a6769a";
        let item = b"branches::contradiction#s40.invariant_preserved.15";
        if !bytes_equal(&mode, b"paired-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 53;
        if bytes_equal(&mode, b"paired-old") { version = 52; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"quotient-class") || bytes_equal(&mode, b"quotient-class-old") || bytes_equal(&mode, b"quotient-class-inner") {
        let released = b"sha256:463fa0f9ca8b80e192ad7c6b87f534afedee157293f0b15a740c9a477723bcdb";
        let expected = b"sha256:a0e40c5f0bc4dfbc5ad4ff769bd8108ffdbd95a690909a5036a11c8d188bc18c";
        let item = b"logic::arithmetic_edges#s158.bounds.1";
        if !bytes_equal(&mode, b"quotient-class-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 53;
        if bytes_equal(&mode, b"quotient-class-old") { version = 52; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"class-order") || bytes_equal(&mode, b"class-order-old") || bytes_equal(&mode, b"class-order-inner") {
        let released = b"sha256:463fa0f9ca8b80e192ad7c6b87f534afedee157293f0b15a740c9a477723bcdb";
        let expected = b"sha256:bf147a8eddfe48eb499fe6b7a5b6cb9a097e1c1a560158d4e93c2385c04f3550";
        let item = b"logic::transfer_bounds#s57.bounds.1";
        if !bytes_equal(&mode, b"class-order-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 53;
        if bytes_equal(&mode, b"class-order-old") { version = 52; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"terminal") || bytes_equal(&mode, b"terminal-old") || bytes_equal(&mode, b"terminal-inner") {
        let released = b"sha256:ff240532e0d88bab4a08e692006c615ddf10f09f0e5d063967932c67a4f85c2a";
        let expected = b"sha256:6d79b7586993c22a98bae6f56472833855566fa26dd6381840740f7126f7308a";
        let item = b"examples::symbolic#s24.postcondition.1";
        if !bytes_equal(&mode, b"terminal-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 53;
        if bytes_equal(&mode, b"terminal-old") { version = 52; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"scaled") || bytes_equal(&mode, b"scaled-old") || bytes_equal(&mode, b"scaled-inner") {
        let released = b"sha256:463fa0f9ca8b80e192ad7c6b87f534afedee157293f0b15a740c9a477723bcdb";
        let expected = b"sha256:1653d59bc50a904e9109997ba4ed90e70e39eeb30dd16e793348623b2f221f94";
        let item = b"logic::transfer_bounds#s54.bounds.1";
        if !bytes_equal(&mode, b"scaled-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 52;
        if bytes_equal(&mode, b"scaled-old") { version = 51; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"range-class") || bytes_equal(&mode, b"range-class-old") || bytes_equal(&mode, b"range-class-inner") {
        let released = b"sha256:463fa0f9ca8b80e192ad7c6b87f534afedee157293f0b15a740c9a477723bcdb";
        let expected = b"sha256:dcdb5b905273c4cdfbc55db2bbded7c4e668d92afbf077ecee6a4992a6cf852c";
        let item = b"statement::range_list#s226.bounds.1";
        if !bytes_equal(&mode, b"range-class-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 52;
        if bytes_equal(&mode, b"range-class-old") { version = 51; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"option-class") || bytes_equal(&mode, b"option-class-old") || bytes_equal(&mode, b"option-class-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:5f901b438b4738ad434ef099c2cd8650fecb3ea5a37aa4d00da27c2b6690df1e";
        let item = b"branches::read_graph_packet#s24.overflow.1";
        if !bytes_equal(&mode, b"option-class-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 52;
        if bytes_equal(&mode, b"option-class-old") { version = 51; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"indices") || bytes_equal(&mode, b"indices-old") || bytes_equal(&mode, b"indices-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:0a985467ea017b6039234abfe3f67ae8b25e5fe68e5caffa3d2a1de1b8044fdf";
        let item = b"branches::negative_row#s104.overflow.1";
        if !bytes_equal(&mode, b"indices-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 51;
        if bytes_equal(&mode, b"indices-old") { version = 50; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"updated") || bytes_equal(&mode, b"updated-old") || bytes_equal(&mode, b"updated-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:10431c5811af4f69da3bef522fb2d2bdc3bb573a2a8d47c65c199c155b7238f4";
        let item = b"branches::negative_row#s110.bounds.1";
        if !bytes_equal(&mode, b"updated-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 51;
        if bytes_equal(&mode, b"updated-old") { version = 50; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"vector") || bytes_equal(&mode, b"vector-old") || bytes_equal(&mode, b"vector-inner") {
        let released = b"sha256:ff240532e0d88bab4a08e692006c615ddf10f09f0e5d063967932c67a4f85c2a";
        let expected = b"sha256:27fc5b08179b90660e81d6b9edcd50f19a7fd898d58281508eec4d9d8ab2c1c6";
        let item = b"examples::ex_int#s9.postcondition.1";
        if !bytes_equal(&mode, b"vector-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 50;
        if bytes_equal(&mode, b"vector-old") { version = 49; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"product") || bytes_equal(&mode, b"product-old") || bytes_equal(&mode, b"product-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:ce6861f8773cc9f7329eae164f912dda29ff9461c92a202d702edf3f3af1decf";
        let item = b"branches::contradiction#s55.bounds.1";
        if !bytes_equal(&mode, b"product-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 50;
        if bytes_equal(&mode, b"product-old") { version = 49; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"length") || bytes_equal(&mode, b"length-old") || bytes_equal(&mode, b"length-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:bae51c274a09c6c0511d406b4955ab00c1f84e4ea37a5ad05f88de0395d37dde";
        let item = b"main::audit_record#s188.bounds.1";
        if !bytes_equal(&mode, b"length-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 49;
        if bytes_equal(&mode, b"length-old") { version = 48; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"affine") || bytes_equal(&mode, b"affine-old") || bytes_equal(&mode, b"affine-inner") {
        let released = b"sha256:ff240532e0d88bab4a08e692006c615ddf10f09f0e5d063967932c67a4f85c2a";
        let expected = b"sha256:2c58637de39aa099d7908369245e2c4e874821da34b2ffcb98f26ecd173ff83c";
        let item = b"examples::rendered#s767.overflow.1";
        if !bytes_equal(&mode, b"affine-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 49;
        if bytes_equal(&mode, b"affine-old") { version = 48; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"decided") || bytes_equal(&mode, b"decided-old") || bytes_equal(&mode, b"decided-inner") {
        let released = b"sha256:9c920f11462dc7aa121ef8b3544ebce35e17257a2bc01d829bbdc702af2cfe47";
        let expected = b"sha256:c50622ae59076234062aa0ddce230cdfe8a5221cac305a986e7a64d8f74a8f2f";
        let item = b"branches::contradiction#s47.overflow.1";
        if !bytes_equal(&mode, b"decided-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 48;
        if bytes_equal(&mode, b"decided-old") { version = 47; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"guarded") || bytes_equal(&mode, b"guarded-old") || bytes_equal(&mode, b"guarded-inner") {
        let released = b"sha256:ff240532e0d88bab4a08e692006c615ddf10f09f0e5d063967932c67a4f85c2a";
        let expected = b"sha256:db144c3bf1e8f2f2ad3e273229d6574b115b3b7d7581800d89d85346543de4e8";
        let item = b"examples::ex_one#s65.spec_wf.2";
        if !bytes_equal(&mode, b"guarded-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 48;
        if bytes_equal(&mode, b"guarded-old") { version = 47; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"forced") || bytes_equal(&mode, b"forced-old") || bytes_equal(&mode, b"forced-inner") {
        let released = b"sha256:463fa0f9ca8b80e192ad7c6b87f534afedee157293f0b15a740c9a477723bcdb";
        let expected = b"sha256:f85a47b384f753eb749502fe4914390dcc40b1e496f0b5847e52f267eff846e6";
        let item = b"logic::infer_node#s219.precondition.1";
        if !bytes_equal(&mode, b"forced-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 47;
        if bytes_equal(&mode, b"forced-old") { version = 46; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"countdown") || bytes_equal(&mode, b"countdown-old") || bytes_equal(&mode, b"countdown-inner") {
        let released = b"sha256:463fa0f9ca8b80e192ad7c6b87f534afedee157293f0b15a740c9a477723bcdb";
        let expected = b"sha256:573a229666e44536ff7fc91e6d8e9193f9ec6dcbc07b19981b7be6955b11cb97";
        let item = b"bundle::bundle_end#s10.termination.1";
        if !bytes_equal(&mode, b"countdown-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 47;
        if bytes_equal(&mode, b"countdown-old") { version = 46; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"wide") || bytes_equal(&mode, b"wide-old") || bytes_equal(&mode, b"wide-inner") {
        let released = b"sha256:463fa0f9ca8b80e192ad7c6b87f534afedee157293f0b15a740c9a477723bcdb";
        let expected = b"sha256:8a04a6c9914543b0bcca3e6c14d10518a615efd7a2bb236d803bf8b0a4fde33a";
        let item = b"binding::bind_selected#s198.bounds.2";
        if !bytes_equal(&mode, b"wide-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 46;
        if bytes_equal(&mode, b"wide-old") { version = 45; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"nested") || bytes_equal(&mode, b"nested-old") || bytes_equal(&mode, b"nested-inner") {
        let released = b"sha256:463fa0f9ca8b80e192ad7c6b87f534afedee157293f0b15a740c9a477723bcdb";
        let expected = b"sha256:820cc2e2ec87e68565c14df8841992b1bf4388e89fa4cec91a8236762e4a9941";
        let item = b"statement::range_list#s304.bounds.1";
        if !bytes_equal(&mode, b"nested-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 46;
        if bytes_equal(&mode, b"nested-old") { version = 45; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"repeated") || bytes_equal(&mode, b"repeated-old") || bytes_equal(&mode, b"repeated-inner") {
        let released = b"sha256:463fa0f9ca8b80e192ad7c6b87f534afedee157293f0b15a740c9a477723bcdb";
        let expected = b"sha256:853c174da6af3d258e45011510f5af3aebe10c4b5c2eb72220654cbe5c5d0a39";
        let item = b"reduce::@example4#d.example.2";
        if !bytes_equal(&mode, b"repeated-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 45;
        if bytes_equal(&mode, b"repeated-old") { version = 44; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"computed-list") || bytes_equal(&mode, b"computed-list-old") || bytes_equal(&mode, b"computed-list-inner") {
        let released = b"sha256:463fa0f9ca8b80e192ad7c6b87f534afedee157293f0b15a740c9a477723bcdb";
        let expected = b"sha256:2071b9fc9ba00ae21ae8458873530be3b5abd06fce7e8579b9bccbe911ed5c6f";
        let item = b"witness::@example5#d.example.1";
        if !bytes_equal(&mode, b"computed-list-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 45;
        if bytes_equal(&mode, b"computed-list-old") { version = 44; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"class-split") || bytes_equal(&mode, b"class-split-old") || bytes_equal(&mode, b"class-split-inner") {
        let released = b"sha256:28fc152be171655b2830a6a3b646ad10aef31298c6691fc7eea4fd1fb5e6d983";
        let expected = b"sha256:3a7c5495cfff30ef34278d266b039d1261fc83a6467c1a4a2c6cf0d85cb28809";
        let item = b"symbols::type_code_in#s554.postcondition.7";
        if !bytes_equal(&mode, b"class-split-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 44;
        if bytes_equal(&mode, b"class-split-old") { version = 43; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"disjunction") || bytes_equal(&mode, b"disjunction-old") || bytes_equal(&mode, b"disjunction-inner") {
        let released = b"sha256:a211fe3602117618bdb43a84ff108e7ea9c06e61379941dd9446a9160cbc93d6";
        let expected = b"sha256:b3bd676fc697da13351e03988869535bd2c3d16be9588194c9326b511ba24d21";
        let item = b"symbols::result_type_in#s58.postcondition.1";
        if !bytes_equal(&mode, b"disjunction-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 43;
        if bytes_equal(&mode, b"disjunction-old") { version = 42; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"single") || bytes_equal(&mode, b"single-old") || bytes_equal(&mode, b"single-inner") {
        let released = b"sha256:cbf55d018d3932b3201c3b3f5972545e742fe6a8eb6fd773b557ff211f63f9af";
        let expected = b"sha256:7447f4ea096f8ff64992cb237f5797276ce68c7bf93e72dbc3f537619cdde9f5";
        let item = b"model::single#s1.postcondition.1";
        if !bytes_equal(&mode, b"single-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 42;
        if bytes_equal(&mode, b"single-old") { version = 41; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"slice-decimal") || bytes_equal(&mode, b"slice-decimal-old") || bytes_equal(&mode, b"slice-decimal-inner") {
        let released = b"sha256:a211fe3602117618bdb43a84ff108e7ea9c06e61379941dd9446a9160cbc93d6";
        let expected = b"sha256:6cf219e7e05113323cf93d6ad1f9ce000f9c59eedddd68c63655fc5d5afc7bdc";
        let item = b"symbols::type_code_in#s25.postcondition.1";
        if !bytes_equal(&mode, b"slice-decimal-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 43;
        if bytes_equal(&mode, b"slice-decimal-old") { version = 42; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"slice-pair") || bytes_equal(&mode, b"slice-pair-old") || bytes_equal(&mode, b"slice-pair-inner") {
        let released = b"sha256:a211fe3602117618bdb43a84ff108e7ea9c06e61379941dd9446a9160cbc93d6";
        let expected = b"sha256:9adc7ca145aea420e6e02cdc37375b5d8450b84ba55fa00f4890a6fb170d37cd";
        let item = b"expr::release_arguments#s55.overflow.1";
        if !bytes_equal(&mode, b"slice-pair-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 43;
        if bytes_equal(&mode, b"slice-pair-old") { version = 42; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"closed-scalar") || bytes_equal(&mode, b"closed-scalar-old") || bytes_equal(&mode, b"closed-scalar-inner") {
        let released = b"sha256:a211fe3602117618bdb43a84ff108e7ea9c06e61379941dd9446a9160cbc93d6";
        let expected = b"sha256:408c6c779365609398dd18d554503584c3da1a76107d55e0670070c38f895898";
        let item = b"symbols::@example131#d.example.2";
        if !bytes_equal(&mode, b"closed-scalar-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 43;
        if bytes_equal(&mode, b"closed-scalar-old") { version = 42; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"tree") || bytes_equal(&mode, b"tree-old") || bytes_equal(&mode, b"tree-inner") {
        let released = b"sha256:cbf55d018d3932b3201c3b3f5972545e742fe6a8eb6fd773b557ff211f63f9af";
        let expected = b"sha256:086cc477e2fbc424d3128329536725d2ac61bd23f60f64a8e9cff73ab7dcc900";
        let item = b"model::offset#s1.postcondition.1";
        if !bytes_equal(&mode, b"tree-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 42;
        if bytes_equal(&mode, b"tree-old") { version = 41; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    if bytes_equal(&mode, b"byte") || bytes_equal(&mode, b"legacy") || bytes_equal(&mode, b"byte-inner") {
        let released = b"sha256:cbf55d018d3932b3201c3b3f5972545e742fe6a8eb6fd773b557ff211f63f9af";
        let expected = b"sha256:6f7926c3d141140e3e853f1519f8b8b2e8a021a18155eb9cd2f2b3f118bbdf36";
        let item = b"expr::type_expression#s2097.postcondition.1";
        if !bytes_equal(&mode, b"byte-inner") && !matches_statement(&s, &expected) { return 2; }
        let mut version: usize = 41;
        if bytes_equal(&mode, b"legacy") { version = 40; }
        print_uint(receipt_kind(&s, &evidence, &released, &expected, &item, version) as u64);
        return 0;
    }
    let base = b"sha256:e8defde5e3f823b83bdcb32c48e776f081967d1d6340d393c8c2174fd470c22c";
    let goal = b"sha256:5513c8ef94c82dd5b2ee7ce0b8739a69c88636088aff4070970e7f5570a06d0a";
    let id = b"expr::type_expression#s1044.postcondition.1";
    // Omit only the outer statement hash when testing alternate formulas.
    if !bytes_equal(&mode, b"inner") && !matches_statement(&s, &goal) { return 2; }
    let mut level: usize = 8;
    if bytes_equal(&mode, b"original") { level = 7; }
    let kind = receipt_kind(&s, &evidence, &base, &goal, &id, level);
    if bytes_equal(&mode, b"matrix") {
        if kind != 17 { return 1; }
        let mut graph: Vec<u8> = vec_new();
        if !boolean_case_graph(&s, true, &mut graph) { return 1; }
        if !matrices(&graph) { return 1; }
    } else { print_uint(kind as u64); }
    0
}
MKT
sh "$here/input.sh" "$work" "$@" > "$work/input"
"$seed" < "$work/input" > "$work/probe.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$work/probe.c" -o "$work/probe"
probe=$work/probe
"$probe" "$statement" "$cert" matrix > "$work/matrix"
[ "$(wc -l < "$work/matrix")" -eq 1 ]
[ "$(sha "$work/matrix")" = 7fba70ade1f3834a2411103172eb341ace98dea6387a8feadd2cb1707a7ffc52 ]
[ "$("$probe" "$statement" "$cert" original)" = 1 ]
[ "$("$probe" "$statement" "$cert" expanded)" = 17 ]

prefix=$(sed 's/\[\[.*$//' "$cert")
grounded=$(sed 's/^.*\[\[//;s/\].*$//' "$cert")
others='[1],[1],[1],[1],[1],[1],[1]'
evidence() {
    printf '%s' "$1" > "$work/changed"
    actual=$("$probe" "$statement" "$work/changed" expanded)
    if [ "$actual" != "$2" ]; then
        echo "Expected result $2 for $3, received $actual" >&2
        exit 1
    fi
}

# Positive rescalings preserve contradiction. Changing any one of
# these twenty coefficients breaks this particular released witness.
twice=$(printf '%s' "$grounded" | tr '1' '2')
evidence "${prefix}[[$twice],$others]}" 17 rescale
i=1
while [ "$i" -le 20 ]; do
    changed=$(printf '%s' "$grounded" | awk -F, -v i="$i" 'BEGIN{OFS=","} {$i=$i+1; print}')
    evidence "${prefix}[[$changed],$others]}" 0 "grounded coefficient $i"
    i=$((i+1))
done
i=1
while [ "$i" -le 7 ]; do
    changed=$(printf '%s' "$others" | awk -F, -v i="$i" 'BEGIN{OFS=","} {$i="[0]"; print}')
    evidence "${prefix}[[$grounded],$changed]}" 0 "singleton $i"
    i=$((i+1))
done
for weights in "[$grounded],[1]" "[1],[$grounded],$others" "[$grounded],$others,[1]" \
    "$others,[$grounded]" "[$grounded,0],$others" "[1],$others" "[-$grounded],$others" \
    "[9223372036854775808,$grounded],$others" "[$grounded],[1,0],[1],[1],[1],[1],[1],[1]"; do
    evidence "${prefix}[$weights]}" 0 'branch count, order or shape'
done
for edit in 's/sha256:e8/sha256:e7/' 's/sha256:55/sha256:56/' 's/s1044/s1045/' \
    's/linear\/4/linear\/3/' 's/"profile"/"prepared":false,"profile"/' \
    's/"congruence"/"unknown"/' 's/}$//'; do
    evidence "$(sed "$edit" "$cert")" 0 "$edit"
done
# Other well-formed shapes stay decoded only.
for edit in 's/"profile"/"prepared":true,"profile"/' 's/"congruence"/"bounds"/' \
    's/"congruence","bounds"/"bounds","congruence"/' 's/"cases"/"case_components"/'; do
    evidence "$(sed "$edit" "$cert")" 1 "$edit"
done

for edit in 's/h24 : t4_2 = false/h24 : t4_2 = true/' \
    's/h14 : (t0_0 = false)/h14 : (t0_0 = true)/' \
    's/h20 : (t1_2 = false)/h20 : (t1_2 = true)/' \
    's/h12 : (t0_0 = false)/h12 : (t0_0 = true)/' \
    's/x0_limit > (Makoto.Seq.len x0_s)/x0_limit ≥ (Makoto.Seq.len x0_s)/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$work/changed" "$statement"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" inner)" = 1 ]
    rc=0
    "$probe" "$work/changed" "$cert" expanded > "$work/out" || rc=$?
    [ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
done

# The all-singleton variant still needs a proof on each of eight
# branches. Omit only the outer statement hash for these synthetic goals.
single=$(printf '%s' "$prefix" | sed 's/"grounded"/"congruence"/')
printf '%s' "${single}[[1],$others]}" > "$work/single"
miniature() {
    printf '%s' "$1" > "$work/goal"
    actual=$("$probe" "$work/goal" "$work/single" inner)
    if [ "$actual" != "$2" ]; then
        echo "Unexpected result $actual for $1" >&2
        exit 1
    fi
}
binders='∀ (x0_a : Bool) (x0_b : Bool) (x0_c : Bool) (x0_i : Int),'
splits='  (h1 : (x0_a = true) ∨ (x0_a = false)) →
  (h2 : (x0_b = true) ∨ (x0_b = false)) →
  (h3 : (x0_c = true) ∨ (x0_c = false)) →'
premises="$binders
$splits
  "
miniature "$premises(x0_a = true) ∨ (x0_a = false)" 17
miniature "$premises(x0_a = true) ∨ (x0_c = false)" 1
miniature "$premises((x0_a = true) ∧ (x0_b = true)) → (x0_c = false)" 1
miniature "$premises((x0_a = false) ∧ (x0_b = false)) → (x0_c = true)" 1
miniature "${premises}False" 1
# Each of these claims fails on precisely one of the eight leaves.
for a in true false; do
    for b in true false; do
        for c in true false; do
            miniature "$premises((x0_a = $a) ∧ ((x0_b = $b) ∧ (x0_c = $c))) → False" 1
        done
    done
done
guarded="$premises(h4 : (x0_a = true) → (x0_i = (0 : Int))) →
  "
miniature "$guarded(x0_a = true) → (x0_i = (0 : Int))" 17
miniature "${guarded}x0_i = (0 : Int)" 1
# Do not extract splits from a guarded hypothesis or silently skip
# unsupported earlier literal alternatives.
for edit in 's/(h1 : /&(False → True) ∨ /' 's/(h1 : /&False → /' \
    's/x0_a = false/x0_a = true/' 's/x0_a = false/x0_b = false/'; do
    part=$(printf '%s' "$splits" | sed "$edit")
    miniature "$binders
$part
  True" 1
done
miniature "$binders
  (h1 : (x0_i = (1 : Int)) ∨ (x0_i = (2 : Int))) →
  (h2 : (x0_a = true) ∨ (x0_a = false)) →
  (h3 : (x0_b = true) ∨ (x0_b = false)) →
  (h4 : (x0_c = true) ∨ (x0_c = false)) →
  True" 1
echo 'Boolean cases replay passed, including 680 grounded cells, 7 constant rows, 27 weight mutations and false claims.'

# Two leaves retain a selected byte range, two have only scalar premises
# and the remaining four use bounds. The older profile must stay closed
# to the new interpretation even with the original statement and weights.
statement=$fixtures/byte-statement
cert=$fixtures/byte-certificate
[ "$(sha "$statement")" = c045c2d563e4c8b1456b4c36f2198d55b6076e7ef59e5969acd490497f1cb949 ]
[ "$(sha "$cert")" = 29c655494f83fda68361ceff500d7c0a06c78c9ac60d9a5cbf28066726480bcc ]
[ "$("$probe" "$statement" "$cert" legacy)" = 0 ]
[ "$("$probe" "$statement" "$cert" byte)" = 17 ]
for edit in 's/"weights":\[\[0,/"weights":[[1,/' 's/"abstract"/"bounds"/' \
    's/,\[1\]\]}$/]}/' 's/,\[1\]\]}$/,[0]]}/' 's/s2097/s2098/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" byte)" = 0 ]
done
for edit in 's/(255 : Int)/(254 : Int)/' 's/→ (t986_0 = (0 : Int))$/→ False/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" byte-inner)" = 0 ]
    rc=0
    "$probe" "$work/changed" "$cert" byte > "$work/out" || rc=$?
    [ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
done
echo 'Guarded byte cases passed, including the previous profile, changed statement, selectors and weights.'

# Splitting the added premise forces bar to 2 or 3, impossible since
# foo is nonnegative and bar = 7 + foo. Both goal children need both
# cases. Only the second goal child introduces a left disjunct.
statement=$work/offset
cert=$work/offset-proof
printf '%s' '∀ (x0_foo : Int) (x0_bar : Int),
  (h1 : (0 : Int) ≤ x0_foo) →
  (h2 : x0_bar = ((7 : Int) + x0_foo)) →
  ((x0_bar = (2 : Int)) ∨ (x0_bar = (3 : Int))) → ((x0_foo = (4 : Int)) ∧ ((x0_foo = (9 : Int)) ∨ (x0_foo = (10 : Int))))' > "$statement"
printf '%s' '{"base":"sha256:cbf55d018d3932b3201c3b3f5972545e742fe6a8eb6fd773b557ff211f63f9af","goal":"sha256:086cc477e2fbc424d3128329536725d2ac61bd23f60f64a8e9cff73ab7dcc900","id":"model::offset#s1.postcondition.1","profile":"makoto-linear/4","steps":["intro",{"premise":2},{"by":"grounded"},{"by":"grounded"},"left",{"premise":2},{"by":"grounded"},{"by":"grounded"}],"translation":"tree","weights":[[1],[1],[1],[1]]}' > "$cert"
[ "$("$probe" "$statement" "$cert" tree-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" tree)" = 11 ]
for edit in 's/"premise":2/"premise":1/' 's/"left"/"right"/' 's/"left",/"left","left",/' \
    's/"grounded"/"unknown"/' 's/\[1\]/[0]/' 's/,\[1\]\]}$/]}/' 's/\]\]}/],[1]]}/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" tree)" = 0 ]
done
# With offset 3, foo = 0 and bar = 3 refute the claim. Moving the
# lower bound to bar instead allows foo = -4 and bar = 3.
for edit in 's/(7 : Int)/(3 : Int)/' 's/≤ x0_foo/≤ x0_bar/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    [ "$("$probe" "$work/changed" "$cert" tree-inner)" = 0 ]
    rc=0
    "$probe" "$work/changed" "$cert" tree > "$work/out" || rc=$?
    [ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
done
echo 'Nested implication branches, two false goals and malformed tree evidence passed.'

# The first conjunct simplifies to true by h2. The remaining disjunction
# must close as a whole by congruence, with a single row of weights.
statement=$work/single-goal
cert=$work/single-proof
printf '%s' '∀ (x0_foo : Int) (x0_bar : Int),
  (h1 : x0_foo = x0_bar) →
  (h2 : x0_foo < (9 : Int)) →
  ((x0_bar = (2 : Int)) ∨ (x0_bar = (3 : Int))) → ((x0_foo < (9 : Int)) ∧ ((x0_foo = (3 : Int)) ∨ (x0_foo = (2 : Int))))' > "$statement"
printf '%s' '{"base":"sha256:cbf55d018d3932b3201c3b3f5972545e742fe6a8eb6fd773b557ff211f63f9af","goal":"sha256:7447f4ea096f8ff64992cb237f5797276ce68c7bf93e72dbc3f537619cdde9f5","id":"model::single#s1.postcondition.1","profile":"makoto-linear/4","steps":["intro",{"by":"congruence"}],"translation":"tree","weights":[[1]]}' > "$cert"
[ "$("$probe" "$statement" "$cert" single-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" single)" = 11 ]
for edit in 's/\[1\]/[0]/' 's/\[1\]/[1],[1]/' 's/"congruence"/"bounds"/' 's/single#/singles#/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" single)" = 0 ]
done
# Changing either disjunct makes foo = bar = 3 or foo = bar = 2 a
# counterexample. A different h2 leaves a conjunction with two children.
for edit in 's/(3 : Int)) ∨/(5 : Int)) ∨/' 's/(2 : Int))))$/(4 : Int))))/' 's/h2 : x0_foo < (9/h2 : x0_foo < (8/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    [ "$("$probe" "$work/changed" "$cert" single-inner)" = 0 ]
    rc=0
    "$probe" "$work/changed" "$cert" single > "$work/out" || rc=$?
    [ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
done
echo 'Normalized disjunction, false alternatives and single-leaf evidence passed.'

# The first of eight case selectors consumes eight class matrices.
# Each of the remaining seven consumes one congruence contradiction.
statement=$fixtures/repeated-statement
cert=$fixtures/repeated-certificate
[ "$(sha "$statement")" = 50ee9c33e8a58845d81cd956cdc15667ab9a2eb86a3a6240663ad8d3d986f92d ]
[ "$(sha "$cert")" = b056b8d394e45ac5306f2c9881b123a0a370c9748fc508e76f1c7fea6fc95856 ]
[ "$("$probe" "$statement" "$cert" repeated-old)" = 1 ]
[ "$("$probe" "$statement" "$cert" repeated)" = 6 ]
for edit in 's/(1 : Int)/(0 : Int)/' 's/65535/0/' 's/(1 : Int)/(0 : Int)/g'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    result=$("$probe" "$work/changed" "$cert" repeated-inner)
    [ "$result" = 0 ] || [ "$result" = 1 ]
done
for edit in 's/\[\[1\]\]/[[0]]/' 's/\[\[1\]\]/[[1],[1]]/' 's/sha256:463/sha256:464/' 's/\.example\./.assertion./'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" repeated)" = 0 ]
done

statement=$fixtures/computed-list-statement
cert=$fixtures/computed-list-certificate
[ "$(sha "$statement")" = f753dd946abadf62aff868f70000c579023d99b5a58ea3ab64a8dc96630bfe77 ]
[ "$(sha "$cert")" = ef8e290305ed08747d2674a0a1cc4432ebac8e59f9ed3f1064bdd71509496b06 ]
[ "$("$probe" "$statement" "$cert" computed-list-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" computed-list)" = 13 ]
for edit in 's/129 : Nat/128 : Nat/' 's/91 : Int/256 : Int/g' 's/129 : Int/128 : Int/g'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    result=$("$probe" "$work/changed" "$cert" computed-list-inner)
    [ "$result" = 0 ] || [ "$result" = 1 ]
done
for edit in 's/\[\[1\]\]/[[0]]/' 's/\[\[1\]\]/[[1],[1]]/' 's/sha256:463/sha256:464/' 's/\.example\./.assertion./'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" computed-list)" = 0 ]
done

echo 'Repeated list reads and bounds checked against two certificates and fourteen changes.'

statement=$fixtures/class-split-statement
cert=$fixtures/class-split-certificate
[ "$(sha "$statement")" = af7bec3b98387472ceae8a36c4e94840a1322de69ed7a352843f6d8fa716f176 ]
[ "$(sha "$cert")" = 5bd93eac8374795916dddf8b92a30bf20e9c2a99f76c26522556c47b42765aaf ]
[ "$("$probe" "$statement" "$cert" class-split-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" class-split)" = 17 ]
for edit in 's/\[\[1\],/[[0],/' 's/\[0,1,0,/[0,0,0,/' 's/\[\[1\],/[/' \
    's/\]\]}$/],[1]]}/' 's/,\[1\]\]}$/]}/' 's/arithmetic_classes/congruence/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" class-split)" = 0 ]
done
printf '%s' "$(sed 's/t279_0 = (84 : Int)/t279_0 = t279_0/' "$statement")" > "$work/changed"
if cmp -s "$statement" "$work/changed"; then exit 1; fi
[ "$("$probe" "$work/changed" "$cert" class-split-inner)" = 0 ]
echo 'Class matrices, Boolean selectors and changed arithmetic premise checked.'

# The S0 binding receipt needs 129, 130 and 132 weights at distinct leaves.
statement=$fixtures/wide-statement
cert=$fixtures/wide-certificate
[ "$(sha "$statement")" = 308267c159c6f41f4b41ed74f15bc8bf89e91e4dbad3f0923ba25f41905af9a6 ]
[ "$(sha "$cert")" = 215b8ea6c687fcdcb149ede13797c97eb909baa441cb2169f3ac29a8d72d8114 ]
"$probe" "$statement" "$cert" class-limit
[ "$("$probe" "$statement" "$cert" wide-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" wide)" = 17 ]
extra=$(awk 'BEGIN { for (i=0; i<63; i++) printf "0," }')
for edit in 's/1,0,1,/1,0,0,/' 's/1,0,1,/1,1,/' 's/1,0,1,/01,0,1,/' \
    's/1,0,1,/9223372036854775808,0,1,/' "s/1,0,1,/1,0,1,$extra/" \
    's/arithmetic_classes/congruence/' 's/grounded/abstract/' 's/,\[1\]\]}$/]}/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" wide)" = 0 ]
done
printf '%s' "$(sed 's/t109_0 ≤ (Makoto.Seq.len x0_s)/t109_0 > (Makoto.Seq.len x0_s)/' "$statement")" > "$work/changed"
if cmp -s "$statement" "$work/changed"; then exit 1; fi
[ "$("$probe" "$work/changed" "$cert" wide-inner)" = 0 ]

statement=$fixtures/nested-statement
cert=$fixtures/nested-certificate
[ "$(sha "$statement")" = 1000de235d5ab87ac6ab1e26d5a66a4f2ea5789cbdbaac7fdc104d62a0b71748 ]
[ "$(sha "$cert")" = 1e833c8775c92eea5576788f632e500af955d33fec0b95b7be9a25414db231f8 ]
[ "$("$probe" "$statement" "$cert" nested-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" nested)" = 18 ]
for edit in 's/\[\[1,/[[0,/' 's/,0,1,/,0,0,/' 's/,0\]\]}$/]]}/' 's/frames/sparse/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" nested)" = 0 ]
done
for edit in 's/t196_0 < (Makoto.Seq.len x0_a)/t196_0 ≥ (Makoto.Seq.len x0_a)/' \
    's/t66_0 = (Makoto.Seq.get x0_a/t66_0 = (Makoto.Seq.get x0_s/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" nested-inner)" = 0 ]
done
echo 'Wide class rows and nested scalar frames passed previous-profile, bound and mutation checks.'

statement=$fixtures/forced-statement
cert=$fixtures/forced-certificate
[ "$(sha "$statement")" = 59a43dba04490efe08d368076f98497bd65db186ea1e3f7a40420c0fdc2a5b9a ]
[ "$(sha "$cert")" = 53e13d95d5a2b01b224260b64efeb4eecb877cd63c34464e4471ea2e0f11c0cd ]
[ "$("$probe" "$statement" "$cert" forced-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" forced)" = 18 ]
for edit in 's/\[\[1\]\]/[[0]]/' 's/\[\[1\]\]/[[1],[1]]/' 's/frames/direct/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" forced)" = 0 ]
done
for edit in '$s/65535/65534/' '$s/x0_lx ≤/x0_lx </' '$s/x0_ly ≤/x0_ly >/' \
    's/t84_0 = (decide (x0_ly >/t84_0 = (decide (x0_ly </'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" forced-inner)" = 0 ]
done

statement=$fixtures/countdown-statement
cert=$fixtures/countdown-certificate
[ "$(sha "$statement")" = 7cd15f36f9e2eee24f0417ed302c271c07e7cd7395ca5151ad55afda281f9077 ]
[ "$(sha "$cert")" = 655d79557334a05a10ffff95f655fd3a8126b3338fbfdd2cbc467178cdbd22e9 ]
[ "$("$probe" "$statement" "$cert" countdown-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" countdown)" = 17 ]
# The original abstract translator also establishes the first branch
# with a single [1] matrix. Keep that alternative valid in both profiles.
printf '%s' "$(sed 's/sparse/abstract/' "$cert")" > "$work/changed"
[ "$("$probe" "$statement" "$work/changed" countdown-old)" = 17 ]
[ "$("$probe" "$statement" "$work/changed" countdown)" = 17 ]
for edit in 's/\[\[1\],/[[0],/' 's/\[\[1\],/[/' 's/sparse/unknown/' 's/arithmetic_classes/bounds/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" countdown)" = 0 ]
done
for edit in '$s/ - x10_p/ - x1_p/' '$s/ < / > /' '$s/(0 : Int)/(1 : Int)/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" countdown-inner)" = 0 ]
done
echo 'Forced frame conjuncts and sparse countdown leaves passed prior-profile and mutation checks.'

statement=$fixtures/decided-statement
cert=$fixtures/decided-certificate
[ "$(sha "$statement")" = 9e572cf2ee97c3ac71e1d3be0b0339befe413480dfefb73aa852d36572af9267 ]
[ "$(sha "$cert")" = b3cc7273bb5de7464bf804b792eb88c79561346e470e3a745ae91ab6b485f2f5 ]
[ "$("$probe" "$statement" "$cert" decided-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" decided)" = 17 ]
for edit in 's/\[\[1\]\]/[[0]]/' 's/\[\[1\]\]/[[1],[1]]/' 's/"bounds"/"unknown"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" decided)" = 0 ]
done
for edit in 's/t13_0 = true/t13_0 = false/' 's/t13_0 = true/t14_0 = true/' \
    's/x1_col < x0_columns/x1_col > x0_columns/' '$s/18446744073709551615/0/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" decided-inner)" = 0 ]
done

statement=$fixtures/guarded-statement
cert=$fixtures/guarded-certificate
[ "$(sha "$statement")" = 3170807fb20f01b9e17bf9e63414b014f02a83f1688d28611f3e7889b0139eea ]
[ "$(sha "$cert")" = b1984fa156484b3bb8319913662a2d268ac751eaa902e3f2747a393071ed5878 ]
[ "$("$probe" "$statement" "$cert" guarded-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" guarded)" = 18 ]
# The older frame graph already establishes the statement with one
# row. Keep that layout independently available in both profiles.
printf '%s' "$(sed 's/\[1\],\[1\]/[1]/' "$cert")" > "$work/changed"
[ "$("$probe" "$statement" "$work/changed" guarded-old)" = 18 ]
[ "$("$probe" "$statement" "$work/changed" guarded)" = 18 ]
for edit in 's/\[1\],\[1\]/[0],[1]/' 's/\[1\],\[1\]/[1],[0]/' 's/\[1\],\[1\]/[1],[1],[1]/' 's/frames/direct/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" guarded)" = 0 ]
done
for edit in '/(h21 :/s/w0 < (128/w0 < (0/' '/(h27 :/s/w0 < (128/w0 < (0/' \
    '/(h35 :/s/t9_0 = false/t9_0 = true/' '/(h34 :/s/t9_0 = true/t9_0 = false/' \
    '$s/18446744073709551615/0/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" guarded-inner)" = 0 ]
done
echo 'Decided bounds and both guarded list arms passed previous-profile and mutation checks.'

statement=$fixtures/length-statement
cert=$fixtures/length-certificate
[ "$(sha "$statement")" = 54499eee33b05ef981cb37e5f0e9dc82721d0ec5ea8ae81f01cec88790bd5213 ]
[ "$(sha "$cert")" = 7d69c2b60c45d3d3933b4c90399f087d41664536c385f18e843aeaff5d943610 ]
[ "$("$probe" "$statement" "$cert" length-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" length)" = 17 ]
for edit in 's/\[1\],\[1\]/[1],[0]/' 's/\[1\],\[1\]/[1]/' 's/"bounds"/"unknown"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" length)" = 0 ]
done
for edit in '$s/(6 : Int)/(7 : Int)/' '$s/x4_progress/x0_s/' '/(h148 :/s/x1_progress) = (7/x1_progress) = (6/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" length-inner)" = 0 ]
done

statement=$fixtures/affine-statement
cert=$fixtures/affine-certificate
[ "$(sha "$statement")" = ca5e1e2c15071446b91d1e9de8c9d29f2bbd26ed14d3fc564f5b7683ce5650da ]
[ "$(sha "$cert")" = d80ddd88866771788d65cbdc78f2be190a9bbb52bb0e6146223a0b71906e5821 ]
[ "$("$probe" "$statement" "$cert" affine-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" affine)" = 17 ]
for edit in 's/\[1\],\[1\],\[1\]/[1],[1],[0]/' 's/\[1\],\[1\]/[1]/' 's/"affine"/"unknown"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" affine)" = 0 ]
done
for edit in '$s/18446744073709551615/0/' '$s/(0 : Int)/(18446744073709551615 : Int)/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" affine-inner)" = 0 ]
done
echo 'Length bounds and ordered affine leaves passed previous-profile and mutation checks.'

statement=$fixtures/vector-statement
cert=$fixtures/vector-certificate
[ "$(sha "$statement")" = f9007e3c28df24e180481152af9651f49c99c1a9f3827eba8fcca9d1c8f54091 ]
[ "$(sha "$cert")" = 5daa8cab5368ba9c3829f372531c9b003eb4a3459e58e5008f7c05dce7c58a2f ]
[ "$("$probe" "$statement" "$cert" vector-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" vector)" = 17 ]
for edit in 's/\[1,0,/[0,0,/' 's/\[1\],\[1\]/[1]/' 's/"abstract"/"unknown"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" vector)" = 0 ]
done
for edit in '$s/(9 : Int)/(10 : Int)/' '$s/x5_dst/x0_dst/' '/(h21 :/s/(32 : Int), //'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" vector-inner)" = 0 ]
done

statement=$fixtures/product-statement
cert=$fixtures/product-certificate
[ "$(sha "$statement")" = aa4fa34ce2b3ef7c7cbdf8bb3ec7f90bdaaeb3f609bd416622284b8c69b8ee98 ]
[ "$(sha "$cert")" = d8f3ed49369f9bdcb199e83261ddf3ac013fa9988a766c222131e5ae7bdcffbe ]
[ "$("$probe" "$statement" "$cert" product-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" product)" = 17 ]
for edit in 's/,3,/,2,/' 's/,1,0,1,0,/,1,0,0,0,/' 's/\],\[.*$/]]}/' 's/\],\[/],[0,/' \
    's/"polynomial"/"unknown"/' 's/"polynomial"/"polynomial","polynomial"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" product)" = 0 ]
done
for edit in '/(h105 :/s/(2 : Int)/(3 : Int)/' 's/x1_col < x0_columns/x1_col ≤ x0_columns/' \
    's/x1_row < x0_rows/x1_row ≤ x0_rows/;s/t15_0 < (Makoto.Seq.len x0_weights)/t15_0 ≤ (Makoto.Seq.len x0_weights)/' \
    's/t16_0 = true/t16_0 = false/' 's/t12_0 = false/t12_0 = true/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" product-inner)" = 0 ]
done
echo 'Vector observations and both polynomial matrices passed previous-profile and mutation checks.'

statement=$fixtures/indices-statement
cert=$fixtures/indices-certificate
[ "$(sha "$statement")" = ed3e75b829da5a1705cf3b7ef111d57d99158a3a608bc40b344588853d27fb2d ]
[ "$(sha "$cert")" = 932add738021490fc8bf0c6afed97e1484cbf1cb360611ca7eeed3dcd0d9ce0d ]
[ "$("$probe" "$statement" "$cert" indices-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" indices)" = 18 ]
for edit in 's/,1,/,0,/' 's/\],\[/],[0,/' 's/\],\[.*$/]]}/' 's/"frames"/"unknown"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" indices)" = 0 ]
done
for edit in '$s/(1 : Int) - x0_sign/(0 : Int) - x0_sign/g' '$s/(1 : Int) - x0_sign/x0_sign - (1 : Int)/g' '/(h76 :/s/(1 : Int)/(2 : Int)/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" indices-inner)" = 0 ]
done

statement=$fixtures/updated-statement
cert=$fixtures/updated-certificate
[ "$(sha "$statement")" = 05615ad39779140170fafb85cb68a262da7371c881e9ad427c372fa9f3401920 ]
[ "$(sha "$cert")" = 36b90d0ce885a6572aacf290dd7fb1315489fecb93bcaaf19bc5b5c56e6e3ee8 ]
[ "$("$probe" "$statement" "$cert" updated-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" updated)" = 18 ]
for edit in 's/,1,/,0,/' 's/\],\[/],[0,/' 's/\],\[.*$/]]}/' 's/"frames"/"unknown"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" updated)" = 0 ]
done
for edit in '$s/t56_0/(65535 : Int)/' '$s/ < / > /' '/(h197 :/s/(2 : Int)/(65535 : Int)/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" updated-inner)" = 0 ]
done
echo 'Index and update frames passed previous-profile and mutation checks.'

# Level 51 decodes these envelopes, leaving the obligation open (kind 1).
statement=$fixtures/scaled-statement
cert=$fixtures/scaled-certificate
[ "$(sha "$statement")" = 7c275383ea00a998d8cacd4188aee99e210675a0c31b4f90bfe3382e85c43868 ]
[ "$(sha "$cert")" = d9dddaf08811b8fdf481ca41c14dbbdb9338e590174c6d9014e4d23210fe8dba ]
[ "$("$probe" "$statement" "$cert" scaled-old)" = 1 ]
[ "$("$probe" "$statement" "$cert" scaled)" = 20 ]
for edit in 's/,3,/,2,/' 's/\],\[/],[0,/' 's/\],\[.*$/]]}/' 's/"arithmetic_classes"/"unknown"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" scaled)" = 0 ]
done
for edit in '$s/ < / > /' '/(h53 :/s/(3 : Int)/(65535 : Int)/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" scaled-inner)" = 0 ]
done

statement=$fixtures/range-class-statement
cert=$fixtures/range-class-certificate
[ "$(sha "$statement")" = aee951a84bc22b3b38941269d857e109ee0c2c47b6058ecaf3a8b80560206a5a ]
[ "$(sha "$cert")" = df635ad8054a9ae0841b30fcf1d34052ec88a2d42ce6248bf9fd3b3366447b43 ]
[ "$("$probe" "$statement" "$cert" range-class-old)" = 1 ]
[ "$("$probe" "$statement" "$cert" range-class)" = 20 ]
for edit in 's/,1,/,0,/' 's/\],\[/],[0,/' 's/\],\[.*$/]]}/' 's/"arithmetic_classes"/"unknown"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" range-class)" = 0 ]
done
for edit in '$s/ < / > /' '/(h374 :/s/(1 : Int)/(65535 : Int)/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" range-class-inner)" = 0 ]
done

statement=$fixtures/option-class-statement
cert=$fixtures/option-class-certificate
[ "$(sha "$statement")" = a81bf1d378c8d9fcdbc8a6aae8509aed7012e4cad3bc6dcf2d15b2a8b5dbe9c8 ]
[ "$(sha "$cert")" = 8162a7fa2f95884f2e46659960b65a45e41c929710475e0435c7cc8df32109ac ]
[ "$("$probe" "$statement" "$cert" option-class-old)" = 1 ]
[ "$("$probe" "$statement" "$cert" option-class)" = 20 ]
for edit in 's/,1,/,0,/' 's/\],\[/],[0,/' 's/\],\[.*$/]]}/' 's/"arithmetic_classes"/"unknown"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" option-class)" = 0 ]
done
for edit in '$s/t10_0 - x0_initial/x0_initial - t10_0/g' '/(h23 :/s/true/false/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" option-class-inner)" = 0 ]
done
echo 'Scaled, wide and option class splits passed previous-profile and mutation checks.'

statement=$fixtures/paired-statement
cert=$fixtures/paired-certificate
[ "$(sha "$statement")" = b5c8a72fea846a752473d735db90d670ca3e185a9140fcf33d57fd4c312d93a3 ]
[ "$(sha "$cert")" = 727fa8d7f0c5e0c65fbffda867a937ac3b07307599a336988e133687239ca2d0 ]
[ "$("$probe" "$statement" "$cert" paired-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" paired)" = 20 ]
for edit in 's/281470681677825/281470681677824/' 's/\],\[/],[0,/' 's/\],\[.*$/]]}/' 's/"arithmetic_classes"/"unknown"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" paired)" = 0 ]
done
for edit in '$s/ ≤ / > /' '$s/281470681677825/1/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" paired-inner)" = 0 ]
done

statement=$fixtures/quotient-class-statement
cert=$fixtures/quotient-class-certificate
[ "$(sha "$statement")" = 4d8c756b2c56779433f69103e351c4cf95b44ecac9d82af339e649c08e649f96 ]
[ "$(sha "$cert")" = 9cd57cf39cdebcddbec08d222d96465864fc3a4045edd506767f0d2807b082f4 ]
[ "$("$probe" "$statement" "$cert" quotient-class-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" quotient-class)" = 20 ]
for edit in 's/,3,/,2,/' 's/\],\[/],[0,/' 's/\],\[.*$/]]}/' 's/"arithmetic_classes"/"unknown"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" quotient-class)" = 0 ]
done
for edit in '$s/ < / > /' '/(h297 :/s/(3 : Int)/(1 : Int)/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" quotient-class-inner)" = 0 ]
done

statement=$fixtures/class-order-statement
cert=$fixtures/class-order-certificate
[ "$(sha "$statement")" = e9cacca8e753414b24afe0f40b69ae0a4a1a1291b4e9052c94b07e5d2ec4aa11 ]
[ "$(sha "$cert")" = d9551f5b4aad335a1d641ed409db081151f5c274f89142820314500574344548 ]
[ "$("$probe" "$statement" "$cert" class-order-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" class-order)" = 20 ]
for edit in 's/,3,/,2,/' 's/\],\[/],[0,/' 's/\],\[.*$/]]}/' 's/"arithmetic_classes"/"unknown"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" class-order)" = 0 ]
done
for edit in '$s/ < / > /' '/(h106 :/s/(1 : Int)/(65535 : Int)/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" class-order-inner)" = 0 ]
done

statement=$fixtures/terminal-statement
cert=$fixtures/terminal-certificate
[ "$(sha "$statement")" = a16f0a62052d2aa12a823bd176b40b81b07db13ec7895146f2fb0d0b4f700828 ]
[ "$(sha "$cert")" = 6fee61b5df341207481cce806dd75db1a9df66cdb339cb31cd901a1620dcc74a ]
[ "$("$probe" "$statement" "$cert" terminal-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" terminal)" = 20 ]
for edit in 's/,1,/,0,/' 's/\],\[/],[0,/' 's/\],\[.*$/]]}/' 's/"arithmetic_classes"/"unknown"/' 's/,"prepared":true//'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" terminal)" = 0 ]
done
for edit in '$s/x0_i < /x0_i > /' '/(h40 :/s/t11_0 t12_0/t12_0 t11_0/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" terminal-inner)" = 0 ]
done
echo 'Paired scales, quotient order and terminal slice matrices passed previous-profile and mutation checks.'

statement=$fixtures/component-product-statement
cert=$fixtures/component-product-certificate
[ "$(sha "$statement")" = 6eb0ca23457de7c3370ecc2a0ce4adf6f2a3256e8405c94adec7cd41ffed502a ]
[ "$(sha "$cert")" = 6cbd1342688d315d55b8094f1a7feb29d261cbda87a2ce815eac04cb11f57dad ]
[ "$("$probe" "$statement" "$cert" component-product-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" component-product)" = 21 ]
for edit in 's/\],\[/],[0,/' 's/\],\[.*$/]]}/' 's/"components":\["/"components":["unknown","/' 's/,"profile"/,"prepared":true,"profile"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" component-product)" = 0 ]
done
for edit in '$s/ ≤ / > /' '$s/18446744073709551615/0/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" component-product-inner)" = 0 ]
done

statement=$fixtures/component-scale-statement
cert=$fixtures/component-scale-certificate
[ "$(sha "$statement")" = 7e9d1757d7b1bad7390aab7566b7d87bdda77985d64dc2be481aee506a6913d6 ]
[ "$(sha "$cert")" = 6cffe6aeb7f4fa936047ef7f68e52b3d18d4bfda16c65dde31c89d84bb14c58a ]
[ "$("$probe" "$statement" "$cert" component-scale-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" component-scale)" = 21 ]
for edit in 's/\],\[/],[0,/' 's/\],\[.*$/]]}/' 's/"components":\["/"components":["unknown","/' 's/,"profile"/,"prepared":true,"profile"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" component-scale)" = 0 ]
done
for edit in '$s/ ≤ / > /' '$s/18446744073709551615/0/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" component-scale-inner)" = 0 ]
done

statement=$fixtures/component-sub-statement
cert=$fixtures/component-sub-certificate
[ "$(sha "$statement")" = d84b0decb4a48c56a469b96f5bc9db45d85e3a681f54c16e34f63d52e6e961c2 ]
[ "$(sha "$cert")" = 64a177d158ac4ceee2131af9e0d4208f4db14bda2cab68701370f89df5c8bb86 ]
[ "$("$probe" "$statement" "$cert" component-sub-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" component-sub)" = 21 ]
for edit in 's/\],\[/],[0,/' 's/\],\[.*$/]]}/' 's/"components":\["/"components":["unknown","/' 's/,"profile"/,"prepared":true,"profile"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" component-sub)" = 0 ]
done
for edit in '$s/ ≤ / > /' '$s/18446744073709551615/0/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" component-sub-inner)" = 0 ]
done

statement=$fixtures/component-ranges-statement
cert=$fixtures/component-ranges-certificate
[ "$(sha "$statement")" = 1a976b5a2e963064cdfec4dae774cdc5f8aaab4929a3e9a5ca0d0aa6e6c880fa ]
[ "$(sha "$cert")" = 75ea5b5343f47ea55ef81079df1b24ebdd600444dc2cb5292ce75e800eb67408 ]
[ "$("$probe" "$statement" "$cert" component-ranges-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" component-ranges)" = 21 ]
for edit in 's/\],\[/],[0,/' 's/\],\[.*$/]]}/' 's/"components":\["/"components":["unknown","/' 's/,"profile"/,"prepared":true,"profile"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" component-ranges)" = 0 ]
done
for edit in 's/= (65535 : Int)/= (65534 : Int)/' 's/w0 < /w0 > /'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" component-ranges-inner)" = 0 ]
done

statement=$fixtures/component-lists-statement
cert=$fixtures/component-lists-certificate
[ "$(sha "$statement")" = 9f73b009d3f18d3c1001ecf17f63d0f5cbd51c422eb41674f0ed629bc2e45e42 ]
[ "$(sha "$cert")" = 4a0b8497a0112d6a7d06ca52d92446457c3627fc444d87792f63c0adb35cb52c ]
[ "$("$probe" "$statement" "$cert" component-lists-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" component-lists)" = 21 ]
for edit in 's/\],\[/],[0,/' 's/\],\[.*$/]]}/' 's/"components":\["/"components":["unknown","/' 's/,"profile"/,"prepared":true,"profile"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" component-lists)" = 0 ]
done
for edit in 's/= (65535 : Int)/= (65534 : Int)/' 's/w0 < /w0 > /'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" component-lists-inner)" = 0 ]
done

statement=$fixtures/component-abstract-statement
cert=$fixtures/component-abstract-certificate
[ "$(sha "$statement")" = e47411eb2b0a09c1172eb7fc3c4e08384f346cf35741205b9b08c18173908cfb ]
[ "$(sha "$cert")" = 5f31ee601ad1346544a5a1994be2c9a49d8a05b15cf8fa7f749b4bb158e6f067 ]
[ "$("$probe" "$statement" "$cert" component-abstract-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" component-abstract)" = 21 ]
for edit in 's/\],\[/],[0,/' 's/\],\[.*$/]]}/' 's/"components":\["/"components":["unknown","/' 's/,"profile"/,"prepared":true,"profile"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" component-abstract)" = 0 ]
done
for edit in '$s/ ≤ / > /' '$s/18446744073709551615/0/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" component-abstract-inner)" = 0 ]
done
echo 'Mixed comparisons and closed range components passed previous-profile and mutation checks.'

statement=$fixtures/control-sparse-statement
cert=$fixtures/control-sparse-certificate
[ "$(sha "$statement")" = 3f3749d27553cace43d1c79ce2983ab3e408a07eed2c4a36c07ff2a08829e693 ]
[ "$(sha "$cert")" = e65551174532ad0947440e96cd828d31af1024fd4a62eaa9a617053ae7fd0386 ]
[ "$("$probe" "$statement" "$cert" control-sparse-old)" = 1 ]
[ "$("$probe" "$statement" "$cert" control-sparse)" = 22 ]
for edit in 's/"weights":\[\[/"weights":[[0,/' 's/"weights":\[.*/"weights":[[0]]}/' 's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" control-sparse)" = 0 ]
done
for edit in '$s/^  .*/  (1 : Int) < (0 : Int)/' '$s/^  .*/  (1 : Int) ≤ (0 : Int)/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" control-sparse-inner)" = 0 ]
done

statement=$fixtures/control-pair-statement
cert=$fixtures/control-pair-certificate
[ "$(sha "$statement")" = 6da2515d2109d9795cc29e02b41be9cb758df7662fc8c6e948839ec773559a76 ]
[ "$(sha "$cert")" = 19be967238fdf73444dba897587cb3861ff1c12f6becadba7eb08f55f67b37f5 ]
[ "$("$probe" "$statement" "$cert" control-pair-old)" = 1 ]
[ "$("$probe" "$statement" "$cert" control-pair)" = 22 ]
for edit in 's/"weights":\[\[/"weights":[[0,/' 's/"weights":\[.*/"weights":[[0]]}/' 's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" control-pair)" = 0 ]
done
for edit in '$s/^  .*/  (1 : Int) < (0 : Int)/' '$s/^  .*/  (1 : Int) ≤ (0 : Int)/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" control-pair-inner)" = 0 ]
done

statement=$fixtures/mask-statement
cert=$fixtures/mask-certificate
[ "$(sha "$statement")" = 6f84c293177337d22e581f77e9e27d2844dacb67050b410d053f54f2c416947e ]
[ "$(sha "$cert")" = 856bba791b7763786ee2bf7254e4cededae5594588d2f0648f7ac1c09a7fe623 ]
[ "$("$probe" "$statement" "$cert" mask-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" mask)" = 20 ]
[ "$("$probe" "$statement" "$cert" mask-inner)" = 20 ]
for edit in 's/\[\[1,/[[0,/' 's/\[1\],\[1,/[1],[0,/' 's/\[1\],\[1\],/[0],[1],/' \
    's/,\[1\]\]}$/]}/' 's/\]\]}$/],[1]]}/' 's/,\[1\]\]}$/,[0]]}/' \
    's/"arithmetic_classes"/"prepared_arithmetic_classes"/' 's/linear\/4/linear\/3/' \
    's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" mask)" = 0 ]
done
# Reach the arithmetic checker even when the conclusion has been changed.
for edit in '$s/x0_first ≤ x0_last/x0_first < x0_first/' '$s/x0_first ≤ x0_last/x0_last < x0_first/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" mask-inner)" = 0 ]
done
echo 'Checked seven mask branches, ten altered receipts and two false conclusions.'

statement=$fixtures/measure-statement
cert=$fixtures/measure-certificate
[ "$(sha "$statement")" = 615646e5c44ceb02bfde3338e106f1215d31f5db09317a0ad0cf6f3f71ae78fe ]
[ "$(sha "$cert")" = fe82ab418594ed0b89ba959eb383a2d9fcd6886eeb5b0ba659459e5685e29e52 ]
[ "$("$probe" "$statement" "$cert" measure-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" measure)" = 21 ]
[ "$("$probe" "$statement" "$cert" measure-inner)" = 21 ]
for edit in 's/"sparse","grounded"/"grounded","sparse"/' 's/,"grounded"//' \
    's/"grounded"/"grounded","sparse"/' 's/"components","weights"/"case_components","weights"/' \
    's/\[1,0,0,0,1\]/[0,0,0,0,0]/' 's/\[1,0,0,0,1\],//' \
    's/,1\]\]}$/,0]]}/' 's/\]\]}$/],[1]]}/' 's/,"id":"/,"id":"other_/' \
    's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" measure)" = 0 ]
done
# Bypass only the statement digest in this test so that the two false
# assertions actually reach the arithmetic checker with the same weights.
for edit in '$s/x2_p/x1_p/' '$s/(0 : Int)/(18446744073709551615 : Int)/' 's/(h207 : x2_p = t59_0)/(h207 : x2_p = x1_p)/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" measure-inner)" = 0 ]
done
echo 'Checked both measure components, ten changes to the receipt and three changed propositions.'

statement=$fixtures/thin-overflow-statement
cert=$fixtures/thin-overflow-certificate
[ "$(sha "$statement")" = 665d7e85b4c86112e2b039395d10ad1bd7a335c97a747083895145ffe529b20f ]
[ "$(sha "$cert")" = 80759b29dd6018e23d45f3777aecbb141118f9e0aa36b4b1538d1ecb585e1e30 ]
[ "$("$probe" "$statement" "$cert" thin-overflow-old)" -lt 2 ]
[ "$("$probe" "$statement" "$cert" thin-overflow)" = 29 ]
for edit in 's/"weights":\[\[/"weights":[[0,/' 's/"weights":\[.*/"weights":[[0]]}/' 's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" thin-overflow)" = 0 ]
done
printf '%s' "$(sed '$s/18446744073709551615/0/' "$statement")" > "$work/changed"
if cmp -s "$statement" "$work/changed"; then exit 1; fi
[ "$("$probe" "$work/changed" "$cert" thin-overflow-inner)" -lt 2 ]

statement=$fixtures/capacity-slice-statement
cert=$fixtures/capacity-slice-certificate
[ "$(sha "$statement")" = 5ed385548e60936d2e709e8e6a5dd3f196202be9cebc2862e06be1a59b89dea3 ]
[ "$(sha "$cert")" = 35e59592774d9fcfde3674b918c1223cd745b6f1d77ed46086e50d25b0897a9f ]
[ "$("$probe" "$statement" "$cert" capacity-slice-old)" -lt 2 ]
[ "$("$probe" "$statement" "$cert" capacity-slice)" = 23 ]
printf '%s' "$(sed 's/\[\[1\]\]/[[2]]/' "$cert")" > "$work/doubled"
[ "$("$probe" "$statement" "$work/doubled" capacity-slice)" = 23 ]
for edit in 's/\[\[1\]\]/[[0]]/' 's/\[\[1\]\]/[[1,1]]/' 's/\[\[1\]\]/[[1],[1]]/' 's/"id":"/"id":"other_/' 's/"goal":"sha256:/&f/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" capacity-slice)" = 0 ]
done
for edit in '$s/≤/</' '/(h40 :/s/cr20 = true/cr20 = false/' '$s/t10_0/(t10_0 + (1 : Int))/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" capacity-slice-inner)" -lt 2 ]
done

statement=$fixtures/guarded-push-statement
cert=$fixtures/guarded-push-certificate
[ "$(sha "$statement")" = ba038ddf887db272fd39745e95a3230f790d26775bc52a023dcccb079bf25af7 ]
[ "$(sha "$cert")" = 3a45d8f96d1852d7cdf8ae4b870a54a7d0950073a77ed5bf5597795e1a2e1e3c ]
[ "$("$probe" "$statement" "$cert" guarded-push-old)" -lt 2 ]
[ "$("$probe" "$statement" "$cert" guarded-push)" = 23 ]
printf '%s' "$(sed 's/\[\[1\]\]/[[2]]/' "$cert")" > "$work/doubled"
[ "$("$probe" "$statement" "$work/doubled" guarded-push)" = 0 ]
for edit in 's/\[\[1\]\]/[[0]]/' 's/\[\[1\]\]/[[1,1]]/' 's/\[\[1\]\]/[[1],[1]]/' 's/"id":"/"id":"other_/' 's/"goal":"sha256:/&f/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" guarded-push)" = 0 ]
done
for edit in '$s/(1 : Int)/(2 : Int)/' '$s/16777216/16777215/' '/(h16 :/s/x0_ok = true/x0_ok = false/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" guarded-push-inner)" -lt 2 ]
done

statement=$fixtures/scaled-case-statement
cert=$fixtures/scaled-case-certificate
[ "$(sha "$statement")" = f1f0b1cc93ed042247b9dedc991820fcfc317fd1251421131e0dc4b7729a8a11 ]
[ "$(sha "$cert")" = de822b0a7bc31909991118c3b40d71dfd2a162760420b14f143de1ea46009900 ]
[ "$("$probe" "$statement" "$cert" scaled-case-old)" -lt 2 ]
[ "$("$probe" "$statement" "$cert" scaled-case)" = 17 ]
# Check both selectors, both constant leaves and a nonconstant leaf.
for edit in 's/,1,/,0,/' 's/\[\[0,/[[0,0,/' 's/\[\[0,/[[/' 's/\[1\],\[1\]/[0],[1]/' \
    's/\[1\],\[1\]/[1],[0]/' 's/"bounds"/"congruence"/' 's/"arithmetic_classes"/"bounds"/' \
    's/"profile":/"prepared":true,"profile":/' 's/"id":"/"id":"bad_/' 's/"goal":"sha256:/&f/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" scaled-case)" -lt 2 ]
done
# Bypass the outer digest here to exercise the calculation itself.
for edit in '/(h37 : /s/false/true/' '/(h265 : /s/3 : Int/4 : Int/' '/(h304 : /s/2 : Int/3 : Int/' \
    '$s/x8_nodes/x0_graph/' '$s/</≥/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" scaled-case-inner)" -lt 2 ]
done

statement=$fixtures/control-product-statement
cert=$fixtures/control-product-certificate
[ "$(sha "$statement")" = d63b2f4c31cac3a34746e2f140d472cbd61725340cbc64024daeecc3c210df3a ]
[ "$(sha "$cert")" = da4911f27299602d557b5ddaf09751c256d7f26b92ef8ff4a2e1ae4f66104fc8 ]
[ "$("$probe" "$statement" "$cert" control-product-old)" -lt 2 ]
[ "$("$probe" "$statement" "$cert" control-product)" = 22 ]
# Change an active multiplier, the first and last dimensions, the
# prepared flag, the selector and its exact binding.
for edit in 's/,1,/,0,/' 's/\[\[0,/[[0,0,/' 's/\[\[0,/[[/' 's/,0\]\]}/,1]]}/' \
    's/"prepared":true,//' 's@-big-integers/1@@' 's/"lifted_products"/"bounds"/' 's/"control"/"components"/' \
    's/"id":"/"id":"bad_/' 's/"goal":"sha256:/&f/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" control-product)" -lt 2 ]
done
for edit in '/(h187 : /s/x0_u/x0_v/g' '/(h194 : /s/0 : Int/1 : Int/' '/(h470 : /s/t144_1/t144_0/' \
    '/(h475 : /s@/ x0_v@/ x0_u@' '/(h477 : /s/x0_u/x0_v/' '/(h480 : /s/t147_1/t147_0/' \
    '/(h482 : /s/false/true/g' '/(h485 : /s/true/false/' '$s/x0_v/x0_u/g' '$s/18446744073709551615/1/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" control-product-inner)" -lt 2 ]
done

statement=$fixtures/guarded-product-statement
cert=$fixtures/guarded-product-certificate
[ "$(sha "$statement")" = 72067bb81d9bd716777e3bb8ba8cd1d828d1210ff903f38e1d505e20c8c9cb3d ]
[ "$(sha "$cert")" = 5bf28ce5dc85e6e57fabd092003bf93efeaf531ad1e0a189cf8a35577d7ba4ba ]
[ "$("$probe" "$statement" "$cert" guarded-product-old)" -lt 2 ]
[ "$("$probe" "$statement" "$cert" guarded-product)" = 5 ]
# Require each exact branch dimension and the original binding.
for edit in 's/\[\[1,/[[0,/' 's/\[\[1,/[[1,0,/' 's/\[\[1,/[[/' 's/,0\]\]}/,1]]}/' \
    's/"prepared":true,//' 's@-big-integers/1@@' 's/"id":"/"id":"bad_/' 's/"goal":"sha256:/&f/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" guarded-product)" -lt 2 ]
done
# Query the rule directly as well as the outer statement binding.
for edit in '/(h388 : /s@/ x0_k@/ x0_n@' '/(h390 : /s/x0_n/x0_k/' '/(h394 : /s/true/false/' \
    '/(h383 : /s/9223372036854775808/9223372036854775807/' '$s/x0_k/x0_n/g' '$s/18446744073709551615/10/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" guarded-product-inner)" -lt 2 ]
done

statement=$fixtures/bounded-subtraction-statement
cert=$fixtures/bounded-subtraction-certificate
[ "$(sha "$statement")" = ebc985562c8d1707be35f682626571cde83f5f9b3a0505e3a87c8b9dba17b309 ]
[ "$(sha "$cert")" = 14c9f9e8cb3185090d9728c82055de65fefd1cec5b45a6483a3115e15b1fb302 ]
[ "$("$probe" "$statement" "$cert" bounded-subtraction-old)" -lt 2 ]
[ "$("$probe" "$statement" "$cert" bounded-subtraction)" = 5 ]
printf '%s' "$(sed 's/\[\[1\]\]/[[2]]/' "$cert")" > "$work/doubled"
[ "$("$probe" "$statement" "$work/doubled" bounded-subtraction)" = 5 ]
for edit in 's/\[\[1\]\]/[[0]]/' 's/\[\[1\]\]/[[1,1]]/' 's/\[\[1\]\]/[[1],[1]]/' 's/"id":"/"id":"other_/' 's/"goal":"sha256:/&f/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" bounded-subtraction)" = 0 ]
done
for edit in '$s/(3 : Int)/(64 : Int)/g' '$s/18446744073709551615/8/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" bounded-subtraction-inner)" -lt 2 ]
done

statement=$fixtures/type-alternative-statement
cert=$fixtures/type-alternative-certificate
[ "$(sha "$statement")" = 1e354cb34103e3a34c60e51604cf89e13a4b57b34afc1dccf740a04d866c5d5b ]
[ "$(sha "$cert")" = 2dac3a2265bbfd536c5919ad01587a75c8ac28687487bf0104966e30d469b67d ]
[ "$("$probe" "$statement" "$cert" alternative-old)" -lt 2 ]
[ "$("$probe" "$statement" "$cert" alternative)" = 23 ]
for edit in 's/\[\[1\]\]/[[0]]/' 's/\[\[1\]\]/[[1,1]]/' 's/\[\[1\]\]/[[1],[1]]/' 's/"id":"/"id":"other_/' 's/"goal":"sha256:/&f/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" alternative)" = 0 ]
done
for edit in '$s/(100 : Int)/(101 : Int)/' '$s/(16777316 : Int)/(16777315 : Int)/' '/(h384 : /s/false/true/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" alternative-inner)" -lt 2 ]
done

statement=$fixtures/updated-length-statement
cert=$fixtures/updated-length-certificate
[ "$(sha "$statement")" = 693b6064af68053dbd11ee888673c7a4b4693156b269045b01e44966250c72b4 ]
[ "$(sha "$cert")" = 43269e075f7f95fd4f93ed8f6c1f6e1bf6fcb62a10af18cdf9c82cce8c487e93 ]
[ "$("$probe" "$statement" "$cert" updated-length-old)" -lt 2 ]
[ "$("$probe" "$statement" "$cert" updated-length)" = 13 ]
for edit in 's/"weights":\[\[/"weights":[[0,/' 's/"weights":\[.*/"weights":[[0]]}/' 's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" updated-length)" = 0 ]
done
printf '%s' "$(sed '/(h120 : /s/(3 : Int)/(4 : Int)/' "$statement")" > "$work/changed"
if cmp -s "$statement" "$work/changed"; then exit 1; fi
[ "$("$probe" "$work/changed" "$cert" updated-length-inner)" -lt 2 ]

statement=$fixtures/joined-reads-statement
cert=$fixtures/joined-reads-certificate
[ "$(sha "$statement")" = 803db42776be39d438dc6f75aa6685bd833dadba49e238b66d2f9dfe41fdf76d ]
[ "$(sha "$cert")" = 5ca1aa80efa31245845df96258c83a47fb416b3b6b19aaeb0dd2ffb4391ce56b ]
[ "$("$probe" "$statement" "$cert" joined-reads-old)" -lt 2 ]
[ "$("$probe" "$statement" "$cert" joined-reads)" = 14 ]
for edit in 's/"weights":\[\[/"weights":[[0,/' 's/"weights":\[.*/"weights":[[0]]}/' 's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" joined-reads)" = 0 ]
done
printf '%s' "$(sed '$s/18446744073709551615/18446744073709551614/' "$statement")" > "$work/changed"
if cmp -s "$statement" "$work/changed"; then exit 1; fi
[ "$("$probe" "$work/changed" "$cert" joined-reads-inner)" -lt 2 ]

statement=$fixtures/masked-sum-statement
cert=$fixtures/masked-sum-certificate
[ "$(sha "$statement")" = 42cbe24b968daf38e2e4cdbb741834d9dc57004a530769de66ff081fbe65db8a ]
[ "$(sha "$cert")" = 66330f580c3d935e377a71eb39bba8676bfa7b02c9df63dae9390160cbe9af9a ]
[ "$("$probe" "$statement" "$cert" masked-sum-old)" -lt 2 ]
[ "$("$probe" "$statement" "$cert" masked-sum)" = 14 ]
for edit in 's/"weights":\[\[/"weights":[[0,/' 's/"weights":\[.*/"weights":[[0]]}/' 's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" masked-sum)" = 0 ]
done
printf '%s' "$(sed '$s/18446744073709551615/8589934589/' "$statement")" > "$work/changed"
if cmp -s "$statement" "$work/changed"; then exit 1; fi
[ "$("$probe" "$work/changed" "$cert" masked-sum-inner)" -lt 2 ]

statement=$fixtures/masked-index-statement
cert=$fixtures/masked-index-certificate
[ "$(sha "$statement")" = 6fd00cef96c2432cf8940cc8d9afd4dc09ed36b969cbd10d9edb7cc1e7f2d1ab ]
[ "$(sha "$cert")" = 690494d42d46c7ef7523b1aff6279bf968bfe786048fc10a85f3972e9eb29075 ]
[ "$("$probe" "$statement" "$cert" masked-index-old)" -lt 2 ]
[ "$("$probe" "$statement" "$cert" masked-index)" = 14 ]
for edit in 's/"weights":\[\[/"weights":[[0,/' 's/"weights":\[.*/"weights":[[0]]}/' 's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" masked-index)" = 0 ]
done
printf '%s' "$(sed '$s/(Makoto.Seq.len x1_sum)/(0 : Int)/' "$statement")" > "$work/changed"
if cmp -s "$statement" "$work/changed"; then exit 1; fi
[ "$("$probe" "$work/changed" "$cert" masked-index-inner)" -lt 2 ]

statement=$fixtures/masked-branches-statement
cert=$fixtures/masked-branches-certificate
[ "$(sha "$statement")" = 6182be89b7adb7d419f026c37080039ff8448c61ba3e2aca45de3d73803e59b2 ]
[ "$(sha "$cert")" = baaed7e7409719cc899fa3a28a87599f46ba065a4d0142856b97634496a0aef0 ]
[ "$("$probe" "$statement" "$cert" masked-branches-old)" -lt 2 ]
[ "$("$probe" "$statement" "$cert" masked-branches)" = 14 ]
for edit in 's/"weights":\[\[/"weights":[[0,/' 's/"weights":\[.*/"weights":[[0]]}/' 's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" masked-branches)" = 0 ]
done
printf '%s' "$(sed '$s/(Makoto.Seq.len x1_rows)/(0 : Int)/' "$statement")" > "$work/changed"
if cmp -s "$statement" "$work/changed"; then exit 1; fi
[ "$("$probe" "$work/changed" "$cert" masked-branches-inner)" -lt 2 ]

statement=$fixtures/bounded-read-statement
cert=$fixtures/bounded-read-certificate
[ "$(sha "$statement")" = 21fc5c94e415806d31ea465fa4def972de9d9d60b5aa8fe9f1d226b3dbc98c1c ]
[ "$(sha "$cert")" = 28b8fd5e60b0b4095cd8e0d11a6a8f6e00f8015acbdc8a5bddce794a4f959a46 ]
[ "$("$probe" "$statement" "$cert" bounded-read-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" bounded-read)" = 13 ]
for edit in 's/"weights":\[\[/"weights":[[0,/' 's/"weights":\[.*/"weights":[[0]]}/' 's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" bounded-read)" = 0 ]
done
printf '%s' "$(sed '$s/4294967295/4294967294/' "$statement")" > "$work/changed"
if cmp -s "$statement" "$work/changed"; then exit 1; fi
[ "$("$probe" "$work/changed" "$cert" bounded-read-inner)" = 0 ]

statement=$fixtures/selected-consequent-statement
cert=$fixtures/selected-consequent-certificate
[ "$(sha "$statement")" = 3118b93db4010d48fb67613e30c0c015d127ca8f4b863c146508a0977e8aaa8b ]
[ "$(sha "$cert")" = ed8be46b2cb12e6b662a0044d092cb06a52569507d4599694d2ea8f3d6cb2056 ]
[ "$("$probe" "$statement" "$cert" selected-consequent-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" selected-consequent)" = 15 ]
for edit in 's/"weights":\[\[/"weights":[[0,/' 's/"weights":\[.*/"weights":[[0]]}/' 's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" selected-consequent)" = 0 ]
done
printf '%s' "$(sed '$s/(65 : Int)/(64 : Int)/' "$statement")" > "$work/changed"
if cmp -s "$statement" "$work/changed"; then exit 1; fi
[ "$("$probe" "$work/changed" "$cert" selected-consequent-inner)" = 0 ]

statement=$fixtures/word-carry-statement
cert=$fixtures/word-carry-certificate
[ "$(sha "$statement")" = 11d986c55797dfec056e5535705862ad992a1e2e7ab5b15ac812e816d7f1d52b ]
[ "$(sha "$cert")" = 67bbabce32cd46e91cec23d3351fd166b15d117507ba1ac48a70c836a59d79dc ]
[ "$("$probe" "$statement" "$cert" word-carry-old)" = 1 ]
[ "$("$probe" "$statement" "$cert" word-carry)" = 15 ]
for edit in 's/"weights":\[\[/"weights":[[0,/' 's/"weights":\[.*/"weights":[[0]]}/' 's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" word-carry)" = 0 ]
done
printf '%s' "$(sed '$s/≤ (9 : Int)/≤ (0 : Int)/' "$statement")" > "$work/changed"
if cmp -s "$statement" "$work/changed"; then exit 1; fi
[ "$("$probe" "$work/changed" "$cert" word-carry-inner)" = 0 ]

statement=$fixtures/word-add-statement
cert=$fixtures/word-add-certificate
[ "$(sha "$statement")" = aa34555cebc17359c87b6c380fc92cf92e95c2ac5961c354c48c294e70fec757 ]
[ "$(sha "$cert")" = 5f83d4c3357bcaa7217923e154a15c7178ca5e00ced527e5385fdc33eb671967 ]
[ "$("$probe" "$statement" "$cert" word-add-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" word-add)" = 15 ]
for edit in 's/"weights":\[\[/"weights":[[0,/' 's/"weights":\[.*/"weights":[[0]]}/' 's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" word-add)" = 0 ]
done
printf '%s' "$(sed '$s/18446744073709551615/0/' "$statement")" > "$work/changed"
if cmp -s "$statement" "$work/changed"; then exit 1; fi
[ "$("$probe" "$work/changed" "$cert" word-add-inner)" = 0 ]

statement=$fixtures/scaled-limit-statement
cert=$fixtures/scaled-limit-certificate
[ "$(sha "$statement")" = 0429cf8f9c7efdb44514a01dc9b079052b4683f1763ceec746e6552b6d1855a9 ]
[ "$(sha "$cert")" = 6d0c0132235a498df4baa1e9c47d0e9b917e9759a8e41fe24d8f5255ec5b4b01 ]
[ "$("$probe" "$statement" "$cert" scaled-limit-old)" = 1 ]
[ "$("$probe" "$statement" "$cert" scaled-limit)" = 13 ]
for edit in 's/"weights":\[\[/"weights":[[0,/' 's/"weights":\[.*/"weights":[[0]]}/' 's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" scaled-limit)" = 0 ]
done
printf '%s' "$(sed '$s/(4 : Int)/(18446744073709551615 : Int)/g' "$statement")" > "$work/changed"
if cmp -s "$statement" "$work/changed"; then exit 1; fi
[ "$("$probe" "$work/changed" "$cert" scaled-limit-inner)" = 0 ]

statement=$fixtures/divided-index-statement
cert=$fixtures/divided-index-certificate
[ "$(sha "$statement")" = bd286c0dc639e56c81625a23cd9f20e19352bb16a863f4ceedc21f7a63b4e43d ]
[ "$(sha "$cert")" = 44a75b72e33174c47ccbfc566e4a5c5f4319849badf67b679ddff9779b49b1ec ]
[ "$("$probe" "$statement" "$cert" divided-index-old)" = 1 ]
[ "$("$probe" "$statement" "$cert" divided-index)" = 13 ]
for edit in 's/"weights":\[\[/"weights":[[0,/' 's/"weights":\[.*/"weights":[[0]]}/' 's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" divided-index)" = 0 ]
done
printf '%s' "$(sed '$s/(Makoto.Seq.len x1_link)/(0 : Int)/' "$statement")" > "$work/changed"
if cmp -s "$statement" "$work/changed"; then exit 1; fi
[ "$("$probe" "$work/changed" "$cert" divided-index-inner)" = 0 ]

statement=$fixtures/expanded-quotient-statement
cert=$fixtures/expanded-quotient-certificate
[ "$(sha "$statement")" = aa1d9041a5ba6e273765a646b7975f0494d0656cefef8f32be9d88a2753f7fef ]
[ "$(sha "$cert")" = 58447c7c3f4294532f381e86471172cda2aa0f21d9255af9169546353b51e86b ]
[ "$("$probe" "$statement" "$cert" expanded-quotient-old)" = 1 ]
[ "$("$probe" "$statement" "$cert" expanded-quotient)" = 24 ]
for edit in 's/"weights":\[\[/"weights":[[0,/' 's/"weights":\[.*/"weights":[[0]]}/' 's/,"profile"/,"prepared":true,"profile"/' 's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" expanded-quotient)" = 0 ]
done
# At x = 65531 the result is 10925. Weakening the antecedent or
# decreasing the bound by one each allows a real counterexample.
for edit in 's/65532/65533/' 's/10926/10925/' 's|/ (6 : Int)|/ (5 : Int)|' 's|/ (6 : Int)|/ (0 : Int)|' 's|/ (6 : Int)|/ (-6 : Int)|' 's|/ (6 : Int)|/ x0_i|' 's|t1_0 + (4 : Int)|t1_0 + (x0_i / (6 : Int))|'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" expanded-quotient-inner)" = 0 ]
done

statement=$fixtures/array-reads-statement
cert=$fixtures/array-reads-certificate
[ "$(sha "$statement")" = d8169f7dc38ef000421eaabc95373c8d8b0f3469cf0dfc13d5ab40fa87c26f2d ]
[ "$(sha "$cert")" = 47eda19b04c93ba268e93ec8af70c07d42b283a325c2be8d33a76c52ede77fa3 ]
[ "$("$probe" "$statement" "$cert" array-reads-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" array-reads)" = 12 ]
for edit in 's/"weights":\[\[/"weights":[[0,/' 's/"weights":\[.*/"weights":[[0]]}/' 's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" array-reads)" = 0 ]
done
for edit in '$s/^  .* ∧ /  ((1 : Int) ≤ (0 : Int)) ∧ /' '$s/ ∧ .*$/ ∧ ((1 : Int) ≤ (0 : Int))/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" array-reads-inner)" = 0 ]
done

statement=$fixtures/array-guards-statement
cert=$fixtures/array-guards-certificate
[ "$(sha "$statement")" = ead951947902a9733732731d1d720708d41acdba23000cd33080b911421fc03e ]
[ "$(sha "$cert")" = 8b8b7fc7eb33b745597cabd4d33c4affa429b286dc78483b87f2556ef833fd0d ]
[ "$("$probe" "$statement" "$cert" array-guards-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" array-guards)" = 12 ]
for edit in 's/"weights":\[\[/"weights":[[0,/' 's/"weights":\[.*/"weights":[[0]]}/' 's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" array-guards)" = 0 ]
done
for edit in '$s/^  .* ∧ /  ((1 : Int) ≤ (0 : Int)) ∧ /' '$s/ ∧ .*$/ ∧ ((1 : Int) ≤ (0 : Int))/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" array-guards-inner)" = 0 ]
done

statement=$fixtures/array-slices-statement
cert=$fixtures/array-slices-certificate
[ "$(sha "$statement")" = 7dcc3e5092df9bbc609fbdbce779d2fd762b9b1e114f66ffeb52f7915ba3cbce ]
[ "$(sha "$cert")" = 7d0072401116cfd6ee8ba3d742fd404c55e01b7e6decf6a2609fe3ff91e0885a ]
[ "$("$probe" "$statement" "$cert" array-slices-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" array-slices)" = 12 ]
for edit in 's/"weights":\[\[/"weights":[[0,/' 's/"weights":\[.*/"weights":[[0]]}/' 's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" array-slices)" = 0 ]
done
for edit in '$s/^  .* ∧ /  ((1 : Int) ≤ (0 : Int)) ∧ /' '$s/ ∧ .*$/ ∧ ((1 : Int) ≤ (0 : Int))/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" array-slices-inner)" = 0 ]
done

statement=$fixtures/control-encoding-statement
cert=$fixtures/control-encoding-certificate
[ "$(sha "$statement")" = 27c2817d720eeda4f27c9a628dc2f68395d8af64a157667bd379287ea3239a2d ]
[ "$(sha "$cert")" = 20b086c1efde56170856845e6b043ac354a3ab41a1903c80ace123fe70962805 ]
[ "$("$probe" "$statement" "$cert" control-encoding-old)" = 1 ]
[ "$("$probe" "$statement" "$cert" control-encoding)" = 22 ]
# This pair has a canonical envelope but no interpretation. A complete
# verifier must refuse it, as it refuses the old profile above.
printf '%s' "$(sed 's|concrete_encodings|arithmetic_classes|' "$cert")" > "$work/changed"
if cmp -s "$cert" "$work/changed"; then exit 1; fi
[ "$("$probe" "$statement" "$work/changed" control-encoding)" = 1 ]
for edit in 's/"weights":\[\[/"weights":[[0,/' 's/"weights":\[.*/"weights":[[0]]}/' 's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/' 's|,\[1\]\]}$|,[0]]}|' 's|concrete_encodings","bounds|bounds","arithmetic_classes|'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" control-encoding)" = 0 ]
done
for edit in '$s/^  ((0 : Int) ≤ (x0_hi - (1 : Int)))/  ((1 : Int) ≤ (0 : Int))/' '$s/∧ ((x0_hi - (1 : Int)) ≤ (18446744073709551615 : Int))/∧ ((1 : Int) ≤ (0 : Int))/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" control-encoding-inner)" = 0 ]
done

statement=$fixtures/control-order-statement
cert=$fixtures/control-order-certificate
[ "$(sha "$statement")" = dc0b65d801e0c4c14d996bb0bbb024f63f9999e66ba07c15408f2d5edeee8cfd ]
[ "$(sha "$cert")" = 9c10b06671fee081bbd41a9d7847b374c4f99c61d59c3f2d6e1e7a6d0cc9a39a ]
[ "$("$probe" "$statement" "$cert" control-order-old)" = 1 ]
[ "$("$probe" "$statement" "$cert" control-order)" = 22 ]
for edit in 's/"weights":\[\[/"weights":[[0,/' 's/"weights":\[.*/"weights":[[0]]}/' 's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" control-order)" = 0 ]
done
for edit in '$s/^  .*/  (1 : Int) < (0 : Int)/' '$s/^  .*/  (1 : Int) ≤ (0 : Int)/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" control-order-inner)" = 0 ]
done

statement=$fixtures/control-bounds-statement
cert=$fixtures/control-bounds-certificate
[ "$(sha "$statement")" = be056481bf1219aa9aa7271f6c0dcf29af57a859f2388b123a313cae4b10e3a4 ]
[ "$(sha "$cert")" = 24871cbf5edb1c35fb473b14f66efd607eb328552fcd268d5f1443ef45182894 ]
[ "$("$probe" "$statement" "$cert" control-bounds-old)" = 1 ]
[ "$("$probe" "$statement" "$cert" control-bounds)" = 22 ]
for edit in 's/"weights":\[\[/"weights":[[0,/' 's/"weights":\[.*/"weights":[[0]]}/' 's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" control-bounds)" = 0 ]
done
for edit in '$s/^  .*/  (1 : Int) < (0 : Int)/' '$s/^  .*/  (1 : Int) ≤ (0 : Int)/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" control-bounds-inner)" = 0 ]
done

statement=$fixtures/control-classes-statement
cert=$fixtures/control-classes-certificate
[ "$(sha "$statement")" = 52f5ecb3bce3df8218bec2af5bae09ecb9408587884eee9972d40d1f3d0d47f9 ]
[ "$(sha "$cert")" = 9c6a57b38584ba6bba0a8d6939c1dbe3394f75d68e62d4d48e71c3b735aaf1c6 ]
[ "$("$probe" "$statement" "$cert" control-classes-old)" = 1 ]
[ "$("$probe" "$statement" "$cert" control-classes)" = 22 ]
for edit in 's/"weights":\[\[/"weights":[[0,/' 's/"weights":\[.*/"weights":[[0]]}/' 's/,"id":"/,"id":"other_/' 's/"goal":"sha256:[^"]*"/"goal":"sha256:invalid"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" control-classes)" = 0 ]
done
for edit in '$s/^  .*/  (1 : Int) < (0 : Int)/' '$s/^  .*/  (1 : Int) ≤ (0 : Int)/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" control-classes-inner)" = 0 ]
done

statement=$fixtures/root-orders-statement
cert=$fixtures/root-orders-certificate
[ "$(sha "$statement")" = de2c6447c13d0234bbb815fc380aaf62eb7dcddd1bad10e15e66ab798bd56b43 ]
[ "$(sha "$cert")" = 59814178b3a0cd260387bc084eb3cfbe1fd84fa8a26f9f7cb118f4da492585ed ]
[ "$("$probe" "$statement" "$cert" root-orders-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" root-orders)" = 11 ]
for edit in 's/\],\[/],[0,/' 's/\],\[.*$/]]}/' 's/"premise":[0-9][0-9]*/"premise":1024/' 's/"by":"[^"]*"/"by":"unknown"/' 's/"steps":\[/"steps":["intro",/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" root-orders)" = 0 ]
done
# Kind 1 decodes the prepared envelope without granting replay.
printf '%s' "$(sed 's/,"profile"/,"prepared":true,"profile"/' "$cert")" > "$work/changed"
if cmp -s "$cert" "$work/changed"; then exit 1; fi
[ "$("$probe" "$statement" "$work/changed" root-orders)" = 1 ]
for edit in '$s/ < / > /' '/(h249 :/s/ ∨ / ∧ /'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" root-orders-inner)" = 0 ]
done

statement=$fixtures/root-length-statement
cert=$fixtures/root-length-certificate
[ "$(sha "$statement")" = e1170bcad2825a44b224838bb81f83891088fcd362ab11920827afec534dada6 ]
[ "$(sha "$cert")" = 6badd2bce1e7adc4c381c5f704ddcab051672ffdfe56b83ef66047a943f9767a ]
[ "$("$probe" "$statement" "$cert" root-length-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" root-length)" = 11 ]
for edit in 's/\],\[/],[0,/' 's/\],\[.*$/]]}/' 's/"premise":[0-9][0-9]*/"premise":1024/' 's/"by":"[^"]*"/"by":"unknown"/' 's/"steps":\[/"steps":["intro",/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" root-length)" = 0 ]
done
# Kind 1 decodes the prepared envelope without granting replay.
printf '%s' "$(sed 's/,"profile"/,"prepared":true,"profile"/' "$cert")" > "$work/changed"
if cmp -s "$cert" "$work/changed"; then exit 1; fi
[ "$("$probe" "$statement" "$work/changed" root-length)" = 1 ]
for edit in '$s/ < / > /' '/(h420 :/s/ ∨ / ∧ /'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" root-length-inner)" = 0 ]
done

statement=$fixtures/root-chain-statement
cert=$fixtures/root-chain-certificate
[ "$(sha "$statement")" = dfcf5eedf10d0ca14b2d2140b9b683a5d241f1edff726b9c924ecca620d9c807 ]
[ "$(sha "$cert")" = 93cc3e79ff81005c91df881994908ad4fb6f0598eaa35de765535373b526859d ]
[ "$("$probe" "$statement" "$cert" root-chain-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" root-chain)" = 11 ]
for edit in 's/\],\[/],[0,/' 's/\],\[.*$/]]}/' 's/"premise":[0-9][0-9]*/"premise":1024/' 's/"by":"[^"]*"/"by":"unknown"/' 's/"steps":\[/"steps":["intro",/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" root-chain)" = 0 ]
done
# Kind 1 decodes the prepared envelope without granting replay.
printf '%s' "$(sed 's/,"profile"/,"prepared":true,"profile"/' "$cert")" > "$work/changed"
if cmp -s "$cert" "$work/changed"; then exit 1; fi
[ "$("$probe" "$statement" "$work/changed" root-chain)" = 1 ]
for edit in '$s/ < / > /' '/(h251 :/s/ ∨ / ∧ /'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" root-chain-inner)" = 0 ]
done

statement=$fixtures/root-read-statement
cert=$fixtures/root-read-certificate
[ "$(sha "$statement")" = 6c263601c96c03f9904c8e9c9aa2175a210000143000f5553c253f17403f45fa ]
[ "$(sha "$cert")" = ea39ea2323cc7730851c1b68132dad8af0e9846e054b4a2eddaa6b4defe249b0 ]
[ "$("$probe" "$statement" "$cert" root-read-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" root-read)" = 11 ]
for edit in 's/\],\[/],[0,/' 's/\],\[.*$/]]}/' 's/"premise":[0-9][0-9]*/"premise":1024/' 's/"by":"[^"]*"/"by":"unknown"/' 's/"steps":\[/"steps":["intro",/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" root-read)" = 0 ]
done
# Kind 1 decodes the prepared envelope without granting replay.
printf '%s' "$(sed 's/,"profile"/,"prepared":true,"profile"/' "$cert")" > "$work/changed"
if cmp -s "$cert" "$work/changed"; then exit 1; fi
[ "$("$probe" "$statement" "$work/changed" root-read)" = 1 ]
for edit in '$s/ = / ≠ /' '/(h30 :/s/ ∨ / ∧ /'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" root-read-inner)" = 0 ]
done

statement=$fixtures/root-stored-statement
cert=$fixtures/root-stored-certificate
[ "$(sha "$statement")" = f44cf15afe3d1e9bf144c13878c236979d56a6dd274082a698a36ae43edbd154 ]
[ "$(sha "$cert")" = 8b2045f945e10f5748ec2b7e3e95e1c8c12bc6c431a8f24dc6f50bf89596d53f ]
[ "$("$probe" "$statement" "$cert" root-stored-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" root-stored)" = 11 ]
for edit in 's/\],\[/],[0,/' 's/\],\[.*$/]]}/' 's/"premise":[0-9][0-9]*/"premise":1024/' 's/"by":"[^"]*"/"by":"unknown"/' 's/"steps":\[/"steps":["intro",/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" root-stored)" = 0 ]
done
# Kind 1 decodes the prepared envelope without granting replay.
printf '%s' "$(sed 's/,"profile"/,"prepared":true,"profile"/' "$cert")" > "$work/changed"
if cmp -s "$cert" "$work/changed"; then exit 1; fi
[ "$("$probe" "$statement" "$work/changed" root-stored)" = 1 ]
for edit in '$s/ = / ≠ /' '/(h24 :/s/ ∨ / ∧ /'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" root-stored-inner)" = 0 ]
done

statement=$fixtures/root-alias-statement
cert=$fixtures/root-alias-certificate
[ "$(sha "$statement")" = 88b0fd01cfb297ba578e1b8f75876499e9cc390095da2c322302b7112f09f807 ]
[ "$(sha "$cert")" = b6b7d51403fa83c5bd21416ae7f02b6fb4fae05108a597e045f126390b1f5dcf ]
[ "$("$probe" "$statement" "$cert" root-alias-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" root-alias)" = 11 ]
for edit in 's/\],\[/],[0,/' 's/\],\[.*$/]]}/' 's/"premise":[0-9][0-9]*/"premise":1024/' 's/"by":"[^"]*"/"by":"unknown"/' 's/"steps":\[/"steps":["intro",/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" root-alias)" = 0 ]
done
# Kind 1 decodes the prepared envelope without granting replay.
printf '%s' "$(sed 's/,"profile"/,"prepared":true,"profile"/' "$cert")" > "$work/changed"
if cmp -s "$cert" "$work/changed"; then exit 1; fi
[ "$("$probe" "$statement" "$work/changed" root-alias)" = 1 ]
for edit in '$s/ = / ≠ /' '/(h61 :/s/ ∨ / ∧ /'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" root-alias-inner)" = 0 ]
done
echo 'Root premise trees passed previous-profile and mutation checks.'



# The 96 original premises do not trigger an initial selection.
# Check all 119 branches for the complete disjunctive postcondition.
statement=$fixtures/disjunction-statement
cert=$fixtures/disjunction-certificate
[ "$(sha "$statement")" = 8bfb42e46340c69f4dd278f9b5d4173726c107c070e1235c7a86ae78c13a9ff9 ]
[ "$(sha "$cert")" = 0a8847c1ac78c0592adce792826bdf47ed23385b37dd816c77e2c6c8f7f24085 ]
[ "$("$probe" "$statement" "$cert" disjunction-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" disjunction)" = 12 ]
for edit in 's/\[\[0,0,1,/[[0,0,0,/' 's/,1\]\]}$/,0]]}/' 's/\]\]}$/],[1]]}/' \
    's/,\[[0-9,]*\]\]}$/]}/' 's/result_type_in#/result_type_out#/' 's/"abstract"/"unknown"/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" disjunction)" = 0 ]
done
# An item of 100 now makes the computed code fall outside every
# advertised range. Also require the original statement digest.
for edit in '$s/(671092876777316 : Int)/(1900000099 : Int)/' 's/(1900000000 : Int)/(800000000000000 : Int)/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    [ "$("$probe" "$work/changed" "$cert" disjunction-inner)" = 0 ]
    rc=0
    "$probe" "$work/changed" "$cert" disjunction > "$work/out" || rc=$?
    [ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
done
echo 'Disjunctive observation replay passed on 119 branches, malformed evidence and changed ranges.'

# symbols::type_code_in#s25.postcondition.1
statement=$fixtures/slice-decimal-statement
cert=$fixtures/slice-decimal-certificate
[ "$(sha "$statement")" = 3a76ff9d5a8da5b6918372dacb57622c08dea1e64b4d5914602ddb4658df80d2 ]
[ "$(sha "$cert")" = 35ff6c1bd44825d61dfbf28806365f1b07fdd3a831224a9789bf5811e69b9306 ]
[ "$("$probe" "$statement" "$cert" slice-decimal-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" slice-decimal)" = 23 ]
for edit in 's/,"weights":.*/,"weights":[[0]]}/' 's/]]}/],[1]]}/' 's/"id":"/"id":"stale_/' 's/,"weights":.*/,"weights":[]}/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" slice-decimal)" = 0 ]
done
# The gap at 4.6e15 satisfies the branch guard in h34.
printf '%s' "$(sed '$s/(6600000000000000 : Int)/(4600000000000000 : Int)/g' "$statement")" > "$work/changed"
[ "$("$probe" "$work/changed" "$cert" slice-decimal-inner)" = 0 ]
rc=0
"$probe" "$work/changed" "$cert" slice-decimal > "$work/out" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1

# expr::release_arguments#s55.overflow.1
statement=$fixtures/slice-pair-statement
cert=$fixtures/slice-pair-certificate
[ "$(sha "$statement")" = 664c6ead0f5fc271624a4a9689d3cf4da7bb83c0fa667bf2dab26a7f0526a6ab ]
[ "$(sha "$cert")" = 9ba5d964b673bf17e7542663a4a2c6a5dcd945f2c9dcc38aea3d6834d7581839 ]
[ "$("$probe" "$statement" "$cert" slice-pair-old)" = 0 ]
[ "$("$probe" "$statement" "$cert" slice-pair)" = 23 ]
for edit in 's/,"weights":.*/,"weights":[[0]]}/' 's/]]}/],[1]]}/' 's/"id":"/"id":"stale_/' 's/,"weights":.*/,"weights":[]}/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" slice-pair)" = 0 ]
done

# symbols::@example131#d.example.2
statement=$fixtures/closed-scalar-statement
cert=$fixtures/closed-scalar-certificate
[ "$(sha "$statement")" = 0d6bd6a9ca97a9aad57f27e5cafb565bb45eb26e1c80d45d4f11d588c5a3244f ]
[ "$(sha "$cert")" = 162bdc572b4e2cac1f568fc975d78a82ba0b029699a8333b7f5f947075676c14 ]
[ "$("$probe" "$statement" "$cert" closed-scalar-old)" = 1 ]
[ "$("$probe" "$statement" "$cert" closed-scalar)" = 6 ]
for edit in 's/,"weights":.*/,"weights":[[0]]}/' 's/]]}/],[1]]}/' 's/"id":"/"id":"stale_/' 's/,"weights":.*/,"weights":[]}/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    if cmp -s "$cert" "$work/changed"; then exit 1; fi
    [ "$("$probe" "$statement" "$work/changed" closed-scalar)" = 0 ]
done
printf '¬(%s)' "$(cat "$statement")" > "$work/changed"
# The envelope is valid, but constant reduction cannot establish
# the negation. Result 1 is decoded only and fails complete replay.
[ "$("$probe" "$work/changed" "$cert" closed-scalar-inner)" = 1 ]
rc=0
"$probe" "$work/changed" "$cert" closed-scalar > "$work/out" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
echo "Sliced, closed and malformed scalar certificates checked."
