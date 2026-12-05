//! Independent reference records from the digest and permutation versions in Iroha.

use blake2::digest::consts::{U1, U16, U32, U64};
use sha2::Digest;
use shake::{ExtendableOutput, XofReader};

fn input(len: usize) -> Vec<u8> {
    (0..len).map(|i| (i * 73 + 19) as u8).collect()
}

fn emit(name: &str, len: usize, digest: &[u8]) {
    print!("{name} {len}");
    for byte in digest {
        print!(" {byte}");
    }
    println!();
}

fn fixed<D: Digest>(name: &str, lengths: &[usize]) {
    for &len in lengths {
        emit(name, len, &D::digest(input(len)));
    }
}

fn xof<const RATE: usize>(name: &str) {
    for len in [RATE - 1, RATE, RATE + 1] {
        let mut state = shake::Shake::<RATE>::default();
        shake::Update::update(&mut state, &input(len));
        let mut bytes = [0; 353];
        state.finalize_xof().read(&mut bytes);
        emit(name, len, &bytes);
    }
}

fn permutation<const ROUNDS: usize>() {
    let mut state = std::array::from_fn(|i| (i as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15));
    keccak::Keccak::new().with_p1600::<ROUNDS>(|permute| permute(&mut state));
    print!("p1600 {ROUNDS}");
    for lane in state {
        print!(" {lane}");
    }
    println!();
}

fn main() {
    let small = [55, 56, 63, 64, 65];
    let large = [111, 112, 127, 128, 129];
    fixed::<sha2::Sha224>("Sha224", &small);
    fixed::<sha2::Sha256>("Sha256", &small);
    fixed::<sha2::Sha384>("Sha384", &large);
    fixed::<sha2::Sha512>("Sha512", &large);
    fixed::<sha2::Sha512_224>("Sha512_224", &large);
    fixed::<sha2::Sha512_256>("Sha512_256", &large);
    fixed::<sha3::Sha3_224>("Sha3_224", &[143, 144, 145]);
    fixed::<sha3::Sha3_256>("Sha3_256", &[135, 136, 137]);
    fixed::<sha3::Sha3_384>("Sha3_384", &[103, 104, 105]);
    fixed::<sha3::Sha3_512>("Sha3_512", &[71, 72, 73]);
    fixed::<sha3::Keccak256>("Keccak256", &[135, 136, 137]);
    xof::<168>("Shake128");
    xof::<136>("Shake256");
    for len in [127, 128, 129] {
        fixed::<blake2::Blake2b<U1>>("Blake2b", &[len]);
        fixed::<blake2::Blake2b<U16>>("Blake2b", &[len]);
        fixed::<blake2::Blake2b<U32>>("Blake2b", &[len]);
        fixed::<blake2::Blake2b<U64>>("Blake2b", &[len]);
    }
    macro_rules! rounds {
        ($($n:literal),*) => { $(permutation::<$n>();)* };
    }
    rounds!(
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24
    );
}
