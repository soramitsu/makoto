//! Extra public test vectors checked by the same pinned blst crate as reference.rs.
use blst::{
    BLST_ERROR::BLST_SUCCESS,
    min_pk::{AggregateSignature, SecretKey},
};

const DST: &[u8] = b"BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_";

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|v| format!("{v:02x}")).collect()
}

fn main() {
    let scalars = (0..31)
        .map(|i| SecretKey::key_gen(&[i; 32], b"Makoto public fixture").unwrap())
        .collect::<Vec<_>>();
    let keys = scalars.iter().map(|k| k.sk_to_pk()).collect::<Vec<_>>();
    for key in &keys {
        println!("key {}", hex(&key.to_bytes()));
    }
    // Straddle SHA-256 block joins, the DST shortening threshold and message prefixes.
    for (size, dst_len, aug_len) in [
        (0, 1, 0),
        (1, 43, 0),
        (31, 255, 32),
        (32, 256, 32),
        (33, 257, 32),
        (63, 17, 0),
        (64, 43, 1),
        (65, 255, 64),
        (1025, 511, 128),
    ] {
        let msg: Vec<u8> = (0..size).map(|i| (i * 151 + 17) as u8).collect();
        let dst: Vec<u8> = (0..dst_len).map(|i| (i * 31 + 9) as u8).collect();
        let aug: Vec<u8> = (0..aug_len).map(|i| (i * 57 + 2) as u8).collect();
        let sig = scalars[0].sign(&msg, &dst, &aug);
        assert_eq!(
            sig.verify(true, &msg, &dst, &aug, &keys[0], true),
            BLST_SUCCESS
        );
        println!(
            "single {} {} {} {}",
            hex(&msg),
            hex(&dst),
            hex(&aug),
            hex(&sig.to_bytes())
        );
    }
    for groups in [
        vec![vec![0]],
        vec![vec![0, 1, 2]],
        vec![vec![0, 1], vec![2]],
        vec![vec![0, 1], vec![0, 2]],
        vec![vec![4, 5], vec![0], vec![2, 3, 1]],
        vec![(0..11).collect(), (11..21).collect()],
        (0..21).map(|x| vec![x]).collect(),
        vec![(0..31).collect()],
        vec![vec![0, 7, 8, 16, 30]],
        // blst verifies this signature. Makoto deliberately rejects the repeated signer.
        vec![vec![0, 0]],
    ] {
        let mut messages = Vec::new();
        let mut shares = Vec::new();
        let mut signers = Vec::new();
        let digests: Vec<_> = (0..groups.len()).map(|i| [(i + 17) as u8; 32]).collect();
        for (group, digest) in groups.iter().zip(&digests) {
            for &i in group {
                messages.push(digest.as_slice());
                signers.push(&keys[i]);
                shares.push(scalars[i].sign(digest, DST, &[]));
            }
        }
        let sig = AggregateSignature::aggregate(&shares.iter().collect::<Vec<_>>(), true)
            .unwrap()
            .to_signature();
        assert_eq!(
            sig.aggregate_verify(true, &messages, DST, &signers, true),
            BLST_SUCCESS
        );
        println!(
            "group {:?} {} {}",
            groups,
            hex(&digests.concat()),
            hex(&sig.to_bytes())
        );
    }
}
