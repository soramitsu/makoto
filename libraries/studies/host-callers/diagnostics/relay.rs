//! Compare all copied bytes at the relay ciphertext boundary and check the provider verdict.
pub mod probe;
use makoto_core::FnId;
use makoto_interp::{Interpreter, Outcome, Value};
use probe::{bytes, checked};

fn main() {
    let (program, peer) = probe::load();
    assert!(peer);
    let vm = Interpreter::new(&program).unwrap();
    let name = "soranet_session::relay_ciphertext";
    let index = program
        .fns
        .iter()
        .position(|f| f.name.to_string() == name)
        .unwrap();
    let before: Vec<u8> = (0..1088).map(|i| (i * 53 + 99) as u8).collect();
    let mut count = 0;
    let mut held = 0;
    let mut check = |msg: &[u8]| {
        let expected = msg.get(214..1302);
        let accept = expected.is_some_and(|block| block.iter().any(|&b| b != 0));
        let after = expected.unwrap_or(&before);
        let args = [bytes(msg), bytes(&before)];
        let run = vm
            .run_function(FnId(index as u32), &args, &[], &mut std::io::sink())
            .unwrap();
        held += checked(&run, name);
        assert_eq!(
            run.outcome,
            Outcome::Returned(Value::Bool(accept)),
            "case {count}"
        );
        assert_eq!(
            run.referents[1].as_ref(),
            Some(&bytes(after)),
            "case {count}"
        );
        count += 1;
    };
    for n in [0, 1, 213, 214, 215, 1300, 1301, 1302, 1303, 4096] {
        let msg: Vec<u8> = (0..n).map(|i| (i * 13 + 37) as u8).collect();
        check(&msg);
    }
    for i in [0, 213, 214, 215, 756, 1300, 1301, 1302] {
        let mut msg = vec![0; 1303];
        msg[i] = 255;
        check(&msg);
    }
    check(&[0; 1302]);
    // A single set bit at any position in the payload must suffice. Vary
    // the bit to exercise all eight positions without changing the frame.
    let mut msg = [0; 1302];
    for offset in 0..1088 {
        msg[214 + offset] = 1 << (offset % 8);
        check(&msg);
        msg[214 + offset] = 0;
    }
    println!("{name} matched {count} calls ({held} checks held)");
}
