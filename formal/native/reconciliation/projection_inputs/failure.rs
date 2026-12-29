#![allow(dead_code)]
#[path = "."]
mod checks {
    include!("selfcheck.rs");
    #[path = "reserve.rs"]
    mod reserve;
    use std::sync::atomic::{AtomicUsize,Ordering};
    static FAIL: AtomicUsize = AtomicUsize::new(0);
    pub fn verify() {
        let mut t = mk_totals(&(1,2,3,4,5,6,7));
        for lane in 0..8 {
            FAIL.store(lane,Ordering::SeqCst);
            let before = t;
            assert!(reserve::record(&mut t,8,7,|_| -> Receipt { panic!("unexpected read") }).is_err());
            assert_eq!(before,t);
        }
        FAIL.store(8,Ordering::SeqCst);
        let mut r = Rng(1);
        assert_eq!(reserve::record(&mut t,8,7,|_| r.retail_receipt()).unwrap(), (8,0));
    }
}
fn main() { checks::verify(); }
