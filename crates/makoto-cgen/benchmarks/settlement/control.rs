//! Compile with and without --cfg narrow_product and explicit overflow checks.
//! Both inputs arrive at runtime so constant folding cannot decide the result.
fn total(unit_price: u64, quantity: u64) -> u128 {
    #[cfg(narrow_product)]
    {
        (unit_price * quantity) as u128
    }
    #[cfg(not(narrow_product))]
    {
        (unit_price as u128) * (quantity as u128)
    }
}

fn main() {
    let mut args = std::env::args().skip(1);
    let unit_price = args.next().unwrap().parse().unwrap();
    let quantity = args.next().unwrap().parse().unwrap();
    println!("{}", total(unit_price, quantity));
}
