// Linked to the currently compiled writer body by canonical_strings.sh.

fn main() {
    let mut count = 0;
    let mut out = String::new();
    let mut input = String::new();
    for n in 0..=0x10ffff {
        let Some(c) = char::from_u32(n) else { continue };
        input.clear();
        input.push(c);
        out.clear();
        out.push_str("seed");
        write_string(&mut out, &input);
        let fragment = out
            .strip_prefix("seed\"")
            .and_then(|s| s.strip_suffix('"'))
            .expect("writer changed prior output or delimiters");
        if matches!(n, 0..32 | 34 | 92) {
            print!("{n} ");
            for b in fragment.as_bytes() {
                print!("{b:02x}");
            }
            println!();
        } else if fragment != input {
            eprintln!("unexpected spelling of ordinary U+{n:04x}");
            std::process::exit(1);
        }
        count += 1;
    }
    println!("count {count}");
}
