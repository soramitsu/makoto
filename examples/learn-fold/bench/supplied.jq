def replace_once($before;$after):
    split($before) |
    if length == 2 then join($after) else error("expected one " + $before) end;

replace_once("pub fn labels(";
    "fn finished(a: u8, b: u8, x: u8, y: u8, k: usize) -> bool {\n"
    + "    if 9u8 <= b { true } else { a <= 2u8 }\n}\n\npub fn labels(") |
replace_once("let halt = if 9u8 <= b { true } else { a <= 2u8 };\n        if halt {";
    "let haltflag = finished(a, b, have, want, k);\n        if haltflag {")
