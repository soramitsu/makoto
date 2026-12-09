use super::*;
use codes::*;
#[test]
fn constant_and_runtime_contexts_infer_the_same_structural_operands() {
    let schema = r#"
        #[derive(Copy)] struct S { n: u8 }
        enum E { A, B }
    "#;
    for (a, b) in [
        ("b\"AB\"", "[65u8,66]"),
        ("()", "()"),
        ("u8::MAX", "255u8"),
        ("1u8 << 2u32", "4u8"),
        ("1u8 <= 2 && 3u8 > 2", "true"),
        ("E::A", "E::A"),
        ("S { n: 5 }.n", "5u8"),
        ("S { n: 3 }", "S { n: 3 }"),
        ("Some(4u8)", "Some(4u8)"),
        ("[0,1u8]", "[0u8,1]"),
        ("if false { 2 } else if true { 4u8 } else { 5 }", "4u8"),
        ("{ 9u8 }", "9u8"),
        ("match false { true=>1, _=>2u8 }", "2u8"),
    ] {
        let source = format!(
            "{schema}
            const SAME:bool=({a})==({b});
            fn main()->u8 {{
                let same=({a})==({b});
                assert SAME && same && (({a})==({b}));
                if same {{ 0 }} else {{ 1 }}
            }}"
        );
        execute(&source, 0);
    }
}

#[test]
fn compound_writes_are_ordered_and_their_result_is_observable() {
    let source = r#"
        fn edit(x:&mut u8) {
            x *= 3; x /= 2; x %= 10;
            x |= 8; x &= 13; x ^= 1;
            x <<= 1u32; x >>= 2u32;
        }
        fn main() -> u8 {
            let mut x=10u8;
            edit(&mut x);
            if x >= 6 { x } else { unreachable }
        }
    "#;
    // 10 -> 30 -> 15 -> 5 -> 13 -> 13 -> 12 -> 24 -> 6.
    execute(source, 6);
    let canonical = makoto_syntax::format(source).unwrap();
    execute(&canonical, 6);
}

#[test]
fn refined_enum_and_array_constants_survive_weakened_shared_loans() {
    let source = r#"
        enum Mode { Read, Write }
        type ReadOnly=Mode where match self { Mode::Read=>true, Mode::Write=>false };
        type Enabled=bool where match self { true=>true, false=>false };
        type Digit=u8 where self<=9;
        type Nonzero=Digit where self>0;
        const MODE:ReadOnly=Mode::Read;
        const READY:Enabled=true;
        const VALUES:Option<[Nonzero;2]>=Some([1,9]);
        const EMPTY:()=();
        fn inspect(n:&u8)->u8 { n }
        fn selected(mode:ReadOnly, ready:Enabled)->u8
            ensures ready==true && mode==Mode::Read
        {
            match mode {
                Mode::Read => if ready==true {
                    match VALUES {
                        Some(values)=>{ let n=values[1]; inspect(&n) },
                        None=>0,
                    }
                } else {0},
                Mode::Write=>0,
            }
        }
        fn main()->u8 { let u=EMPTY; selected(MODE,READY) }
    "#;
    execute(source, 9);
    for (a, b) in [
        ("MODE:ReadOnly=Mode::Read", "MODE:ReadOnly=Mode::Write"),
        ("READY:Enabled=true", "READY:Enabled=false"),
        ("[1,9]", "[1,10]"),
        ("[1,9]", "[0,9]"),
    ] {
        reject(&source.replace(a, b), CONST_REFINEMENT);
    }
}

#[test]
fn nested_coercions_and_sequence_bindings_are_checked_inside_refinements() {
    let source = r#"
        type Digit=u8 where self<=9;
        type Checked=u8 where {
            let digit:Digit=self;
            let zero:nat=0;
            let empty:Seq<u8>=Seq::empty();
            let pair:Seq<u8>=[self,0u8];
            let values=empty.concat(pair);
            let ints:Seq<int>=[-(digit as int),zero+1];
            match self {
                0=>false,
                _=>values[0]==digit && ints[0]+self==0 && ints[1]==1 && i8::MIN<0,
            }
        };
        const VALUE:Checked=7;
        fn identity(n:Checked)->Checked { n }
        fn main()->u8 { identity(VALUE) }
    "#;
    execute(source, 7);
    for (a, b) in
        [("Checked=7", "Checked=10"), ("Checked=7", "Checked=0"), ("zero:nat=0", "zero:nat=-1"), ("zero+1", "1/zero")]
    {
        reject(&source.replace(a, b), CONST_REFINEMENT);
    }
}

#[test]
fn inference_tracks_shadowed_bindings_in_matches_and_block_tails() {
    let source = r#"
        spec fn value(n:Option<u8>)->bool {
            let x=if false { 0 } else { let y:u8=5; y };
            (match n { Some(x)=>x, None=>0u8 })==x &&
            ({ let x=3u8; x })==3 &&
            (match n { Some(_)=>true, None=>false })
        }
        fn main()->u8 {
            let x=5u8;
            let picked=if false { 0 } else if true { let y:u8=x; y } else { 1 };
            let n=Some(picked);
            let same=(match n { Some(x)=>x, None=>0u8 })==x;
            ghost let empty:Seq<int>=Seq::empty();
            ghost let xs:Seq<int>=[1,2,3];
            assert empty.len()==0 && (exists |i in 0..xs.len()| xs[i]==2);
            assert value(n) && !value(None);
            match n { Some(_) => if same { 1 } else { 2 }, None => 0 }
        }
    "#;
    execute(source, 1);
}

#[test]
fn returning_operands_cut_off_enclosing_evaluations() {
    for body in [
        "let x:u8=if true { return 7; } else { return 9; };",
        "let x:u8=match true { true=>{return 7;}, false=>{return 9;} };",
        "let x:[u8;1]=[{return 7;}];",
        "let x=identity({return 7;});",
        "while ({return 7;}) decreases 0 {}",
        "return {return 7;};",
    ] {
        execute(&format!("fn identity(n:u8)->u8{{n}} fn main()->u8{{ {body} }}"), 7);
    }
    execute("fn done(){} fn main(){ return done(); }", 0);
}
