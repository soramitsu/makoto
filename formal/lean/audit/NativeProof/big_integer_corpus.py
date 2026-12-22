"""Contracts over BigInt and BigUint for `makoto-linear/4-big-integers/1`, with false variants.

Each case is one module with a specification, a body and edits that make one contract false.
The script writes the packages to a temporary directory, runs `kamotsu proof-coverage` and
compares the open obligations with the recorded ones. A false variant that is fully proved
is an error in any case. The first group guided the rules. The second was written afterwards
and was then used to extend them, so neither group is a blind sample.
"""
import argparse
import collections
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.set_int_max_str_digits(0)
# True contracts that stay open: a product of three bounds, and a bound that needs the
# expansion of a sum of two constants squared.
OPEN = ["cube_sign::cube_sign#s2.postcondition.1", "i64_quad::i64_quad#s3.postcondition.1"]
MANIFEST = """[package]
name = "corpus"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = [%s]
"""
C200 = 2**200 + 17
C201 = 2**200
D128 = 2**128 + 7
A256 = 2**256 - 189
B300 = 2**300 + 12345
V4096 = 2**4096 + 1
W4096 = 2**4096 - 2**2048 + 3
V16384 = 2**16384 - 5
STEP = 2**150 + 3

cases = []


def case(name, spec, body, *false):
    cases.append((name, spec, body, false))


# 1 shifted quadratics
for tag, C, D in [("200", C200, D128), ("4096", V4096, W4096)]:
    case(f"quad_exact_{tag}", f"pub fn quad_exact_{tag}(x: BigInt) -> BigInt\n    ensures result == (x - {C}) * (x - {C}) + {D};",
         f"pub fn quad_exact_{tag}(x: BigInt) -> BigInt {{ (x - {C}) * (x - {C}) + {D} }}",
         (f"(x - {C}) * (x - {C}) + {D};", f"(x - {C}) * (x - {C}) + {D+1};"))
    case(f"quad_let_{tag}", f"pub fn quad_let_{tag}(x: BigInt) -> BigInt\n    ensures result == (x - {C}) * (x - {C}) + {D}\n    ensures result >= {D};",
         f"pub fn quad_let_{tag}(x: BigInt) -> BigInt {{ let d = x - {C}; d * d + {D} }}",
         (f"result >= {D}", f"result >= {D+1}"))
    case(f"quad_expand_{tag}", f"pub fn quad_expand_{tag}(x: BigInt) -> BigInt\n    ensures result == x * x - {2*C} * x + {C*C+D};",
         f"pub fn quad_expand_{tag}(x: BigInt) -> BigInt {{ let d = x - {C}; d * d + {D} }}",
         (f"{C*C+D}", f"{C*C+D-1}"))
    case(f"quad_min_{tag}", f"pub fn quad_min_{tag}(x: BigInt) -> BigInt\n    ensures x == {C} ==> result == {D}\n    ensures x != {C} ==> result > {D};",
         f"pub fn quad_min_{tag}(x: BigInt) -> BigInt {{ let d = x - {C}; d * d + {D} }}",
         (f"x == {C} ==>", f"x == {C+1} ==>"), (f"x != {C} ==>", f"x != {C+1} ==>"))
    # 2 distance
    case(f"dist_u_{tag}", f"pub fn dist_u_{tag}(x: BigUint) -> BigUint\n    ensures x >= {C} ==> result == x - {C}\n    ensures x < {C} ==> result == {C} - x\n    ensures result <= x + {C};",
         f"pub fn dist_u_{tag}(x: BigUint) -> BigUint {{ if x >= {C} {{ x - {C} }} else {{ {C} - x }} }}",
         (f"result == x - {C}", f"result == x - {C-1}"), (f"result <= x + {C}", f"result < x + {C}"))
    case(f"dist_u_unsafe_{tag}", f"pub fn dist_u_unsafe_{tag}(x: BigUint) -> BigUint\n    requires x >= {C} - 1 + 1;",
         f"pub fn dist_u_unsafe_{tag}(x: BigUint) -> BigUint {{ x - {C} }}",
         (f"{C} - 1 + 1", f"{C} - 1"))
    case(f"dist_s_{tag}", f"pub fn dist_s_{tag}(x: BigInt) -> BigInt\n    ensures result >= 0\n    ensures result == x - {C} || result == {C} - x\n    ensures result >= x - {C};",
         f"pub fn dist_s_{tag}(x: BigInt) -> BigInt {{ if x > {C} {{ x - {C} }} else {{ {C} - x }} }}",
         ("result >= 0", "result >= 1"))
    # 3 affine
    A, B = (A256, B300) if tag == "200" else (W4096, V4096)
    case(f"affine_{tag}", f"pub fn affine_{tag}(x: BigInt) -> BigInt\n    requires x >= 0\n    ensures result == {A} * x + {B}\n    ensures result >= {B}\n    ensures x >= 1 ==> result >= {A+B}\n    ensures x <= 1000 ==> result <= {1000*A+B};",
         f"pub fn affine_{tag}(x: BigInt) -> BigInt {{ {A} * x + {B} }}",
         (f"result >= {B}", f"result >= {B+1}"), (f"x >= 1 ==> result >= {A+B}", f"x >= 1 ==> result >= {A+B+1}"), (f"x <= 1000 ==> result <= {1000*A+B}", f"x <= 1000 ==> result <= {1000*A+B-1}"))
    case(f"affine_mono_{tag}", f"pub fn affine_mono_{tag}(x: BigInt, y: BigInt) -> bool\n    requires x < y\n    ensures result;",
         f"pub fn affine_mono_{tag}(x: BigInt, y: BigInt) -> bool {{ {A} * x + {B} < {A} * y + {B} }}",
         ("requires x < y", "requires x <= y"))
    # 4 clamp
    lo, hi = -C, C + 2**100
    case(f"clamp_{tag}", f"pub fn clamp_{tag}(x: BigInt) -> BigInt\n    ensures {lo} <= result && result <= {hi}\n    ensures {lo} <= x && x <= {hi} ==> result == x;",
         f"pub fn clamp_{tag}(x: BigInt) -> BigInt {{ if x < {lo} {{ {lo} }} else {{ if x > {hi} {{ {hi} }} else {{ x }} }} }}",
         (f"result <= {hi}", f"result < {hi}"), (f"{lo} <= result", f"{lo+1} <= result"))
    case(f"minmax_{tag}", f"pub fn minmax_{tag}(x: BigUint, y: BigUint) -> BigUint\n    requires x <= {C} && y <= {C}\n    ensures result <= {2*C}\n    ensures result >= x && result >= y;",
         f"pub fn minmax_{tag}(x: BigUint, y: BigUint) -> BigUint {{ x + y }}",
         (f"result <= {2*C}", f"result <= {2*C-1}"))
    case(f"cmp_{tag}", f"pub fn cmp_{tag}(x: BigInt) -> bool\n    requires x >= {C}\n    ensures result\n    ensures x > {C-17} && x > {C-1} && x > -{C};",
         f"pub fn cmp_{tag}(x: BigInt) -> bool {{ x > {C-17} }}",
         (f"x > {C-1}", f"x > {C}"), (f"{{ x > {C-17} }}", f"{{ x > {C+17} }}"))
    # 6 division by huge literal
    case(f"udivrem_{tag}", f"pub fn udivrem_{tag}(x: BigUint) -> (BigUint, BigUint)\n    ensures result.0 * {C} + result.1 == x\n    ensures result.1 < {C}\n    ensures x < {C} ==> result.0 == 0 && result.1 == x\n    ensures result.0 <= x;",
         f"pub fn udivrem_{tag}(x: BigUint) -> (BigUint, BigUint) {{ (x / {C}, x % {C}) }}",
         (f"result.1 < {C}", f"result.1 < {C-1}"), (f"x < {C} ==> result.0 == 0", f"x < {C+1} ==> result.0 == 0"), (f"result.0 * {C} + result.1 == x", f"result.0 * {C+1} + result.1 == x"))
    case(f"sdivrem_{tag}", f"pub fn sdivrem_{tag}(x: BigInt) -> (BigInt, BigInt)\n    ensures result.0 * {C} + result.1 == x\n    ensures result.1 < {C} && -{C} < result.1\n    ensures x >= 0 ==> result.0 >= 0 && result.1 >= 0\n    ensures x <= 0 ==> result.0 <= 0 && result.1 <= 0;",
         f"pub fn sdivrem_{tag}(x: BigInt) -> (BigInt, BigInt) {{ (x / {C}, x % {C}) }}",
         (f"result.1 < {C} && -{C} < result.1", f"result.1 < {C} && 0 <= result.1"), ("x >= 0 ==> result.0 >= 0", "x >= 0 ==> result.0 >= 1"), ("x <= 0 ==> result.0 <= 0 && result.1 <= 0", "x <= 0 ==> result.0 < 0 && result.1 <= 0"))
    # tight bounds from division
    case(f"udivbound_{tag}", f"pub fn udivbound_{tag}(x: BigUint) -> BigUint\n    requires x <= {C*1000+5}\n    ensures result <= 1000;",
         f"pub fn udivbound_{tag}(x: BigUint) -> BigUint {{ x / {C} }}",
         ("result <= 1000", "result <= 999"))

# 5 narrowing
case("narrow_u128", f"pub fn narrow_u128(x: BigUint) -> Option<u128>\n    ensures match result {{ Some(v) => v == x, None => x > {2**128-1} }};",
     f"pub fn narrow_u128(x: BigUint) -> Option<u128> {{ if x <= {2**128-1} {{ Some(x as u128) }} else {{ None }} }}",
     (f"if x <= {2**128-1}", f"if x <= {2**128}"))
case("narrow_i64", f"pub fn narrow_i64(x: BigInt) -> Option<i64>\n    ensures match result {{ Some(v) => v == x, None => x > {2**63-1} || x < -{2**63} }};",
     f"pub fn narrow_i64(x: BigInt) -> Option<i64> {{ if x <= {2**63-1} && x >= -{2**63} {{ Some(x as i64) }} else {{ None }} }}",
     (f"x >= -{2**63} {{", f"x >= -{2**63+1} {{"))
case("narrow_i128", f"pub fn narrow_i128(x: BigInt) -> Option<i128>\n    ensures match result {{ Some(v) => v == x, None => true }};",
     f"pub fn narrow_i128(x: BigInt) -> Option<i128> {{ if x <= {2**127-1} && x >= -{2**127} {{ Some(x as i128) }} else {{ None }} }}",
     (f"x <= {2**127-1}", f"x <= {2**127}"))
case("narrow_biguint", f"pub fn narrow_biguint(x: BigInt) -> BigUint\n    requires x >= -{C200}\n    ensures result == x + {C200};",
     f"pub fn narrow_biguint(x: BigInt) -> BigUint {{ (x + {C200}) as BigUint }}",
     (f"x >= -{C200}", f"x >= -{C200+1}"))
case("scaled_narrow", f"pub fn scaled_narrow(x: BigUint) -> u64\n    requires x < {C200 * 2**64}\n    ensures result == x / {C200};",
     f"pub fn scaled_narrow(x: BigUint) -> u64 {{ (x / {C200}) as u64 }}",
     (f"requires x < {C200 * 2**64}", f"requires x <= {C200 * 2**64}"))
# loops
case("loop_step", f"pub fn loop_step(n: u64) -> BigUint\n    ensures result == n * {STEP};",
     f"pub fn loop_step(n: u64) -> BigUint {{\n    let mut i: u64 = 0;\n    let mut sum: BigUint = 0;\n    while i < n\n        invariant i <= n\n        invariant sum == i * {STEP}\n        decreases n - i\n    {{\n        sum = sum + {STEP};\n        i += 1;\n    }}\n    sum\n}}",
     (f"sum = sum + {STEP}", f"sum = sum + {STEP+1}"))
case("loop_bound", f"pub fn loop_bound(n: u64, x: BigUint) -> BigUint\n    requires x <= {STEP}\n    ensures result <= n * {STEP};",
     f"pub fn loop_bound(n: u64, x: BigUint) -> BigUint {{\n    let mut i: u64 = 0;\n    let mut sum: BigUint = 0;\n    while i < n\n        invariant i <= n\n        invariant sum <= i * {STEP}\n        decreases n - i\n    {{\n        sum = sum + x;\n        i += 1;\n    }}\n    sum\n}}",
     (f"requires x <= {STEP}", f"requires x <= {STEP+1}"))
case("loop_big_measure", f"pub fn loop_big_measure(n: BigUint) -> BigUint\n    ensures result == n * {STEP};",
     f"pub fn loop_big_measure(n: BigUint) -> BigUint {{\n    let mut i: BigUint = 0;\n    let mut sum: BigUint = 0;\n    while i < n\n        invariant i <= n\n        invariant sum == i * {STEP}\n        decreases n - i\n    {{\n        sum = sum + {STEP};\n        i = i + 1;\n    }}\n    sum\n}}",
     ("decreases n - i", "decreases n"))
case("loop_reduce", f"pub fn loop_reduce(n: BigUint) -> BigUint\n    ensures result < {C200};",
     f"pub fn loop_reduce(n: BigUint) -> BigUint {{\n    let mut r: BigUint = n;\n    while r >= {C200}\n        invariant r <= n\n        decreases r\n    {{\n        r = r - {C200};\n    }}\n    r\n}}",
     (f"while r >= {C200}", f"while r > {C200}"))
case("loop_affine", f"pub fn loop_affine(n: u64) -> BigInt\n    ensures result == {A256} - n * {STEP};",
     f"pub fn loop_affine(n: u64) -> BigInt {{\n    let mut i: u64 = 0;\n    let mut v: BigInt = {A256};\n    while i < n\n        invariant i <= n\n        invariant v == {A256} - i * {STEP}\n        decreases n - i\n    {{\n        v = v - {STEP};\n        i += 1;\n    }}\n    v\n}}",
     (f"ensures result == {A256} - n", f"ensures result == {A256+1} - n"))
# structs / arrays
case("st_shift", f"pub struct Pt {{ pub x: BigInt, pub y: BigUint }}\npub fn st_shift(p: Pt) -> Pt\n    requires p.y >= {C200}\n    ensures result.x == p.x + {D128}\n    ensures result.y == p.y - {C200};",
     f"pub fn st_shift(p: Pt) -> Pt {{ Pt {{ x: p.x + {D128}, y: p.y - {C200} }} }}",
     (f"p.y >= {C200}", f"p.y >= {C200-1}"))
case("arr_set", f"pub fn arr_set(a: &mut [BigInt; 4], i: usize)\n    requires i < 4\n    ensures a[i] == old(a)[i] + {C200}\n    ensures forall |k in 0..4| k != i ==> a[k] == old(a)[k];",
     f"pub fn arr_set(a: &mut [BigInt; 4], i: usize) {{ a[i] = a[i] + {C200}; }}",
     (f"old(a)[i] + {C200}", f"old(a)[i] + {C200+1}"))
case("arr_bound", f"pub fn arr_bound(a: &[BigUint], i: usize) -> BigUint\n    requires i < a.len()\n    requires forall |k in 0..a.len()| a[k] <= {C200}\n    ensures result <= {C200 + 1};",
     f"pub fn arr_bound(a: &[BigUint], i: usize) -> BigUint {{ a[i] + 1 }}",
     (f"ensures result <= {C200 + 1}", f"ensures result <= {C200}"))
# calls
case("caller", f"pub fn callee(x: BigInt) -> BigInt\n    requires x >= {C200}\n    ensures result >= {C200 + D128};\npub fn caller(x: BigInt) -> BigInt\n    ensures result >= {C200};",
     f"pub fn callee(x: BigInt) -> BigInt {{ x + {D128} }}\npub fn caller(x: BigInt) -> BigInt {{ if x > {C200-1} {{ callee(x) }} else {{ {C200} }} }}",
     (f"if x > {C200-1}", f"if x > {C200-2}"))
# products of bounded variables
case("bounded_product", f"pub fn bounded_product(x: BigUint, y: BigUint) -> BigUint\n    requires x <= {C200} && y <= {D128}\n    ensures result <= {C200*D128};",
     f"pub fn bounded_product(x: BigUint, y: BigUint) -> BigUint {{ x * y }}",
     (f"result <= {C200*D128}", f"result <= {C200*D128-1}"))
case("two_var", f"pub fn two_var(x: BigInt, y: BigInt) -> BigInt\n    ensures result >= {D128};",
     f"pub fn two_var(x: BigInt, y: BigInt) -> BigInt {{ (x - {C200}) * (x - {C200}) + (y + {A256}) * (y + {A256}) + {D128} }}",
     (f"result >= {D128}", f"result >= {D128+1}"))
# spec functions
case("spec_fn", f"pub spec fn target(x: int) -> int {{ if x >= {C200} {{ x - {C200} }} else {{ {C200} - x }} }}\npub fn spec_fn(x: BigInt) -> BigInt\n    ensures result == target(x as int)\n    ensures result >= 0;",
     f"pub fn spec_fn(x: BigInt) -> BigInt {{ if x >= {C200} {{ x - {C200} }} else {{ {C200} - x }} }}",
     (f"{{ x - {C200} }} else {{ {C200} - x }} }}\npub fn", f"{{ x - {C200} }} else {{ {C200+1} - x }} }}\npub fn"))
# examples (closed)
X, Y = V16384, W4096
case("ex_mul", f"pub fn ex_mul(x: BigInt, y: BigInt) -> BigInt\n    ensures result == x * y;\nexample ex_mul({X}, -{Y}) admits {-X*Y};",
     f"pub fn ex_mul(x: BigInt, y: BigInt) -> BigInt {{ x * y }}", (f"admits {-X*Y}", f"admits {-X*Y+1}"))
q = -(X // Y); r = -(X % Y)
case("ex_sdiv", f"pub fn ex_sdiv(x: BigInt, y: BigInt) -> (BigInt, BigInt)\n    requires y != 0\n    ensures result.0 * y + result.1 == x\n    ensures x < 0 && y > 0 ==> result.1 <= 0 && -y < result.1;\nexample ex_sdiv(-{X}, {Y}) admits ({q}, {r});",
     f"pub fn ex_sdiv(x: BigInt, y: BigInt) -> (BigInt, BigInt) {{ (x / y, x % y) }}", (f"admits ({q}, {r})", f"admits ({q-1}, {r+Y})"))
case("ex_sdiv_op", f"pub fn ex_sdiv_op(x: BigInt, y: BigInt) -> BigInt\n    requires y > 0 && x >= 0\n    ensures result == x / y;\nexample ex_sdiv_op({X}, {Y}) admits {X//Y};",
     f"pub fn ex_sdiv_op(x: BigInt, y: BigInt) -> BigInt {{ x / y }}")
case("ex_udiv", f"pub fn ex_udiv(x: BigUint, y: BigUint) -> BigUint\n    requires y != 0\n    ensures result == x / y;\nexample ex_udiv({X}, {Y}) admits {X//Y};",
     f"pub fn ex_udiv(x: BigUint, y: BigUint) -> BigUint {{ x / y }}", (f"admits {X//Y}", f"admits {X//Y+1}"))
case("ex_spec", f"pub spec fn cost(x: int) -> int {{ if x >= {C200} {{ (x - {C200}) * (x - {C200}) }} else {{ {C200} - x }} }}\npub fn ex_spec(x: BigInt) -> BigInt\n    ensures result == cost(x as int);\nexample ex_spec({X}) admits {(X-C200)**2};\nexample ex_spec(0) admits {C200};\nexample ex_spec(1) forbids {C200};",
     f"pub fn ex_spec(x: BigInt) -> BigInt {{ if x >= {C200} {{ (x - {C200}) * (x - {C200}) }} else {{ {C200} - x }} }}", (f"example ex_spec(0) admits {C200}", f"example ex_spec(0) admits {C200-1}"))

# nested closed values
case("ex_record", f"#[derive(Copy)]\npub struct Point {{ pub x: BigInt, pub on: bool }}\npub fn ex_record(p: Point) -> Point\n    ensures result.x == p.x * p.x\n    ensures result.on == !p.on;\nexample ex_record(Point {{ x: {C200}, on: true }}) admits Point {{ x: {C200**2}, on: false }};\nexample ex_record(Point {{ x: {C200}, on: true }}) forbids Point {{ x: {C200**2}, on: true }};",
     f"pub fn ex_record(p: Point) -> Point {{ Point {{ x: p.x * p.x, on: !p.on }} }}",
     (f"admits Point {{ x: {C200**2}", f"admits Point {{ x: {C200**2+1}"), (f"admits Point {{ x: {C200**2}, on: false", f"admits Point {{ x: {C200**2}, on: true"))
case("ex_array", f"pub fn ex_array(a: [BigUint; 3], i: usize) -> BigUint\n    requires i < 3\n    ensures result == a[i as int] + {D128};\nexample ex_array([{C200}, 5, {V4096}], 2) admits {V4096 + D128};\nexample ex_array([{C200}, 5, {V4096}], 0) forbids {V4096 + D128};",
     f"pub fn ex_array(a: [BigUint; 3], i: usize) -> BigUint {{ a[i] + {D128} }}",
     (f"2) admits {V4096 + D128}", f"2) admits {V4096 + D128 - 1}"), ("2) admits", "0) admits"))
case("ex_bool", f"pub fn ex_bool(x: BigInt, strict: bool) -> bool\n    ensures result == (if strict {{ x > {C200} }} else {{ x >= {C200} }});\nexample ex_bool({C200}, true) admits false;\nexample ex_bool({C200}, false) admits true;\nexample ex_bool({C200}, false) forbids false;",
     f"pub fn ex_bool(x: BigInt, strict: bool) -> bool {{ if strict {{ x > {C200} }} else {{ x >= {C200} }} }}",
     ("true) admits false", "true) admits true"), ("false) forbids false", "false) forbids true"))
case("ex_pow", f"pub spec fn power(b: int, n: int) -> int\n    decreases n\n{{ if n <= 0 {{ 1 }} else {{ b * power(b, n - 1) }} }}\npub fn ex_pow(b: BigInt) -> BigInt\n    ensures result == b * b * b;\nexample ex_pow({C200}) admits {C200**3};",
     f"pub fn ex_pow(b: BigInt) -> BigInt {{ b * b * b }}")
# the same shapes with small constants
case("small_quad", "pub fn small_quad(x: BigInt) -> BigInt\n    ensures x == 5 ==> result == 3\n    ensures x != 5 ==> result > 3\n    ensures result == x * x - 10 * x + 28;",
     "pub fn small_quad(x: BigInt) -> BigInt { let d = x - 5; d * d + 3 }", ("x != 5 ==>", "x != 6 ==>"))
case("small_div", "pub fn small_div(x: BigInt) -> (BigInt, BigInt)\n    ensures result.0 * 10 + result.1 == x\n    ensures x >= 0 ==> result.0 >= 0 && 0 <= result.1 && result.1 < 10\n    ensures x <= 0 ==> result.0 <= 0 && -10 < result.1 && result.1 <= 0;",
     "pub fn small_div(x: BigInt) -> (BigInt, BigInt) { (x / 10, x % 10) }", ("-10 < result.1", "-9 < result.1"))
case("var_div", "pub fn var_div(x: BigUint, y: BigUint) -> (BigUint, BigUint)\n    requires y > 0\n    ensures result.0 * y + result.1 == x\n    ensures result.1 < y\n    ensures result.0 <= x;",
     "pub fn var_div(x: BigUint, y: BigUint) -> (BigUint, BigUint) { (x / y, x % y) }", ("result.0 <= x", "result.0 < x"))
case("three_var", f"pub fn three_var(x: BigInt, y: BigInt, z: BigInt) -> BigInt\n    requires x >= {C200} && y >= 0\n    ensures result >= y * {C200};",
     f"pub fn three_var(x: BigInt, y: BigInt, z: BigInt) -> BigInt {{ x * y + (z - {D128}) * (z - {D128}) }}", (f"requires x >= {C200} && y >= 0", f"requires x >= {C200}"))
case("cross_quad", f"pub fn cross_quad(x: BigInt, y: BigInt) -> BigInt\n    ensures result >= {D128};",
     f"pub fn cross_quad(x: BigInt, y: BigInt) -> BigInt {{ let a = x - y; let b = x + y - {C200}; a * a + 3 * b * b + {D128} }}", (f"result >= {D128}", f"result > {D128}"))
case("piecewise", f"pub fn piecewise(x: BigInt) -> BigInt\n    ensures result >= 0\n    ensures x >= {C200} ==> result == {A256} * (x - {C200});",
     f"pub fn piecewise(x: BigInt) -> BigInt {{ if x >= {C200} {{ {A256} * (x - {C200}) }} else {{ if x < 0 {{ {B300} - x }} else {{ {C200} - x }} }} }}", ("result >= 0", "result >= 1"))
case("abs_scaled", f"pub fn abs_scaled(x: BigInt, y: BigInt) -> BigInt\n    ensures result >= 0\n    ensures result == 0 ==> x == {C200} && y == -{A256};",
     f"pub fn abs_scaled(x: BigInt, y: BigInt) -> BigInt {{\n    let a = if x >= {C200} {{ x - {C200} }} else {{ {C200} - x }};\n    let b = if y + {A256} >= 0 {{ y + {A256} }} else {{ 0 - (y + {A256}) }};\n    {A256} * a + {STEP} * b\n}}", (f"x == {C200} && y", f"x == {C200+1} && y"))

# Shapes written after the first version of the rules.
P = 2**521 - 1
Q = 10**80 + 7
case("weighted_quad", f"pub fn weighted_quad(x: BigInt, y: BigInt) -> BigInt\n    ensures result >= {D128}\n    ensures x == {P} && y == {Q} ==> result == {D128};",
     f"pub fn weighted_quad(x: BigInt, y: BigInt) -> BigInt {{ let a = x - {P}; let b = y - {Q}; 7 * a * a + {Q} * b * b + {D128} }}", (f"result >= {D128}", f"result >= {D128+1}"))
case("convex_mid", f"pub fn convex_mid(x: BigInt, y: BigInt) -> BigInt\n    ensures 2 * result <= x * x + y * y;",
     f"pub fn convex_mid(x: BigInt, y: BigInt) -> BigInt {{ x * y }}", ("2 * result <=", "3 * result <="))
case("mono_square", f"pub fn mono_square(x: BigInt, y: BigInt) -> (BigInt, BigInt)\n    requires {Q} <= x && x <= y\n    ensures result.0 <= result.1;",
     f"pub fn mono_square(x: BigInt, y: BigInt) -> (BigInt, BigInt) {{ (x * x, y * y) }}", (f"{Q} <= x && x <= y", f"-{Q} <= x && x <= y"))
case("cube_sign", f"pub fn cube_sign(x: BigInt) -> BigInt\n    requires x >= {Q}\n    ensures result >= {Q**3};",
     f"pub fn cube_sign(x: BigInt) -> BigInt {{ x * x * x }}", (f"{Q**3}", f"{Q**3+1}"))
case("quartic", f"pub fn quartic(x: BigInt) -> BigInt\n    ensures result >= 0;",
     f"pub fn quartic(x: BigInt) -> BigInt {{ let s = (x - {Q}) * (x - {Q}); s * s }}", ("result >= 0", "result >= 1"))
case("plateau", f"pub fn plateau(x: BigInt) -> BigInt\n    ensures 0 <= result && result <= {P}\n    ensures {Q} <= x && x <= {2*Q} ==> result == 0;",
     f"pub fn plateau(x: BigInt) -> BigInt {{ if x < {Q} {{ if {Q} - x > {P} {{ {P} }} else {{ {Q} - x }} }} else {{ if x > {2*Q} {{ if x - {2*Q} > {P} {{ {P} }} else {{ x - {2*Q} }} }} else {{ 0 }} }} }}", (f"x <= {2*Q} ==>", f"x <= {2*Q+1} ==>"))
case("l1_three", f"pub fn l1_three(x: BigInt, y: BigInt, z: BigInt) -> BigInt\n    ensures result >= 0;",
     f"pub fn l1_three(x: BigInt, y: BigInt, z: BigInt) -> BigInt {{\n    let a = if x >= {Q} {{ x - {Q} }} else {{ {Q} - x }};\n    let b = if y >= {P} {{ y - {P} }} else {{ {P} - y }};\n    let c = if z >= 0 {{ z }} else {{ -z }};\n    a + 2 * b + {Q} * c\n}}", ("result >= 0", "result >= 1"))
case("ceil_div", f"pub fn ceil_div(x: BigUint) -> BigUint\n    ensures result * {Q} >= x\n    ensures result * {Q} < x + {Q};",
     f"pub fn ceil_div(x: BigUint) -> BigUint {{ (x + {Q-1}) / {Q} }}", (f"< x + {Q}", f"< x + {Q-1}"))
case("mod_twice", f"pub fn mod_twice(x: BigUint) -> BigUint\n    ensures result == x % {Q};",
     f"pub fn mod_twice(x: BigUint) -> BigUint {{ (x % {Q}) % {Q} }}", (f"result == x % {Q}", f"result == x % {Q-1}"))
case("mod_add", f"pub fn mod_add(x: BigUint, y: BigUint) -> BigUint\n    requires x < {P} && y < {P}\n    ensures result < {P}\n    ensures result == x + y || result + {P} == x + y;",
     f"pub fn mod_add(x: BigUint, y: BigUint) -> BigUint {{ let s = x + y; if s >= {P} {{ s - {P} }} else {{ s }} }}", (f"requires x < {P} && y < {P}", f"requires x <= {P} && y <= {P}"))
case("mod_mul", f"pub fn mod_mul(x: BigUint, y: BigUint) -> BigUint\n    ensures result < {P};",
     f"pub fn mod_mul(x: BigUint, y: BigUint) -> BigUint {{ (x * y) % {P} }}", (f"result < {P}", f"result < {P-1}"))
case("halve", f"pub fn halve(x: BigInt) -> BigInt\n    requires x >= {P}\n    ensures result < x\n    ensures 2 * result <= x && x <= 2 * result + 1;",
     f"pub fn halve(x: BigInt) -> BigInt {{ x / 2 }}", (f"requires x >= {P}", f"requires x >= -{P}"))
case("midpoint", f"pub fn midpoint(lo: BigInt, hi: BigInt) -> BigInt\n    requires lo < hi\n    ensures lo <= result && result < hi;",
     f"pub fn midpoint(lo: BigInt, hi: BigInt) -> BigInt {{ lo + (hi - lo) / 2 }}", ("result < hi", "result <= lo"))
case("u128_product", f"pub fn u128_product(x: u128, y: u128) -> BigUint\n    ensures result <= {(2**128-1)**2};",
     f"pub fn u128_product(x: u128, y: u128) -> BigUint {{ (x as BigUint) * (y as BigUint) }}", (f"{(2**128-1)**2}", f"{(2**128-1)**2-1}"))
case("i64_quad", f"pub fn i64_quad(x: i64) -> BigInt\n    ensures 0 <= result && result <= {(2**63+Q)**2};",
     f"pub fn i64_quad(x: i64) -> BigInt {{ let d = (x as BigInt) - {Q}; d * d }}", (f"{(2**63+Q)**2}", f"{(2**63+Q)**2-1}"))
case("sum_loop", f"pub fn sum_loop(n: u64) -> BigUint\n    ensures result == n as int * {Q} + {P};",
     f"pub fn sum_loop(n: u64) -> BigUint {{\n    let mut s: BigUint = {P};\n    let mut i: u64 = 0;\n    while i < n\n        invariant i <= n\n        invariant s == i as int * {Q} + {P}\n        decreases n - i\n    {{\n        s = s + {Q};\n        i = i + 1;\n    }}\n    s\n}}", (f"* {Q} + {P};", f"* {Q} + {P+1};"))
case("square_loop", f"pub fn square_loop(n: u32) -> BigUint\n    ensures result == n as int * n as int;",
     f"pub fn square_loop(n: u32) -> BigUint {{\n    let mut s: BigUint = 0;\n    let mut i: u32 = 0;\n    while i < n\n        invariant i <= n\n        invariant s == i as int * i as int\n        decreases n - i\n    {{\n        s = s + 2 * (i as BigUint) + 1;\n        i = i + 1;\n    }}\n    s\n}}", ("ensures result == n as int * n as int", "ensures result == n as int * n as int + 1"))
case("gcd_step", f"pub fn gcd_step(a: BigUint, b: BigUint) -> BigUint\n    ensures b > 0 ==> result <= b;",
     f"pub fn gcd_step(a: BigUint, b: BigUint) -> BigUint {{\n    let mut x = a;\n    let mut y = b;\n    while y != 0\n        invariant y <= b\n        invariant b > 0 && y == 0 ==> x <= b\n        decreases y\n    {{\n        let r = x % y;\n        x = y;\n        y = r;\n    }}\n    x\n}}", ("b > 0 ==> result <= b", "b > 0 ==> result < b"))
case("rec_measure", f"pub fn rec_measure(n: BigUint) -> BigUint\n    ensures result == n * {Q}\n    decreases n;",
     f"pub fn rec_measure(n: BigUint) -> BigUint {{ if n == 0 {{ 0 }} else {{ rec_measure(n - 1) + {Q} }} }}", (f"n * {Q}", f"n * {Q-1}"))
case("arr_fold", f"pub fn arr_fold(a: [BigInt; 3]) -> BigInt\n    requires forall |i in 0..3| a[i] >= {Q}\n    ensures result >= {3*Q};",
     f"pub fn arr_fold(a: [BigInt; 3]) -> BigInt {{ a[0] + a[1] + a[2] }}", (f"result >= {3*Q}", f"result >= {3*Q+1}"))
case("slice_max", f"pub fn slice_max(a: &[BigUint]) -> usize\n    requires a.len() > 0\n    ensures result < a.len()\n    ensures forall |j in 0..a.len()| a[j] <= a[result as int];",
     f"pub fn slice_max(a: &[BigUint]) -> usize {{\n    let mut best: usize = 0;\n    let mut i: usize = 1;\n    while i < a.len()\n        invariant 1 <= i && i <= a.len() && best < i\n        invariant forall |j in 0..i| a[j] <= a[best as int]\n        decreases a.len() - i\n    {{\n        if a[i] > a[best] {{ best = i; }}\n        i = i + 1;\n    }}\n    best\n}}", ("a[j] <= a[result as int]", "a[j] < a[result as int]"))
case("diff_squares", f"pub fn diff_squares(x: BigInt, y: BigInt) -> BigInt\n    ensures result == x * x - y * y;",
     f"pub fn diff_squares(x: BigInt, y: BigInt) -> BigInt {{ (x - y) * (x + y) }}", ("x * x - y * y", "x * x + y * y"))
case("scaled_sum4", f"pub fn scaled_sum4(a: BigUint, b: BigUint, c: BigUint, d: BigUint) -> BigUint\n    requires a <= {Q} && b <= {Q} && c <= {P} && d <= {P}\n    ensures result <= {3*Q+5*Q+7*P+11*P};",
     f"pub fn scaled_sum4(a: BigUint, b: BigUint, c: BigUint, d: BigUint) -> BigUint {{ 3 * a + 5 * b + 7 * c + 11 * d }}", (f"{3*Q+5*Q+7*P+11*P}", f"{3*Q+5*Q+7*P+11*P-1}"))
case("unrelated_constants", "pub fn unrelated_constants(x: BigInt) -> BigInt\n    requires x >= " + str(3**200) + "\n    ensures result >= " + str(3**200 + 5**150 + 7**130 + 11**100) + ";",
     f"pub fn unrelated_constants(x: BigInt) -> BigInt {{ x + {5**150} + {7**130} + {11**100} }}", (str(3**200 + 5**150 + 7**130 + 11**100), str(3**200 + 5**150 + 7**130 + 11**100 + 1)))
case("rosenbrock", f"pub fn rosenbrock(x: BigInt, y: BigInt) -> BigInt\n    ensures result >= 0;",
     f"pub fn rosenbrock(x: BigInt, y: BigInt) -> BigInt {{ let a = {Q} - x; let b = y - x * x; a * a + 100 * b * b }}", ("result >= 0", "result >= 1"))


def coverage(kamotsu, root, modules):
    """The obligations of one package, by module."""
    (root / "src").mkdir(parents=True)
    (root / "Kamotsu.toml").write_text(MANIFEST % ", ".join(f'"{name}"' for name, _, _ in modules))
    for name, spec, body in modules:
        (root / f"src/{name}.spec.mkt").write_text(spec + "\n")
        (root / f"src/{name}.mkt").write_text(body + "\n")
    env = {**os.environ, "KAMOTSU_EVIDENCE_CACHE": "off"}
    report = root / "report.json"
    run = subprocess.run([kamotsu, "--package", root, "proof-coverage", "--report", report],
                         env=env, capture_output=True, text=True)
    if not report.exists():
        raise SystemExit(run.stdout[-2000:] + run.stderr[-2000:])
    found = collections.defaultdict(list)
    for goal in json.loads(report.read_text())["obligations"]:
        found[goal["id"].split("::")[0]].append(goal)
    return found


def variants():
    for name, spec, body, false in cases:
        for k, (old, new) in enumerate(false):
            if old in spec:
                changed = spec.replace(old, new, 1), body
            else:
                changed = spec, body.replace(old, new, 1)
            if changed == (spec, body):
                raise ValueError(f"{name}: the edit {k} changes nothing")
            yield f"{name}_f{k}", *changed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kamotsu", type=Path)
    kamotsu = parser.parse_args().kamotsu.resolve()
    with tempfile.TemporaryDirectory(prefix="big-integer-corpus-") as tmp:
        true = coverage(kamotsu, Path(tmp) / "true", [c[:3] for c in cases])
        false = coverage(kamotsu, Path(tmp) / "false", list(variants()))
    goals = [goal for module in true.values() for goal in module]
    unproved = [goal["id"] for goal in goals if not goal["replayed"]]
    wide = sum((goal["evidence_profile"] or "").endswith("-big-integers/1") for goal in goals)
    accepted = [name for name, module in false.items() if all(goal["replayed"] for goal in module)]
    print(f"Replayed {len(goals) - len(unproved)} of {len(goals)} goals in {len(true)} modules, "
          f"{wide} under the big integer interpretation. Open: {', '.join(unproved) or 'none'}.")
    print(f"Left an obligation open in {len(false) - len(accepted)} of {len(false)} false variants.")
    if accepted:
        raise SystemExit(f"false contracts proved: {accepted}")
    if unproved != OPEN:
        raise SystemExit(f"expected these open goals: {OPEN}")


if __name__ == "__main__":
    main()
