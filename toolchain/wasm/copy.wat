;; Assemble with wat2wasm copy.wat -o copy.wasm.
(module
  (import "kamotsu" "read"
    (func $read (param i32 i32 i32 i32) (result i32)))
  (import "kamotsu" "write"
    (func $write (param i32 i32 i32 i32) (result i32)))
  (memory (export "memory") 1)
  (data (i32.const 0) "input.txtsrc/out.mkt")
  (func (export "generate") (local $len i32)
    (local.set $len (call $read (i32.const 0) (i32.const 9) (i32.const 32) (i32.const 4096)))
    (if (i32.gt_u (local.get $len) (i32.const 4096)) (then unreachable))
    (drop (call $write (i32.const 9) (i32.const 11) (i32.const 32) (local.get $len)))))
