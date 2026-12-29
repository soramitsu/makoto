def bad_alias := arguments @0@ @1@ @2@ @3@ (depth @0@) @4@ (fp @0@)
theorem rejects_alias : bad_alias.any (fun (s,b) => decide (valid (depth @0@) s b 32 64)) = false := by decide +kernel
def bad_outside := arguments @0@ @1@ @5@ @3@ (depth @0@) @4@ (fp @0@)
theorem rejects_outside : bad_outside.any (fun (s,b) => decide (valid (depth @0@) s b 32 64)) = false := by decide +kernel
def bad_callee := arguments @0@ @1@ @6@ @7@ (depth @0@) @4@ (fp @0@)
theorem rejects_callee : bad_callee.any (fun (s,b) => decide (valid (depth @0@) s b 32 64)) = false := by decide +kernel
theorem rejects_skip : edgeOK env f fp sites (@8@,0x14000002) = false := by decide +kernel
theorem rejects_fp_clobber : edgeOK env f fp sites (@9@,0xaa0003fd) = false := by decide +kernel
