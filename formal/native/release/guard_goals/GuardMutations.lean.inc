theorem differentGuardOffset : decode @0@ @1@ ≠ some (.load @2@ @2@ @3@) := by decide +kernel
theorem differentSpillWord : decode @4@ @5@ ≠ some (.store @2@ 29 @6@) := by decide +kernel
theorem compareGuardToItself : decode @7@ @8@ ≠ some (.compare @9@ @10@) := by decide +kernel
theorem branchWhenEqual : decode @11@ @12@ ≠ some (.bne @13@) := by decide +kernel
theorem redirectFailureCall : decode @13@ @14@ ≠ some (.bl @15@) := by decide +kernel
theorem clobberFramePointer : edges releaseEnv mutDepth @16@ @17@ @18@ 2852127741 @19@ @20@ = false := by decide +kernel
theorem overwriteGuardInBody : edges releaseEnv mutDepth @16@ @17@ @18@ @21@ @19@ @20@ = false := by decide +kernel
theorem skipGuardAndInvokeFailure : edges releaseEnv mutDepth @16@ @17@ @18@ @22@ @19@ @20@ = false := by decide +kernel
theorem skipGuardAndUseOldFlags : edges releaseEnv mutDepth @16@ @17@ @18@ @23@ @19@ @20@ = false := by decide +kernel
