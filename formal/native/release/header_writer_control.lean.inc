theorem changedCoreDisagrees :
    coreByte 0 40 0 (fun _ => 0) 0 0 = 77 ∧
    wire 0 40 0 (fun _ => 0) 0 0 = 78 ∧
    coreByte 0 40 0 (fun _ => 0) 0 0 ≠ wire 0 40 0 (fun _ => 0) 0 0 := by decide
end Norito.Release.HeaderWriterControl
