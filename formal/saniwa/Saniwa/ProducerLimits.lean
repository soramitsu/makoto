module

import all Lean.Shell

/-- The pinned shell keeps its runtime resource controls private. Keep their
    use confined to this module while sharing the exporter with the frontend. -/
public def Saniwa.setProducerLimits : IO Unit := do
  Lean.Internal.setMaxMemory (2048 * 1024 * 1024)
  Lean.Internal.setMaxHeartbeat 200000000
