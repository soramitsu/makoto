import CorePrograms
import WorkspaceAll

open Windows

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem workspace_core (input : List (Fin 256)) :
    Source.Agrees workspaceSource program input (fromStream input) 0 := by
  exact ⟨36, by cbv, Source.ExactPrefix.empty (fromStream input).input (workspace_all {})⟩

#print axioms workspace_core
