import StackPatch

namespace Windows

def patchFrame (cut value : Nat) (f : WriteFrame) : WriteFrame :=
  {f with state := patch cut value f.state}

end Windows
