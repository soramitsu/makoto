import DataCallTrace

/-- Calls with value arguments, against the recorded observations. -/
def main : List String → IO Unit := Makoto.S1.Raw.Full.Calls.Trace.compare Makoto.S1.Raw.Full.Calls.values none
