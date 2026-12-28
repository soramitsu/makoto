"""Keep the interface of the two pinned ARM readers for the callback imports."""
import json
from pathlib import Path

if __package__:
    from .regenerated_recorder import encoded, invoke
else:
    from regenerated_recorder import encoded, invoke

HERE = Path(__file__).resolve().parent
DATA = ("RetailBoot", "HiddenDispatchData")
PROOFS = {k: tuple(v) for k, v in json.loads((HERE / "recorder_checks/proofs.json").read_bytes()).items()}


def inputs(directory):
    return json.loads(invoke("inputs", paths=[directory]))


def checked(sources):
    return json.loads(invoke("checked", (HERE / "step_stream.h").read_bytes(), encoded(sources)))
