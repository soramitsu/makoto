"""Compare every continuous-run recording with the earlier unaltered C run."""
import argparse
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile

from regenerate_sail import file_sha
from sail_preflight import check


PIN = "ddc3e979d8cb1cb3ce6cc6bed8ae4871f27c71930e7682a958abd5b263129029"
PREFIX = "native-recordings/recordings/continuous/run/"


def archive(path):
    check(file_sha(path)==PIN,"wrong companion recording archive")
    files = {}
    with ZipFile(path) as z:
        for item in z.infolist():
            if item.filename.startswith(PREFIX) and not item.is_dir():
                name = item.filename.removeprefix(PREFIX)
                check(name not in files,"duplicate recording")
                with z.open(item) as f:
                    files[name]=[item.file_size,hashlib.file_digest(f,"sha256").hexdigest()]
    expect = {f"{i}/{n}" for i in range(33) for n in ("pc.bin","out","memory.bin")}
    check(files.keys()==expect | {"bank.bin","branches.bin","control.bin","instructions.bin",
                                  "opening.bin","steps.log"} and
          files["instructions.bin"][0] == 1303714456, "wrong recording inventory")
    return files


def local(path):
    records = {}
    for p in path.rglob("*"):
        check(not p.is_symlink(),"symlink in recording")
        if p.is_file():
            records[p.relative_to(path).as_posix()] = [p.stat().st_size,file_sha(p)]
    return records


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--recordings",required=True,type=Path)
    p.add_argument("--run",action="append",type=Path,default=[])
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output",type=Path)
    mode.add_argument("--verify",type=Path)
    args=p.parse_args()
    files=archive(args.recordings)
    for root in args.run:
        check(local(root)==files,"different run "+str(root))
    doc=dict(recordings=PIN,files=files,bytes=sum(v[0] for v in files.values()))
    data=json.dumps(doc,sort_keys=True,indent=2)+"\n"
    if args.output:
        with args.output.open("x") as f:
            f.write(data)
    else:
        check(args.verify.read_text()==data,"wrong recorded observations")
    print(f"Matched {len(files)} files and {doc['bytes']} bytes in the reference and {len(args.run)} local runs.")


if __name__=="__main__":
    main()
