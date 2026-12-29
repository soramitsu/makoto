"""Exercise plan approval, provider changes and verification with a qualified provider.

The compiler must already name the provider in unix-providers-qualified.txt. With an
unqualified one, --unqualified checks that no release can use it.
"""

import argparse
import json
import os
from pathlib import Path
import platform
import shutil
import tempfile

from build import HOSTS, inventory, tool
from fixture import BUILD, RECIPES, VARIABLE, compiler, package, released, require


def changed(archive):
    """The archive with another member date, which every linker still accepts."""
    require(archive[:8] == b"!<arch>\n" and archive[24:25] == b"0", "unexpected archive date")
    return archive[:24] + b"1" + archive[25:]


def check(kamotsu, target, original, tmp, unqualified):
    provider, root = tmp / "provider", package(tmp)
    shutil.copytree(original, provider)
    lock, archive = provider / "provider.lock", provider / "lib/libcrypto.a"
    saved, pristine = lock.read_bytes(), archive.read_bytes()
    require(inventory(target, provider) == saved, "the lock differs from the files")
    run = compiler(kamotsu, root, provider)
    published = root / "target/release"

    def refused(*codes, args=BUILD, absent=False):
        run(*args, absent=absent, failure=codes)

    refused("C0721", absent=True)
    if unqualified:
        # A correct lock is no qualification.
        refused("C0712")
        require(not published.exists(), "a refused build published a release")
        print(f"{target}: no release links the unqualified provider {tool(saved)}")
        return

    def plan():
        data = run("plan", "--release", "--resolve-tools")["plan"]
        require(data["recipe"]["id"] == RECIPES[target], data["recipe"])
        require(data["host_libraries"]["provider_lock"] == tool(saved), data["host_libraries"])
        approval, = data["approvals"]
        require(approval["status"] == "measured", approval)
        return approval["approval_digest"]

    approved = plan()
    approval = (*BUILD, "--expect-plan", approved)
    # A changed archive under the old lock.
    archive.write_bytes(changed(pristine))
    refused("C0712")
    # The same archive under a correct new lock: no longer the qualified provider.
    lock.write_bytes(inventory(target, provider))
    refused("C0712")
    refused("K0007", args=approval)
    require(not published.exists(), "a refused build published a release")

    archive.write_bytes(pristine)
    lock.write_bytes(saved)
    require(plan() == approved, "restoring the provider changed the plan")
    release = run(*approval)["release"]
    ofuda, binary = released(root, release)
    certificate = json.loads(ofuda.read_bytes())
    require(certificate["codegen"]["recipe"]["id"] == RECIPES[target], certificate["codegen"])
    require(dict(id="unix-static-crypto/1", digest=tool(saved)) in certificate["runtime"]["components"],
            certificate["runtime"])
    first = ofuda.read_bytes(), binary.read_bytes()
    ofuda, binary = released(root, run(*BUILD, "--locked")["release"])
    require((ofuda.read_bytes(), binary.read_bytes()) == first, "the locked release differs")

    verify = ("verify", "--unreviewed", "--policy", "Kotowari.toml", ofuda, binary)
    require(run(*verify)["verify"]["outcome"] == "accepted", "verification failed")
    refused("C0721", args=verify, absent=True)
    archive.write_bytes(changed(pristine))
    refused("C0712", args=verify)
    lock.write_bytes(inventory(target, provider))
    refused("C0712", args=verify)
    print(f"{target}: released, reproduced and verified with {tool(saved)}; absent, changed and "
          "relocked providers and an obsolete approval were refused")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--kamotsu", type=Path, required=True)
    parser.add_argument("--unqualified", action="store_true", help="the compiler does not name this provider")
    args = parser.parse_args()
    target = HOSTS.get((platform.system(), platform.machine()))
    if not target or not os.environ.get(VARIABLE):
        parser.error(f"requires macOS on Apple ARM64 or Linux, and a provider in {VARIABLE}")
    with tempfile.TemporaryDirectory(prefix="makoto provider controls ") as work:
        check(args.kamotsu.resolve(), target, Path(os.environ[VARIABLE]).resolve(strict=True),
              Path(work).resolve(), args.unqualified)
