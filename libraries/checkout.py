"""Populate the independent library repositories pinned in sources.toml."""

import argparse
import hashlib
from importlib import import_module
import io
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import tomllib

EXPORT_SOURCES = "export-sources.toml"


def git(directory, *args):
    """Keep inspection read-only, including Git's optional index refresh."""
    result = subprocess.run(
        ["git", "--no-optional-locks", *args], cwd=directory, capture_output=True
    )
    if result.returncode:
        detail = result.stderr.decode(errors="replace").strip()
        raise ValueError(f"git {args[0]} failed {detail}")
    return result.stdout


def fetch_revision(directory, revision):
    """Retry only transient transport failures, always at the same immutable pin."""
    transient = ("ssl connection timeout", "connection timed out", "operation timed out",
                 "connection reset by peer", "could not resolve host:", "returned error: 502",
                 "returned error: 503", "returned error: 504")
    for delay in (2, 6, None):
        try:
            git(directory, "fetch", "--depth=1", "--no-tags", "origin", revision)
            return
        except ValueError as error:
            detail = str(error).lower()
            if delay is None or not any(reason in detail for reason in transient):
                raise
            print(f"{directory.name}: transient Git fetch failure, retrying in {delay}s",
                  file=sys.stderr, flush=True)
            time.sleep(delay)


def regular_file(root, name):
    """Refuse symlinks anywhere between the checkout root and the file."""
    path = root / name
    if path.resolve() != path or not path.is_file():
        raise ValueError(f"expected a regular file at {path}")
    return path


def digest_files(root, entries):
    digest = hashlib.sha256()
    for mode, name in entries:
        path = regular_file(root, os.fsdecode(name))
        digest.update(mode + b" " + name + b"\0")
        with path.open("rb") as stream:
            digest.update(hashlib.file_digest(stream, "sha256").digest())
    return digest.hexdigest()


def source_digest(directory: Path) -> str:
    """Hash tracked files in Git index order, independently of Git's object IDs.

    Each record contains the ASCII index mode, a space, the raw path, a NUL
    byte and the 32 binary bytes of the file's SHA-256 digest.
    """
    if directory.is_symlink():
        raise ValueError(f"refusing symlink {directory}")
    root = directory.resolve()
    entries = []
    for entry in git(root, "ls-files", "--stage", "-z").split(b"\0"):
        if not entry:
            continue
        metadata, name = entry.split(b"\t", 1)
        mode, _, stage = metadata.split()
        if mode not in (b"100644", b"100755") or stage != b"0":
            raise ValueError(f"expected a tracked regular file at {os.fsdecode(name)}")
        entries.append((mode, name))
    return digest_files(root, entries)


def exported_digests(directory, names):
    """Hash every file in the finished packages, including non-compiler inputs."""
    if sorted(p.name for p in directory.iterdir()) != sorted(names):
        raise ValueError("unexpected packages in linked export")
    result = {}
    for name in sorted(names):
        root = directory / name
        if root.is_symlink() or not root.is_dir():
            raise ValueError(f"expected package directory at {root}")
        entries = []
        for path in root.rglob("*"):
            if path.is_symlink() or path.name == ".git":
                raise ValueError(f"unexpected entry at {path}")
            if not path.is_dir():
                mode = b"100755" if path.stat().st_mode & 0o100 else b"100644"
                entries.append((mode, os.fsencode(path.relative_to(root))))
        result[name] = digest_files(root, sorted(entries, key=lambda e: e[1]))
    return result


def closure_digest(digests):
    digest = hashlib.sha256()
    for name, sha256 in sorted(digests.items()):
        digest.update(name.encode("ascii") + b"\0" + bytes.fromhex(sha256))
    return digest.hexdigest()


def load_sources(root, manifest="sources.toml"):
    sources = tomllib.loads(regular_file(root, manifest).read_text(encoding="utf-8"))
    packages = sources.get("libraries")
    if not isinstance(packages, dict) or not packages:
        raise ValueError(f"expected library pins in {manifest}")
    for name, pin in packages.items():
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_-]{0,63}", name):
            raise ValueError(f"invalid package name {name!r}")
        if not isinstance(pin, dict) or set(pin) != {"url", "revision", "sha256"}:
            raise ValueError(f"{name} needs url, revision and sha256")
        if not re.fullmatch(r"https://github\.com/[A-Za-z0-9-]+/[A-Za-z0-9_-][A-Za-z0-9_.-]*", pin["url"]):
            raise ValueError(f"invalid GitHub URL for {name}")
        for key, size in (("revision", 40), ("sha256", 64)):
            if not re.fullmatch(f"[0-9a-f]{{{size}}}", pin[key]):
                raise ValueError(f"invalid {key} for {name}")
    return packages


def load_export_sources(root):
    """Return the commits that the reviewed exports and the studies start from."""
    return load_sources(root, EXPORT_SOURCES)


def has_commit(directory, revision):
    try:
        git(directory, "cat-file", "-e", revision + "^{commit}")
    except ValueError:
        return False
    return True


def fetch_export_commit(root, directory, name):
    """Exports read an older commit than the checkout once its pin has moved."""
    if (root / EXPORT_SOURCES).exists():
        pin = load_export_sources(root).get(name)
        if pin and not has_commit(directory, pin["revision"]):
            fetch_revision(directory, pin["revision"])


def verify(directory, name, pin):
    metadata = directory / ".git"
    if directory.is_symlink() or metadata.is_symlink() or not metadata.exists():
        raise ValueError(f"expected an independent Git checkout at {directory}")
    origin = git(directory, "config", "--local", "--get", "remote.origin.url").decode().strip()
    if origin.removesuffix(".git") != pin["url"].removesuffix(".git"):
        raise ValueError("origin differs from the pinned repository")
    if git(directory, "rev-parse", "HEAD").decode().strip() != pin["revision"]:
        raise ValueError(f"expected revision {pin['revision']}, existing checkout preserved")
    if git(directory, "status", "--porcelain", "--untracked-files=all"):
        raise ValueError("local changes present, existing checkout preserved")
    if source_digest(directory) != pin["sha256"]:
        raise ValueError("source SHA-256 mismatch")
    manifest = regular_file(directory, "Kamotsu.toml")
    package = tomllib.loads(manifest.read_text(encoding="utf-8")).get("package")
    if not isinstance(package, dict) or package.get("name") != name:
        raise ValueError("Kamotsu package name mismatch")


def checkout(root, name, pin, check):
    destination = root / name
    if destination.exists() or destination.is_symlink():
        verify(destination, name, pin)
        if not check:
            fetch_export_commit(root, destination, name)
        return
    if check:
        raise ValueError("checkout missing")
    with tempfile.TemporaryDirectory(prefix=f".{name}-", dir=root) as temporary:
        staged = Path(temporary) / name
        staged.mkdir()
        git(staged, "init", "--object-format=sha1")
        # The pin covers the checked-out bytes. Keep LF files intact even
        # when the developer uses automatic CRLF conversion elsewhere.
        git(staged, "config", "--local", "core.autocrlf", "false")
        git(staged, "remote", "add", "origin", pin["url"])
        fetch_revision(staged, pin["revision"])
        git(staged, "checkout", "--detach", pin["revision"])
        verify(staged, name, pin)
        fetch_export_commit(root, staged, name)
        if destination.exists() or destination.is_symlink():
            raise ValueError(f"checkout appeared during download at {destination}")
        staged.rename(destination)


def release_patches(root, packages, *, services=False):
    manifest = tomllib.loads(regular_file(root, "sources.toml").read_text(encoding="utf-8"))
    patches = manifest.get("release", {})
    if not isinstance(patches, dict):
        raise ValueError("expected a table of release patches")
    if services:
        # Each patch applies to the original Git tree. A services version
        # replaces the ordinary patch for that library, never stacks on it.
        migrations = manifest.get("services", {})
        if not isinstance(migrations, dict):
            raise ValueError("expected a table of services patches")
        patches = patches | migrations
    for name, spec in patches.items():
        if (name not in packages or not isinstance(spec, dict)
                or set(spec) != {"patch", "patch_sha256", "sha256"}
                or not re.fullmatch(r"[a-zA-Z0-9_-]+\.patch", spec["patch"])
                or not re.fullmatch("[0-9a-f]{64}", spec["sha256"])):
            raise ValueError(f"invalid release pin for {name}")
        patch = regular_file(root, "patches/" + spec["patch"]).read_bytes()
        if hashlib.sha256(patch).hexdigest() != spec["patch_sha256"]:
            raise ValueError(f"{name} patch SHA-256 mismatch")
        spec["bytes"] = patch
    return patches


def export_package(root, destination, name, pin, overlay):
    """Use the exact upstream tree, even when the developer has local edits."""
    repo = root / name
    if repo.is_symlink() or not (repo / ".git").exists():
        raise ValueError(f"missing {name} repository, run checkout.py first")
    if not has_commit(repo, pin["revision"]):
        raise ValueError(f"{name} lacks export commit {pin['revision']}, run checkout.py first")
    archive = git(repo, "archive", "--format=tar", pin["revision"])
    out = destination / name
    out.mkdir()
    with tarfile.open(fileobj=io.BytesIO(archive)) as files:
        for member in files:
            parts = Path(member.name).parts
            if (not parts or Path(member.name).is_absolute() or ".." in parts
                    or ".git" in parts or not (member.isfile() or member.isdir())):
                raise ValueError(f"unexpected archive entry in {name}")
            if member.isfile():
                path = out / member.name
                path.parent.mkdir(parents=True, exist_ok=True)
                with path.open("xb") as stream:
                    shutil.copyfileobj(files.extractfile(member), stream)
                path.chmod(0o755 if member.mode & 0o111 else 0o644)
    # Make the export its own Git root during patch application. The parent
    # directory might itself be a repository. Never consult the user's index.
    git(out, "init", "--object-format=sha1")
    git(out, "-c", "core.autocrlf=false", "add", "--force", ".")
    if source_digest(out) != pin["sha256"]:
        raise ValueError(f"{name} upstream SHA-256 mismatch")
    if overlay:
        result = subprocess.run(["git", "apply", "--index", "-"], cwd=out,
                                input=overlay["bytes"], capture_output=True)
        if result.returncode or source_digest(out) != overlay["sha256"]:
            raise ValueError(f"{name} release patch or resulting SHA-256 mismatch")
    shutil.rmtree(out / ".git")
    manifest = tomllib.loads(regular_file(out, "Kamotsu.toml").read_text(encoding="utf-8"))
    if manifest["package"]["name"] != name:
        raise ValueError(f"{name} manifest mismatch")
    return manifest.get("dependencies", {})


def export_release(root, packages, patches, package, destination, *, services=False):
    """Publish a complete scratch tree only after every pin has matched."""
    if destination.exists() or destination.is_symlink():
        raise ValueError(f"destination already exists at {destination}")
    with tempfile.TemporaryDirectory(dir=destination.parent) as tmp:
        stage = Path(tmp).resolve() / "export"
        stage.mkdir()
        todo, done = [package], set()
        while todo:
            name = todo.pop()
            if name in done:
                continue
            if name not in packages:
                raise ValueError(f"missing catalog pin for {name}")
            deps = export_package(root, stage, name, packages[name], patches.get(name))
            done.add(name)
            for dep, request in deps.items():
                if not isinstance(request, dict) or request.get("path") != f"../{dep}":
                    raise ValueError(f"expected a pinned sibling for {name} dependency {dep}")
                todo.append(dep)
        if services:
            manifest = tomllib.loads(regular_file(stage / package, "Kamotsu.toml").read_text(encoding="utf-8"))
            if manifest["toolchain"]["makoto"] != "0.2.0":
                raise ValueError(f"{package} has no Makoto 0.2 export")
        stage.rename(destination)
        return sorted(done)


def host_patches(root, packages, patches):
    """The host closure uses its own dependency overlays, including Norito."""
    extra = release_patches(root / "studies/host-callers", packages, services=True)
    if extra.keys() & patches.keys():
        raise ValueError("a host patch would replace an existing catalog patch")
    return patches | extra


def export_catalog(root, packages, patches, package, destination, *, services=False):
    """Return the final package digests for a verified catalog export."""
    linked = {}
    if services:
        manifest = tomllib.loads(regular_file(root, "sources.toml").read_text(encoding="utf-8"))
        linked = manifest.get("linked_services", {})
        if not isinstance(linked, dict):
            raise ValueError("expected a table of linked services exports")
        for name, digest in linked.items():
            if (name not in packages or name in patches or not isinstance(digest, str)
                    or not re.fullmatch("[0-9a-f]{64}", digest)):
                raise ValueError(f"invalid linked services pin for {name}")
    if package not in linked:
        names = export_release(root, packages, patches, package, destination, services=services)
        return {name: patches.get(name, packages[name])["sha256"] for name in names}

    if destination.exists() or destination.is_symlink():
        raise ValueError(f"destination already exists at {destination}")
    # Load the generator from this checkout only. Never import code from
    # a library being exported. The hyphenated study is also a standalone CLI.
    prefix = f"{__package__}." if __package__ else ""
    contracts = import_module(prefix + "studies.host-callers.contracts")
    report = import_module(prefix + "studies.host-callers.report")
    with tempfile.TemporaryDirectory(dir=destination.parent) as tmp:
        stage = Path(tmp).resolve() / "export"
        names = export_release(root, packages, host_patches(root, packages, patches),
                               package, stage, services=True)
        contracts.strengthen(stage, package, report.inventory)
        digests = exported_digests(stage, names)
        if closure_digest(digests) != linked[package]:
            raise ValueError(f"{package} linked services SHA-256 mismatch")
        stage.rename(destination)
        return digests


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--export-release", nargs=2, metavar=("PACKAGE", "NEW_DIRECTORY"),
                      help="export a verified release closure from pinned Git objects, including release patches")
    mode.add_argument("--export-services", nargs=2, metavar=("PACKAGE", "NEW_DIRECTORY"),
                      help="export a Makoto 0.2 package with its pinned services patches and dependencies")
    mode.add_argument("--check", action="store_true", help="verify local checkouts offline")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    try:
        packages = load_sources(root)
        services = args.export_services is not None
        patches = release_patches(root, packages, services=services)
        if args.export_release or args.export_services:
            name, dest = args.export_release or args.export_services
            digests = export_catalog(root, load_export_sources(root), patches, name, Path(dest),
                                     services=services)
            for item, digest in digests.items():
                print(f"{item} {digest} exported")
            return 0
    except (OSError, ValueError, TypeError, KeyError, tarfile.TarError) as exc:
        parser.error(str(exc))
    failed = False
    for name, pin in packages.items():
        try:
            checkout(root, name, pin, args.check)
        except (OSError, ValueError) as exc:
            print(f"{name} failed — {exc}")
            failed = True
        else:
            print(f"{name} {pin['revision']} verified")
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
