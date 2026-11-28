"""Check the package SHA-256 manifest before building in a fresh extraction."""
import hashlib
import os
import re
from pathlib import Path, PurePosixPath

root = Path(__file__).resolve().parents[1]
entries = {}
for line in (root / "SHA256SUMS").read_text().splitlines():
    match = re.fullmatch(r"([a-f0-9]{64})  (.+)", line)
    if not match:
        raise SystemExit("Invalid manifest record")
    expected, name = match.groups()
    relative = PurePosixPath(name)
    if relative.is_absolute() or ".." in relative.parts or ".git" in relative.parts or name in entries:
        raise SystemExit("Unsafe or duplicate manifest name")
    path = root / relative
    if path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise SystemExit("Digest mismatch: " + name)
    entries[name] = expected
found = set()
for dirname, directories, filenames in os.walk(root):
    parent = Path(dirname)
    if parent == root:
        # A clone has a .git directory; a linked worktree has a .git file.
        directories[:] = [name for name in directories if name != ".git"]
        filenames = [name for name in filenames if name != ".git"]
    for name in directories:
        if name == ".git" or (parent / name).is_symlink():
            raise SystemExit("Unexpected nested repository or directory link")
    found.update((parent / name).relative_to(root).as_posix() for name in filenames)
if found != set(entries) | {"SHA256SUMS"}:
    raise SystemExit("The directory contains missing or additional files. Check a fresh extraction.")
print(f"All {len(entries)} manifest entries verified, with no additional files.")
