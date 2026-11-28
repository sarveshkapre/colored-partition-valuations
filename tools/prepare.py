"""Extract the pinned source snapshot without fetching packages or replacing existing files."""
import hashlib
from pathlib import Path
import shutil
import tarfile
import tempfile

root = Path(__file__).resolve().parents[1]
archive = root / "dependencies/sources.tar.gz"
expected = (root / "dependencies/sources.sha256").read_text().split()[0]
if hashlib.sha256(archive.read_bytes()).hexdigest() != expected:
    raise SystemExit("Source archive hash mismatch")
destination = root / "lean/vendor"
if destination.exists():
    raise SystemExit("vendor already exists. Use a fresh extraction to repeat the clean build.")
with tempfile.TemporaryDirectory(dir=root / "lean") as temp:
    stage = Path(temp) / "vendor"
    stage.mkdir()
    with tarfile.open(archive) as source:
        for member in source:
            path = Path(member.name)
            if not member.isfile() or path.is_absolute() or ".." in path.parts:
                raise ValueError(f"Invalid archive member: {path}")
            out = stage / path
            out.parent.mkdir(exist_ok=True, parents=True)
            with out.open("xb") as write:
                shutil.copyfileobj(source.extractfile(member), write)
    stage.rename(destination)
print("Verified and extracted nine pinned upstream source packages.")
