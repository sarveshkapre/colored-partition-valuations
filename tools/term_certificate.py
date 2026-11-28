"""Verify the self-contained proof terms, or regenerate them from a built project."""
import argparse
import gzip
import os
import re
import shutil
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--export-to", type=Path, help="write a newly exported gzip to a new file")
args = parser.parse_args()
if args.export_to:
    commands = (root / "lean/AuditAxioms.lean").read_text()
    names = re.findall(r"^#print axioms (\S+)$", commands, re.M)
    exporter = shutil.which("leanexport") or shutil.which("lean4export")
    if not exporter:
        raise SystemExit("Add leanexport or lean4export to PATH.")
    cmd = ["lake", "env", exporter, "AuditAxioms", "--", *names]
    with args.export_to.open("xb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0, compresslevel=7) as gz:
            with subprocess.Popen(cmd, cwd=root / "lean", stdout=subprocess.PIPE,
                                  env=dict(os.environ, LEAN_NUM_THREADS="1")) as proc:
                shutil.copyfileobj(proc.stdout, gz)
                if proc.wait():
                    raise SystemExit("Export failed; discard the partial output.")
    print(f"Exported the {len(names)} named declarations and their proof dependencies.")
else:
    checker = shutil.which("nanoda_bin")
    if not checker:
        raise SystemExit("Add nanoda_bin to PATH.")
    with gzip.open(root / "evidence/proof-terms.ndjson.gz", "rb") as terms:
        with subprocess.Popen([checker, str(root / "tools/nanoda.json")],
                              stdin=subprocess.PIPE, cwd=root) as proc:
            shutil.copyfileobj(terms, proc.stdin)
            proc.stdin.close()
            if proc.wait():
                raise SystemExit("The independent kernel rejected the export.")
    print("The independent kernel accepted the supplied proof-term certificate.")
