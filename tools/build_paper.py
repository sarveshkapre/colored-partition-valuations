"""Typeset the review manuscript without touching its sources or the supplied PDF."""
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--output", type=Path, help="write a copy to this new file")
parser.add_argument("--exact", action="store_true", help="require the distribution PDF hash")
args = parser.parse_args()
source = Path(__file__).resolve().parents[1] / "manuscript"
digest = lambda data: hashlib.sha256(data).hexdigest()
if args.output and args.output.exists():
    raise SystemExit("Choose a new output file.")
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    for path in source.glob("*.tex"):
        shutil.copyfile(path, work / path.name)
    env = dict(os.environ, SOURCE_DATE_EPOCH="1795737600", FORCE_SOURCE_DATE="1",
               TEXMFVAR=str(work / "tex-var"), TEXMFCONFIG=str(work / "tex-config"),
               TEXMFHOME=str(work / "tex-home"))
    for run in range(3):
        proc = subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error",
                               "-interaction=nonstopmode", "main.tex"],
                              env=env, cwd=work, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        if proc.returncode:
            raise SystemExit(proc.stdout[-5000:])
    log = (work / "main.log").read_text(errors="replace")
    suspect = re.findall(r"^.*(?:Overfull \\[hv]box|Missing character:|LaTeX Warning:|Package rerunfilecheck Warning:).*$", log, re.M)
    if suspect:
        raise SystemExit("\n".join(suspect))
    pdf = (work / "main.pdf").read_bytes()
reference = source / "main.pdf"
matches = reference.exists() and digest(pdf) == digest(reference.read_bytes())
print("Three pdfLaTeX passes completed with resolved references and no overfull boxes.")
print("Rebuilt PDF SHA-256:", digest(pdf))
print("Matches packaged PDF:", matches)
if args.exact and not matches:
    raise SystemExit("Byte comparison failed. Compare pdfTeX and package versions.")
if args.output:
    with args.output.open("xb") as out:
        out.write(pdf)
