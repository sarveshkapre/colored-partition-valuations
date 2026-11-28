"""Re-elaborate the audit commands and check their output against the permitted axioms."""
import json
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parents[1]
lean = root / "lean"
expected = re.findall(r"^#print axioms (\S+)$", (lean / "AuditAxioms.lean").read_text(), re.M)
allowed = set(json.loads((root / "tools/nanoda.json").read_text())["permitted_axioms"])
proc = subprocess.run(["lake", "env", "lean", "AuditAxioms.lean"], cwd=lean,
                      check=True, text=True, stdout=subprocess.PIPE)
seen = {}
for name, items in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", proc.stdout):
    axioms = {word.strip() for word in items.split(",") if word.strip()}
    if name in seen or axioms - allowed:
        raise SystemExit("Unexpected axiom report for " + name)
    seen[name] = axioms
if list(seen) != expected or len(set(expected)) != len(expected):
    raise SystemExit("Missing, repeated, or reordered theorem reports")
print(proc.stdout.strip())
print(f"{len(seen)} theorem reports satisfy the configured axiom policy.")
