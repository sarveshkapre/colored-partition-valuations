"""Find the project's audited theorems and list the axiom declarations in the exchange file."""
import gzip
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parents[1]
expected = re.findall(r"^#print axioms (\S+)$", (root / "lean/AuditAxioms.lean").read_text(), re.M)
allowed = set(json.loads((root / "tools/nanoda.json").read_text())["permitted_axioms"])
names = {0: ""}
theorems = set()
axioms = set()
with gzip.open(root / "evidence/proof-terms.ndjson.gz", "rt", encoding="utf-8") as src:
    metadata = json.loads(next(src))["meta"]
    for line in src:
        # The exporter writes sorted object keys. Skip expression nodes.
        if line.startswith('{"in":'):
            record = json.loads(line)
            segment = record.get("str", record.get("num"))
            prefix = names[segment["pre"]]
            suffix = str(segment.get("str", segment.get("i")))
            names[record["in"]] = prefix + "." + suffix if prefix else suffix
        elif line.startswith('{"thm":'):
            thm = json.loads(line)["thm"]
            if "value" not in thm:
                raise SystemExit("Theorem lacks a proof")
            theorems.add(names[thm["name"]])
        elif line.startswith('{"axiom":'):
            axioms.add(names[json.loads(line)["axiom"]["name"]])

if set(expected) - theorems or axioms != allowed:
    raise SystemExit("Required theorem proof or expected axiom list differs")
print("Exporter and toolchain:", json.dumps(metadata, sort_keys=True))
print("Axioms:", ", ".join(sorted(axioms)))
print(f"Found all {len(expected)} audited names as theorems with proof values.")
for name in expected:
    print(name)
