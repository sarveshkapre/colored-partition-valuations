"""Replay project modules serially. Then independently check the theorem proof terms in Rust."""
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
work = root / "lean"
modules = (work / "modules.txt").read_text().splitlines() + ["AuditAxioms"]
env = dict(os.environ, LEAN_NUM_THREADS="1")

def in_lake(*args, **kwargs):
    return subprocess.run(["lake", "env", *args], cwd=work, env=env, check=True, **kwargs)

for module in modules:
    print(f"leanchecker {module}", flush=True)
    in_lake("leanchecker", "-v", module)
print(f"Lean replay passed for {len(modules)} modules.", flush=True)
if "--lean-only" in sys.argv[1:]:
    raise SystemExit(0)

decls = re.findall(r"^#print axioms (\S+)$", (work / "AuditAxioms.lean").read_text(), re.M)
exporter = shutil.which("leanexport") or shutil.which("lean4export")
checker = shutil.which("nanoda_bin")
if not exporter or not checker:
    raise SystemExit("Put leanexport (or lean4export) and nanoda_bin on PATH for independent replay.")
command = ["lake", "env", exporter, "AuditAxioms", "--", *decls]
print(f"Exporting {len(decls)} declarations and their proof dependencies for Nanoda.", flush=True)
with subprocess.Popen(command, cwd=work, env=env, stdout=subprocess.PIPE) as export:
    result = subprocess.run([checker, str(root / "tools/nanoda.json")], stdin=export.stdout, cwd=work, env=env)
    export.stdout.close()
    export_code = export.wait()
if result.returncode or export_code:
    raise SystemExit(f"Kernel replay failed: export={export_code}, nanoda={result.returncode}")
print("Independent Nanoda replay passed.", flush=True)
