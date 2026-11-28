"""Export both Comparator environments from a built, pinned Lean project.

Run with 'lake env python3 -B ../comparator/export_inputs.py NEW_DIRECTORY'
inside lean/. The destination must be new. The proof modules, compiled Mathlib
and matching leanexport must already be available.
"""
import argparse
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("destination", type=Path)
args = parser.parse_args()
source = Path(__file__).resolve().parent
dest = args.destination.resolve()
config = json.loads((source / "comparator.json").read_text())
# Lake 4.36.0 comparator's builtinTargets and primitiveTargets. These built-ins
# must be present in both environments even when a theorem does not use them.
primitives = (
    "Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble "
    "Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList "
    "Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam "
    "semiOutParam outParam"
).split()
targets = (["Quot", "Quot.mk", "Quot.lift", "Quot.ind"] + config["theorem_names"]
           + config["permitted_axioms"] + primitives)
lean = shutil.which("lean")
exporter = shutil.which("leanexport")
if not lean or not exporter or not os.environ.get("LEAN_PATH"):
    parser.error("Run inside the built project using the pinned Lake environment.")
if "version 4.36.0," not in subprocess.check_output([lean, "--version"], text=True):
    parser.error("Lean 4.36.0 is required.")
paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
dest.mkdir(mode=0o700)
with tempfile.TemporaryDirectory() as build:
    work = Path(build)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *paths]))
    # Recompile the bridge from the same distributed source as the main build.
    for path in [source.parent / "lean/ReviewBridge.lean", source / "Challenge.lean", source / "Solution.lean"]:
        shutil.copyfile(path, work / path.name)
        subprocess.run([lean, "-o", path.stem + ".olean", path.name], cwd=work, env=env, check=True)
    for module in ("Challenge", "Solution"):
        with (work / (module + ".ndjson")).open("wb") as out:
            subprocess.run([exporter, module, "--", *targets], cwd=work, env=env, stdout=out, check=True)
    for module in ("Challenge", "Solution"):
        shutil.copyfile(work / (module + ".ndjson"), dest / (module.lower() + ".ndjson"))
    shutil.copyfile(source / "comparator.json", dest / "comparator.json")
