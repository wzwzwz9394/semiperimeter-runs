"""Check the module sources. Pass --build for a serial Lean compilation."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
args = argparse.ArgumentParser(description=__doc__)
args.add_argument("--upstream", type=Path, help="Use a local Affine Elliott source for the hash check")
args.add_argument("--build", action="store_true", help="Build from scratch using the pinned Lake dependencies")
options = args.parse_args()
packages = root / ".lake/packages"
if options.build and options.upstream:
    args.error("--build uses the pinned Lake checkout")
upstream = options.upstream.resolve() if options.upstream else packages / "AffineElliott"
own = {"Bridge", "A385812.Specification", "A385812.Elementary", "A385812.Transfer", "A385812", "Audit437"}
with (root / "verification/modules.tsv").open() as stream:
    rows = list(csv.DictReader(stream, delimiter="\t"))
names = {r["module"] for r in rows}
if len(names) != len(rows) or len(rows) != 4519 or not own <= names or "ElliottChallenge" in names:
    raise SystemExit("Incorrect module closure")

def source(name):
    directory = root if name in own else upstream
    return directory, Path(*name.split(".")).with_suffix(".lean")

for r in rows:
    name = r["module"]
    folder, src = source(name)
    if hashlib.sha256((folder / src).read_bytes()).hexdigest() != r["source_sha256"]:
        raise SystemExit("Changed source " + name)
print("All 4519 module sources match the recorded checksums.", flush=True)
if not options.build:
    raise SystemExit(0)

def read(command, cwd=root):
    return subprocess.check_output(command, cwd=cwd, text=True).strip()

if "version 4.37.0," not in read(["lean", "--version"]):
    raise SystemExit("Use Lean 4.37.0")
for dep in json.loads((root / "lake-manifest.json").read_text())["packages"]:
    if read(["git", "rev-parse", "HEAD"], packages / dep["name"]) != dep["rev"]:
        raise SystemExit("Wrong revision for " + dep["name"])
output = root / ".lake/reproduction"
lib, logs = output / "lib", output / "logs"
lib.mkdir(parents=True, exist_ok=False)
logs.mkdir(parents=True, exist_ok=True)
search = read(["lake", "env", "printenv", "LEAN_PATH"])
env = {**os.environ, "LEAN_PATH": str(lib) + os.pathsep + search, "LEAN_NUM_THREADS": "1"}
params = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3",
          "-DmaxHeartbeats=4000000", "-Dpp.unicode.fun=true"]

def run(command, folder, label):
    with (logs / (label + ".log")).open("w") as stream:
        subprocess.run(command, cwd=folder, env=env, check=True, stdout=stream, stderr=subprocess.STDOUT)

lean = ["lean", "-j1", "-M9600"]
for i, r in enumerate(rows, 1):
    name = r["module"]
    folder, src = source(name)
    dest = (lib / src).with_suffix(".olean")
    dest.parent.mkdir(parents=True, exist_ok=True)
    flags = params if name.startswith("AffineGRH.") else []
    run([*lean, "--root=.", *flags, "-o", str(dest), str(src)], folder, name)
    if i % 25 == 0 or name in own:
        print(f"{i} of {len(rows)}  {name}", flush=True)
run([*lean, "verification/Conjuncts.lean"], root, "Conjuncts")
from check import compare_trace, compare_targets
compare_targets()
for key, module in [("A385812", "A385812"), ("A386525", "Bridge")]:
    dest = output / (key + ".tsv")
    label = "Inspect" + key
    run(["lean", "-j1", "-M20480", "--run", "verification/" + label + ".lean",
         module, "OMA.S_oeis_" + key.lower() + ".main", str(dest)], root, label)
    compare_trace(key, dest)
for label in ["Audit437", "Conjuncts", "Bridge", "InspectA385812", "InspectA386525"]:
    print((logs / (label + ".log")).read_text())
