"""Offline integrity and scope checks. Use Lean to check the actual proofs."""
import argparse
import csv
import gzip
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / "verification"
LOCAL = {"A385812", "Bridge", "Audit437", "A385812.Elementary",
         "A385812.Specification", "A385812.Transfer"}
PINS = {
    "AffineElliott": "0ab1014590b54c25ad1ccee5bb29ad43281ac785",
    "mathlib": "b19a33db3379b26e9dd8e640ee93c4f0548fca0a",
}
TARGETS = {
    "A385812": "928d8d73141983803b1bdb91cdaf3f37abcf817bdb7b8786749b85e3ba72691f",
    "A386525": "a32bfc75150979516aa0d35a78da2a4d0c3be7ab452bb4da91b582cea6b9a95e",
}


def require(test, reason):
    if not test:
        raise SystemExit("Check failed: " + reason)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def statement(key):
    raw = (HERE / "targets" / (key + ".lean.txt")).read_bytes()
    require(digest(raw) == TARGETS[key], key + " reference source")
    return raw.decode("utf-8")


def compare_targets():
    a, b = map(statement, TARGETS)
    spec = (ROOT / "A385812/Specification.lean").read_text(encoding="utf-8")
    main = (ROOT / "A385812.lean").read_text(encoding="utf-8")
    bridge = (ROOT / "Bridge.lean").read_text(encoding="utf-8")
    require(a.replace("theorem main :", "def Statement : Prop :=")
            .replace(" := by\n  sorry", "") == spec, "A385812 definitions or proposition")
    target = a.split("theorem main :")[1].split(" := by")[0]
    require(target == main.split("theorem main :")[1].split(" :=")[0], "A385812 target")
    semi = b.split("noncomputable def semi")[1].splitlines()[0]
    require(semi == bridge.split("noncomputable def semi")[1].splitlines()[0], "semi")
    target = b.split("theorem main : ")[1].split(" := by")[0]
    require(target == bridge.split("theorem main : ")[1].split(" := by")[0], "A386525 target")
    require(target == bridge.split("def Statement : Prop :=\n  ")[1].splitlines()[0],
            "A386525 proposition")
    print("Matched both formal statements and the definitions used in the targets.")


def verify_manifest(upstream):
    require((ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0",
            "Lean version")
    deps = json.loads((ROOT / "lake-manifest.json").read_bytes())["packages"]
    revisions = {p["name"]: p["rev"] for p in deps}
    require(all(revisions.get(k) == v for k, v in PINS.items()), "dependency revisions")
    with (HERE / "modules.tsv").open(encoding="utf-8") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    names = {r["module"] for r in rows}
    require(len(rows) == len(names) == 4519 and LOCAL <= names and "ElliottChallenge" not in names,
            "source list")
    checked = 0
    for r in rows:
        name = r["module"]
        parent = ROOT if name in LOCAL else upstream
        if parent is not None:
            source = Path(*name.split(".")).with_suffix(".lean")
            require(digest((parent / source).read_bytes()) == r["source_sha256"], name)
            checked += 1
    print("Verified", checked, "Lean module hashes.")


def compare_trace(key, live=None):
    path = HERE / key
    data = gzip.decompress((path / "declarations.tsv.gz").read_bytes())
    require(digest(data) == (path / "declarations.sha256").read_text().split()[0],
            key + " declaration archive")
    if live:
        require(set(data.splitlines()) == set(live.read_bytes().splitlines()),
                key + " changed dependency set")
    expected = ("OMA.S_oeis_" + key.lower() + ".main").encode()
    names = {line.split(b"\t")[0] for line in data.splitlines()}
    require(data.startswith(expected + b"\t"), key + " root")
    require({b"New.grh", b"AffineElliott.Registration.separate", b"LR.runs"} <= names
            and b"sorryAx" not in names, key + " dependency chain")
    if key == "A386525":
        require(b"OMA.S_oeis_a385812.main" not in names, "unexpected use of A385812.main")
    print(key, len(names), "reachable declarations.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, help="check all Affine Elliott sources too")
    args = parser.parse_args()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        expected, path = line.split("  ", 1)
        require(digest((ROOT / path).read_bytes()) == expected, path)
    compare_targets()
    verify_manifest(args.upstream)
    for key in TARGETS:
        compare_trace(key)


if __name__ == "__main__":
    main()
