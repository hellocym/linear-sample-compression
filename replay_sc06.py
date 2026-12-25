#!/usr/bin/env python3
"""Replay all standalone local theorems under Lean 4.36.0."""
import argparse
import json
import pathlib
import re
import subprocess
from fetch_upstream import SHA256, verified

ROOT = pathlib.Path(__file__).resolve().parent
MANIFEST = json.loads((ROOT / "proofs" / "replay_manifest.json").read_text(encoding="utf-8"))
FILES = MANIFEST["local_replay"]
RENAMES = {"if_pos": "ite_eq_left", "if_neg": "ite_eq_right",
           "dif_pos": "dite_eq_left", "dif_neg": "dite_eq_right"}

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--lean-project", type=pathlib.Path, default=ROOT)
    p.add_argument("--upstream-dir", type=pathlib.Path, default=ROOT / "SC05Upstream20261225")
    p.add_argument("--through", choices=("SC05", "SC06"), default="SC06")
    p.add_argument("--list", action="store_true", help="print selected local proof paths")
    args = p.parse_args()
    files = FILES if args.through == "SC06" else MANIFEST["sc05_prefix"]
    if args.list:
        print("\n".join(files))
        return
    lines = []
    for name, digest in SHA256.items():
        path = args.upstream_dir / name
        verified(path, digest)
        source = path.read_text(encoding="utf-8")
        for old, new in RENAMES.items():
            source = re.sub(r"\b" + old + r"\b", new, source)
        source = source.replace("Mathlib.Data.Prod.Lex", "Mathlib.Order.Prod.Lex.Basic")
        lines.extend(source.splitlines())
    for name in files:
        lines.extend((ROOT / name).read_text(encoding="utf-8").splitlines())
    imports = list(dict.fromkeys(line for line in lines if line.startswith("import Mathlib")))
    body = [line for line in lines if not line.startswith("import ")]
    combined = "\n".join(imports + body) + "\n"
    completed = subprocess.run(
        ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
        input=combined.encode("utf-8"), cwd=args.lean_project, check=False)
    raise SystemExit(completed.returncode)

if __name__ == "__main__":
    main()

