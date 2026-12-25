#!/usr/bin/env python3
"""Validate the repository index, local Markdown links, and the pinned source."""
import hashlib
import json
import re
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "proofs" / "replay_manifest.json"
PINNED_SHA256 = "80723745554b75da17071339ba401426ed7b2185473f1ee204b7aeffb714b1ea"

def within_root(path):
    path = path.resolve()
    path.relative_to(ROOT)
    return path

def main():
    m = json.loads(MANIFEST.read_text(encoding="utf-8"))
    local, prefix, conditional = m["local_replay"], m["sc05_prefix"], m["conditional_sc04"]
    if len(local) != len(set(local)) or local[:len(prefix)] != prefix:
        raise ValueError("duplicate local module or inconsistent SC05 prefix")
    declared = set(local) | set(conditional) | {m["pinned_sc04"]}
    actual = {p.relative_to(ROOT).as_posix() for p in (ROOT/"proofs").rglob("*.lean")}
    if declared != actual:
        raise ValueError(f"proof inventory mismatch: {declared ^ actual}")
    for name in declared:
        if not within_root(ROOT/name).is_file():
            raise ValueError(f"missing proof {name}")
    if hashlib.sha256((ROOT/m["pinned_sc04"]).read_bytes()).hexdigest() != PINNED_SHA256:
        raise ValueError("pinned SC04 adapter hash changed")
    broken = []
    md = list(ROOT.glob("*.md"))
    for folder in ("docs", "proofs", "experiments", "audit"):
        md.extend((ROOT/folder).rglob("*.md"))
    for file in md:
        text = file.read_text(encoding="utf-8")
        for target in re.findall(r"\]\(([^)\s]+)\)", text):
            if target.startswith("#") or urlsplit(target).scheme:
                continue
            path = unquote(urlsplit(target).path)
            if not path:
                continue
            dest = within_root(file.parent/path)
            if not dest.exists():
                broken.append((str(file.relative_to(ROOT)), target))
    if broken:
        raise ValueError(f"broken local Markdown links: {broken}")
    print(f"Verified {len(actual)} proof files ({len(local)} local replay entries), pinned adapter SHA-256, and links in {len(md)} Markdown files.")

if __name__ == "__main__":
    main()
