#!/usr/bin/env python3
"""Fetch the six original SC05 source files, verifying their published copies."""
import argparse
import hashlib
import pathlib
import urllib.request

BASE = "https://arxiv.org/src/2612.25653v1/anc/"
SHA256 = {
    "HallCode.lean": "11195b793a4e3070b8443b950985d7215d20cf2185b10428ae61e0f7fb1db6a2",
    "Switches.lean": "4085fad822883c61ef22f5152dc98083bbbb3e95218df05f6b8cb6ec448a2f40",
    "Fallback.lean": "d2f0221d9bcfe81ab63ef8d41eb566b6f673ccacff54614b44d9d7c5e61476f0",
    "Combine.lean": "9c9f1673bbe00d095c07104f176b4a55c5746da7986ac62a83d691f63c2518ef",
    "TwoSchemes.lean": "8af627db2753190ec155433d7cd26bc43e5d2f42ee2723b86ee6ec4ed741f817",
    "Unordered.lean": "999e50bf5d5e0896943dc4e08515ad65b8c15c49ac67447cc813d98c083d2ed2",
}

def verified(path, digest):
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"SHA-256 mismatch: {path}")

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--output", type=pathlib.Path,
                   default=pathlib.Path(__file__).resolve().parent / "SC05Upstream20261225")
    dest = p.parse_args().output
    dest.mkdir(parents=True, exist_ok=True)
    for name, digest in SHA256.items():
        path = dest / name
        if not path.exists():
            request = urllib.request.Request(BASE + name, headers={"User-Agent": "SampleCompressionResearch/1.0"})
            with urllib.request.urlopen(request, timeout=120) as response:
                data = response.read()
            if hashlib.sha256(data).hexdigest() != digest:
                raise SystemExit(f"Downloaded SHA-256 mismatch: {name}")
            path.write_bytes(data)
        verified(path, digest)
        print(f"Verified {name}")

if __name__ == "__main__":
    main()

