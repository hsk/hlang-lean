#!/usr/bin/env python3
"""全版を 703 命令の表と照合する。"""
import os, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FIX = "test/fixtures/instructions.tsv"
EXE = ".exe" if os.name == "nt" else ""
STEPS = [
    ["lake", "test"],
    ["cargo", "run", "--release", "--manifest-path", "others/rust/Cargo.toml", "--bin", "asmcheck", "--", FIX],
]
for lang in ("c", "cpp"):
    STEPS += [["cmake", "-S", f"others/{lang}", "-B", f"others/{lang}/build"], ["cmake", "--build", f"others/{lang}/build", "--config", "Release"]]
    built = ROOT / "others" / lang / "build"
    STEPS.append([lambda b=built: str(next(p for p in (b / f"asmcheck{EXE}", b / "Release" / f"asmcheck{EXE}") if p.exists())), FIX])

for step in STEPS:
    cmd = [a() if callable(a) else a for a in step]
    if subprocess.run(cmd, cwd=ROOT).returncode != 0:
        sys.exit(f"失敗: {' '.join(cmd)}")
