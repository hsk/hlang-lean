#!/usr/bin/env python3
"""Lean / OCaml / Rust / C / C++ 版のビルド時間・ディレクトリサイズ・実行性能を測り、表（Markdown）を出す。"""
import filecmp, os, platform, shutil, statistics, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "bench" / "out"
EXE = ".exe" if os.name == "nt" else ""
ENV = dict(os.environ, DUNE_CACHE="disabled")
NINJA = ["-G", "Ninja"] if shutil.which("ninja") else []

def cmake_side(lang, ext):
    def make(kind, directory):
        d = ROOT / "others" / lang / directory
        return dict(cache=d, setup=[["cmake", "-S", f"others/{lang}", "-B", f"others/{lang}/{directory}", *NINJA, f"-DCMAKE_BUILD_TYPE={kind}"]],
                    build=["cmake", "--build", f"others/{lang}/{directory}", "--config", kind, "--target", "asmbench"])
    rel = make("Release", "build")
    binary = ROOT / "others" / lang / "build" / (f"asmbench{EXE}" if NINJA or os.name != "nt" else "Release/asmbench.exe")
    return dict(rel, dev=make("Debug", "build-debug"), bin=binary, source=ROOT / "others" / lang / f"asm.{ext}",
                sources=[f"others/{lang}/asm.{ext}", f"others/{lang}/asm.h" if lang == "c" else f"others/{lang}/asm.hpp"],
                line="int bench_dummy{i} = {i};\n")

lake = dict(cache=ROOT / ".lake", setup=[], build=["lake", "build", "asmbench"])
SIDES = {
    "Lean": dict(lake, dev=lake, bin=ROOT / ".lake" / "build" / "bin" / f"asmbench{EXE}",
                 source=ROOT / "Hlang" / "Asm.lean", sources=["Hlang/Asm.lean"], line="def benchDummy{i} := {i}\n"),
    "OCaml": dict(cache=ROOT / "others" / "ocaml" / "_build", setup=[],
                  build=["dune", "build", "--root", "others/ocaml", "--profile", "release", "asmbench.exe"],
                  dev=dict(cache=ROOT / "others" / "ocaml" / "_build", setup=[],
                           build=["dune", "build", "--root", "others/ocaml", "asmbench.exe"]),
                  bin=ROOT / "others" / "ocaml" / "_build" / "default" / "asmbench.exe",  # dune はどの OS でも .exe
                  source=ROOT / "others" / "ocaml" / "asm.ml", sources=["others/ocaml/asm.ml"], line="let bench_dummy{i} = {i}\n"),
    "Rust": dict(cache=ROOT / "others" / "rust" / "target", setup=[],
                 build=["cargo", "build", "--release", "--manifest-path", "others/rust/Cargo.toml", "--bin", "asmbench"],
                 dev=dict(cache=ROOT / "others" / "rust" / "target", setup=[],
                          build=["cargo", "build", "--manifest-path", "others/rust/Cargo.toml", "--bin", "asmbench"]),
                 bin=ROOT / "others" / "rust" / "target" / "release" / f"asmbench{EXE}",
                 source=ROOT / "others" / "rust" / "src" / "lib.rs", sources=["others/rust/src/lib.rs"],
                 line="pub const BENCH_DUMMY{i}: u32 = {i};\n"),
    "C": cmake_side("c", "c"),
    "C++": cmake_side("cpp", "cpp"),
}

def timed(cmds):
    t = time.perf_counter()
    for cmd in cmds:
        p = subprocess.run(cmd, cwd=ROOT, env=ENV, capture_output=True, text=True, errors="replace")
        if p.returncode != 0:
            sys.exit(f"失敗: {' '.join(cmd)}\n{p.stdout}{p.stderr}")
    return time.perf_counter() - t

def size_mb(path):
    """ディスク使用量（st_blocks のない Windows ではファイルサイズの合計）"""
    seen, total = set(), 0
    for f in path.rglob("*"):
        if f.is_symlink() or not f.is_file():
            continue
        s = f.stat()
        if (s.st_dev, s.st_ino) not in seen:  # ハードリンクは1回だけ数える
            seen.add((s.st_dev, s.st_ino))
            total += s.st_blocks * 512 if hasattr(s, "st_blocks") else s.st_size
    return total / 1e6

def clean(cfg):
    shutil.rmtree(cfg["cache"], ignore_errors=True)

def full(cfg):
    return cfg["setup"] + [cfg["build"]]

def edit_and_build(side, cfg, count):
    """定義を1つずつ足しながら count 回ビルドする。(時間のリスト, 変更が残った状態のサイズ)"""
    original = side["source"].read_bytes()
    times, added = [], ""
    try:
        for i in range(count):
            added += side["line"].format(i=i)
            side["source"].write_bytes(original + added.encode())
            times.append(timed([cfg["build"]]))
        return times, size_mb(cfg["cache"])
    finally:
        side["source"].write_bytes(original)

def builds(side):
    r = {}
    cleans, noops = [], []
    for _ in range(3):
        clean(side)
        cleans.append(timed(full(side)))
        noops.append(timed([side["build"]]))
    r["clean"], r["noop"] = statistics.median(cleans), statistics.median(noops)
    r["size"] = size_mb(side["cache"])
    r["incr"] = statistics.median(edit_and_build(side, side, 3)[0])
    timed([side["build"]])
    r["bin"] = side["bin"].stat().st_size / 1e6

    dev = side["dev"]  # 開発中の使い方: 開発用ビルドを作り、直しては作り直す
    clean(dev)
    timed(full(dev))
    r["dev_size"] = size_mb(dev["cache"])
    r["dev_grown"] = edit_and_build(side, dev, 5)[1]
    clean(dev)
    timed(full(side))
    r["lines"] = sum(len((ROOT / s).read_text(encoding="utf-8").splitlines()) for s in side["sources"])
    return r

def run_once(cmd):
    """(出力の key=value, 全体の秒, 最大メモリ MB。Windows では None)"""
    t = time.perf_counter()
    p = subprocess.Popen(cmd, cwd=ROOT, stdout=subprocess.PIPE, text=True)
    text = p.stdout.read()
    rss = None
    if hasattr(os, "wait4"):
        _, status, usage = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(status)
        rss = usage.ru_maxrss / (1 << 20 if sys.platform == "darwin" else 1 << 10)
    else:
        p.wait()
    wall = time.perf_counter() - t
    if p.returncode != 0:
        sys.exit(f"失敗: {cmd}")
    return dict(kv.split("=") for kv in text.split()), wall, rss

def main():
    OUT.mkdir(exist_ok=True)
    print(f"# 計測結果\n\n- 環境: {platform.platform()} / {platform.machine()}\n- 時間と性能は中央値（ビルド3回、実行5回）。サイズの MB は 10^6 バイト\n")
    built = {name: builds(s) for name, s in SIDES.items()}
    head = lambda title: print(f"\n## {title}\n\n| | " + " | ".join(SIDES) + " |\n|---|" + "---|" * len(SIDES))
    row = lambda label, key, fmt: print(f"| {label} | " + " | ".join(format(built[n][key], fmt) for n in SIDES) + " |")
    head("ビルド時間（配布向け、秒）")
    row("最初から", "clean", ".2f"); row("変更なし", "noop", ".2f"); row("1ファイル変更", "incr", ".2f")
    head("サイズ")
    row("配布向けビルド後のビルド用ディレクトリ (MB)", "size", ".1f")
    row("開発用ビルド直後 (MB)", "dev_size", ".1f")
    row("開発用で5回直してビルドした後 (MB)", "dev_grown", ".1f")
    row("実行ファイル (MB)", "bin", ".2f")
    row("アセンブラのソース (行)", "lines", "d")

    print("\n## 実行\n\n| 行数 | 版 | 生成 (ms) | 組み立て (ms) | 全体 (ms) | 最大メモリ (MB) |\n|---|---|---|---|---|---|")
    for blocks in (1000, 10000, 40000, 160000):
        for name, s in SIDES.items():
            runs = [run_once([str(s["bin"]), str(blocks)]) for _ in range(5)]
            med = lambda f: statistics.median(f(r) for r in runs)
            rss = "-" if runs[0][2] is None else f"{med(lambda r: r[2]):.0f}"
            print(f"| {runs[0][0]['lines']} | {name} | {med(lambda r: int(r[0]['gen_ms'])):.0f} | "
                  f"{med(lambda r: int(r[0]['asm_ms'])):.0f} | {med(lambda r: r[1]) * 1000:.0f} | {rss} |")
        for name, s in SIDES.items():  # 出力の一致も毎回確かめる
            run_once([str(s["bin"]), str(blocks), str(OUT / name)])
            for ext in (".bin", ".sym"):
                first = next(iter(SIDES))
                if not filecmp.cmp(OUT / f"{name}{ext}", OUT / f"{first}{ext}", shallow=False):
                    sys.exit(f"出力が一致しない: {name} blocks={blocks} {ext}")

if __name__ == "__main__":
    main()
