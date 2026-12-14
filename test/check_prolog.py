#!/usr/bin/env python3
"""Prolog 版（others/prolog/）の照合。

1. zlib と PNG の実装を、Python の zlib を基準に確かめる
2. 仕様（png_spec.pl）が、Lean 版と Prolog 版の書き出しを受け入れ、壊したファイルを拒むことを確かめる

使い方: python3 test/check_prolog.py
Prolog 版は遅いので、check_codecs.py より小さいデータだけを使う。
"""
import random, subprocess, sys, tempfile, zlib
from pathlib import Path

from check_codecs import ROOT, SIGNATURE, chunk, make_png, read_rgba8_png

PL = ROOT / "others" / "prolog"
LEAN = ROOT / ".lake" / "build" / "bin" / "codectool"
failures, count = [], 0


def check(name, cond):
    global count
    count += 1
    if not cond:
        failures.append(name)
        print("NG", name)


def run(*args):
    return subprocess.run(list(map(str, args)), capture_output=True, timeout=300)


def prolog(*args):
    return run("swipl", PL / "codectool.pl", *args)


def satisfies(tmp, png, rgba, w, h):
    (tmp / "s.png").write_bytes(png)
    (tmp / "s.rgba").write_bytes(rgba)
    return run("swipl", PL / "spec_check.pl", tmp / "s.png", tmp / "s.rgba", w, h).returncode == 0


def check_zlib(tmp):
    src, z, out = tmp / "src", tmp / "z", tmp / "out"
    text = (ROOT / "Hlang" / "Zlib.lean").read_bytes()
    data = {"empty": b"", "one": b"a", "zeros": bytes(20_000), "text": text[:8_000],
            "random": random.randbytes(5_000),
            "skew": bytes(min(255, int(random.expovariate(0.6))) for _ in range(5_000))}
    for name, d in data.items():
        src.write_bytes(d)
        for mode in ("compress", "compress-fixed"):
            p = prolog(mode, src, z)
            check(f"{mode} {name}", p.returncode == 0 and not p.stderr and zlib.decompress(z.read_bytes()) == d)
        for level, strategy in [(0, 0), (9, 0), (6, zlib.Z_FIXED)]:
            c = zlib.compressobj(level, zlib.DEFLATED, 15, 8, strategy)
            z.write_bytes(c.compress(d) + c.flush())
            p = prolog("decompress", z, out)
            check(f"decompress {name} level={level}", p.returncode == 0 and out.read_bytes() == d)
    for k in range(30):
        b = bytearray(zlib.compress(random.randbytes(50) * 20))
        b[random.randrange(len(b))] ^= 1 << random.randrange(8)
        z.write_bytes(bytes(b))
        p = prolog("decompress", z, out)
        check("壊れた zlib で異常終了", p.returncode in (0, 1))


def check_png(tmp):
    src, raw, out = tmp / "i.png", tmp / "raw", tmp / "o.png"
    for color, depths in [(0, [1, 2, 4, 8, 16]), (2, [8, 16]), (3, [1, 2, 4, 8]), (4, [8, 16]), (6, [8, 16])]:
        for depth in depths:
            for w, h in [(1, 1), (7, 11)]:
                data, expected = make_png(w, h, color, depth)
                src.write_bytes(data)
                p = prolog("png", src, raw, out)
                name = f"png color={color} depth={depth} {w}x{h}"
                ok = p.returncode == 0 and not p.stderr
                check(name + ": 読み込み", ok and raw.read_bytes() == expected)
                check(name + ": 書き出し", ok and read_rgba8_png(out.read_bytes()) == expected)


def check_spec(tmp):
    src, raw, out = tmp / "i.png", tmp / "raw", tmp / "o.png"
    for w, h in [(1, 1), (7, 11), (33, 20)]:
        data, rgba = make_png(w, h, 6, 8)
        src.write_bytes(data)
        for name, tool in [("Lean", [LEAN]), ("Prolog", ["swipl", PL / "codectool.pl"])]:
            p = run(*tool, "png", src, raw, out)
            encoded = out.read_bytes()
            check(f"仕様: {name} の書き出し {w}x{h}", p.returncode == 0 and satisfies(tmp, encoded, rgba, w, h))
    # 仕様はフィルタの選び方と IDAT の分け方を限定しない（make_png は行ごとに変え、IDAT を 2 つに分ける）
    check("仕様: 別の書き出し方", satisfies(tmp, data, rgba, w, h))
    wrong = bytearray(rgba)
    wrong[5] ^= 1
    check("仕様: 画素が違えば拒む", not satisfies(tmp, data, bytes(wrong), w, h))
    crc = bytearray(data)
    crc[-1] ^= 1
    check("仕様: CRC が違えば拒む", not satisfies(tmp, bytes(crc), rgba, w, h))
    check("仕様: 後ろに余りがあれば拒む", not satisfies(tmp, data + b"\0", rgba, w, h))
    size = w * 4
    filtered = b"".join(b"\x05" + rgba[y * size:(y + 1) * size] for y in range(h))
    bad = SIGNATURE + chunk(b"IHDR", data[16:29]) + chunk(b"IDAT", zlib.compress(filtered)) + chunk(b"IEND", b"")
    check("仕様: 無いフィルタ番号は拒む", not satisfies(tmp, bad, rgba, w, h))


def check_step(tmp):
    """操作的意味論の規則をたどって書いたファイルを、Python と形の仕様で確かめる"""
    for w, h in [(1, 1), (7, 11), (16, 8)]:
        _, rgba = make_png(w, h, 6, 8)
        (tmp / "st.rgba").write_bytes(rgba)
        p = run("swipl", PL / "step_encode.pl", tmp / "st.rgba", w, h, tmp / "st.png")
        ok = p.returncode == 0 and not p.stderr
        check(f"遷移: 書き出し {w}x{h} {p.stderr[:300]}", ok)
        if ok:
            data = (tmp / "st.png").read_bytes()
            check(f"遷移: Python で読める {w}x{h}", read_rgba8_png(data) == rgba)
            check(f"遷移: 形の仕様を満たす {w}x{h}", satisfies(tmp, data, rgba, w, h))


def main():
    if run("lake", "build", "codectool").returncode != 0:
        sys.exit("ビルドに失敗")
    random.seed(1)
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        for name, f in [("zlib", check_zlib), ("PNG", check_png), ("仕様", check_spec), ("遷移", check_step)]:
            before = len(failures)
            f(tmp)
            print(f"{name}: 失敗 {len(failures) - before}", flush=True)
    print(f"確認 {count} 件")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
