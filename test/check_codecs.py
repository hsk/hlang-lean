#!/usr/bin/env python3
"""zlib・PNG・GIF を、Python の zlib と Pillow を基準に照合する。

使い方: python3 test/check_codecs.py
Pillow がなければ GIF の照合だけ飛ばして、そう表示する。
道具が標準エラーに何か出したら（PANIC など）、終了コードが 0 でも失敗にする。
"""
import io, math, os, random, struct, subprocess, sys, tempfile, zlib
from pathlib import Path

try:
    from PIL import Image, ImageDraw
except ImportError:
    Image = None

ROOT = Path(__file__).resolve().parent.parent
TOOL = ROOT / ".lake" / "build" / "bin" / ("codectool.exe" if os.name == "nt" else "codectool")
failures = []


def check(name, cond):
    if not cond:
        failures.append(name)
        print("NG", name)


def tool(*args):
    """成功するはずの呼び出し。失敗や標準エラーへの出力は記録する"""
    p = subprocess.run([str(TOOL), *map(str, args)], capture_output=True, timeout=300)
    err = p.stderr.decode("utf-8", "replace")
    check(f"{args[0]}: 終了コード {p.returncode} {err[:300]}", p.returncode == 0 and not err)
    return p.returncode == 0


def tool_broken(*args):
    """壊れた入力。エラーで終わるのはよいが、異常終了と PANIC は失敗"""
    p = subprocess.run([str(TOOL), *map(str, args)], capture_output=True, timeout=300)
    check(f"{args[0]}: 壊れた入力で異常終了", p.returncode in (0, 1) and b"PANIC" not in p.stderr)


# ---- zlib ----

def check_zlib(tmp):
    text = (ROOT / "Hlang" / "Zlib.lean").read_bytes()
    data = {
        "empty": b"", "one": b"a", "two": b"ab", "zeros": bytes(1_000_000),
        "random": random.randbytes(300_000), "text": text * 40,
        "skew": bytes(min(255, int(random.expovariate(0.6))) for _ in range(200_000)),
        "mix": text * 5 + random.randbytes(100_000) + bytes(70_000) + text * 5,
    }
    src, z, out = tmp / "src", tmp / "z", tmp / "out"
    for name, d in data.items():
        src.write_bytes(d)
        for mode in ("compress", "compress-fixed"):
            if tool(mode, src, z):
                check(f"{mode} {name}: Python で展開", zlib.decompress(z.read_bytes()) == d)
                if tool("decompress", z, out):
                    check(f"{mode} {name}: 往復", out.read_bytes() == d)
        for level, strategy in [(0, 0), (1, 0), (9, 0), (6, zlib.Z_FIXED), (6, zlib.Z_HUFFMAN_ONLY)]:
            c = zlib.compressobj(level, zlib.DEFLATED, 15, 8, strategy)
            z.write_bytes(c.compress(d) + c.flush())
            if tool("decompress", z, out):
                check(f"decompress {name} level={level} strategy={strategy}", out.read_bytes() == d)
    for k in range(100):
        b = bytearray(zlib.compress(random.randbytes(50) * 20))
        for _ in range(1 + k % 4):
            b[random.randrange(len(b))] ^= 1 << random.randrange(8)
        z.write_bytes(bytes(b))
        tool_broken("decompress", z, out)


# ---- PNG ----

SIGNATURE = b"\x89PNG\r\n\x1a\n"


def chunk(kind, body):
    return struct.pack(">I", len(body)) + kind + body + struct.pack(">I", zlib.crc32(kind + body))


def paeth(a, b, c):
    p = a + b - c
    return min((abs(p - a), 0, a), (abs(p - b), 1, b), (abs(p - c), 2, c))[2]


def make_png(w, h, color, depth):
    """(PNG のバイト列, 期待する RGBA)。行ごとにフィルタを変え、IDAT は 2 つに分ける"""
    channels = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}[color]
    top = (1 << depth) - 1
    palette = random.randbytes(3 * (top + 1)) if color == 3 else b""
    pixels = [[[random.randint(0, top) for _ in range(channels)] for _ in range(w)] for _ in range(h)]
    trns = b""
    if color == 3:
        trns = random.randbytes((top + 1) // 2)
    elif color in (0, 2):
        trns = b"".join(struct.pack(">H", v) for v in pixels[0][0])
    rows = []
    for row in pixels:
        values = [v for p in row for v in p]
        if depth == 16:
            rows.append(b"".join(struct.pack(">H", v) for v in values))
        else:
            bits = "".join(format(v, f"0{depth}b") for v in values)
            bits += "0" * (-len(bits) % 8)
            rows.append(bytes(int(bits[i:i + 8], 2) for i in range(0, len(bits), 8)))
    bpp = max(1, channels * depth // 8)
    raw, prev = bytearray(), bytes(len(rows[0]))
    for y, row in enumerate(rows):
        f = y % 5
        raw.append(f)
        for i, v in enumerate(row):
            a, b, c = row[i - bpp] if i >= bpp else 0, prev[i], prev[i - bpp] if i >= bpp else 0
            raw.append((v - (0, a, b, (a + b) // 2, paeth(a, b, c))[f]) & 255)
        prev = row

    def to8(v):
        return v >> 8 if depth == 16 else v * 255 // top

    expected = bytearray()
    for row in pixels:
        for p in row:
            alpha = 0 if p == pixels[0][0] else 255
            if color == 0:
                expected += bytes([to8(p[0])] * 3 + [alpha])
            elif color == 2:
                expected += bytes([*map(to8, p), alpha])
            elif color == 3:
                i = p[0]
                expected += palette[3 * i:3 * i + 3] + bytes([trns[i] if i < len(trns) else 255])
            elif color == 4:
                expected += bytes([to8(p[0])] * 3 + [to8(p[1])])
            else:
                expected += bytes(map(to8, p))
    body = zlib.compress(bytes(raw))
    out = SIGNATURE + chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, depth, color, 0, 0, 0))
    if palette:
        out += chunk(b"PLTE", palette)
    if trns:
        out += chunk(b"tRNS", trns)
    out += chunk(b"IDAT", body[:7]) + chunk(b"IDAT", body[7:]) + chunk(b"IEND", b"")
    return out, bytes(expected)


def read_rgba8_png(f):
    """8 ビット RGBA の PNG を、Pillow を使わずに読む"""
    assert f[:8] == SIGNATURE
    i, idat = 8, b""
    while i < len(f):
        n = struct.unpack(">I", f[i:i + 4])[0]
        kind, body = f[i + 4:i + 8], f[i + 8:i + 8 + n]
        assert struct.unpack(">I", f[i + 8 + n:i + 12 + n])[0] == zlib.crc32(kind + body)
        if kind == b"IHDR":
            w, h = struct.unpack(">II", body[:8])
            assert body[8:] == bytes([8, 6, 0, 0, 0])
        if kind == b"IDAT":
            idat += body
        i += 12 + n
    raw, size = zlib.decompress(idat), w * 4
    out, prev = bytearray(), bytes(size)
    for y in range(h):
        k = y * (size + 1)
        f_, row = raw[k], bytearray(raw[k + 1:k + 1 + size])
        for j in range(size):
            a, b, c = row[j - 4] if j >= 4 else 0, prev[j], prev[j - 4] if j >= 4 else 0
            row[j] = (row[j] + (0, a, b, (a + b) // 2, paeth(a, b, c))[f_]) & 255
        out += row
        prev = row
    return bytes(out)


def check_png(tmp):
    src, raw, out = tmp / "i.png", tmp / "raw", tmp / "o.png"
    for color, depths in [(0, [1, 2, 4, 8, 16]), (2, [8, 16]), (3, [1, 2, 4, 8]), (4, [8, 16]), (6, [8, 16])]:
        for depth in depths:
            for w, h in [(1, 1), (7, 11), (33, 20)]:
                data, expected = make_png(w, h, color, depth)
                src.write_bytes(data)
                if tool("png", src, raw, out):
                    name = f"png color={color} depth={depth} {w}x{h}"
                    check(name + ": 読み込み", raw.read_bytes() == expected)
                    check(name + ": 書き出し", read_rgba8_png(out.read_bytes()) == expected)
    good, _ = make_png(33, 20, 6, 8)
    for k in range(400):
        b = bytearray(good)
        if k % 2:
            b = b[:random.randrange(len(b))]
        else:
            b[random.randrange(8, len(b))] ^= 1 << random.randrange(8)
        src.write_bytes(bytes(b))
        tool_broken("png", src, raw, out)


# ---- GIF ----

def norm(rgba):
    """透明な画素の色は比べない"""
    a = bytearray(rgba)
    for i in range(0, len(a), 4):
        if a[i + 3] == 0:
            a[i:i + 3] = b"\0\0\0"
    return bytes(a)


def pillow_frames(data):
    im = Image.open(io.BytesIO(data))
    frames, delays = [], []
    for i in range(getattr(im, "n_frames", 1)):
        im.seek(i)
        frames.append(norm(im.convert("RGBA").tobytes()))
        delays.append(im.info.get("duration", 0) // 10)
    return im.size, frames, delays


def lean_frames(tmp, data):
    """(大きさ, フレーム, 表示時間, 繰り返し, 書き直した GIF)。失敗は None"""
    src, raw, out = tmp / "i.gif", tmp / "raw", tmp / "o.gif"
    src.write_bytes(data)
    if not tool("gif", src, raw, out):
        return None
    header, delays, body = raw.read_bytes().split(b"\n", 2)
    w, h, n, loop = header.split()
    size = (int(w), int(h))
    step = size[0] * size[1] * 4
    frames = [norm(body[i * step:(i + 1) * step]) for i in range(int(n))]
    return size, frames, [int(x) for x in delays.split()], loop, out.read_bytes()


def fits_gif(frames, reserve):
    """どのフレームも GIF の色数に収まる（書き直しても劣化しない）か"""
    limit = 255 if reserve else 256
    return all(len({f[i:i + 4] for i in range(0, len(f), 4) if f[i + 3]}) <= limit for f in frames)


def scene(w, h, n, colors, transparent):
    pal = [tuple(random.randrange(256) for _ in range(3)) + (255,) for _ in range(colors)]
    base = Image.new("RGBA", (w, h), (0, 0, 0, 0) if transparent else pal[0])
    frames = []
    for k in range(n):
        im = base.copy()
        x = (k * 7) % w
        ImageDraw.Draw(im).ellipse([x, h // 4, x + w // 3, h // 4 + h // 2], fill=pal[(k + 1) % colors])
        for _ in range(w * h // 3):
            im.putpixel((random.randrange(w // 3 + 1), random.randrange(h)), random.choice(pal))
        frames.append(im)
    return frames


def save_gif(frames, **options):
    b = io.BytesIO()
    frames[0].save(b, "GIF", save_all=True, append_images=frames[1:], **options)
    return b.getvalue()


def gif_cases():
    yield "1x1", save_gif([Image.new("RGB", (1, 1), (9, 8, 7))])
    for w, h, n, colors, transparent in [(33, 20, 5, 4, False), (64, 48, 8, 16, True), (120, 90, 6, 200, False),
                                         (200, 150, 3, 255, True), (300, 200, 2, 64, False)]:
        frames = scene(w, h, n, colors, transparent)
        name = f"{w}x{h} n={n} colors={colors} transparent={transparent}"
        for optimize in (False, True):
            for disposal in (1, 2):
                yield (f"{name} optimize={optimize} disposal={disposal}",
                       save_gif(frames, duration=70, loop=0, optimize=optimize, disposal=disposal))
        yield f"interlace {name}", save_gif(frames[:1], interlace=True)
        # 消去方法 3 は、透過のある場面だけ比べる。透過がないと、先頭フレームを
        # 「前の状態」に戻したときの色が Pillow と違う（docs/zlib-image-notes.md）
        if transparent:
            yield f"disposal3 {name}", save_gif(frames, duration=50, loop=3, disposal=3)


def psnr(a, b):
    m = sum((x - y) ** 2 for x, y in zip(a, b)) / len(a)
    return 99.0 if m == 0 else 10 * math.log10(255 * 255 / m)


def check_gif(tmp):
    base = None
    for name, data in gif_cases():
        got = lean_frames(tmp, data)
        if got is None:
            continue
        size, frames, delays, loop, rewritten = got
        psize, pframes, pdelays = pillow_frames(data)
        check(f"gif {name}: 読み込み", (size, frames) == (psize, pframes))
        if len(frames) > 1:
            check(f"gif {name}: 表示時間", delays == pdelays)
        transparent = any(0 in f[3::4] for f in frames)
        if fits_gif(frames, transparent):
            esize, eframes, edelays = pillow_frames(rewritten)
            check(f"gif {name}: 書き出し", (esize, eframes) == (size, frames))
            back = lean_frames(tmp, rewritten)
            check(f"gif {name}: 読み直し", back is not None and back[1:4] == (frames, delays, loop))
        if name.startswith("disposal3"):
            base = data
    out = tmp / "broken"
    for k in range(600):
        b = bytearray(base)
        if k % 2:
            b = b[:random.randrange(len(b))]
        else:
            for _ in range(1 + k % 5):
                b[random.randrange(6, len(b))] ^= 1 << random.randrange(8)
        out.write_bytes(bytes(b))
        tool_broken("gif", out, tmp / "raw", tmp / "o.gif")
    # 全面が不透明なフレームの後に、透明な所があるフレームが来る並び。
    # 透過色を宣言しないフレームがあると、Pillow は消すときに背景色で塗る
    red, blue, hole = bytes([200, 0, 0, 255]), bytes([0, 0, 200, 255]), bytes(4)
    wanted = [red * 16, red * 8 + hole * 8, blue * 16, hole * 4 + blue * 12]
    src, o = tmp / "a.rgba", tmp / "a.gif"
    src.write_bytes(b"".join(wanted))
    if tool("gif-from-rgba", 4, 4, src, o):
        check("gif 不透明と透過の混在", pillow_frames(o.read_bytes())[1] == wanted)
    # 減色: 256 色を超える入力
    gradient = bytes(v for y in range(256) for x in range(256) for v in (x, y, (x + y) // 2))
    for name, rgb, threshold in [("gradient", gradient, 33), ("noise", random.randbytes(256 * 256 * 3), 24)]:
        src, o = tmp / "q.rgba", tmp / "q.gif"
        src.write_bytes(Image.frombytes("RGB", (256, 256), rgb).convert("RGBA").tobytes())
        if tool("gif-from-rgba", 256, 256, src, o):
            value = psnr(rgb, Image.open(o).convert("RGB").tobytes())
            check(f"gif 減色 {name}: PSNR {value:.1f} < {threshold}", value >= threshold)


# ---- 写真 ----

def check_photo(tmp):
    """test/chomado.jpg があれば、実際の写真でも確かめる（画像はリポジトリに含めない）"""
    photo = ROOT / "test" / "chomado.jpg"
    if not photo.exists():
        print("写真: test/chomado.jpg がないので飛ばした")
        return
    im = Image.open(photo).convert("RGBA")
    size, rgba = im.size, im.tobytes()
    src, raw, out = tmp / "p.png", tmp / "p.raw", tmp / "p.out"
    im.save(src)
    if tool("png", src, raw, out):
        check("写真 png: 読み込み", raw.read_bytes() == rgba)
        check("写真 png: 書き出し", Image.open(io.BytesIO(out.read_bytes())).convert("RGBA").tobytes() == rgba)
    src.write_bytes(rgba)
    if tool("compress", src, out):
        check("写真 zlib: Python で展開", zlib.decompress(out.read_bytes()) == rgba)
    if tool("gif-from-rgba", *size, src, out):
        value = psnr(im.convert("RGB").tobytes(), Image.open(io.BytesIO(out.read_bytes())).convert("RGB").tobytes())
        check(f"写真 gif 減色: PSNR {value:.1f} < 35", value >= 35)


def main():
    if subprocess.run(["lake", "build", "codectool"], cwd=ROOT).returncode != 0:
        sys.exit("ビルドに失敗")
    random.seed(1)
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        for name, f in [("zlib", check_zlib), ("PNG", check_png)] + ([("GIF", check_gif), ("写真", check_photo)] if Image else []):
            before = len(failures)
            f(tmp)
            print(f"{name}: 失敗 {len(failures) - before}")
    if not Image:
        print("GIF: Pillow がないので飛ばした（python3 -m pip install pillow）")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
