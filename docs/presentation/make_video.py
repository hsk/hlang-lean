"""PNG の圧縮と証明の紹介動画を作る。

    python3 docs/presentation/make_video.py [--long] [--no-photo] [出力.mp4]

短い版は X の無料アカウント（140 秒まで）と Discord（20MB まで）の両方に載せられる。
長い版（--long）は Discord 向け。140 秒を超えるので X の無料アカウントには載らない。

必要なもの: macOS（say の声 Kyoko とヒラギノ）、ffmpeg、Pillow
"""
import subprocess, sys, tempfile, unicodedata, glob, os
from PIL import Image, ImageDraw, ImageFont

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
W, H = 1920, 1080
BG, FG, DIM = (18, 24, 38), (238, 242, 248), (140, 154, 178)
BLUE, GREEN, ORANGE, RED = (92, 156, 255), (86, 204, 140), (255, 176, 72), (255, 110, 110)


def font(weight, size):
    for f in glob.glob('/System/Library/Fonts/*.ttc'):
        if unicodedata.normalize('NFC', os.path.basename(f)) == f'ヒラギノ角ゴシック W{weight}.ttc':
            return ImageFont.truetype(f, size)
    raise SystemExit('ヒラギノが見つかりません')


def text(d, xy, s, size=44, color=FG, weight=3, anchor='mm'):
    d.text(xy, s, font=font(weight, size), fill=color, anchor=anchor)


def box(d, x, y, w, h, label, color=BLUE, size=38, sub=None):
    d.rounded_rectangle([x, y, x + w, y + h], 18, outline=color, width=5)
    text(d, (x + w / 2, y + h / 2 - (24 if sub else 0)), label, size, FG, 6)
    if sub:
        text(d, (x + w / 2, y + h / 2 + 38), sub, 36, DIM)


def arrow(d, x1, y1, x2, y2, color=DIM):
    d.line([x1, y1, x2, y2], fill=color, width=6)
    dx, dy = x2 - x1, y2 - y1
    n = (dx * dx + dy * dy) ** 0.5
    ux, uy = dx / n, dy / n
    d.polygon([(x2, y2), (x2 - 22 * ux + 13 * uy, y2 - 22 * uy - 13 * ux),
               (x2 - 22 * ux - 13 * uy, y2 - 22 * uy + 13 * ux)], fill=color)


def title(d, s):
    text(d, (100, 100), s, 58, FG, 7, 'lm')
    d.line([100, 155, 1820, 155], fill=(52, 64, 90), width=3)


# ---- 場面 ----
def s_title(d, im):
    text(d, (960, 360), 'PNG の圧縮を作って、', 96, FG, 8)
    text(d, (960, 490), '証明した', 130, BLUE, 8)
    text(d, (960, 680), 'Lean 4 で書く PNG と zlib', 48, DIM)


def s_chunks(d, im):
    title(d, 'PNG ファイルの中身')
    x = 100
    for label, sub, w, c in [('署名', '8 バイト', 280, DIM), ('IHDR', '幅・高さ・形式', 380, BLUE),
                             ('IDAT', '圧縮した画素', 640, GREEN), ('IEND', '終わり', 300, BLUE)]:
        box(d, x, 360, w, 220, label, c, 52, sub)
        x += w + 40
    text(d, (960, 700), '各チャンク ＝ 長さ ＋ 種類 ＋ 中身 ＋ CRC', 46, DIM)


def s_stages(d, im):
    title(d, '圧縮は 3 段')
    for i, (a, b) in enumerate([('行フィルタ', '隣との差にする'), ('LZ77', '繰り返しをまとめる'),
                                ('ハフマン符号', 'よく出る値を短く')]):
        box(d, 110 + i * 600, 350, 500, 230, a, BLUE, 52, b)
        if i < 2:
            arrow(d, 620 + i * 600, 465, 700 + i * 600, 465)
    text(d, (960, 700), 'ブロックごとに 無圧縮 ／ 固定 ／ 動的 の短いものを選ぶ', 46, GREEN)


def s_photo(d, im, photo=True):
    title(d, '写真 1 枚で試す（292×346）')
    if photo:
        p = Image.open(os.path.join(ROOT, 'test', 'chomado.jpg')).convert('RGB')
        p = p.resize((p.width * 2, p.height * 2), Image.LANCZOS)
        im.paste(p, (130, 200))
    x = 800 if photo else 350
    for i, (label, n, c) in enumerate([('生の画素', 404474, DIM), ('この実装の PNG', 117932, GREEN),
                                       ('Pillow の既定設定', 119979, BLUE)]):
        y = 270 + i * 170
        text(d, (x, y), label, 40, FG, 6, 'lm')
        w = int(720 * n / 404474)
        d.rectangle([x, y + 35, x + w, y + 90], fill=c)
        text(d, (x + w + 20, y + 62), f'{n:,}', 36, FG, 3, 'lm')
    text(d, (x, 790), 'この 1 枚での結果（バイト）', 36, DIM, 3, 'lm')


def s_test_proof(d, im):
    title(d, 'テストと証明')
    text(d, (500, 290), 'テスト', 60, ORANGE, 7)
    text(d, (1420, 290), '証明', 60, GREEN, 7)
    for x, y in [(330, 450), (520, 520), (640, 420), (420, 630), (600, 680), (300, 580), (690, 590)]:
        d.ellipse([x - 14, y - 14, x + 14, y + 14], fill=ORANGE)
    d.rounded_rectangle([1170, 390, 1670, 710], 30, fill=GREEN)
    text(d, (500, 800), '試した入力で正しい', 42)
    text(d, (1420, 800), '条件を満たすすべての入力で正しい', 42)


def s_roundtrip(d, im):
    title(d, '定理: 必ず成功して、元に戻る')
    box(d, 130, 300, 420, 200, '画像', BLUE, 56)
    box(d, 750, 300, 420, 200, 'PNG ファイル', GREEN, 50)
    box(d, 1370, 300, 420, 200, '同じ画像', BLUE, 56)
    arrow(d, 570, 400, 730, 400)
    arrow(d, 1190, 400, 1350, 400)
    text(d, (650, 355), 'encode', 36, DIM)
    text(d, (1270, 355), 'decode', 36, DIM)
    text(d, (960, 640), '∃ file, encode img = .ok file ∧ decode file = .ok img', 46, ORANGE)
    text(d, (960, 760), '条件: 幅・高さが 1 以上、画素数 2^26 以下、画素データの長さが正しい', 42, DIM)


def s_bound(d, im):
    title(d, '定理: 縮まなくても、膨らまない')
    text(d, (960, 250), 'どんなデータも縮む可逆圧縮は作れない', 46, FG, 6)
    text(d, (960, 345), '縮まないときは無圧縮で入れる。増えるのはヘッダだけ', 42, GREEN)
    text(d, (960, 455), '乱数を zlib 圧縮して増えたバイト数', 38, DIM)
    cols = [(560, '元の大きさ'), (960, '増えた量'), (1360, '証明した上限')]
    for x, s in cols:
        text(d, (x, 530), s, 38, BLUE, 6)
    d.line([360, 570, 1560, 570], fill=DIM, width=3)
    for i, row in enumerate([('100', '11', '12'), ('65,536', '26', '42'), ('2,000,000', '616', '924')]):
        for (x, _), s in zip(cols, row):
            text(d, (x, 630 + i * 80), s, 46)


def s_speed(d, im):
    title(d, '作る → 堅牢にする → 遅くなる → 速くする')
    for i, (label, v, c) in enumerate([('組み替える前', 336, DIM), ('堅牢にした直後', 479, RED),
                                       ('直した後', 330, GREEN)]):
        x = 370 + i * 440
        h = int(v * 0.85)
        d.rectangle([x, 760 - h, x + 300, 760], fill=c)
        text(d, (x + 150, 720 - h), f'{v} ms', 52, FG, 7)
        text(d, (x + 150, 810), label, 38)
    text(d, (960, 220), '圧縮時間（一様な乱数 2 MB）。出力は 1 バイトも同じ', 36, DIM)


def s_branch(d, im):
    title(d, '証明が見つけた分岐')
    for i, (label, c) in enumerate([('無圧縮が最短？', BLUE), ('動的が最短で\n検査に合格？', BLUE),
                                    ('無圧縮が固定より\n短い？', GREEN), ('固定', DIM)]):
        x = 80 + i * 465
        d.rounded_rectangle([x, 370, x + 370, 560], 18, outline=c, width=6)
        d.multiline_text((x + 185, 465), label, font=font(6, 38), fill=FG, anchor='mm',
                         align='center', spacing=16)
        if i < 3:
            arrow(d, x + 380, 465, x + 455, 465)
    text(d, (1195, 620), '↑ 足した分岐', 42, GREEN, 6)
    text(d, (960, 760), '表が検査に落ちると、無圧縮より長くても固定を使っていた', 42, ORANGE)


def s_limits(d, im):
    title(d, '証明していないこと')
    for i, s in enumerate(['メモリ不足やスタックあふれ', '速さ（8192×8192 の乱数画像は約 5 分）',
                           'PNG の規格への適合（Pillow との照合で確認）',
                           'このエンコーダが書かない形式の読み込み']):
        d.ellipse([250, 290 + i * 130, 278, 318 + i * 130], fill=ORANGE)
        text(d, (320, 304 + i * 130), s, 50, FG, 3, 'lm')


def s_end(d, im):
    text(d, (960, 340), '往復する・必ず成功する・膨らまない', 70, FG, 7)
    text(d, (960, 520), 'github.com/hsk/hlang-lean', 66, BLUE, 6)
    text(d, (960, 690), '実装 約 830 行 ／ 証明 約 2,270 行', 44, DIM)


# ---- 長い版だけの場面 ----
def s_filter(d, im):
    title(d, '行フィルタの例')
    for row, (label, vals, c) in enumerate([('画素の値', [100, 102, 104, 106, 108, 110], BLUE),
                                            ('左との差', [100, 2, 2, 2, 2, 2], GREEN)]):
        y = 300 + row * 260
        text(d, (130, y + 70), label, 46, FG, 6, 'lm')
        for i, v in enumerate(vals):
            box(d, 460 + i * 220, y, 180, 140, str(v), c, 52)
    text(d, (960, 800), '同じ値が並ぶと、後の段で縮めやすい', 42, DIM)


def s_lz77(d, im):
    title(d, 'LZ77 の例')
    text(d, (960, 330), 'abcabcabc', 120, FG, 6)
    arrow(d, 960, 420, 960, 540)
    text(d, (960, 660), 'a  b  c  （距離 3、長さ 6）', 84, GREEN, 6)
    text(d, (960, 800), '「3 文字前から 6 文字コピー」', 42, DIM)


def s_theorem_code(d, im):
    title(d, '大きさの上限の定理（Lean 4）')
    for i, line in enumerate(['theorem file_size_le (img : Image) (file : ByteArray)',
                              '    (h : encode img = .ok file) :',
                              '    let raw := (img.width * 4 + 1) * img.height',
                              '    file.size ≤ raw',
                              '      + 6 * (raw / 65535 + raw / 16384 + 1) + 63']):
        d.text((200, 270 + i * 80), line, font=ImageFont.truetype('/System/Library/Fonts/Menlo.ttc', 44),
               fill=FG if i != 4 else GREEN)
    text(d, (960, 780), '63 は、署名・チャンクの枠と CRC・zlib の枠', 40, DIM)


def s_panic(d, im):
    title(d, '証明が通っていても、実行は確かめる')
    d.rounded_rectangle([200, 280, 1720, 440], 18, fill=(8, 11, 20), outline=RED, width=4)
    text(d, (960, 360), 'PANIC: index out of bounds', 60, RED, 6)
    text(d, (960, 540), '書き換えの途中で、範囲外を読むコードが入った', 46)
    text(d, (960, 640), '出力は正しく、往復の証明もこれを排除しない', 46, ORANGE)
    text(d, (960, 760), 'Lean の論理では、範囲外の [i]! は既定値になる', 40, DIM)


def s_max(d, im):
    title(d, '上限の大きさで動かす（8192×8192）')
    cols = [(500, '画像'), (960, '時間'), (1420, 'メモリ最大')]
    for x, s in cols:
        text(d, (x, 320), s, 46, BLUE, 6)
    d.line([300, 375, 1620, 375], fill=DIM, width=3)
    for i, row in enumerate([('乱数', '296 秒', '1.5 GiB'), ('単色', '36 秒', '1.6 GiB')]):
        for (x, _), s in zip(cols, row):
            text(d, (x, 460 + i * 120), s, 60)
    text(d, (960, 760), 'どちらも成功し、Pillow で読んだ画素が一致', 44, GREEN)


LONG_SCENES = {
    # この場面の後に足す
    s_stages: [(s_filter, [('行フィルタは、画素を隣との差に置き換えます。', None),
                           ('なだらかに変わる画像では、同じ値が並ぶようになります。', None)]),
               (s_lz77, [('LZ77 は、前に出た並びを、距離と長さに置き換えます。', None),
                         ('エー、ビー、シーの繰り返しなら、三文字前から六文字コピー、で表せます。'
                          , 'エービーシーの繰り返しなら、三文字前から六文字コピー、で表せます。')])],
    s_bound: [(s_theorem_code, [('これがその定理です。', None),
                                ('画素を無圧縮で入れた大きさに、ブロックごとの数バイトと、枠の六十三バイトを足した値を超えません。',
                                 None)])],
    s_branch: [(s_panic, [('一方で、証明では見つからない不具合もありました。', None),
                          ('書き換えの途中で、範囲の外を読むコードが入り、実行すると警告が出ました。', None),
                          ('出力は正しく、証明も通っていました。実行して確かめることも大事です。', None)])],
    s_limits: [(s_max, [('上限の大きさの画像も、実際に動かしました。', None),
                        ('成功はしますが、乱数の画像では約五分かかりました。速さはこれからの課題です。', None)])],
}


# (場面, [(字幕, 読み。None なら字幕をそのまま読む)])
SCENES = [
    (s_title, [('PNG の圧縮を自分で作って、正しさを証明してみました。',
                'ピーエヌジーの圧縮を自分で作って、正しさを証明してみました。')]),
    (s_chunks, [('PNG は、署名と小さな箱の列です。画素は圧縮して IDAT に入ります。',
                 'ピーエヌジーは、署名と小さな箱の列です。画素は圧縮して、アイダットに入ります。')]),
    (s_stages, [('圧縮は三段です。隣との差を取り、繰り返しをまとめ、よく出る値に短い符号を付けます。', None)]),
    (s_photo, [('この写真では、約 40 万バイトが約 12 万バイトになりました。', None)]),
    (s_test_proof, [('テストが調べるのは、試した入力だけです。', None),
                    ('証明は、条件を満たすすべての入力が対象です。', None)]),
    (s_roundtrip, [('大きさが範囲内の画像なら、書き出しは必ず成功し、読み直すと元に戻ります。', None)]),
    (s_bound, [('どうしても縮まないデータもあります。', None),
               ('そのときは無圧縮で入れるので、増えるのはヘッダの分だけです。これも証明しました。', None)]),
    (s_speed, [('証明しやすい形に書き換えたら、遅くなりました。', None),
               ('原因を直して速くしても、証明はちゃんと通っています。', None)]),
    (s_branch, [('上限を証明しようとすると、無圧縮を選ばない分岐が残っていました。', None),
                ('実際に起きたことはありませんが、証明のおかげで気づいて直せました。', None)]),
    (s_limits, [('ただし、証明していないこともあります。メモリ不足や速さは、定理の外です。', None)]),
    (s_end, [('コードと証明は公開しています。ぜひ見てみてください。', None)]),
]


def run(*a):
    subprocess.run(a, check=True)


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    photo = '--no-photo' not in sys.argv
    long = '--long' in sys.argv
    name = 'png-proof' + ('-long' if long else '') + ('' if photo else '-nophoto') + '.mp4'
    out = args[0] if args else os.path.join(HERE, name)
    scenes = []
    for scene, lines in SCENES:
        scenes.append((scene, lines))
        if long:
            scenes += LONG_SCENES.get(scene, [])
    with tempfile.TemporaryDirectory() as tmp:
        parts, n = [], 0
        for scene, lines in scenes:
            base = Image.new('RGB', (W, H), BG)
            d = ImageDraw.Draw(base)
            if scene is s_photo:
                scene(d, base, photo)
            else:
                scene(d, base)
            for caption, reading in lines:
                if scene is s_photo and not photo:
                    caption = '写真を 1 枚試すと、約 40 万バイトが約 12 万バイトになりました。'
                im = base.copy()
                c = ImageDraw.Draw(im)
                c.rectangle([0, 900, W, H], fill=(8, 11, 20))
                size = 46
                while c.textlength(caption, font=font(3, size)) > W - 120:
                    size -= 2
                text(c, (960, 990), caption, size)
                png, aiff, mp4 = (os.path.join(tmp, f'{n}.{e}') for e in ('png', 'aiff', 'mp4'))
                im.save(png)
                run('say', '-v', 'Kyoko', '-o', aiff, reading or caption)
                dur = float(subprocess.check_output(
                    ['ffprobe', '-v', 'error', '-show_entries', 'format=duration', '-of',
                     'csv=p=0', aiff])) + 0.8
                run('ffmpeg', '-v', 'error', '-y', '-loop', '1', '-framerate', '30', '-i', png,
                    '-i', aiff, '-af', 'adelay=300:all=1,apad', '-t', f'{dur:.3f}',
                    '-c:v', 'libx264', '-tune', 'stillimage', '-pix_fmt', 'yuv420p',
                    '-c:a', 'aac', '-ar', '48000', '-ac', '2', mp4)
                parts.append(mp4)
                n += 1
        lst = os.path.join(tmp, 'list.txt')
        with open(lst, 'w') as f:
            f.writelines(f"file '{p}'\n" for p in parts)
        run('ffmpeg', '-v', 'error', '-y', '-f', 'concat', '-safe', '0', '-i', lst,
            '-c:v', 'copy', '-af', 'loudnorm=I=-16:TP=-1.5:LRA=11', '-c:a', 'aac', '-b:a', '128k',
            '-ar', '48000', '-movflags', '+faststart', out)
    print(out)


if __name__ == '__main__':
    main()
