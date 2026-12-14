"""逆アセンブラの証明の発表: スライド（dis-slides.pdf）、台本（dis-talk.md）、
読み上げ付きの動画（dis-proof.mp4 は 2 分 20 秒以内、dis-proof-long.mp4 は全部）を作る。

    python3 docs/presentation/make_dis.py [--no-video]

必要なものは make_video.py と同じ。
"""
import os, sys, subprocess, tempfile
from PIL import Image, ImageDraw
from make_video import (W, H, BG, FG, DIM, BLUE, GREEN, ORANGE, RED, HERE,
                        text, font, box, arrow, title, run)
from make_lt import code, table


def s_title(d, im):
    text(d, (960, 300), 'Lean で Z80 の逆アセンブラ', 56, DIM, 6)
    text(d, (960, 480), '「組み立て直すと元に戻る」', 100, BLUE, 8)
    text(d, (960, 620), 'を証明する', 100, BLUE, 8)


def s_what(d, im):
    title(d, 'アセンブラと逆アセンブラ')
    box(d, 130, 380, 660, 260, '21 00 40', BLUE, 76, '機械語（バイト列）')
    box(d, 1130, 380, 660, 260, 'ld hl,0x4000', GREEN, 72, 'アセンブリ言語')
    arrow(d, 820, 450, 1100, 450)
    text(d, (960, 405), '逆アセンブル', 40)
    arrow(d, 1100, 570, 820, 570)
    text(d, (960, 615), 'アセンブル', 40)
    text(d, (960, 790), 'どちらも HLang の道具を Lean に移植したもの', 44, DIM)


def s_direction(d, im):
    title(d, '成り立つ向きは、片方だけ')
    text(d, (330, 320), 'バイト → 文 → バイト', 56, FG, 7, 'lm')
    text(d, (1500, 320), '必ず元に戻る', 56, GREEN, 7)
    text(d, (330, 500), '文 → バイト → 文', 56, FG, 7, 'lm')
    text(d, (1500, 500), '戻るとは限らない', 56, RED, 7)
    for i, s in enumerate(['sub a,b と書いても、戻すと sub b', 'ラベルや式は、数になって戻る',
                           'db で書いたバイトが、命令として読まれる']):
        text(d, (960, 660 + i * 80), s, 40, DIM)


def s_theorem(d, im):
    title(d, '定理: どんなバイナリでも戻る')
    code(d, ['theorem assemble_items (bin : ByteArray) (org : Nat)',
             '    (data : List (Nat × Nat))           -- db にする範囲',
             '    (hsize : org + bin.size ≤ 65536) :',
             '    assemble ((items bin org data org).map (·.2.1))',
             '      (Int64.ofNat org) = .ok (bin, {})'], y=300, x=170, size=46, step=88)
    text(d, (960, 850), '64KB に収まれば、中身も、db の範囲指定も、何でもよい', 44, GREEN)


def s_props(d, im):
    title(d, '証明した性質')
    for i, (a, b) in enumerate([('往復', '1 命令でも、バイナリ全体でも'),
                                ('過不足がない', '各行の長さの合計 = バイナリの大きさ'),
                                ('必ず進む', 'どんな入力でも、1 行は 1〜4 バイト'),
                                ('先読みしすぎない', '返した長さより先は、結果に影響しない'),
                                ('あいまいさがない', '違うバイト列が、同じ命令にならない')]):
        y = 270 + i * 130
        text(d, (250, y), a, 52, ORANGE, 7, 'lm')
        text(d, (850, y), b, 44, FG, 3, 'lm')


def s_how(d, im):
    title(d, '証明の仕方: 全部たどる')
    for i, (a, b) in enumerate([('分岐の木', '1 バイトずつ読む'), ('全部の枝', '番地 0 で実行して確認'),
                                ('全部の番地', '約 1,700 万組を確認')]):
        box(d, 110 + i * 600, 340, 500, 240, a, BLUE, 52, b)
        if i < 2:
            arrow(d, 620 + i * 600, 460, 700 + i * 600, 460)
    text(d, (960, 720), '番地で変わるのは、相対ジャンプだけ', 48)
    text(d, (960, 820), '総当たりは native_decide（Lean のコンパイラも信頼する）', 38, DIM)


def s_bug(d, im):
    title(d, '証明が見つけた不具合')
    text(d, (960, 340), '番地 0 の 18 fc は「jr 0xfffe」', 60)
    text(d, (960, 470), '組み立て直すと「届かない」と断られる', 60, RED, 7)
    text(d, (960, 640), '距離を 0xfffe - 0 - 2 = 65532 と計算していた', 44, DIM)
    text(d, (960, 750), '64KB で回り込ませて修正。移植元の OCaml 版も同じ性質', 44, GREEN)
    text(d, (960, 840), 'テストは番地 0x4000 だけで、見つからなかった', 40, ORANGE)


def s_hard(d, im):
    title(d, '苦労: 大きすぎる場合分け')
    box(d, 140, 330, 620, 300, '命令表が 1 つ', RED, 52, '証明の道具が時間切れ')
    arrow(d, 800, 480, 1090, 480)
    box(d, 1130, 330, 650, 300, '3 つに分ける', GREEN, 52, '約 20 秒で通る')
    text(d, (960, 760), '証明したい関数は、最初から小さく分けて書く', 48, ORANGE, 6)


def s_speed(d, im):
    title(d, '証明は分けて、実行は速く')
    text(d, (960, 250), '64KB の逆アセンブル一覧（ms、短いほど速い）', 40, DIM)
    for i, (a, v, c) in enumerate([('書き換える前', 31.9, DIM), ('証明用の分岐の木', 37.6, RED),
                                   ('作り置きを使う', 31.6, GREEN)]):
        y = 340 + i * 130
        text(d, (560, y + 40), a, 44, FG, 6, 'rm')
        d.rectangle([600, y, 600 + v * 27, y + 80], fill=c)
        text(d, (620 + v * 27, y + 40), f'{v}', 44, FG, 6, 'lm')
    text(d, (960, 780), '@[csimp] theorem dis_eq_disFast : @dis = @disFast', 46, BLUE, 6)
    text(d, (960, 860), '等しいと証明した速い版に、コンパイル時だけ差し替える', 40)


def s_limits(d, im):
    title(d, '証明していないこと')
    for i, s in enumerate(['文字列にした出力を読み戻すこと（定理は命令のデータが対象）',
                           'ラベルを付けた ZMA 出力の往復（テストで確認）',
                           'Z80 の仕様どおりに読めていること',
                           '速さ（測って確認）']):
        text(d, (250, 320 + i * 140), '・' + s, 46, FG, 3, 'lm')


def s_end(d, im):
    text(d, (960, 340), '「どんなバイナリでも」が言える', 76, FG, 7)
    text(d, (960, 540), 'github.com/hsk/hlang-lean', 66, BLUE, 6)
    text(d, (960, 720), 'ありがとうございました', 56, DIM)


# (見出し, 描画, 短い版に入れるか, [話す文。(字幕, 読み) なら読みを別にする])
TALK = [
    ('タイトル', s_title, True, [
        'Z80の逆アセンブラをリーンで作り、組み立て直すと元に戻ることを証明しました。']),
    ('道具の説明', s_what, True, [
        'アセンブラは文を機械語にします。逆アセンブラは、その逆です。']),
    ('向き', s_direction, True, [
        '元に戻るのは、バイトから文にして、バイトに戻す向きだけです。',
        '逆向きは、書き方の違いやラベルが失われるので、戻るとは限りません。']),
    ('定理', s_theorem, True, [
        '証明した定理です。六十四キロバイトに収まるなら、中身がどんなバイト列でも、'
        'どこをデータ扱いにしても、組み立て直すと元のバイナリになります。']),
    ('性質の一覧', s_props, False, [
        'ほかにも、行の抜けや重なりがないこと、必ず先へ進むこと、',
        '先を読みすぎないこと、違うバイト列が同じ命令にならないことを証明しました。']),
    ('証明の仕方', s_how, True, [
        '逆アセンブラを、一バイトずつ読む分岐の木にして、全部の枝を実行して確かめます。',
        '番地で変わるのは相対ジャンプだけなので、全部の番地と距離の組も確かめます。']),
    ('不具合', s_bug, True, [
        '証明の途中で、不具合が見つかりました。',
        '番地の端をまたぐ相対ジャンプが、組み立て直せなかったのです。',
        'テストは一つの番地しか試しておらず、気づきませんでした。']),
    ('苦労', s_hard, False, [
        '苦労したのは、アセンブラの大きな場合分けです。証明の道具が時間切れになりました。',
        '表を三つに分けると、約二十秒で通りました。']),
    ('高速化', s_speed, True, [
        '証明のために分岐の木にすると、一覧の表示が遅くなりました。',
        '一バイト目ごとの木を作り置きして、同じ結果になると証明してから差し替えると、速さが戻りました。']),
    ('限界', s_limits, False, [
        'ただし、文字列の読み戻しや、ラベル付きの出力、Z80の仕様への適合は、証明していません。']),
    ('まとめ', s_end, True, [
        'テストは試した例だけ。証明は、どんなバイナリでも、と言えます。ありがとうございました。']),
]


def spoken(line):
    if isinstance(line, tuple):
        return line
    return (line.replace('リーン', 'Lean'), line.replace('Z80', 'ゼットはちじゅう'))


def slide(draw):
    im = Image.new('RGB', (W, H), BG)
    draw(ImageDraw.Draw(im), im)
    return im


def concat(parts, tmp, name):
    lst = os.path.join(tmp, name + '.txt')
    with open(lst, 'w') as f:
        f.writelines(f"file '{p}'\n" for p in parts)
    run('ffmpeg', '-v', 'error', '-y', '-f', 'concat', '-safe', '0', '-i', lst,
        '-c:v', 'copy', '-af', 'loudnorm=I=-16:TP=-1.5:LRA=11', '-c:a', 'aac',
        '-b:a', '128k', '-ar', '48000', '-movflags', '+faststart', os.path.join(HERE, name))


def duration(path):
    return float(subprocess.check_output(
        ['ffprobe', '-v', 'error', '-show_entries', 'format=duration', '-of', 'csv=p=0', path]))


def build(talk, prefix, heading, script):
    """talk からスライド、台本、動画（{prefix}-slides.pdf など）を作る。make_gif.py も使う"""
    slides = [slide(draw) for _, draw, _, _ in talk]
    slides[0].save(os.path.join(HERE, f'{prefix}-slides.pdf'), save_all=True,
                   append_images=slides[1:], resolution=150)
    md = [f'# {heading}', '',
          f'このファイルは `{script}` が生成します。直すときは `{script}` を直してください。',
          '★ の付いた場面が、短い版の動画に入ります。', '']
    for i, (head, _, short, lines) in enumerate(talk, 1):
        md += [f'## {i}. {head}{" ★" if short else ""}', ''] + [spoken(x)[0] for x in lines] + ['']
    with open(os.path.join(HERE, f'{prefix}-talk.md'), 'w', encoding='utf-8') as f:
        f.write('\n'.join(md))
    if '--no-video' in sys.argv:
        return
    with tempfile.TemporaryDirectory() as tmp:
        all_parts, short_parts, n = [], [], 0
        for base, (_, _, short, lines) in zip(slides, talk):
            for line in lines:
                caption, reading = spoken(line)
                aiff, png, mp4 = (os.path.join(tmp, f'{n}.{e}') for e in ('aiff', 'png', 'mp4'))
                run('say', '-v', 'Kyoko', '-o', aiff, reading)
                dur = duration(aiff) + 0.6
                im = base.copy()
                c = ImageDraw.Draw(im)
                c.rectangle([0, 900, W, H], fill=(8, 11, 20))
                # 長い字幕は 2 行にする
                rows = [caption]
                if c.textlength(caption, font=font(3, 44)) > W - 100:
                    cuts = [k + 1 for k, ch in enumerate(caption) if ch in '、。']
                    k = min(cuts, key=lambda k: abs(k - len(caption) / 2))
                    rows = [caption[:k], caption[k:]]
                for j, s in enumerate(rows):
                    text(c, (960, 990 + (j - (len(rows) - 1) / 2) * 62), s, 44)
                im.save(png)
                run('ffmpeg', '-v', 'error', '-y', '-loop', '1', '-framerate', '30', '-i', png,
                    '-i', aiff, '-af', 'adelay=200:all=1,apad', '-t', f'{dur:.3f}',
                    '-c:v', 'libx264', '-preset', 'veryfast', '-threads', '2', '-tune', 'stillimage',
                    '-pix_fmt', 'yuv420p', '-c:a', 'aac', '-ar', '48000', '-ac', '2', mp4)
                all_parts.append(mp4)
                if short:
                    short_parts.append(mp4)
                n += 1
        concat(short_parts, tmp, f'{prefix}-proof.mp4')
        concat(all_parts, tmp, f'{prefix}-proof-long.mp4')
    for name in (f'{prefix}-proof.mp4', f'{prefix}-proof-long.mp4'):
        p = os.path.join(HERE, name)
        print(f'{name}: {duration(p):.1f} 秒, {os.path.getsize(p) / 1e6:.1f} MB')


def main():
    build(TALK, 'dis', 'Lean で Z80 の逆アセンブラ: 組み立て直すと元に戻る、を証明する', 'make_dis.py')


if __name__ == '__main__':
    main()
