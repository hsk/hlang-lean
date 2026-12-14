"""GIF の証明の発表: スライド（gif-slides.pdf）、台本（gif-talk.md）、
読み上げ付きの動画（gif-proof.mp4 は 2 分 20 秒以内、gif-proof-long.mp4 は全部）を作る。

    python3 docs/presentation/make_gif.py [--no-video]

必要なものは make_video.py と同じ。
"""
from make_video import FG, DIM, BLUE, GREEN, ORANGE, RED, text, box, arrow, title
from make_lt import code
from make_dis import build


def s_title(d, im):
    text(d, (960, 300), 'Lean で GIF アニメの読み書き', 56, DIM, 6)
    text(d, (960, 480), '「書いて読むと元に戻る」', 100, BLUE, 8)
    text(d, (960, 620), 'を証明する', 100, BLUE, 8)


def s_what(d, im):
    title(d, 'GIF アニメーション')
    box(d, 130, 380, 660, 260, '画素の列', BLUE, 68, 'フレームごとの RGBA')
    box(d, 1130, 380, 660, 260, 'GIF ファイル', GREEN, 68, '色表と LZW 圧縮')
    arrow(d, 820, 450, 1100, 450)
    text(d, (960, 405), 'encode', 40)
    arrow(d, 1100, 570, 820, 570)
    text(d, (960, 615), 'decode', 40)
    text(d, (960, 800), 'PNG は、この LZW の特許をきっかけに生まれた形式', 44, DIM)


def s_theorem(d, im):
    title(d, '定理: 条件を満たせば、必ず戻る')
    code(d, ['theorem decode_encode (a : Animation)',
             '    (ha : Lossless a) :',
             '    ∃ file, encode a = .ok file',
             '          ∧ decode file = .ok a'], y=320, x=300, size=56, step=104)
    text(d, (960, 850), '「書き出しに成功する」ことも、定理に含まれる', 46, GREEN)


def s_cond(d, im):
    title(d, '条件: GIF で表せるものに限る')
    for i, (a, b) in enumerate([('大きさ', '幅と高さは 1〜65535、合計 2^26 画素まで'),
                                ('透明度', '不透明か、4 バイトとも 0'),
                                ('色の数', '1 フレーム 256 色まで（透明を使うなら 255 色）'),
                                ('時間など', '表示時間と繰り返し回数は 65535 まで')]):
        y = 290 + i * 130
        text(d, (200, y), a, 52, ORANGE, 7, 'lm')
        text(d, (620, y), b, 44, FG, 3, 'lm')
    text(d, (960, 830), '外れると、半透明は丸められ、色は減らされて、元には戻らない', 40, DIM)


def s_lzw(d, im):
    title(d, 'LZW: 辞書を作りながら圧縮する')
    text(d, (960, 270), 'A B A B A B A', 72, FG, 7)
    for i, (a, b) in enumerate([('A', 'AB = 6'), ('B', 'BA = 7'), ('6', 'ABA = 8'), ('8', '')]):
        box(d, 190 + i * 400, 400, 340, 200, a, BLUE, 80, f'登録 {b}' if b else '終わり')
    text(d, (960, 720), '辞書は送らない。読む側が、同じものを作り直す', 48, GREEN)
    text(d, (960, 830), '最後の 8 は、読む側の辞書にまだ無い', 48, RED, 7)


def s_inv(d, im):
    title(d, '証明の要: 1 つ遅れる辞書')
    box(d, 140, 330, 640, 300, '書く側の辞書', BLUE, 56, '符号 → 語 の関数 S')
    box(d, 1140, 330, 640, 300, '読む側の辞書', GREEN, 56, 'いつも 1 語 遅れる')
    arrow(d, 810, 480, 1110, 480)
    text(d, (960, 750), 'この関係が崩れないことを、画素の列の帰納法で示す', 48)
    text(d, (960, 840), '「まだ無い符号」が来る場合も、この中で扱う', 40, DIM)


def s_layers(d, im):
    title(d, '下から積み上げる')
    for i, (a, b) in enumerate([('4. アニメーション', 'フレーム数の帰納法'),
                                ('3. 1 フレーム', '読む前の画面を、不変条件にする'),
                                ('2. 画素', '描画、色表と色番号、変わった矩形'),
                                ('1. バイト列', '「次にこれがあれば、こう読む」をつなぐ')]):
        y = 290 + i * 150
        text(d, (250, y), a, 52, ORANGE, 7, 'lm')
        text(d, (900, y), b, 44, FG, 3, 'lm')


def s_speed(d, im):
    title(d, '苦労: 証明用に直したら遅くなった')
    code(d, ['x <<< 1     -- 自然数だと、多倍長の計算を呼ぶ',
             '2 * x       -- 速い'], y=330, x=260, size=52, step=110)
    text(d, (960, 650), '推測で 3 回直しても変わらず、測ったら 1 行が原因だった', 48, ORANGE, 6)
    text(d, (960, 800), '読み込んで書き直す: 1501ms → 1119ms（書き出しは約 7% 遅いまま）', 40, DIM)


def s_size(d, im):
    title(d, '証明の大きさ')
    for i, (a, v, c) in enumerate([('LZW', 720, BLUE), ('GIF ファイル', 1450, GREEN),
                                   ('PNG と zlib', 2270, DIM)]):
        y = 310 + i * 150
        text(d, (520, y + 45), a, 48, FG, 6, 'rm')
        d.rectangle([560, y, 560 + v * 0.46, y + 90], fill=c)
        text(d, (580 + v * 0.46, y + 45), f'約 {v:,} 行', 44, FG, 6, 'lm')
    text(d, (960, 850), '圧縮よりも、ファイルの組み立ての方が長かった', 46, ORANGE, 6)


def s_limits(d, im):
    title(d, '証明していないこと')
    for i, s in enumerate(['ほかのソフトが作った GIF を正しく読むこと',
                           'ほかのソフトが、同じように表示すること',
                           '減色の質',
                           '速さと、メモリが足りること']):
        text(d, (250, 320 + i * 140), '・' + s, 46, FG, 3, 'lm')
    text(d, (960, 850), '表示の互換性は、Pillow との照合で確認', 40, DIM)


def s_end(d, im):
    text(d, (960, 340), '「条件を満たすなら、必ず」が言える', 76, FG, 7)
    text(d, (960, 540), 'github.com/hsk/hlang-lean', 66, BLUE, 6)
    text(d, (960, 720), 'ありがとうございました', 56, DIM)


def gif(caption):
    return (caption, caption.replace('GIF', 'ジフ').replace('リーン', 'Lean'))


TALK = [
    ('タイトル', s_title, True, [
        gif('GIFアニメの読み書きをリーンで作り、書いて読むと元に戻ることを証明しました。')]),
    ('道具の説明', s_what, True, [
        gif('GIFは、色の表と、LZWという圧縮で画像を保存します。')]),
    ('定理', s_theorem, True, [
        '証明した定理です。条件を満たすアニメーションは、必ず書き出せて、読み直すと元に戻ります。']),
    ('条件', s_cond, True, [
        gif('条件は、GIFで表せる範囲です。透明は、あるか無いかだけ。色は一枚に二百五十六色までです。')]),
    ('LZW', s_lzw, True, [
        'LZWは、辞書を作りながら圧縮します。辞書は送らず、読む側が作り直します。',
        'ときどき、読む側の辞書にまだ無い番号が届きます。']),
    ('不変条件', s_inv, True, [
        '読む側の辞書は、いつも一語遅れます。この関係が崩れないことを示すのが、証明の要です。']),
    ('積み上げ', s_layers, False, [
        'ファイル全体は、バイトの読み方、画素、一枚の画像、アニメーションの順に積み上げました。']),
    ('苦労', s_speed, True, [
        '証明しやすく直したら、遅くなりました。',
        '推測では直らず、測ってみると、一ビットずらす一行が原因でした。']),
    ('大きさ', s_size, False, [
        '証明は、圧縮の部分が約七百行、ファイル全体が約千四百五十行です。',
        '合わせると、ピーエヌジーと同じくらいになりました。']),
    ('限界', s_limits, False, [
        gif('ただし、ほかのソフトが作ったGIFを正しく読めることは、証明していません。'),
        '他のソフトでの見え方は、照合で確かめています。']),
    ('まとめ', s_end, True, [
        '条件を満たすなら、必ず元に戻る。そう言えるのが証明です。ありがとうございました。']),
]


if __name__ == '__main__':
    build(TALK, 'gif', 'Lean で GIF アニメの読み書き: 書いて読むと元に戻る、を証明する', 'make_gif.py')
