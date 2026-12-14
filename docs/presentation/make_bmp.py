"""BMP の発表: スライド（bmp-slides.pdf）、台本（bmp-talk.md）、
読み上げ付きの動画（bmp-proof.mp4 は 2 分 20 秒以内、bmp-proof-long.mp4 は全部）を作る。

    python3 docs/presentation/make_bmp.py [--no-video]

必要なものは make_video.py と同じ。
"""
from make_video import FG, DIM, BLUE, GREEN, ORANGE, RED, text, box, arrow, title
from make_lt import code
from make_dis import build


def rows(d, items, y=300, step=140, x2=800, size=48):
    for i, (a, b) in enumerate(items):
        text(d, (180, y + i * step), a, 52, ORANGE, 7, 'lm')
        text(d, (x2, y + i * step), b, size, FG, 3, 'lm')


def table(d, data, xs, y=300, step=110, size=44):
    for i, row in enumerate(data):
        for j, (x, s) in enumerate(zip(xs, row)):
            text(d, (x, y + i * step), s, size, DIM if i == 0 else FG, 3 if i == 0 else 6,
                 'lm' if j == 0 else 'mm')


def s_title(d, im):
    text(d, (960, 300), 'Lean で BMP の読み書き', 56, DIM, 6)
    text(d, (960, 480), '簡単な形式でも', 100, BLUE, 8)
    text(d, (960, 620), 'いろいろ言える', 100, BLUE, 8)


def s_two(d, im):
    title(d, 'BMP: 画素の入れ方が 2 つ')
    box(d, 130, 360, 760, 320, '無圧縮', BLUE, 76, '1 画素 = 1 バイト')
    box(d, 1030, 360, 760, 320, 'RLE8', GREEN, 76, '同じ値の並びをまとめる')
    text(d, (960, 800), 'どちらを使ってもよい。同じ画像になる（256 色の場合）', 46, DIM)


def s_cmd(d, im):
    title(d, 'RLE8 の命令')
    rows(d, [('繰り返し', 'n v　　　　　v を n 個（2 バイト）'),
             ('そのまま', '00 n 画素…　n 個をそのまま（偶数にそろえる）'),
             ('行の終わり', '00 00'),
             ('全体の終わり', '00 01')], x2=650, size=46)


def s_choice(d, im):
    title(d, '長い所を先にまとめる、は最短ではない')
    text(d, (960, 270), '1 2 3 4 4 4 5 6 7', 72, FG, 7)
    text(d, (220, 430), '「4 4 4」を繰り返しにする', 50, RED, 7, 'lm')
    text(d, (220, 520), 'そのまま 3 個 6 + 繰り返し 2 + そのまま 3 個 6 = 14 バイト', 44, FG, 3, 'lm')
    text(d, (220, 680), '全部そのまま', 50, GREEN, 7, 'lm')
    text(d, (220, 770), '見出し 2 + 画素 9 + 詰め物 1 = 12 バイト', 44, FG, 3, 'lm')


def s_dp(d, im):
    title(d, '後ろから、最短を書いていく')
    for i, (x, line) in enumerate([(250, '行末の値 = 0'),
                                   (250, '位置 i の値 = 次の中の最小'),
                                   (360, '繰り返し n 個:  2 + 位置 i+n の値'),
                                   (360, 'そのまま n 個:  2 + n + (n が奇数なら 1) + 位置 i+n の値')]):
        text(d, (x, 330 + i * 120), line, 50, FG, 3, 'lm')
    text(d, (960, 850), '行ごとに独立。値段は最初から決まっている', 46, GREEN, 6)


def s_cost(d, im):
    title(d, '計算量')
    text(d, (960, 310), '1 つの位置で調べる命令', 48, DIM)
    text(d, (960, 450), '255 + 253 = 高々 508 通り', 90, BLUE, 8)
    text(d, (960, 620), '画像が大きくなっても増えないので、画素数に比例する', 46, FG, 6)
    text(d, (960, 780), '手間を数える版で、書き出し全体が画素数の定数倍と証明（定数は大きい）', 40, ORANGE)


def s_theorem(d, im):
    title(d, '証明した定理')
    code(d, ['decode (encode img) = some img',
             '(encodeRle rows).length ≤ bytes.length',
             'decodeRle f bytes [] = some rows'], y=290, x=300, size=52, step=110)
    text(d, (960, 650), '上から: 往復 / 最短 / 仕様に合う列は全部読める', 44, FG, 6)
    text(d, (960, 760), '下の 2 つの条件は「bytes が仕様に合う」', 40, DIM)
    text(d, (960, 860), 'native_decide も sorry も使っていない', 44, GREEN, 6)


def s_result(d, im):
    title(d, '動かした結果（画素データのバイト数）')
    table(d, [('画像', '無圧縮', 'RLE8 の最短', '選んだ方'),
              ('一色 300×40', '12,000', '240', 'RLE8'),
              ('短い並び 255×30', '7,680', '2,008', 'RLE8'),
              ('長短まざり 600×10', '6,000', '4,544', 'RLE8'),
              ('乱数 61×33', '2,112', 'これ以上', '無圧縮')], [220, 900, 1270, 1640])
    text(d, (960, 880), 'Pillow と、互いに読めることを確認', 40, DIM)


def s_compare(d, im):
    title(d, 'DEFLATE（PNG の圧縮）と比べると')
    table(d, [('', 'BMP の RLE8', 'DEFLATE'),
              ('値段', '固定', '区切り方で変わる'),
              ('前を見る範囲', 'なし', '32,768 バイト'),
              ('厳密な最短', '実際に計算できる', '大きすぎて実行できない')], [220, 900, 1500],
          y=320, step=140)
    text(d, (960, 900), 'DEFLATE の最短が多項式時間という点は、未証明の考察', 36, DIM)


def s_skip(d, im):
    title(d, '注意: 「最短」の範囲')
    text(d, (960, 340), 'RLE8 には、画素を飛ばす命令もある', 56, FG, 7)
    text(d, (960, 500), '飛ばした所の色は、読むソフトしだい', 50, RED, 6)
    text(d, (960, 660), 'この定理は、すべての画素を書く列の中での最短', 50, GREEN, 6)
    text(d, (960, 820), '24 ビットの BMP や RLE4 も扱っていない', 40, DIM)


def s_end(d, im):
    text(d, (960, 340), '仕様・最短・計算量を、小さな形式で一通り', 68, FG, 7)
    text(d, (960, 540), 'github.com/hsk/hlang-lean', 66, BLUE, 6)
    text(d, (960, 720), 'ありがとうございました', 56, DIM)


def bmp(caption, reading=None):
    r = reading or caption
    return (caption, r.replace('BMP', 'ビットマップ').replace('リーン', 'Lean')
            .replace('RLE8', 'アールエルイーはち'))


TALK = [
    ('タイトル', s_title, True, [
        bmp('BMPの読み書きをリーンで作りました。簡単な形式ですが、いろいろなことが言えます。')]),
    ('2 つの入れ方', s_two, True, [
        bmp('BMPには、そのまま並べる無圧縮と、同じ値をまとめるRLE8があります。')]),
    ('命令', s_cmd, False, [
        bmp('RLE8の命令は、繰り返しと、そのまま並べる、の二つが中心です。')]),
    ('選び方', s_choice, True, [
        '同じ画像でも、書き方は何通りもあります。',
        '同じ値が三つ並ぶ所をまとめると十四バイト。全部そのまま書くと、十二バイトで済みます。']),
    ('動的計画法', s_dp, True, [
        '最短は、行の後ろから順に求めます。値段が決まっているので、道順の問題になります。']),
    ('計算量', s_cost, True, [
        '一つの場所で調べる命令は、多くても五百八通り。時間は画素の数に比例します。']),
    ('定理', s_theorem, True, [
        '証明したのは、書いて読むと戻ること、これより短く書けないこと、',
        '仕様に合う列は、どれも読めることです。']),
    ('結果', s_result, True, [
        '一色の画像は、五十分の一になりました。乱数の画像は縮まないので、無圧縮を選びます。']),
    ('比較', s_compare, True, [
        'PNGで使う圧縮は、選び方で値段が変わるので、こう簡単にはいきません。']),
    ('範囲', s_skip, False, [
        'ただし、画素を飛ばす命令を使えば、もっと短くなることがあります。これは含めていません。']),
    ('まとめ', s_end, True, [
        '仕様、最短、計算量を、小さな形式で一通り見られました。ありがとうございました。']),
]


if __name__ == '__main__':
    build(TALK, 'bmp', 'Lean で BMP の読み書き: 簡単な形式でもいろいろ言える', 'make_bmp.py')
