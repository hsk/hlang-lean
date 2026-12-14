"""固定ハフマンの最適な区切りの証明の発表: スライド（opt-slides.pdf）、台本（opt-talk.md）、
読み上げ付きの動画（opt-proof.mp4 は 2 分 20 秒以内、opt-proof-long.mp4 は全部）を作る。

    python3 docs/presentation/make_opt.py [--no-video]

必要なものは make_video.py と同じ。
"""
from make_video import FG, DIM, BLUE, GREEN, ORANGE, RED, text, box, arrow, title
from make_lt import code
from make_dis import build


def s_title(d, im):
    text(d, (960, 300), 'DEFLATE の圧縮（固定ハフマン）', 56, DIM, 6)
    text(d, (960, 480), '「これより短くできない」', 100, BLUE, 8)
    text(d, (960, 620), 'を Lean で証明する', 100, BLUE, 8)


def s_lz77(d, im):
    title(d, 'LZ77: 同じ並びは「長さと距離」で書く')
    text(d, (960, 330), 'abcabc', 110, FG, 7)
    arrow(d, 960, 420, 960, 520)
    text(d, (960, 620), 'a  b  c  (長さ 3, 距離 3)', 70, BLUE, 7)
    text(d, (960, 780), '「3 バイト前から、3 バイト写す」', 48, DIM)


def s_cost(d, im):
    title(d, '固定ハフマン: ビット数が最初から決まっている')
    for i, (a, b) in enumerate([('そのまま 1 バイト', '8 か 9 ビット'),
                                ('参照（長さと距離）', '12〜31 ビットで、3〜258 バイト'),
                                ('ブロックの始めと終わり', '合わせて 10 ビット')]):
        y = 330 + i * 160
        text(d, (200, y), a, 52, ORANGE, 7, 'lm')
        text(d, (900, y), b, 48, FG, 3, 'lm')
    text(d, (960, 830), 'どう区切るかで、合計が変わる', 46, GREEN, 6)


def s_choice(d, im):
    title(d, '区切り方は 1 つではない')
    text(d, (960, 270), 'abc.bcdefgh.abcdefgh', 72, FG, 7)
    text(d, (960, 370), '末尾の abcdefgh をどう書くか', 40, DIM)
    text(d, (220, 500), '長い方を先に取る', 50, RED, 7, 'lm')
    text(d, (220, 590), '参照「abc」14 + 参照「defgh」14 = 28 ビット', 46, FG, 3, 'lm')
    text(d, (220, 720), '最短', 50, GREEN, 7, 'lm')
    text(d, (220, 810), '「a」そのまま 8 + 参照「bcdefgh」14 = 22 ビット', 46, FG, 3, 'lm')


def s_path(d, im):
    title(d, '区切り方は、道順')
    xs = [200 + i * 190 for i in range(9)]
    y = 540
    for i, c in enumerate('abcdefgh'):
        text(d, ((xs[i] + xs[i + 1]) / 2, y + 60), c, 56, DIM, 6)
    for x in xs:
        d.ellipse([x - 14, y - 14, x + 14, y + 14], fill=FG)
    d.arc([xs[0], 330, xs[3], 750], 180, 360, fill=RED, width=8)
    d.arc([xs[3], 270, xs[8], 810], 180, 360, fill=RED, width=8)
    d.arc([xs[0], 450, xs[1], 630], 0, 180, fill=GREEN, width=8)
    d.arc([xs[1], 280, xs[8], 800], 0, 180, fill=GREEN, width=8)
    text(d, (xs[1] + 90, 310), '14', 48, RED, 7)
    text(d, (xs[5] + 90, 240), '14', 48, RED, 7)
    text(d, (xs[0] + 90, 670), '8', 48, GREEN, 7)
    text(d, (xs[4] + 90, 840), '14', 48, GREEN, 7)
    text(d, (1810, 330), '赤 28', 40, RED, 7, 'rm')
    text(d, (1810, 800), '緑 22', 40, GREEN, 7, 'rm')


def s_dp(d, im):
    title(d, '後ろから、最安値を書いていく')
    for i, (x, line) in enumerate([(250, 'opt(終わり) = 0'),
                                   (250, 'opt(i) = 次の中の最小値'),
                                   (360, 'そのまま 1 バイト:  8 か 9 + opt(i+1)'),
                                   (360, '参照できる全部の（長さ, 距離）:'),
                                   (470, '参照のビット数 + opt(i+長さ)')]):
        text(d, (x, 300 + i * 100), line, 52, FG, 3, 'lm')
    text(d, (960, 850), 'これを動的計画法という', 46, GREEN, 6)


def s_theorem(d, im):
    title(d, '定理')
    code(d, ['theorem optimal_minimal (d : Array UInt8)',
             '    (bits : List Bool)',
             '    (h : FixedBlocks bits [] d.toList.reverse) :',
             '    (optimalBits d).length ≤ bits.length'], y=320, x=230, size=50, step=100)
    text(d, (960, 780), 'd を表す固定ハフマンのビット列は、どれもこれより短くない', 46, GREEN, 6)
    text(d, (960, 860), 'bits の条件は、前に書いた DEFLATE の仕様をそのまま使う', 38, DIM)


def s_how(d, im):
    title(d, '証明の仕方')
    for i, (a, b) in enumerate([('候補は漏れない', 'どの参照にも、同じ長さで距離が同じか近い候補がある'),
                                ('表は最小', 'どの 1 歩を選んでも、表の値より安くならない'),
                                ('仕様へつなぐ', 'ビット列を 1 記号ずつたどる帰納法'),
                                ('実際に書ける', '表の道を書くと、ちょうどその長さになる')]):
        y = 290 + i * 150
        text(d, (160, y), a, 52, ORANGE, 7, 'lm')
        text(d, (720, y), b, 40, FG, 3, 'lm')


def s_check(d, im):
    title(d, '動かして比べる（出力のバイト数）')
    rows = [('データ', '入力', 'この区切り', 'zlib 固定'), ('README', '4,245', '2,376', '2,393'),
            ('Lean のソース', '12,000', '4,397', '4,492'), ('a と b の乱れた並び', '4,000', '860', '963'),
            ('乱数', '3,000', '3,163', '3,005')]
    for i, row in enumerate(rows):
        y = 290 + i * 100
        for j, (x, s) in enumerate(zip([200, 1000, 1350, 1720], row)):
            c = DIM if i == 0 else GREEN if j == 2 and i < 4 else FG
            text(d, (x, y), s, 44, c, 6 if i else 3, 'lm' if j == 0 else 'rm')
    text(d, (960, 830), '乱数は、zlib が無圧縮に切り替えるので、zlib の方が短い', 40, ORANGE)


def s_limits(d, im):
    title(d, '証明していないこと')
    for i, s in enumerate(['無圧縮や動的ハフマンも含めた最短',
                           '速いこと（最悪は、長さの 2 乗）',
                           '今の compress への組み込み',
                           'native_decide を使わないこと']):
        text(d, (250, 320 + i * 140), '・' + s, 46, FG, 3, 'lm')


def s_end(d, im):
    text(d, (960, 340), '固定ハフマンの中では、これが最短', 76, FG, 7)
    text(d, (960, 540), 'github.com/hsk/hlang-lean', 66, BLUE, 6)
    text(d, (960, 720), 'ありがとうございました', 56, DIM)


TALK = [
    ('タイトル', s_title, True, [
        '圧縮のある方式で、これより短くできないことを、リーンで証明しました。']),
    ('LZ77', s_lz77, True, [
        ('圧縮では、前に出た並びを、長さと距離で書きます。',
         '圧縮では、前に出た並びを、長さと、距離で書きます。')]),
    ('ビット数', s_cost, True, [
        '固定ハフマンという方式では、何を書くと何ビットかが、最初から決まっています。']),
    ('区切り方', s_choice, True, [
        '区切り方は、何通りもあります。',
        '長く写せる所を先に取ると、この例では二十八ビット。',
        '一文字をそのまま書いてから長く写すと、二十二ビットで済みます。']),
    ('道順', s_path, True, [
        'これは道順の問題です。一番安い道を探せばよいのです。']),
    ('動的計画法', s_dp, True, [
        '後ろの位置から順に、終わりまでの最安値を書いていきます。',
        '各位置で、すべての進み方を比べます。']),
    ('定理', s_theorem, True, [
        '証明した定理です。固定ハフマンの仕様に合うどんなビット列も、これより短くなりません。']),
    ('証明の仕方', s_how, False, [
        '証明は四つの部分です。候補に漏れがないこと。表の値が最小であること。',
        'それを仕様のビット列につなぎ、最後に、その長さで実際に書けることを示します。']),
    ('比較', s_check, True, [
        '実際に動かすと、普通の道具の固定方式より、少し短くなりました。',
        '乱数だけは、相手が無圧縮に切り替えるので、負けます。定理の範囲の外です。']),
    ('限界', s_limits, False, [
        'ただし、ほかの方式を含めた最短や、速さは、証明していません。']),
    ('まとめ', s_end, True, [
        '固定ハフマンの中では、これが最短です。ありがとうございました。']),
]


if __name__ == '__main__':
    build(TALK, 'opt', 'LZ77 の区切り方: これより短くできない、を Lean で証明する', 'make_opt.py')
