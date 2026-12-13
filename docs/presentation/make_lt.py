"""5 分のライトニングトーク: 台本（lightning-talk.md）と、読み上げ付きの動画（lt.mp4）を作る。

    python3 docs/presentation/make_lt.py [--script-only]

必要なものは make_video.py と同じ。
"""
import os, sys, subprocess, tempfile
from PIL import Image, ImageDraw, ImageFont
import make_video as mv
from make_video import (W, H, BG, FG, DIM, BLUE, GREEN, ORANGE, HERE,
                        text, font, box, arrow, title, run)


def code(d, lines, x=160, y=250, size=42, step=68):
    mono = ImageFont.truetype('/System/Library/Fonts/Menlo.ttc', size)
    for i, line in enumerate(lines):
        # Menlo にない日本語のコメントは、ヒラギノで描く
        if '--' in line:
            head, tail = line.split('--', 1)
            d.text((x, y + i * step), head, font=mono, fill=FG)
            d.text((x + d.textlength(head, font=mono), y + i * step), '--' + tail,
                   font=font(3, size - 4), fill=DIM)
        else:
            d.text((x, y + i * step), line, font=mono, fill=FG)


def table(d, cols, rows, y=330, size=56):
    for x, s in cols:
        text(d, (x, y), s, 44, BLUE, 6)
    d.line([260, y + 55, 1660, y + 55], fill=DIM, width=3)
    for i, row in enumerate(rows):
        for (x, _), s in zip(cols, row):
            text(d, (x, y + 140 + i * 110), s, size)


def lt_title(d, im):
    text(d, (960, 300), '証明できるプログラミング言語', 70, DIM, 6)
    text(d, (960, 450), 'Lean で PNG を考える', 120, BLUE, 8)
    text(d, (960, 660), '5 分のライトニングトーク', 48, DIM)


def lt_lean(d, im):
    title(d, 'Lean とは')
    box(d, 200, 330, 680, 250, 'プログラミング言語', BLUE, 58, '関数を書いて実行する')
    box(d, 1040, 330, 680, 250, '定理証明支援系', GREEN, 58, '証明を書いて機械が検査する')
    text(d, (960, 750), '1 つの言語で、同じコードに対して両方できる', 48)


def lt_logic(d, im):
    title(d, '述語論理')
    for i, (a, b, c) in enumerate([('命題', '真か偽かが決まる文', '10 は偶数'),
                                   ('述語', '変数を入れると命題になる', 'n は偶数'),
                                   ('∀', 'すべての〜について', 'どの n にも、より大きい m がある'),
                                   ('∃', '〜が存在する', 'n = 2 × k となる k がある')]):
        y = 260 + i * 150
        text(d, (300, y), a, 68, ORANGE, 7)
        text(d, (500, y), b, 44, FG, 6, 'lm')
        text(d, (1150, y), c, 40, DIM, 3, 'lm')


def lt_nat(d, im):
    title(d, '自然数でそのまま書ける')
    code(d, ['-- 述語: 自然数を受け取って、命題を返す',
             'def IsEven (n : Nat) : Prop := ∃ k, n = 2 * k',
             '',
             '-- 「ある k がある」は、その k を出して示す',
             'theorem ten_is_even : IsEven 10 := ⟨5, rfl⟩',
             '',
             '-- どの n にも、より大きい m がある',
             'theorem exists_bigger : ∀ n : Nat, ∃ m : Nat, n < m :=',
             '  fun n => ⟨n + 1, Nat.lt_succ_self n⟩'], y=230, size=40, step=70)


def lt_induction(d, im):
    title(d, '無限個は、帰納法で')
    code(d, ['def sumTo : Nat → Nat',
             '  | 0 => 0',
             '  | n + 1 => sumTo n + (n + 1)',
             '',
             'theorem two_sumTo (n : Nat) :',
             '    2 * sumTo n = n * (n + 1) := by',
             '  induction n with',
             '  | zero => rfl            -- 0 で成り立つ',
             '  | succ n ih => ...       -- n で成り立つなら n+1 でも'], y=230, size=42, step=70)


def lt_even_add(d, im):
    title(d, '仮定から結論を組み立てる')
    code(d, ['-- 偶数 + 偶数は、偶数',
             'theorem even_add (a b : Nat)',
             '    (ha : IsEven a) (hb : IsEven b) :',
             '    IsEven (a + b) := by',
             '  obtain ⟨x, hx⟩ := ha   -- a = 2 * x',
             '  obtain ⟨y, hy⟩ := hb   -- b = 2 * y',
             '  exact ⟨x + y, by omega⟩'], y=260, size=44, step=82)


def lt_curry(d, im):
    title(d, '証明はプログラム')
    for i, (a, b) in enumerate([('命題', '型'), ('証明', 'その型の値'), ('A ならば B', 'A を B にする関数')]):
        y = 260 + i * 180
        box(d, 250, y, 560, 130, a, BLUE, 48)
        arrow(d, 840, y + 65, 1080, y + 65)
        box(d, 1110, y, 560, 130, b, GREEN, 48)
    text(d, (960, 830), '型検査が通ることが、証明の検査', 44, ORANGE)


def lt_frontier(d, im):
    title(d, '数学の最前線でも')
    table(d, [(720, '取り組んだ数'), (1360, '解いた数')],
          [('353', '9'), ('492', '44')], y=300, size=72)
    for i, s in enumerate(['エルデシュ問題', 'OEIS の予想']):
        text(d, (300, 440 + i * 110), s, 46)
    text(d, (960, 700), 'Google DeepMind の AI と Lean（2026 年）', 44, GREEN)
    text(d, (960, 780), '一方、エルデシュ問題は 652 問が未解決（2026 年 8 月）', 40, ORANGE)
    text(d, (960, 855), '出典: arXiv 2605.22763、Quanta Magazine 2026-08-03', 32, DIM)


def lt_why(d, im):
    title(d, 'なぜ PNG を選んだか')
    for i, (a, b, c) in enumerate([('JavaScript の時代', 'AJAX の頃に、JS で PNG を', '読み書きする例があった'),
                                   ('わかりやすい', '画像は、結果が', '目で見える'),
                                   ('インデックスカラー', 'レトロゲームや昔の計算機で', 'よく扱う形式')]):
        x = 100 + i * 590
        d.rounded_rectangle([x, 300, x + 540, 640], 18, outline=BLUE, width=5)
        text(d, (x + 270, 385), a, 46, FG, 7)
        text(d, (x + 270, 500), b, 36, DIM)
        text(d, (x + 270, 560), c, 36, DIM)
    text(d, (960, 750), 'インデックスカラーは、今の実装では読み込みだけ（正しさは未証明）', 38, ORANGE)


def lt_png(d, im):
    title(d, '本題: PNG ではどうか')
    for i, (a, b) in enumerate([('行フィルタ', '隣との差'), ('LZ77', '繰り返し'),
                                ('ハフマン符号', '短い符号')]):
        box(d, 110 + i * 600, 320, 500, 220, a, BLUE, 52, b)
        if i < 2:
            arrow(d, 620 + i * 600, 430, 700 + i * 600, 430)
    text(d, (960, 660), 'PNG と zlib を Lean で実装（約 830 行）', 50)
    text(d, (960, 750), '性質を証明（約 2,270 行）', 50, GREEN)


def lt_thanks(d, im):
    text(d, (960, 330), 'プログラムについても「すべて」が言える', 70, FG, 7)
    text(d, (960, 520), 'github.com/hsk/hlang-lean', 66, BLUE, 6)
    text(d, (960, 700), 'ありがとうございました', 56, DIM)


# (見出し, 描画, 画面の説明, [話す文。(字幕, 読み) なら読みを別にする])
TALK = [
    ('タイトル', lt_title, '題「Lean で PNG を考える」', [
        ('今日は、証明できるプログラミング言語 Lean で、PNG を考えてみた話をします。',
         '今日は、証明できるプログラミング言語リーンで、ピーエヌジーを考えてみた話をします。')]),
    ('Lean とは', lt_lean, 'プログラミング言語と定理証明支援系の 2 つの顔', [
        ('Lean は、プログラミング言語であり、定理の証明を機械に検査させる道具でもあります。',
         'リーンは、プログラミング言語であり、定理の証明を機械に検査させる道具でもあります。'),
        '書いたプログラムについて、そのまま定理を述べて証明できます。']),
    ('述語論理', lt_logic, '命題、述語、∀、∃ と例', [
        '土台になるのは述語論理の考え方です。',
        '真か偽かが決まる文が、命題。変数を入れると命題になるのが、述語です。',
        'そして「すべての」と「存在する」の二つを使って、文を組み立てます。']),
    ('自然数で使う', lt_nat, '偶数の述語と、∀ と ∃ を使った定理（コード）', [
        'これは、自然数でそのまま書けます。偶数とは、二倍すると自分になる数がある、ということです。',
        '十が偶数であることは、五を出せば示せます。どんな数にも、より大きい数があることは、一を足して示します。']),
    ('帰納法', lt_induction, '1 から n までの和の定理（コード）', [
        '自然数は無限にあるので、全部を試すことはできません。',
        'そこで帰納法です。ゼロで成り立ち、ある数で成り立てば次でも成り立つことを示せば、すべての数で成り立ちます。']),
    ('仮定と結論', lt_even_add, '偶数 + 偶数は偶数（コード）', [
        'もう一つ。偶数と偶数を足すと偶数になる、という定理です。',
        '仮定からは、二倍すると a になる x と、二倍すると b になる y が取り出せます。',
        '答えの半分は x 足す y です。残りの計算は、Lean が自動で確かめてくれます。']),
    ('証明はプログラム', lt_curry, '命題＝型、証明＝値、ならば＝関数', [
        'Lean では、命題は型で、証明はその型の値です。',
        'ですから、型検査が通ることが、そのまま証明の検査になります。']),
    ('数学の最前線', lt_frontier, 'DeepMind の成果の数字と、未解決の残り', [
        'この仕組みは、数学の最前線でも使われています。',
        ('二〇二六年には、AI と Lean を組み合わせて、エルデシュの未解決問題が九問解かれました。',
         '二〇二六年には、エーアイとリーンを組み合わせて、エルデシュの未解決問題が九問解かれました。'),
        'とはいえ、挑戦したのは三百五十三問で、まだ多くは未解決です。いくつも解かれ始めた、という段階です。',
        ('AI が書いた証明でも、Lean が一行ずつ検査するので、論理の飛躍は通りません。',
         'エーアイが書いた証明でも、リーンが一行ずつ検査するので、論理の飛躍は通りません。'),
        'ただし、定理の文面が、知りたい問いと合っているかは、人が確かめる必要があります。']),
    ('なぜ PNG か', lt_why, '3 つの理由（JavaScript の時代、わかりやすさ、インデックスカラー）', [
        ('では、身近なプログラムではどうでしょう。題材には PNG を選びました。',
         'では、身近なプログラムではどうでしょう。題材には、ピーエヌジーを選びました。'),
        ('エイジャックスの頃、ジャバスクリプトで PNG を読んだり書いたりする例が出てきました。',
         'エイジャックスの頃、ジャバスクリプトでピーエヌジーを読んだり書いたりする例が出てきました。'),
        '画像は結果が目で見えてわかりやすく、レトロゲームや昔のコンピュータでは、番号で色を指すインデックスカラーをよく扱います。']),
    ('本題: PNG', lt_png, '圧縮の 3 段と行数', [
        ('そこで、PNG の読み書きと、中で使う圧縮を Lean で作りました。',
         'そこで、ピーエヌジーの読み書きと、中で使う圧縮をリーンで作りました。'),
        '隣の画素との差を取り、繰り返しをまとめ、よく出る値に短い符号を付けて圧縮します。']),
    ('行フィルタ', mv.s_filter, '画素の値と左との差', [
        '最初の行フィルタは、画素を隣との差に置き換えます。',
        'なだらかに変わる画像では、同じ値が並ぶようになります。']),
    ('LZ77', mv.s_lz77, 'abcabcabc の例', [
        ('次の LZ77 は、前に出た並びを、距離と長さに置き換えます。',
         '次のエルゼット七十七は、前に出た並びを、距離と長さに置き換えます。'),
        ('abc の繰り返しなら、三文字前から六文字コピー、で表せます。',
         'エービーシーの繰り返しなら、三文字前から六文字コピー、で表せます。')]),
    ('定理 1: 往復', mv.s_roundtrip, 'encode → decode の図と定理の式', [
        'テストが調べるのは、試した入力だけです。',
        '証明したのは、大きさが範囲内のどんな画像でも、書き出しは必ず成功し、読み直すと元に戻る、ということです。']),
    ('定理 2: 上限', mv.s_bound, '乱数で増えた量と、証明した上限の表', [
        'どんなデータも縮む圧縮は作れません。',
        'でも、縮まないときは無圧縮で入れるので、増えるのはヘッダの分だけです。これも証明しました。']),
    ('証明が見つけた分岐', mv.s_branch, '分岐を 1 本足した図', [
        'この証明をしようとして、無圧縮を選ばない分岐が残っていることに気づきました。',
        '実際に起きたことはありませんが、直しました。']),
    ('遅くなって、速くする', mv.s_speed, '圧縮時間の棒グラフ', [
        'ちなみに、証明しやすく書き換えたら、一度遅くなりました。',
        '直して速くしても、証明は通っています。']),
    ('証明で見つからなかった不具合', mv.s_panic, 'PANIC の表示', [
        '逆に、証明では見つからない不具合もありました。',
        '書き換えの途中で、範囲の外を読むコードが入り、実行すると警告が出ました。',
        '出力は正しく、証明も通っていました。実行して確かめることも大事です。']),
    ('限界', mv.s_limits, '証明していないことの一覧', [
        'もちろん、証明していないこともあります。メモリ不足や速さ、規格への適合は、定理の外です。',
        'そこは、実行して確かめます。']),
    ('まとめ', lt_thanks, 'まとめと URL', [
        '述語論理の「すべて」を、動くプログラムについて言える。それが Lean の面白さです。ありがとうございました。']),
]


def spoken(line):
    return line if isinstance(line, tuple) else (line, line.replace('Lean', 'リーン'))


def main():
    video = '--script-only' not in sys.argv
    md = ['# 5 分のライトニングトーク: Lean で PNG を考える', '',
          'このファイルは `make_lt.py` が生成します。直すときは `make_lt.py` を直してください。',
          '時間は macOS の読み上げ（Kyoko）で測った目安です。', '']
    total = 0.0
    with tempfile.TemporaryDirectory() as tmp:
        parts, n = [], 0
        for i, (head, draw, screen, lines) in enumerate(TALK, 1):
            base = Image.new('RGB', (W, H), BG)
            draw(ImageDraw.Draw(base), base)
            start = total
            for line in lines:
                caption, reading = spoken(line)
                aiff = os.path.join(tmp, f'{n}.aiff')
                run('say', '-v', 'Kyoko', '-o', aiff, reading)
                dur = float(subprocess.check_output(
                    ['ffprobe', '-v', 'error', '-show_entries', 'format=duration', '-of',
                     'csv=p=0', aiff])) + 0.7
                total += dur
                if video:
                    im = base.copy()
                    c = ImageDraw.Draw(im)
                    c.rectangle([0, 900, W, H], fill=(8, 11, 20))
                    size = 46
                    while c.textlength(caption, font=font(3, size)) > W - 100:
                        size -= 2
                    text(c, (960, 990), caption, size)
                    png, mp4 = (os.path.join(tmp, f'{n}.{e}') for e in ('png', 'mp4'))
                    im.save(png)
                    run('ffmpeg', '-v', 'error', '-y', '-loop', '1', '-framerate', '30', '-i', png,
                        '-i', aiff, '-af', 'adelay=250:all=1,apad', '-t', f'{dur:.3f}',
                        '-c:v', 'libx264', '-tune', 'stillimage', '-pix_fmt', 'yuv420p',
                        '-c:a', 'aac', '-ar', '48000', '-ac', '2', mp4)
                    parts.append(mp4)
                n += 1
            md += [f'## {i}. {head}（{int(start) // 60}:{int(start) % 60:02d}）', '',
                   f'**画面**: {screen}', '', '**話すこと**:', '']
            md += [spoken(x)[0] for x in lines] + ['']
        md += [f'合計の目安: {int(total) // 60} 分 {int(total) % 60} 秒', '',
               '## 参考', '',
               '- 自然数の例（Lean でそのまま検査できる）: [lt_examples.lean](lt_examples.lean)',
               '- G. Tsoukalas et al., "Advancing Mathematics Research with AI-Driven Formal Proof '
               'Search": https://arxiv.org/abs/2605.22763',
               '- Quanta Magazine, "Why the Legendary Erdős Problems Are Falling to AI": '
               'https://www.quantamagazine.org/why-the-legendary-erdos-problems-are-falling-to-ai-20260803/',
               '']
        with open(os.path.join(HERE, 'lightning-talk.md'), 'w', encoding='utf-8') as f:
            f.write('\n'.join(md))
        if video:
            lst = os.path.join(tmp, 'list.txt')
            with open(lst, 'w') as f:
                f.writelines(f"file '{p}'\n" for p in parts)
            run('ffmpeg', '-v', 'error', '-y', '-f', 'concat', '-safe', '0', '-i', lst,
                '-c:v', 'copy', '-af', 'loudnorm=I=-16:TP=-1.5:LRA=11', '-c:a', 'aac',
                '-b:a', '128k', '-ar', '48000', '-movflags', '+faststart',
                os.path.join(HERE, 'lt.mp4'))
    print(f'{total:.1f} 秒')


if __name__ == '__main__':
    main()
