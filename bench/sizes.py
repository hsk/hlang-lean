#!/usr/bin/env python3
"""ビルド用ディレクトリの中身を、実行ファイルと中間生成物の種類に分けて測り、表（Markdown）を出す。"""
import collections, os
from run import ENV, EXE, ROOT, SIDES, clean, edit_and_build, full, timed

KINDS = ["差分ビルド用キャッシュ", "オブジェクト", "ライブラリ", "インタフェース情報", "生成した C", "デバッグ情報", "その他"]
SUFFIX = {".o": "オブジェクト", ".obj": "オブジェクト", ".cmx": "オブジェクト",
          ".a": "ライブラリ", ".lib": "ライブラリ", ".rlib": "ライブラリ", ".cmxa": "ライブラリ",
          ".rmeta": "インタフェース情報", ".olean": "インタフェース情報", ".ilean": "インタフェース情報",
          ".ir": "インタフェース情報", ".cmi": "インタフェース情報", ".cmt": "インタフェース情報", ".cmti": "インタフェース情報",
          ".c": "生成した C", ".pdb": "デバッグ情報"}

def kind(rel):
    if "incremental" in rel.parts:
        return "差分ビルド用キャッシュ"
    if any(p.endswith(".dSYM") for p in rel.parts):
        return "デバッグ情報"
    return SUFFIX.get(rel.suffix, "その他")

def measure(cache, binary):
    sizes, seen = collections.Counter(), set()
    files = [binary] + [f for f in cache.rglob("*") if f.is_file() and not f.is_symlink()]
    for f in files:  # 最初に実行ファイルを数え、同じ実体（ハードリンク）は数えない
        s = f.stat()
        if (s.st_dev, s.st_ino) in seen:
            continue
        seen.add((s.st_dev, s.st_ino))
        n = s.st_blocks * 512 if hasattr(s, "st_blocks") else s.st_size
        sizes["実行ファイル" if f == binary else kind(f.relative_to(cache))] += n / 1e6
    return sizes

def main():
    dev_bin = {"Rust": ROOT / "others" / "rust" / "target" / "debug" / f"asmbench{EXE}"}
    for lang, d in (("C", "c"), ("C++", "cpp")):
        dev_bin[lang] = ROOT / "others" / d / "build-debug" / SIDES[lang]["bin"].relative_to(ROOT / "others" / d / "build")
    small = {"CARGO_PROFILE_DEV_DEBUG": "0", "CARGO_INCREMENTAL": "0"}
    columns = [(n, s, {}) for n, s in SIDES.items()]
    columns.insert(3, ("Rust（小さくする設定）", SIDES["Rust"], small))
    tables = {"配布向けビルド": {}, "開発用ビルド（5回直した後）": {}}
    for name, side, extra in columns:
        lang = name.split("（")[0]
        saved = dict(ENV)
        ENV.update(extra)
        try:
            clean(side)
            timed(full(side))
            tables["配布向けビルド"][name] = measure(side["cache"], side["bin"])
            dev = side["dev"]
            clean(dev)
            timed(full(dev))
            edit_and_build(side, dev, 5)
            tables["開発用ビルド（5回直した後）"][name] = measure(dev["cache"], dev_bin.get(lang, side["bin"]))
            clean(dev)
        finally:
            ENV.clear()
            ENV.update(saved)
    names = [c[0] for c in columns]
    print("# ビルド用ディレクトリの内訳（MB = 10^6 バイト）")
    for title, table in tables.items():
        print(f"\n## {title}\n\n| | " + " | ".join(names) + " |\n|---|" + "---|" * len(names))
        def row(label, value):
            print(f"| {label} | " + " | ".join(f"{value(table[n]):.2f}" for n in names) + " |")
        row("**中間生成物の合計**", lambda s: sum(s[k] for k in KINDS))
        for k in KINDS:
            if any(table[n][k] for n in names):
                row(f"　{k}", lambda s: s[k])
        row("実行ファイル", lambda s: s["実行ファイル"])
        row("ディレクトリ全体", lambda s: sum(s.values()))

if __name__ == "__main__":
    main()
