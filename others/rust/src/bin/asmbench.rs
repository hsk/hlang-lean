//! 使い方: asmbench ブロック数 [出力の名前]。others/ocaml/asmbench.ml と同じ入力を作る
use hlang_asm::*;
use std::time::Instant;

struct Rand(u64);
impl Rand {
    fn next(&mut self, n: u64) -> u64 {
        self.0 = (self.0 * 1103515245 + 12345) & 0x7fffffff;
        (self.0 >> 16) % n
    }
}

fn num(n: u64) -> Arg {
    Arg::I(Expr::Num(n as i64))
}
fn at(r: &'static str, d: i64) -> Arg {
    Arg::M(Box::new(Arg::X(r, Expr::Num(d))))
}
fn mem(a: Arg) -> Arg {
    Arg::M(Box::new(a))
}

fn random_ins(r: &mut Rand) -> Line {
    use Arg::R;
    let ins = |op, args| Line::Ins(op, args);
    match r.next(16) {
        0 => ins("ld", vec![R("a"), num(r.next(256))]),
        1 => ins("ld", vec![R("hl"), num(r.next(30000))]),
        2 => ins("ld", vec![R("b"), mem(R("hl"))]),
        3 => ins("inc", vec![R("de")]),
        4 => ins("add", vec![R("a"), R("c")]),
        5 => ins("xor", vec![R("a")]),
        6 => ins("cp", vec![num(r.next(256))]),
        7 => ins("push", vec![R("bc")]),
        8 => ins("pop", vec![R("af")]),
        9 => ins("ld", vec![at("ix", r.next(100) as i64), R("a")]),
        10 => {
            let d = r.next(100) as i64;
            let b = r.next(8);
            ins("bit", vec![num(b), at("iy", -d)])
        }
        11 => ins("srl", vec![R("h")]),
        12 => ins("ex", vec![R("de"), R("hl")]),
        13 => ins("ldir", vec![]),
        14 => ins("out", vec![mem(num(0x99)), R("a")]),
        _ => ins("sbc", vec![R("hl"), R("de")]),
    }
}

const OPS: [&str; 18] = ["+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^", "==", "!=", "<", ">", "<=", ">=", "&&", "||"];

fn label(i: u64) -> String {
    format!("L{i}")
}
fn sym(i: u64) -> Expr {
    Expr::Sym(label(i))
}
fn b(e: Expr) -> Box<Expr> {
    Box::new(e)
}

fn gen(blocks: u64) -> Vec<Line> {
    let mut r = Rand(1);
    let mut acc = Vec::new();
    for i in 0..blocks {
        if i == blocks / 2 {
            acc.push(Line::Org(0x40000000));
        }
        acc.push(Line::Label(label(i)));
        for _ in 0..12 {
            acc.push(random_ins(&mut r));
        }
        acc.push(Line::Ins("jr", vec![Arg::R("nz"), Arg::I(sym(i))]));
        let j = r.next(blocks + 1);
        acc.push(Line::Ins("call", vec![Arg::I(sym(j))]));
        let j = r.next(blocks + 1);
        acc.push(Line::Ins("ld", vec![Arg::R("hl"), Arg::I(Expr::Add(b(sym(j)), b(Expr::Num(3))))]));
        acc.push(Line::Ins("jp", vec![Arg::R("z"), Arg::I(sym(i + 1))]));
        acc.push(Line::Ins("jr", vec![Arg::I(Expr::Here)]));
        acc.push(Line::Db(vec![Expr::Lo(b(sym(i))), Expr::Hi(b(sym(i))), Expr::Uop("~", b(Expr::Num(i as i64)))]));
        let k = r.next(7) as i64;
        let o = OPS[r.next(OPS.len() as u64) as usize];
        acc.push(Line::Dw(vec![sym(i), Expr::Bop(o, b(sym(i)), b(Expr::Num(1 + k)))]));
        acc.push(Line::Equ(
            format!("E{i}"),
            Expr::Bop("&", b(Expr::Bop("*", b(sym(i)), b(Expr::Num(2)))), b(Expr::Num(0xffff))),
        ));
        match r.next(8) {
            0 => acc.push(Line::Align(4)),
            1 => acc.push(Line::Fit(8)),
            2 => acc.push(Line::Ds(3)),
            _ => {}
        }
    }
    acc.push(Line::Label(label(blocks)));
    acc.push(Line::Ins("ret", vec![]));
    acc
}

fn main() {
    let argv: Vec<String> = std::env::args().collect();
    let blocks: u64 = argv[1].parse().unwrap();
    let t0 = Instant::now();
    let lines = gen(blocks);
    let t1 = Instant::now();
    let (bin, syms) = assemble(0x4000, &lines).unwrap();
    let t2 = Instant::now();
    println!("lines={} bytes={} gen_ms={} asm_ms={}", lines.len(), bin.len(), (t1 - t0).as_millis(), (t2 - t1).as_millis());
    if let Some(name) = argv.get(2) {
        std::fs::write(format!("{name}.bin"), &bin).unwrap();
        let mut rows: Vec<String> = syms.iter().map(|(k, v)| format!("{k} {v}\n")).collect();
        rows.sort();
        std::fs::write(format!("{name}.sym"), rows.concat()).unwrap();
    }
}
