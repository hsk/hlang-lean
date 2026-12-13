//! Z80 アセンブラ。`others/ocaml/asm.ml` の移植。
use std::collections::HashMap;
use std::fmt::Write;

pub enum Expr {
    Num(i64),
    Sym(String),
    Add(Box<Expr>, Box<Expr>),
    Lo(Box<Expr>),
    Hi(Box<Expr>),
    Bop(&'static str, Box<Expr>, Box<Expr>),
    Uop(&'static str, Box<Expr>),
    Here,
}

pub enum Arg {
    R(&'static str),
    I(Expr),
    M(Box<Arg>),
    X(&'static str, Expr),
}

pub enum Line {
    Ins(&'static str, Vec<Arg>),
    Label(String),
    Db(Vec<Expr>),
    Dw(Vec<Expr>),
    Ds(usize),
    Align(i64),
    Fit(i64),
    Org(i64),
    Equ(String, Expr),
    Rem(String),
}

pub type R<T> = Result<T, String>;

pub fn show_expr(e: &Expr) -> String {
    let num = |n: i64| if n < 10 { n.to_string() } else { format!("0x{n:x}") };
    match e {
        Expr::Num(n) => num(*n),
        Expr::Sym(s) => s.clone(),
        Expr::Add(a, b) => match **b {
            Expr::Num(n) if n < 0 => format!("{}-{}", show_expr(a), -n),
            _ => format!("{}+{}", show_expr(a), show_expr(b)),
        },
        Expr::Lo(a) => format!("({})&255", show_expr(a)),
        Expr::Hi(a) => format!("({})>>8", show_expr(a)),
        Expr::Bop(o, a, b) => format!("({} {o} {})", show_expr(a), show_expr(b)),
        Expr::Uop(o, a) => format!("({o}{})", show_expr(a)),
        Expr::Here => "$".into(),
    }
}

pub fn show_arg(z: bool, a: &Arg) -> String {
    match a {
        Arg::R(r) => r.to_string(),
        Arg::I(e) => show_expr(e),
        Arg::M(a) if z => format!("[{}]", show_arg(z, a)),
        Arg::M(a) => format!("({})", show_arg(z, a)),
        Arg::X(r, Expr::Num(n)) if *n < 0 => format!("{r}-{}", -n),
        Arg::X(r, e) => format!("{r}+{}", show_expr(e)),
    }
}

pub fn show_ins(z: bool, op: &str, args: &[Arg]) -> String {
    if args.is_empty() {
        return op.to_string();
    }
    if z && op == "jp" {
        if let [Arg::M(a)] = args {
            if matches!(**a, Arg::R(_)) {
                return format!("{op} {}", show_arg(z, a));
            }
        }
    }
    let list: Vec<String> = args.iter().map(|a| show_arg(z, a)).collect();
    format!("{op} {}", list.join(","))
}

pub fn show_line(z: bool, l: &Line) -> String {
    let list = |es: &[Expr]| es.iter().map(show_expr).collect::<Vec<_>>().join(",");
    match l {
        Line::Ins(op, args) => format!("    {}", show_ins(z, op, args)),
        Line::Label(l) => format!("{l}:"),
        Line::Db(es) => format!("    {}{}", if z { "defb " } else { "db " }, list(es)),
        Line::Dw(es) => format!("    {}{}", if z { "defw " } else { "dw " }, list(es)),
        Line::Ds(n) => format!("    {} {n}", if z { "space" } else { "ds" }),
        Line::Align(n) => format!("    align {n}"),
        Line::Fit(n) => format!("    fit {n}"),
        Line::Org(n) => format!("    org 0x{n:x}"),
        Line::Equ(l, e) => {
            let mut s = l.clone();
            let _ = write!(s, "{}{}", if z { " := " } else { ": equ " }, show_expr(e));
            s
        }
        Line::Rem(s) => format!("; {s}"),
    }
}

/* ---- オペランドの分類 ---- */

fn reg(a: &Arg) -> Option<&str> {
    match a {
        Arg::R(r) => Some(r),
        _ => None,
    }
}
fn imm(a: &Arg) -> Option<&Expr> {
    match a {
        Arg::I(e) => Some(e),
        _ => None,
    }
}
fn mreg(a: &Arg) -> Option<&str> {
    match a {
        Arg::M(a) => reg(a),
        _ => None,
    }
}
fn mimm(a: &Arg) -> Option<&Expr> {
    match a {
        Arg::M(a) => imm(a),
        _ => None,
    }
}

fn index(x: Option<&str>, l: &[&str]) -> Option<i64> {
    let x = x?;
    l.iter().position(|y| *y == x).map(|i| i as i64)
}
fn r8(a: &Arg) -> Option<i64> {
    if mreg(a) == Some("hl") {
        return Some(6);
    }
    index(reg(a), &["b", "c", "d", "e", "h", "l", "", "a"])
}
fn rp(a: &Arg) -> Option<i64> {
    index(reg(a), &["bc", "de", "hl", "sp"])
}
fn rp2(a: &Arg) -> Option<i64> {
    index(reg(a), &["bc", "de", "hl", "af"])
}
fn cc(a: &Arg) -> Option<i64> {
    index(reg(a), &["nz", "z", "nc", "c", "po", "pe", "p", "m"])
}
fn alu_index(op: &str) -> Option<i64> {
    index(Some(op), &["add", "adc", "sub", "sbc", "and", "xor", "or", "cp"])
}
fn rot_index(op: &str) -> Option<i64> {
    index(Some(op), &["rlc", "rrc", "rl", "rr", "sla", "sra", "sll", "srl"])
}

fn plain(op: &str) -> Option<&'static [i64]> {
    Some(match op {
        "nop" => &[0x00], "rlca" => &[0x07], "rrca" => &[0x0f], "rla" => &[0x17],
        "rra" => &[0x1f], "daa" => &[0x27], "cpl" => &[0x2f], "scf" => &[0x37],
        "ccf" => &[0x3f], "halt" => &[0x76], "ret" => &[0xc9], "exx" => &[0xd9],
        "di" => &[0xf3], "ei" => &[0xfb], "neg" => &[0xed, 0x44], "retn" => &[0xed, 0x45],
        "reti" => &[0xed, 0x4d], "rrd" => &[0xed, 0x67], "rld" => &[0xed, 0x6f],
        "ldi" => &[0xed, 0xa0], "cpi" => &[0xed, 0xa1], "ini" => &[0xed, 0xa2],
        "outi" => &[0xed, 0xa3], "ldd" => &[0xed, 0xa8], "cpd" => &[0xed, 0xa9],
        "ind" => &[0xed, 0xaa], "outd" => &[0xed, 0xab], "ldir" => &[0xed, 0xb0],
        "cpir" => &[0xed, 0xb1], "inir" => &[0xed, 0xb2], "otir" => &[0xed, 0xb3],
        "lddr" => &[0xed, 0xb8], "cpdr" => &[0xed, 0xb9], "indr" => &[0xed, 0xba],
        "otdr" => &[0xed, 0xbb],
        _ => return None,
    })
}

/* ---- 1 命令を機械語にする ---- */

struct Ctx<'a> {
    syms: &'a HashMap<String, i64>,
    last: bool,
    at: i64,
}

impl Ctx<'_> {
    /// `here` は未定義ラベルに仮に与える番地
    fn eval(&self, here: i64, e: &Expr) -> R<i64> {
        let t = |c: bool| c as i64;
        Ok(match e {
            Expr::Num(n) => *n,
            Expr::Sym(s) => match self.syms.get(s) {
                Some(a) => *a,
                None if self.last => return Err(format!("未定義のラベル: {s}")),
                None => here,
            },
            Expr::Add(a, b) => self.eval(here, a)?.wrapping_add(self.eval(here, b)?),
            Expr::Lo(a) => self.eval(here, a)? & 0xff,
            Expr::Hi(a) => (self.eval(here, a)? >> 8) & 0xff,
            Expr::Here => self.at,
            Expr::Uop(o, a) => {
                let x = self.eval(here, a)?;
                match *o {
                    "-" => x.wrapping_neg(),
                    "~" => !x,
                    _ => t(x == 0),
                }
            }
            Expr::Bop(o, a, b) => {
                let x = self.eval(here, a)?;
                let y = self.eval(here, b)?;
                match *o {
                    "+" => x.wrapping_add(y),
                    "-" => x.wrapping_sub(y),
                    "*" => x.wrapping_mul(y),
                    "/" | "%" if y == 0 => return Err("0 で割った".into()),
                    "/" => x.wrapping_div(y),
                    "%" => x.wrapping_rem(y),
                    "<<" => x.wrapping_shl(y as u32),
                    ">>" => x.wrapping_shr(y as u32),
                    "&" => x & y,
                    "|" => x | y,
                    "^" => x ^ y,
                    "==" => t(x == y),
                    "!=" => t(x != y),
                    "<" => t(x < y),
                    ">" => t(x > y),
                    "<=" => t(x <= y),
                    ">=" => t(x >= y),
                    "&&" => t(x != 0 && y != 0),
                    "||" => t(x != 0 || y != 0),
                    _ => return Err(format!("知らない演算: {o}")),
                }
            }
        })
    }

    /// HL だけを考えた符号化
    fn encode_hl(&self, pc: i64, op: &str, args: &[Arg], out: &mut Vec<u8>) -> R<()> {
        let fail = || -> String { format!("命令が組み立てられない: {}", show_ins(false, op, args)) };
        let v = |e: &Expr| self.eval(self.at, e);
        macro_rules! put {
            ($($b:expr),*) => {{ $(out.push(($b) as u8);)* return Ok(()) }};
        }
        macro_rules! word {
            ($e:expr; $($b:expr),*) => {{ let x = v($e)?; put!($($b,)* x, x >> 8) }};
        }
        let rel = |e: &Expr| -> R<i64> {
            let d = v(e)? - pc - 2;
            if !(-128..=127).contains(&d) {
                return Err(format!("相対ジャンプが届かない: {}", show_ins(false, op, args)));
            }
            Ok(d)
        };
        if args.is_empty() {
            if let Some(b) = plain(op) {
                out.extend(b.iter().map(|x| *x as u8));
                return Ok(());
            }
        }
        match (op, args) {
            ("ld", [x, y]) => {
                match (reg(x), mreg(y), mreg(x), reg(y)) {
                    (Some("a"), Some("bc"), _, _) => put!(0x0a),
                    (Some("a"), Some("de"), _, _) => put!(0x1a),
                    (_, _, Some("bc"), Some("a")) => put!(0x02),
                    (_, _, Some("de"), Some("a")) => put!(0x12),
                    _ => {}
                }
                if let (Some("a"), Some(e)) = (reg(x), mimm(y)) { word!(e; 0x3a) }
                if let (Some(e), Some("a")) = (mimm(x), reg(y)) { word!(e; 0x32) }
                match (reg(x), reg(y)) {
                    (Some("i"), Some("a")) => put!(0xed, 0x47),
                    (Some("a"), Some("i")) => put!(0xed, 0x57),
                    (Some("r"), Some("a")) => put!(0xed, 0x4f),
                    (Some("a"), Some("r")) => put!(0xed, 0x5f),
                    _ => {}
                }
                if let (Some("hl"), Some(e)) = (reg(x), mimm(y)) { word!(e; 0x2a) }
                if let (Some(e), Some("hl")) = (mimm(x), reg(y)) { word!(e; 0x22) }
                if let (Some("sp"), Some("hl")) = (reg(x), reg(y)) { put!(0xf9) }
                if let (Some(p), Some(e)) = (rp(x), mimm(y)) { word!(e; 0xed, 0x4b + 16 * p) }
                if let (Some(e), Some(p)) = (mimm(x), rp(y)) { word!(e; 0xed, 0x43 + 16 * p) }
                if let (Some(p), Some(e)) = (rp(x), imm(y)) { word!(e; 0x01 + 16 * p) }
                if let (Some(r), Some(e)) = (r8(x), imm(y)) { put!(0x06 + 8 * r, v(e)?) }
                match (r8(x), r8(y)) {
                    (Some(a), Some(b)) if !(a == 6 && b == 6) => put!(0x40 + 8 * a + b),
                    _ => {}
                }
            }
            ("inc", [x]) => {
                if let Some(r) = r8(x) { put!(0x04 + 8 * r) }
                if let Some(p) = rp(x) { put!(0x03 + 16 * p) }
            }
            ("dec", [x]) => {
                if let Some(r) = r8(x) { put!(0x05 + 8 * r) }
                if let Some(p) = rp(x) { put!(0x0b + 16 * p) }
            }
            ("add", [x, q]) if reg(x) == Some("hl") && rp(q).is_some() => put!(0x09 + 16 * rp(q).unwrap()),
            ("adc", [x, q]) if reg(x) == Some("hl") && rp(q).is_some() => put!(0xed, 0x4a + 16 * rp(q).unwrap()),
            ("sbc", [x, q]) if reg(x) == Some("hl") && rp(q).is_some() => put!(0xed, 0x42 + 16 * rp(q).unwrap()),
            ("mulub", [x, y]) if reg(x) == Some("a") && matches!(reg(y), Some("b" | "c" | "d" | "e")) => {
                put!(0xed, 0xc1 + 8 * r8(y).unwrap())
            }
            ("muluw", [x, y]) if reg(x) == Some("hl") && matches!(reg(y), Some("bc" | "sp")) => {
                put!(0xed, 0xc3 + 16 * rp(y).unwrap())
            }
            ("jp", [Arg::I(e)]) => word!(e; 0xc3),
            ("jp", [c, Arg::I(e)]) => {
                if let Some(y) = cc(c) { word!(e; 0xc2 + 8 * y) }
            }
            ("jp", [a]) if mreg(a) == Some("hl") => put!(0xe9),
            ("jr", [Arg::I(e)]) => put!(0x18, rel(e)?),
            ("jr", [c, Arg::I(e)]) => {
                if let Some(y) = cc(c).filter(|y| *y < 4) { put!(0x20 + 8 * y, rel(e)?) }
            }
            ("djnz", [Arg::I(e)]) => put!(0x10, rel(e)?),
            ("call", [Arg::I(e)]) => word!(e; 0xcd),
            ("call", [c, Arg::I(e)]) => {
                if let Some(y) = cc(c) { word!(e; 0xc4 + 8 * y) }
            }
            ("ret", [c]) => {
                if let Some(y) = cc(c) { put!(0xc0 + 8 * y) }
            }
            ("rst", [Arg::I(e)]) => put!(0xc7 + v(e)?),
            ("push", [q]) => {
                if let Some(p) = rp2(q) { put!(0xc5 + 16 * p) }
            }
            ("pop", [q]) => {
                if let Some(p) = rp2(q) { put!(0xc1 + 16 * p) }
            }
            ("ex", [x, y]) => {
                match (reg(x), reg(y), mreg(x)) {
                    (Some("de"), Some("hl"), _) => put!(0xeb),
                    (Some("af"), Some("af'"), _) => put!(0x08),
                    (_, Some("hl"), Some("sp")) => put!(0xe3),
                    _ => {}
                }
            }
            ("in", [x, y]) => {
                if let (Some("a"), Some(e)) = (reg(x), mimm(y)) { put!(0xdb, v(e)?) }
                if let (Some(r), Some("c")) = (r8(x), mreg(y)) { put!(0xed, 0x40 + 8 * r) }
            }
            ("out", [x, y]) => {
                if let (Some(e), Some("a")) = (mimm(x), reg(y)) { put!(0xd3, v(e)?) }
                if let (Some("c"), Some(r)) = (mreg(x), r8(y)) { put!(0xed, 0x41 + 8 * r) }
            }
            ("im", [Arg::I(e)]) => match v(e)? {
                0 => put!(0xed, 0x46),
                1 => put!(0xed, 0x56),
                2 => put!(0xed, 0x5e),
                _ => {}
            },
            ("bit" | "res" | "set", [Arg::I(b), x]) => {
                if let Some(r) = r8(x) {
                    let b = v(b)?;
                    if !(0..=7).contains(&b) {
                        return Err(format!("ビット番号が範囲外: {}", show_ins(false, op, args)));
                    }
                    let base = index(Some(op), &["bit", "res", "set"]).unwrap() + 1;
                    put!(0xcb, 0x40 * base + 8 * b + r)
                }
            }
            _ => {}
        }
        // 8bit 演算（add a,b と sub b の両方の書き方）と回転・シフト
        let x = match args {
            [a, x] if reg(a) == Some("a") => Some(x),
            [x] => Some(x),
            _ => None,
        };
        if let (Some(n), Some(x)) = (alu_index(op), x) {
            if let Some(r) = r8(x) { put!(0x80 + 8 * n + r) }
            if let Some(e) = imm(x) { put!(0xc6 + 8 * n, v(e)?) }
        }
        if let (Some(n), [x]) = (rot_index(op), args) {
            if let Some(r) = r8(x) { put!(0xcb, 8 * n + r) }
        }
        Err(fail())
    }

    /// IX/IY は「HL の読み替え」
    fn encode(&self, pc: i64, op: &str, args: &[Arg], out: &mut Vec<u8>) -> R<()> {
        let is_ix = |r: &str| r == "ix" || r == "iy";
        let uses = |a: &Arg| match a {
            Arg::R(r) => is_ix(r),
            Arg::M(m) => matches!(**m, Arg::X(..)) || matches!(**m, Arg::R(r) if is_ix(r)),
            _ => false,
        };
        if !args.iter().any(uses) {
            return self.encode_hl(pc, op, args, out);
        }
        let mut pre: Option<u8> = None;
        let mut disp: Option<u8> = None;
        let mut set = |r: &str| -> R<()> {
            let p = if r == "ix" { 0xdd } else { 0xfd };
            if pre.is_some_and(|q| q != p) {
                return Err(format!("IX と IY は混ぜられない: {}", show_ins(false, op, args)));
            }
            pre = Some(p);
            Ok(())
        };
        let hl = || Arg::M(Box::new(Arg::R("hl")));
        let mut new = Vec::with_capacity(args.len());
        for a in args {
            new.push(match a {
                Arg::R(r) if is_ix(r) => {
                    set(r)?;
                    Arg::R("hl")
                }
                Arg::M(m) => match &**m {
                    Arg::R(r) if is_ix(r) => {
                        set(r)?;
                        if op != "jp" {
                            disp = Some(0);
                        }
                        hl()
                    }
                    Arg::X(r, e) => {
                        set(r)?;
                        disp = Some(self.eval(self.at, e)? as u8);
                        hl()
                    }
                    _ => hl_or_copy(m),
                },
                _ => copy(a),
            });
        }
        let mut b = Vec::with_capacity(4);
        self.encode_hl(pc, op, &new, &mut b)?;
        out.push(pre.unwrap());
        match (disp, b.as_slice()) {
            (None, b) => out.extend_from_slice(b),
            (Some(d), [0xcb, o]) => out.extend_from_slice(&[0xcb, d, *o]),
            (Some(d), [o, rest @ ..]) => {
                out.extend_from_slice(&[*o, d]);
                out.extend_from_slice(rest);
            }
            (Some(_), []) => unreachable!(),
        }
        Ok(())
    }
}

/// IX/IY を使う命令に混ざる相手のオペランドは、レジスタか数値だけ
fn copy(a: &Arg) -> Arg {
    match a {
        Arg::R(r) => Arg::R(r),
        Arg::I(Expr::Num(n)) => Arg::I(Expr::Num(*n)),
        Arg::I(e) => Arg::I(Expr::Sym(show_expr(e))),
        Arg::M(m) => hl_or_copy(m),
        Arg::X(r, _) => Arg::R(r),
    }
}
fn hl_or_copy(m: &Arg) -> Arg {
    Arg::M(Box::new(copy(m)))
}

/* ---- 全体を組み立てる ---- */

fn pass(last: bool, org: i64, lines: &[Line], syms: &mut HashMap<String, i64>) -> R<Vec<u8>> {
    let mut buf: Vec<u8> = Vec::new();
    let mut base = org;
    for l in lines {
        let at = base + buf.len() as i64;
        let ctx = Ctx { syms, last, at };
        match l {
            Line::Ins(op, args) => ctx.encode(at, op, args, &mut buf)?,
            Line::Label(name) => {
                if !last && syms.contains_key(name) {
                    return Err(format!("ラベルが重複: {name}"));
                }
                syms.insert(name.clone(), at);
            }
            Line::Db(es) => {
                for e in es {
                    let x = ctx.eval(base + buf.len() as i64, e)?;
                    buf.push(x as u8);
                }
            }
            Line::Dw(es) => {
                for e in es {
                    let x = ctx.eval(base + buf.len() as i64, e)?;
                    buf.push(x as u8);
                    buf.push((x >> 8) as u8);
                }
            }
            Line::Ds(n) => buf.resize(buf.len() + n, 0),
            Line::Align(n) => {
                while (base + buf.len() as i64) % n != 0 {
                    buf.push(0);
                }
            }
            Line::Fit(n) => {
                if ((base + buf.len() as i64) & 0xff) + n > 256 {
                    while (base + buf.len() as i64) & 0xff != 0 {
                        buf.push(0);
                    }
                }
            }
            Line::Org(n) => base = n - buf.len() as i64,
            Line::Equ(name, e) => {
                let x = ctx.eval(at, e)?;
                syms.insert(name.clone(), x);
            }
            Line::Rem(_) => {}
        }
    }
    Ok(buf)
}

pub fn assemble(org: i64, lines: &[Line]) -> R<(Vec<u8>, HashMap<String, i64>)> {
    let mut syms = HashMap::new();
    pass(false, org, lines, &mut syms)?;
    let bin = pass(true, org, lines, &mut syms)?;
    Ok((bin, syms))
}
