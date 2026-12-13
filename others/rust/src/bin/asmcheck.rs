//! test/fixtures/instructions.tsv と突き合わせる
use hlang_asm::*;

fn num(s: &str) -> Option<i64> {
    match s.strip_prefix("0x") {
        Some(h) => i64::from_str_radix(h, 16).ok(),
        None => s.parse().ok(),
    }
}

fn operand(s: &str) -> Arg {
    if let Some(n) = num(s) {
        return Arg::I(Expr::Num(n));
    }
    let leak = |s: &str| -> &'static str { Box::leak(s.to_string().into_boxed_str()) };
    if (s.starts_with("ix") || s.starts_with("iy")) && s.len() > 3 {
        let n = num(&s[3..]).unwrap();
        return Arg::X(leak(&s[..2]), Expr::Num(if &s[2..3] == "-" { -n } else { n }));
    }
    Arg::R(leak(s))
}

fn parse(s: &str) -> Line {
    let (op, rest) = s.split_once(' ').unwrap_or((s, ""));
    let args = rest
        .split(',')
        .filter(|a| !a.is_empty())
        .map(|a| match a.strip_prefix('(').and_then(|a| a.strip_suffix(')')) {
            Some(inner) => Arg::M(Box::new(operand(inner))),
            None => operand(a),
        })
        .collect();
    Line::Ins(Box::leak(op.to_string().into_boxed_str()), args)
}

fn main() {
    let text = std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap();
    let (mut total, mut bad) = (0, 0);
    for row in text.lines() {
        let Some((want, src)) = row.split_once('\t') else { continue };
        total += 1;
        let line = parse(src);
        let back = show_line(false, &line)[4..].to_string();
        let got = match assemble(0, std::slice::from_ref(&line)) {
            Ok((bin, _)) => bin.iter().map(|b| format!("{b:02x}")).collect(),
            Err(e) => e,
        };
        if got != want || back != src {
            bad += 1;
            println!("NG {src}: want {want}, got {got}");
        }
    }
    println!("asm: {total} 命令、不一致 {bad}");
    std::process::exit(if bad == 0 && total > 0 { 0 } else { 1 });
}
