// 使い方: asmbench ブロック数 [出力の名前]。others/ocaml/asmbench.ml と同じ入力を作る
#include "asm.hpp"

#include <algorithm>
#include <chrono>
#include <fstream>
#include <iostream>

using namespace hlang;

namespace {

std::uint64_t seed = 1;
std::uint64_t rnd(std::uint64_t n) {
    seed = (seed * 1103515245 + 12345) & 0x7fffffff;
    return (seed >> 16) % n;
}

ExprP num(std::int64_t n) { return std::make_shared<Expr>(Expr{Expr::Num, n}); }
ExprP node(Expr::Kind k, ExprP a = {}, ExprP b = {}, std::string_view op = {}) {
    return std::make_shared<Expr>(Expr{k, 0, {}, op, std::move(a), std::move(b)});
}
std::string label(std::uint64_t i) { return "L" + std::to_string(i); }
ExprP sym(std::uint64_t i) { return std::make_shared<Expr>(Expr{Expr::Sym, 0, label(i)}); }

ArgP R(std::string_view r) { return std::make_shared<Arg>(Arg{Arg::R, r}); }
ArgP I(ExprP e) { return std::make_shared<Arg>(Arg{Arg::I, {}, std::move(e)}); }
ArgP mem(ArgP a) { return std::make_shared<Arg>(Arg{Arg::M, {}, {}, std::move(a)}); }
ArgP at(std::string_view r, std::int64_t d) { return mem(std::make_shared<Arg>(Arg{Arg::X, r, num(d)})); }

Line ins(std::string_view op, std::vector<ArgP> args = {}) { return Line{Line::Ins, op, {}, std::move(args)}; }

Line random_ins() {
    switch (rnd(16)) {
    case 0: return ins("ld", {R("a"), I(num(rnd(256)))});
    case 1: return ins("ld", {R("hl"), I(num(rnd(30000)))});
    case 2: return ins("ld", {R("b"), mem(R("hl"))});
    case 3: return ins("inc", {R("de")});
    case 4: return ins("add", {R("a"), R("c")});
    case 5: return ins("xor", {R("a")});
    case 6: return ins("cp", {I(num(rnd(256)))});
    case 7: return ins("push", {R("bc")});
    case 8: return ins("pop", {R("af")});
    case 9: return ins("ld", {at("ix", rnd(100)), R("a")});
    case 10: {
        std::int64_t d = rnd(100), b = rnd(8);
        return ins("bit", {I(num(b)), at("iy", -d)});
    }
    case 11: return ins("srl", {R("h")});
    case 12: return ins("ex", {R("de"), R("hl")});
    case 13: return ins("ldir");
    case 14: return ins("out", {mem(I(num(0x99))), R("a")});
    default: return ins("sbc", {R("hl"), R("de")});
    }
}

const std::string_view ops[] = {"+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^", "==", "!=", "<", ">", "<=", ">=", "&&", "||"};

std::vector<Line> gen(std::uint64_t blocks) {
    std::vector<Line> acc;
    for (std::uint64_t i = 0; i < blocks; i++) {
        if (i == blocks / 2) acc.push_back(Line{Line::Org, {}, {}, {}, {}, 0x40000000});
        acc.push_back(Line{Line::Label, {}, label(i)});
        for (int k = 0; k < 12; k++) acc.push_back(random_ins());
        acc.push_back(ins("jr", {R("nz"), I(sym(i))}));
        auto j = rnd(blocks + 1);
        acc.push_back(ins("call", {I(sym(j))}));
        j = rnd(blocks + 1);
        acc.push_back(ins("ld", {R("hl"), I(node(Expr::Add, sym(j), num(3)))}));
        acc.push_back(ins("jp", {R("z"), I(sym(i + 1))}));
        acc.push_back(ins("jr", {I(node(Expr::Here))}));
        acc.push_back(Line{Line::Db, {}, {}, {}, {node(Expr::Lo, sym(i)), node(Expr::Hi, sym(i)), node(Expr::Uop, num(i), {}, "~")}});
        std::int64_t k = rnd(7);
        auto o = ops[rnd(std::size(ops))];
        acc.push_back(Line{Line::Dw, {}, {}, {}, {sym(i), node(Expr::Bop, sym(i), num(1 + k), o)}});
        acc.push_back(Line{Line::Equ, {}, "E" + std::to_string(i), {}, {}, 0,
                           node(Expr::Bop, node(Expr::Bop, sym(i), num(2), "*"), num(0xffff), "&")});
        switch (rnd(8)) {
        case 0: acc.push_back(Line{Line::Align, {}, {}, {}, {}, 4}); break;
        case 1: acc.push_back(Line{Line::Fit, {}, {}, {}, {}, 8}); break;
        case 2: acc.push_back(Line{Line::Ds, {}, {}, {}, {}, 3}); break;
        default: break;
        }
    }
    acc.push_back(Line{Line::Label, {}, label(blocks)});
    acc.push_back(ins("ret"));
    return acc;
}

}  // namespace

int main(int argc, char** argv) {
    using clock = std::chrono::steady_clock;
    auto ms = [](auto d) { return std::chrono::duration_cast<std::chrono::milliseconds>(d).count(); };
    std::uint64_t blocks = argc > 1 ? std::stoull(argv[1]) : 1000;
    auto t0 = clock::now();
    auto lines = gen(blocks);
    auto t1 = clock::now();
    auto r = assemble(0x4000, lines);
    auto t2 = clock::now();
    std::cout << "lines=" << lines.size() << " bytes=" << r.bin.size() << " gen_ms=" << ms(t1 - t0) << " asm_ms=" << ms(t2 - t1) << "\n";
    if (argc > 2) {
        std::string name = argv[2];
        std::ofstream(name + ".bin", std::ios::binary).write(reinterpret_cast<const char*>(r.bin.data()), r.bin.size());
        std::vector<std::string> rows;
        for (auto& [k, v] : r.syms) rows.push_back(k + " " + std::to_string(v) + "\n");
        std::sort(rows.begin(), rows.end());
        std::ofstream f(name + ".sym", std::ios::binary);
        for (auto& row : rows) f << row;
    }
}
