// Z80 アセンブラ。others/ocaml/asm.ml の移植
#pragma once
#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace hlang {

struct Expr;
using ExprP = std::shared_ptr<const Expr>;
struct Expr {
    enum Kind { Num, Sym, Add, Lo, Hi, Bop, Uop, Here } kind;
    std::int64_t n = 0;
    std::string sym{};
    std::string_view op{};
    ExprP a{}, b{};
};

struct Arg;
using ArgP = std::shared_ptr<const Arg>;
struct Arg {
    enum Kind { R, I, M, X } kind;
    std::string_view r{};
    ExprP e{};
    ArgP m{};
};

struct Line {
    enum Kind { Ins, Label, Db, Dw, Ds, Align, Fit, Org, Equ, Rem } kind;
    std::string_view op{};
    std::string name{};
    std::vector<ArgP> args{};
    std::vector<ExprP> es{};
    std::int64_t n = 0;
    ExprP e{};
};

using Syms = std::unordered_map<std::string, std::int64_t>;
struct Result {
    std::vector<std::uint8_t> bin;
    Syms syms;
};

std::string show_expr(const Expr& e);
std::string show_ins(bool z, std::string_view op, const std::vector<ArgP>& args);
std::string show_line(bool z, const Line& l);
/// 失敗は std::runtime_error
Result assemble(std::int64_t org, const std::vector<Line>& lines);

}  // namespace hlang
