#include "asm.hpp"

#include <algorithm>
#include <cstdio>
#include <initializer_list>
#include <optional>
#include <stdexcept>

namespace hlang {
namespace {

using std::int64_t;
using std::uint8_t;
using std::string_view;
using Args = std::vector<ArgP>;
using Bytes = std::vector<uint8_t>;

std::string hex(int64_t n) {
    char t[32];
    std::snprintf(t, sizeof t, "%llx", static_cast<unsigned long long>(n));
    return t;
}

std::string show_arg(bool z, const Arg& a) {
    switch (a.kind) {
    case Arg::R: return std::string(a.r);
    case Arg::I: return show_expr(*a.e);
    case Arg::M: return (z ? "[" : "(") + show_arg(z, *a.m) + (z ? "]" : ")");
    case Arg::X:
        if (a.e->kind == Expr::Num && a.e->n < 0) return std::string(a.r) + "-" + std::to_string(-a.e->n);
        return std::string(a.r) + "+" + show_expr(*a.e);
    }
    return {};
}

int index_of(string_view x, std::initializer_list<string_view> list) {
    auto it = std::find(list.begin(), list.end(), x);
    return it == list.end() ? -1 : static_cast<int>(it - list.begin());
}

bool is_reg(const Arg& a, string_view name) { return a.kind == Arg::R && a.r == name; }
bool is_mreg(const Arg& a, string_view name) { return a.kind == Arg::M && is_reg(*a.m, name); }
const Expr* imm(const Arg& a) { return a.kind == Arg::I ? a.e.get() : nullptr; }
const Expr* mimm(const Arg& a) { return a.kind == Arg::M ? imm(*a.m) : nullptr; }

int r8(const Arg& a) {
    if (is_mreg(a, "hl")) return 6;
    return a.kind == Arg::R && !a.r.empty() ? index_of(a.r, {"b", "c", "d", "e", "h", "l", "", "a"}) : -1;
}
int rp(const Arg& a) { return a.kind == Arg::R ? index_of(a.r, {"bc", "de", "hl", "sp"}) : -1; }
int rp2(const Arg& a) { return a.kind == Arg::R ? index_of(a.r, {"bc", "de", "hl", "af"}) : -1; }
int cc(const Arg& a) { return a.kind == Arg::R ? index_of(a.r, {"nz", "z", "nc", "c", "po", "pe", "p", "m"}) : -1; }

const std::unordered_map<string_view, Bytes> plain = {
    {"nop", {0x00}}, {"rlca", {0x07}}, {"rrca", {0x0f}}, {"rla", {0x17}}, {"rra", {0x1f}},
    {"daa", {0x27}}, {"cpl", {0x2f}}, {"scf", {0x37}}, {"ccf", {0x3f}}, {"halt", {0x76}},
    {"ret", {0xc9}}, {"exx", {0xd9}}, {"di", {0xf3}}, {"ei", {0xfb}}, {"neg", {0xed, 0x44}},
    {"retn", {0xed, 0x45}}, {"reti", {0xed, 0x4d}}, {"rrd", {0xed, 0x67}}, {"rld", {0xed, 0x6f}},
    {"ldi", {0xed, 0xa0}}, {"cpi", {0xed, 0xa1}}, {"ini", {0xed, 0xa2}}, {"outi", {0xed, 0xa3}},
    {"ldd", {0xed, 0xa8}}, {"cpd", {0xed, 0xa9}}, {"ind", {0xed, 0xaa}}, {"outd", {0xed, 0xab}},
    {"ldir", {0xed, 0xb0}}, {"cpir", {0xed, 0xb1}}, {"inir", {0xed, 0xb2}}, {"otir", {0xed, 0xb3}},
    {"lddr", {0xed, 0xb8}}, {"cpdr", {0xed, 0xb9}}, {"indr", {0xed, 0xba}}, {"otdr", {0xed, 0xbb}},
};

struct Ctx {
    const Syms& syms;
    bool final;
    int64_t at;

    // here は未定義ラベルに仮に与える番地
    int64_t eval(int64_t here, const Expr& e) const {
        switch (e.kind) {
        case Expr::Num: return e.n;
        case Expr::Sym: {
            auto it = syms.find(e.sym);
            if (it != syms.end()) return it->second;
            if (final) throw std::runtime_error("未定義のラベル: " + e.sym);
            return here;
        }
        case Expr::Add: { auto x = eval(here, *e.a); return x + eval(here, *e.b); }
        case Expr::Lo: return eval(here, *e.a) & 0xff;
        case Expr::Hi: return (eval(here, *e.a) >> 8) & 0xff;
        case Expr::Here: return at;
        case Expr::Uop: {
            auto x = eval(here, *e.a);
            return e.op == "-" ? -x : e.op == "~" ? ~x : x == 0;
        }
        case Expr::Bop: {
            auto x = eval(here, *e.a), y = eval(here, *e.b);
            auto o = e.op;
            if (o == "+") return x + y;
            if (o == "-") return x - y;
            if (o == "*") return x * y;
            if (o == "/" || o == "%") {
                if (y == 0) throw std::runtime_error("0 で割った");
                return o == "/" ? x / y : x % y;
            }
            if (o == "<<") return static_cast<int64_t>(static_cast<std::uint64_t>(x) << (y & 63));
            if (o == ">>") return x >> (y & 63);
            if (o == "&") return x & y;
            if (o == "|") return x | y;
            if (o == "^") return x ^ y;
            if (o == "==") return x == y;
            if (o == "!=") return x != y;
            if (o == "<") return x < y;
            if (o == ">") return x > y;
            if (o == "<=") return x <= y;
            if (o == ">=") return x >= y;
            if (o == "&&") return x && y;
            if (o == "||") return x || y;
            throw std::runtime_error("知らない演算: " + std::string(o));
        }
        }
        return 0;
    }

    int64_t val(const Expr& e) const { return eval(at, e); }

    // HL だけを考えた符号化
    void encode_hl(int64_t pc, string_view op, const Args& args, Bytes& out) const {
        auto put = [&](std::initializer_list<int64_t> bs) {
            for (auto b : bs) out.push_back(static_cast<uint8_t>(b));
        };
        auto word = [&](const Expr& e, std::initializer_list<int64_t> head) {
            auto w = val(e);
            put(head);
            put({w, w >> 8});
        };
        auto fail = [&](const char* why) -> std::runtime_error {
            return std::runtime_error(std::string(why) + ": " + show_ins(false, op, args));
        };
        auto rel = [&](const Expr& e) {
            auto d = val(e) - pc - 2;
            if (d < -128 || d > 127) throw fail("相対ジャンプが届かない");
            return d;
        };
        const auto n = args.size();
        if (n == 0) {
            if (auto it = plain.find(op); it != plain.end()) {
                out.insert(out.end(), it->second.begin(), it->second.end());
                return;
            }
        }
        const Arg* x = n > 0 ? args[0].get() : nullptr;
        const Arg* y = n > 1 ? args[1].get() : nullptr;
        if (op == "ld" && n == 2) {
            const Expr* e;
            if (is_reg(*x, "a") && is_mreg(*y, "bc")) return put({0x0a});
            if (is_reg(*x, "a") && is_mreg(*y, "de")) return put({0x1a});
            if (is_mreg(*x, "bc") && is_reg(*y, "a")) return put({0x02});
            if (is_mreg(*x, "de") && is_reg(*y, "a")) return put({0x12});
            if (is_reg(*x, "a") && (e = mimm(*y))) return word(*e, {0x3a});
            if ((e = mimm(*x)) && is_reg(*y, "a")) return word(*e, {0x32});
            if (is_reg(*x, "i") && is_reg(*y, "a")) return put({0xed, 0x47});
            if (is_reg(*x, "a") && is_reg(*y, "i")) return put({0xed, 0x57});
            if (is_reg(*x, "r") && is_reg(*y, "a")) return put({0xed, 0x4f});
            if (is_reg(*x, "a") && is_reg(*y, "r")) return put({0xed, 0x5f});
            if (is_reg(*x, "hl") && (e = mimm(*y))) return word(*e, {0x2a});
            if ((e = mimm(*x)) && is_reg(*y, "hl")) return word(*e, {0x22});
            if (is_reg(*x, "sp") && is_reg(*y, "hl")) return put({0xf9});
            if (rp(*x) >= 0 && (e = mimm(*y))) return word(*e, {0xed, 0x4b + 16 * rp(*x)});
            if ((e = mimm(*x)) && rp(*y) >= 0) return word(*e, {0xed, 0x43 + 16 * rp(*y)});
            if (rp(*x) >= 0 && (e = imm(*y))) return word(*e, {0x01 + 16 * rp(*x)});
            if (r8(*x) >= 0 && (e = imm(*y))) return put({0x06 + 8 * r8(*x), val(*e)});
            if (r8(*x) >= 0 && r8(*y) >= 0 && !(r8(*x) == 6 && r8(*y) == 6)) return put({0x40 + 8 * r8(*x) + r8(*y)});
        } else if (op == "inc" && n == 1) {
            if (r8(*x) >= 0) return put({0x04 + 8 * r8(*x)});
            if (rp(*x) >= 0) return put({0x03 + 16 * rp(*x)});
        } else if (op == "dec" && n == 1) {
            if (r8(*x) >= 0) return put({0x05 + 8 * r8(*x)});
            if (rp(*x) >= 0) return put({0x0b + 16 * rp(*x)});
        } else if (op == "add" && n == 2 && is_reg(*x, "hl") && rp(*y) >= 0) {
            return put({0x09 + 16 * rp(*y)});
        } else if (op == "adc" && n == 2 && is_reg(*x, "hl") && rp(*y) >= 0) {
            return put({0xed, 0x4a + 16 * rp(*y)});
        } else if (op == "sbc" && n == 2 && is_reg(*x, "hl") && rp(*y) >= 0) {
            return put({0xed, 0x42 + 16 * rp(*y)});
        } else if (op == "mulub" && n == 2 && is_reg(*x, "a") && y->kind == Arg::R && index_of(y->r, {"b", "c", "d", "e"}) >= 0) {
            return put({0xed, 0xc1 + 8 * r8(*y)});
        } else if (op == "muluw" && n == 2 && is_reg(*x, "hl") && (is_reg(*y, "bc") || is_reg(*y, "sp"))) {
            return put({0xed, 0xc3 + 16 * rp(*y)});
        } else if (op == "jp") {
            if (n == 1 && imm(*x)) return word(*imm(*x), {0xc3});
            if (n == 2 && cc(*x) >= 0 && imm(*y)) return word(*imm(*y), {0xc2 + 8 * cc(*x)});
            if (n == 1 && is_mreg(*x, "hl")) return put({0xe9});
        } else if (op == "jr") {
            if (n == 1 && imm(*x)) return put({0x18, rel(*imm(*x))});
            if (n == 2 && cc(*x) >= 0 && cc(*x) < 4 && imm(*y)) return put({0x20 + 8 * cc(*x), rel(*imm(*y))});
        } else if (op == "djnz" && n == 1 && imm(*x)) {
            return put({0x10, rel(*imm(*x))});
        } else if (op == "call") {
            if (n == 1 && imm(*x)) return word(*imm(*x), {0xcd});
            if (n == 2 && cc(*x) >= 0 && imm(*y)) return word(*imm(*y), {0xc4 + 8 * cc(*x)});
        } else if (op == "ret" && n == 1 && cc(*x) >= 0) {
            return put({0xc0 + 8 * cc(*x)});
        } else if (op == "rst" && n == 1 && imm(*x)) {
            return put({0xc7 + val(*imm(*x))});
        } else if (op == "push" && n == 1 && rp2(*x) >= 0) {
            return put({0xc5 + 16 * rp2(*x)});
        } else if (op == "pop" && n == 1 && rp2(*x) >= 0) {
            return put({0xc1 + 16 * rp2(*x)});
        } else if (op == "ex" && n == 2) {
            if (is_reg(*x, "de") && is_reg(*y, "hl")) return put({0xeb});
            if (is_reg(*x, "af") && is_reg(*y, "af'")) return put({0x08});
            if (is_mreg(*x, "sp") && is_reg(*y, "hl")) return put({0xe3});
        } else if (op == "in" && n == 2) {
            if (is_reg(*x, "a") && mimm(*y)) return put({0xdb, val(*mimm(*y))});
            if (r8(*x) >= 0 && is_mreg(*y, "c")) return put({0xed, 0x40 + 8 * r8(*x)});
        } else if (op == "out" && n == 2) {
            if (mimm(*x) && is_reg(*y, "a")) return put({0xd3, val(*mimm(*x))});
            if (is_mreg(*x, "c") && r8(*y) >= 0) return put({0xed, 0x41 + 8 * r8(*y)});
        } else if (op == "im" && n == 1 && imm(*x)) {
            auto m = val(*imm(*x));
            if (m >= 0 && m <= 2) return put({0xed, m == 0 ? 0x46 : m == 1 ? 0x56 : 0x5e});
        } else if ((op == "bit" || op == "res" || op == "set") && n == 2 && imm(*x) && r8(*y) >= 0) {
            auto b = val(*imm(*x));
            if (b < 0 || b > 7) throw fail("ビット番号が範囲外");
            return put({0xcb, 0x40 * (1 + index_of(op, {"bit", "res", "set"})) + 8 * b + r8(*y)});
        }
        // 8bit 演算（add a,b と sub b の両方の書き方）と回転・シフト
        const Arg* v = n == 2 && is_reg(*x, "a") ? y : n == 1 ? x : nullptr;
        int alu = index_of(op, {"add", "adc", "sub", "sbc", "and", "xor", "or", "cp"});
        if (alu >= 0 && v) {
            if (r8(*v) >= 0) return put({0x80 + 8 * alu + r8(*v)});
            if (imm(*v)) return put({0xc6 + 8 * alu, val(*imm(*v))});
        }
        int rot = index_of(op, {"rlc", "rrc", "rl", "rr", "sla", "sra", "sll", "srl"});
        if (rot >= 0 && n == 1 && r8(*x) >= 0) return put({0xcb, 8 * rot + r8(*x)});
        throw fail("命令が組み立てられない");
    }

    // IX/IY は「HL の読み替え」
    void encode(int64_t pc, string_view op, const Args& args, Bytes& out) const {
        auto is_ix = [](string_view r) { return r == "ix" || r == "iy"; };
        auto uses = [&](const ArgP& a) {
            return (a->kind == Arg::R && is_ix(a->r)) ||
                   (a->kind == Arg::M && (a->m->kind == Arg::X || (a->m->kind == Arg::R && is_ix(a->m->r))));
        };
        if (std::none_of(args.begin(), args.end(), uses)) return encode_hl(pc, op, args, out);
        static const ArgP hl = std::make_shared<Arg>(Arg{Arg::R, "hl"});
        static const ArgP mhl = std::make_shared<Arg>(Arg{Arg::M, {}, {}, hl});
        int pre = 0;
        std::optional<uint8_t> disp;
        Args sub = args;
        for (auto& a : sub) {
            if (!uses(a)) continue;
            const Arg* m = a->kind == Arg::M ? a->m.get() : nullptr;
            int p = (m ? m->r : a->r) == "ix" ? 0xdd : 0xfd;
            if (pre && pre != p) throw std::runtime_error("IX と IY は混ぜられない: " + show_ins(false, op, args));
            pre = p;
            if (!m) { a = hl; continue; }
            if (m->kind == Arg::X) disp = static_cast<uint8_t>(val(*m->e));
            else if (op != "jp") disp = 0;
            a = mhl;
        }
        out.push_back(static_cast<uint8_t>(pre));
        auto start = out.size();
        encode_hl(pc, op, sub, out);
        // 変位は 2 バイト目の位置に差し込む（CB 命令は CB d o の順）
        if (disp) out.insert(out.begin() + static_cast<std::ptrdiff_t>(start) + 1, *disp);
    }
};

Bytes pass(bool final, int64_t org, const std::vector<Line>& lines, Syms& syms) {
    Bytes buf;
    int64_t base = org;
    auto pc = [&] { return base + static_cast<int64_t>(buf.size()); };
    for (const auto& l : lines) {
        Ctx c{syms, final, pc()};
        switch (l.kind) {
        case Line::Ins: c.encode(c.at, l.op, l.args, buf); break;
        case Line::Label:
            if (!final && syms.count(l.name)) throw std::runtime_error("ラベルが重複: " + l.name);
            syms[l.name] = c.at;
            break;
        case Line::Db:
            for (const auto& e : l.es) { auto x = c.eval(pc(), *e); buf.push_back(static_cast<uint8_t>(x)); }
            break;
        case Line::Dw:
            for (const auto& e : l.es) {
                auto x = c.eval(pc(), *e);
                buf.push_back(static_cast<uint8_t>(x));
                buf.push_back(static_cast<uint8_t>(x >> 8));
            }
            break;
        case Line::Ds: buf.insert(buf.end(), static_cast<std::size_t>(l.n), 0); break;
        case Line::Align: while (pc() % l.n != 0) buf.push_back(0); break;
        case Line::Fit:
            if ((pc() & 0xff) + l.n > 256) while (pc() & 0xff) buf.push_back(0);
            break;
        case Line::Org: base = l.n - static_cast<int64_t>(buf.size()); break;
        case Line::Equ: { auto x = c.eval(c.at, *l.e); syms[l.name] = x; break; }
        case Line::Rem: break;
        }
    }
    return buf;
}

}  // namespace

std::string show_expr(const Expr& e) {
    auto num = [](int64_t n) { return n < 10 ? std::to_string(n) : "0x" + hex(n); };
    switch (e.kind) {
    case Expr::Num: return num(e.n);
    case Expr::Sym: return e.sym;
    case Expr::Add:
        if (e.b->kind == Expr::Num && e.b->n < 0) return show_expr(*e.a) + "-" + std::to_string(-e.b->n);
        return show_expr(*e.a) + "+" + show_expr(*e.b);
    case Expr::Lo: return "(" + show_expr(*e.a) + ")&255";
    case Expr::Hi: return "(" + show_expr(*e.a) + ")>>8";
    case Expr::Bop: return "(" + show_expr(*e.a) + " " + std::string(e.op) + " " + show_expr(*e.b) + ")";
    case Expr::Uop: return "(" + std::string(e.op) + show_expr(*e.a) + ")";
    case Expr::Here: return "$";
    }
    return {};
}

std::string show_ins(bool z, std::string_view op, const Args& args) {
    std::string s(op);
    for (std::size_t i = 0; i < args.size(); i++) {
        const Arg* a = args[i].get();
        if (z && args.size() == 1 && op == "jp" && a->kind == Arg::M && a->m->kind == Arg::R) a = a->m.get();
        s += i ? "," : " ";
        s += show_arg(z, *a);
    }
    return s;
}

std::string show_line(bool z, const Line& l) {
    auto list = [&] {
        std::string s;
        for (std::size_t i = 0; i < l.es.size(); i++) s += (i ? "," : "") + show_expr(*l.es[i]);
        return s;
    };
    switch (l.kind) {
    case Line::Ins: return "    " + show_ins(z, l.op, l.args);
    case Line::Label: return l.name + ":";
    case Line::Db: return (z ? "    defb " : "    db ") + list();
    case Line::Dw: return (z ? "    defw " : "    dw ") + list();
    case Line::Ds: return (z ? "    space " : "    ds ") + std::to_string(l.n);
    case Line::Align: return "    align " + std::to_string(l.n);
    case Line::Fit: return "    fit " + std::to_string(l.n);
    case Line::Org: return "    org 0x" + hex(l.n);
    case Line::Equ: return l.name + (z ? " := " : ": equ ") + show_expr(*l.e);
    case Line::Rem: return "; " + l.name;
    }
    return {};
}

Result assemble(std::int64_t org, const std::vector<Line>& lines) {
    Result r;
    pass(false, org, lines, r.syms);
    r.bin = pass(true, org, lines, r.syms);
    return r;
}

}  // namespace hlang
