// test/fixtures/instructions.tsv と突き合わせる
#include "asm.hpp"

#include <cstdio>
#include <cstdlib>
#include <deque>
#include <fstream>
#include <iostream>
#include <optional>

using namespace hlang;

static std::string_view keep(std::string s) {  // 命令名とレジスタ名の置き場
    static std::deque<std::string> pool;
    return pool.emplace_back(std::move(s));
}

static std::optional<std::int64_t> num(const std::string& s) {
    if (s.empty() || s[0] < '0' || s[0] > '9') return {};
    char* end;
    auto n = std::strtoll(s.c_str(), &end, 0);
    if (*end) return {};
    return n;
}

static ExprP lit(std::int64_t n) { return std::make_shared<Expr>(Expr{Expr::Num, n}); }

static ArgP operand(const std::string& s) {
    if (auto n = num(s)) return std::make_shared<Arg>(Arg{Arg::I, {}, lit(*n)});
    if (s.size() > 3 && (s.rfind("ix", 0) == 0 || s.rfind("iy", 0) == 0)) {
        auto n = *num(s.substr(3));
        return std::make_shared<Arg>(Arg{Arg::X, keep(s.substr(0, 2)), lit(s[2] == '-' ? -n : n)});
    }
    return std::make_shared<Arg>(Arg{Arg::R, keep(s)});
}

static Line parse(const std::string& s) {
    auto space = s.find(' ');
    Line l{Line::Ins, keep(s.substr(0, space))};
    while (space != std::string::npos) {
        auto start = space + 1;
        space = s.find(',', start);
        auto a = s.substr(start, space == std::string::npos ? space : space - start);
        if (a.front() == '(' && a.back() == ')')
            l.args.push_back(std::make_shared<Arg>(Arg{Arg::M, {}, {}, operand(a.substr(1, a.size() - 2))}));
        else
            l.args.push_back(operand(a));
    }
    return l;
}

int main(int argc, char** argv) {
    std::ifstream f(argc > 1 ? argv[1] : "test/fixtures/instructions.tsv");
    std::string row;
    int total = 0, bad = 0;
    while (std::getline(f, row)) {
        if (!row.empty() && row.back() == '\r') row.pop_back();
        auto tab = row.find('\t');
        if (tab == std::string::npos) continue;
        auto want = row.substr(0, tab), src = row.substr(tab + 1);
        total++;
        auto line = parse(src);
        auto back = show_line(false, line).substr(4);
        std::string got;
        try {
            for (auto b : assemble(0, {line}).bin) {
                char t[3];
                std::snprintf(t, sizeof t, "%02x", b);
                got += t;
            }
        } catch (const std::exception& e) {
            got = e.what();
        }
        if (got != want || back != src) {
            bad++;
            std::cout << "NG " << src << ": want " << want << ", got " << got << "\n";
        }
    }
    std::cout << "asm: " << total << " 命令、不一致 " << bad << "\n";
    return bad == 0 && total > 0 ? 0 : 1;
}
