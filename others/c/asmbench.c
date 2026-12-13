/* 使い方: asmbench ブロック数 [出力の名前]。others/ocaml/asmbench.ml と同じ入力を作る */
#include "asm.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint64_t seed = 1;
static uint64_t rnd(uint64_t n) {
    seed = (seed * 1103515245 + 12345) & 0x7fffffff;
    return (seed >> 16) % n;
}

static const Expr *expr(ExprKind kind, int64_t n, const char *s, const Expr *a, const Expr *b) {
    Expr *e = xalloc(sizeof *e);
    *e = (Expr){ kind, n, s, a, b };
    return e;
}
static const Expr *num(int64_t n) { return expr(E_NUM, n, 0, 0, 0); }
static const Arg *arg(ArgKind kind, const char *r, const Expr *e, const Arg *m) {
    Arg *a = xalloc(sizeof *a);
    *a = (Arg){ kind, r, e, m };
    return a;
}
static const Arg *R(const char *r) { return arg(A_R, r, 0, 0); }
static const Arg *I(const Expr *e) { return arg(A_I, 0, e, 0); }
static const Arg *mem(const Arg *m) { return arg(A_M, 0, 0, m); }
static const Arg *at(const char *r, int64_t d) { return mem(arg(A_X, r, num(d), 0)); }

static Line *lines;
static size_t len, cap;
static void emit(Line l) {
    if (len == cap) {
        cap = cap ? cap * 2 : 1024;
        lines = realloc(lines, cap * sizeof *lines);
        if (!lines) exit(1);
    }
    lines[len++] = l;
}
static void ins(const char *op, const Arg *a, const Arg *b) {
    emit((Line){ .kind = L_INS, .s = op, .count = b ? 2 : a ? 1 : 0, .args = { a, b } });
}
static void data(LineKind kind, int count, const Expr *a, const Expr *b, const Expr *c) {
    const Expr **es = xalloc(3 * sizeof *es);
    es[0] = a; es[1] = b; es[2] = c;
    emit((Line){ .kind = kind, .count = count, .es = es });
}

static void random_ins(void) {
    switch (rnd(16)) {
    case 0: ins("ld", R("a"), I(num((int64_t)rnd(256)))); break;
    case 1: ins("ld", R("hl"), I(num((int64_t)rnd(30000)))); break;
    case 2: ins("ld", R("b"), mem(R("hl"))); break;
    case 3: ins("inc", R("de"), 0); break;
    case 4: ins("add", R("a"), R("c")); break;
    case 5: ins("xor", R("a"), 0); break;
    case 6: ins("cp", I(num((int64_t)rnd(256))), 0); break;
    case 7: ins("push", R("bc"), 0); break;
    case 8: ins("pop", R("af"), 0); break;
    case 9: ins("ld", at("ix", (int64_t)rnd(100)), R("a")); break;
    case 10: {
        int64_t d = (int64_t)rnd(100), b = (int64_t)rnd(8);
        ins("bit", I(num(b)), at("iy", -d));
        break;
    }
    case 11: ins("srl", R("h"), 0); break;
    case 12: ins("ex", R("de"), R("hl")); break;
    case 13: ins("ldir", 0, 0); break;
    case 14: ins("out", mem(I(num(0x99))), R("a")); break;
    default: ins("sbc", R("hl"), R("de")); break;
    }
}

static const char *const ops[] = { "+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^", "==", "!=", "<", ">", "<=", ">=", "&&", "||" };

static const char *name(char prefix, uint64_t i) {
    char t[32];
    int n = snprintf(t, sizeof t, "%c%" PRIu64, prefix, i);
    return memcpy(xalloc((size_t)n + 1), t, (size_t)n + 1);
}
static const Expr *sym(uint64_t i) { return expr(E_SYM, 0, name('L', i), 0, 0); }

static void gen(uint64_t blocks) {
    for (uint64_t i = 0; i < blocks; i++) {
        if (i == blocks / 2) emit((Line){ .kind = L_ORG, .n = 0x40000000 });
        emit((Line){ .kind = L_LABEL, .s = name('L', i) });
        for (int k = 0; k < 12; k++) random_ins();
        ins("jr", R("nz"), I(sym(i)));
        uint64_t j = rnd(blocks + 1);
        ins("call", I(sym(j)), 0);
        j = rnd(blocks + 1);
        ins("ld", R("hl"), I(expr(E_ADD, 0, 0, sym(j), num(3))));
        ins("jp", R("z"), I(sym(i + 1)));
        ins("jr", I(expr(E_HERE, 0, 0, 0, 0)), 0);
        data(L_DB, 3, expr(E_LO, 0, 0, sym(i), 0), expr(E_HI, 0, 0, sym(i), 0), expr(E_UOP, 0, "~", num((int64_t)i), 0));
        int64_t k = (int64_t)rnd(7);
        const char *o = ops[rnd(sizeof ops / sizeof *ops)];
        data(L_DW, 2, sym(i), expr(E_BOP, 0, o, sym(i), num(1 + k)), 0);
        emit((Line){ .kind = L_EQU, .s = name('E', i),
                     .e = expr(E_BOP, 0, "&", expr(E_BOP, 0, "*", sym(i), num(2)), num(0xffff)) });
        switch (rnd(8)) {
        case 0: emit((Line){ .kind = L_ALIGN, .n = 4 }); break;
        case 1: emit((Line){ .kind = L_FIT, .n = 8 }); break;
        case 2: emit((Line){ .kind = L_DS, .n = 3 }); break;
        default: break;
        }
    }
    emit((Line){ .kind = L_LABEL, .s = name('L', blocks) });
    ins("ret", 0, 0);
}

static long long now_ms(void) {
    struct timespec t;
    timespec_get(&t, TIME_UTC);
    return (long long)t.tv_sec * 1000 + t.tv_nsec / 1000000;
}

static int by_key(const void *a, const void *b) { return strcmp(((const Sym *)a)->key, ((const Sym *)b)->key); }

int main(int argc, char **argv) {
    uint64_t blocks = argc > 1 ? strtoull(argv[1], 0, 10) : 1000;
    long long t0 = now_ms();
    gen(blocks);
    long long t1 = now_ms();
    Bytes bin = {0};
    Syms syms = {0};
    if (!assemble(0x4000, lines, len, &bin, &syms)) { fprintf(stderr, "%s\n", asm_error); return 1; }
    long long t2 = now_ms();
    printf("lines=%zu bytes=%zu gen_ms=%lld asm_ms=%lld\n", len, bin.len, t1 - t0, t2 - t1);
    if (argc > 2) {
        char path[1024];
        snprintf(path, sizeof path, "%s.bin", argv[2]);
        FILE *f = fopen(path, "wb");
        fwrite(bin.p, 1, bin.len, f);
        fclose(f);
        Sym *rows = xalloc(syms.len * sizeof *rows);
        size_t n = 0;
        for (size_t i = 0; i < syms.cap; i++)
            if (syms.p[i].key) rows[n++] = syms.p[i];
        qsort(rows, n, sizeof *rows, by_key);
        snprintf(path, sizeof path, "%s.sym", argv[2]);
        f = fopen(path, "wb");
        for (size_t i = 0; i < n; i++) fprintf(f, "%s %" PRId64 "\n", rows[i].key, rows[i].value);
        fclose(f);
    }
    return 0;
}
