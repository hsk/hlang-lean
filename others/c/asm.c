#include "asm.h"
#include <inttypes.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

char asm_error[256];
static jmp_buf on_error;

void *xalloc(size_t n) {
    void *p = malloc(n);
    if (!p) { fputs("out of memory\n", stderr); exit(1); }
    return p;
}

void bytes_push(Bytes *b, uint8_t x) {
    if (b->len == b->cap) {
        b->cap = b->cap ? b->cap * 2 : 1024;
        b->p = realloc(b->p, b->cap);
        if (!b->p) { fputs("out of memory\n", stderr); exit(1); }
    }
    b->p[b->len++] = x;
}

/* ---- テキストにする ---- */

static void put(Bytes *out, const char *s) { while (*s) bytes_push(out, (uint8_t)*s++); }
static void put_dec(Bytes *out, int64_t n) { char t[32]; snprintf(t, sizeof t, "%" PRId64, n); put(out, t); }
static void put_hex(Bytes *out, int64_t n) { char t[32]; snprintf(t, sizeof t, "%" PRIx64, (uint64_t)n); put(out, t); }
static void put_num(Bytes *out, int64_t n) { if (n < 10) put_dec(out, n); else { put(out, "0x"); put_hex(out, n); } }

void show_expr(Bytes *out, const Expr *e) {
    switch (e->kind) {
    case E_NUM: put_num(out, e->n); break;
    case E_SYM: put(out, e->s); break;
    case E_ADD:
        show_expr(out, e->a);
        if (e->b->kind == E_NUM && e->b->n < 0) { put(out, "-"); put_dec(out, -e->b->n); }
        else { put(out, "+"); show_expr(out, e->b); }
        break;
    case E_LO: put(out, "("); show_expr(out, e->a); put(out, ")&255"); break;
    case E_HI: put(out, "("); show_expr(out, e->a); put(out, ")>>8"); break;
    case E_BOP:
        put(out, "("); show_expr(out, e->a); put(out, " "); put(out, e->s); put(out, " ");
        show_expr(out, e->b); put(out, ")");
        break;
    case E_UOP: put(out, "("); put(out, e->s); show_expr(out, e->a); put(out, ")"); break;
    case E_HERE: put(out, "$"); break;
    }
}

static void show_arg(Bytes *out, int z, const Arg *a) {
    switch (a->kind) {
    case A_R: put(out, a->r); break;
    case A_I: show_expr(out, a->e); break;
    case A_M: put(out, z ? "[" : "("); show_arg(out, z, a->m); put(out, z ? "]" : ")"); break;
    case A_X:
        put(out, a->r);
        if (a->e->kind == E_NUM && a->e->n < 0) { put(out, "-"); put_dec(out, -a->e->n); }
        else { put(out, "+"); show_expr(out, a->e); }
        break;
    }
}

void show_ins(Bytes *out, int z, const char *op, const Arg *const *args, int count) {
    put(out, op);
    for (int i = 0; i < count; i++) {
        const Arg *a = args[i];
        if (z && count == 1 && !strcmp(op, "jp") && a->kind == A_M && a->m->kind == A_R) a = a->m;
        put(out, i ? "," : " ");
        show_arg(out, z, a);
    }
}

static void show_list(Bytes *out, const Line *l) {
    for (int i = 0; i < l->count; i++) { if (i) put(out, ","); show_expr(out, l->es[i]); }
}

void show_line(Bytes *out, int z, const Line *l) {
    switch (l->kind) {
    case L_INS: put(out, "    "); show_ins(out, z, l->s, l->args, l->count); break;
    case L_LABEL: put(out, l->s); put(out, ":"); break;
    case L_DB: put(out, z ? "    defb " : "    db "); show_list(out, l); break;
    case L_DW: put(out, z ? "    defw " : "    dw "); show_list(out, l); break;
    case L_DS: put(out, z ? "    space " : "    ds "); put_dec(out, l->n); break;
    case L_ALIGN: put(out, "    align "); put_dec(out, l->n); break;
    case L_FIT: put(out, "    fit "); put_dec(out, l->n); break;
    case L_ORG: put(out, "    org 0x"); put_hex(out, l->n); break;
    case L_EQU: put(out, l->s); put(out, z ? " := " : ": equ "); show_expr(out, l->e); break;
    case L_REM: put(out, "; "); put(out, l->s); break;
    }
}

/* ---- シンボル表 ---- */

static size_t hash(const char *s) {
    uint64_t h = 1469598103934665603u;
    while (*s) h = (h ^ (uint8_t)*s++) * 1099511628211u;
    return (size_t)h;
}

static Sym *slot(const Syms *t, const char *key) {
    size_t i = hash(key) & (t->cap - 1);
    while (t->p[i].key && strcmp(t->p[i].key, key)) i = (i + 1) & (t->cap - 1);
    return &t->p[i];
}

static const int64_t *find(const Syms *t, const char *key) {
    if (!t->cap) return NULL;
    Sym *s = slot(t, key);
    return s->key ? &s->value : NULL;
}

static void insert(Syms *t, const char *key, int64_t value) {
    if (2 * (t->len + 1) > t->cap) {
        Syms bigger = { 0, t->len, t->cap ? t->cap * 2 : 64 };
        bigger.p = xalloc(bigger.cap * sizeof(Sym));
        memset(bigger.p, 0, bigger.cap * sizeof(Sym));
        for (size_t i = 0; i < t->cap; i++)
            if (t->p[i].key) *slot(&bigger, t->p[i].key) = t->p[i];
        free(t->p);
        *t = bigger;
    }
    Sym *s = slot(t, key);
    if (!s->key) { s->key = key; t->len++; }
    s->value = value;
}

/* ---- オペランドの分類 ---- */

static int index_of(const char *x, const char *const *list, int n) {
    for (int i = 0; i < n; i++) if (!strcmp(x, list[i])) return i;
    return -1;
}
#define INDEX(x, ...) index_of(x, (const char *const[]){__VA_ARGS__}, \
    (int)(sizeof((const char *const[]){__VA_ARGS__}) / sizeof(char *)))

static int is_reg(const Arg *a, const char *name) { return a->kind == A_R && !strcmp(a->r, name); }
static int is_mreg(const Arg *a, const char *name) { return a->kind == A_M && is_reg(a->m, name); }
static const Expr *imm(const Arg *a) { return a->kind == A_I ? a->e : NULL; }
static const Expr *mimm(const Arg *a) { return a->kind == A_M ? imm(a->m) : NULL; }

static int r8(const Arg *a) {
    if (is_mreg(a, "hl")) return 6;
    return a->kind == A_R && *a->r ? INDEX(a->r, "b", "c", "d", "e", "h", "l", "", "a") : -1;
}
static int rp(const Arg *a) { return a->kind == A_R ? INDEX(a->r, "bc", "de", "hl", "sp") : -1; }
static int rp2(const Arg *a) { return a->kind == A_R ? INDEX(a->r, "bc", "de", "hl", "af") : -1; }
static int cc(const Arg *a) { return a->kind == A_R ? INDEX(a->r, "nz", "z", "nc", "c", "po", "pe", "p", "m") : -1; }

static const struct { const char *name; uint8_t len, b[2]; } plain[] = {
    {"nop",1,{0x00}}, {"rlca",1,{0x07}}, {"rrca",1,{0x0f}}, {"rla",1,{0x17}}, {"rra",1,{0x1f}},
    {"daa",1,{0x27}}, {"cpl",1,{0x2f}}, {"scf",1,{0x37}}, {"ccf",1,{0x3f}}, {"halt",1,{0x76}},
    {"ret",1,{0xc9}}, {"exx",1,{0xd9}}, {"di",1,{0xf3}}, {"ei",1,{0xfb}}, {"neg",2,{0xed,0x44}},
    {"retn",2,{0xed,0x45}}, {"reti",2,{0xed,0x4d}}, {"rrd",2,{0xed,0x67}}, {"rld",2,{0xed,0x6f}},
    {"ldi",2,{0xed,0xa0}}, {"cpi",2,{0xed,0xa1}}, {"ini",2,{0xed,0xa2}}, {"outi",2,{0xed,0xa3}},
    {"ldd",2,{0xed,0xa8}}, {"cpd",2,{0xed,0xa9}}, {"ind",2,{0xed,0xaa}}, {"outd",2,{0xed,0xab}},
    {"ldir",2,{0xed,0xb0}}, {"cpir",2,{0xed,0xb1}}, {"inir",2,{0xed,0xb2}}, {"otir",2,{0xed,0xb3}},
    {"lddr",2,{0xed,0xb8}}, {"cpdr",2,{0xed,0xb9}}, {"indr",2,{0xed,0xba}}, {"otdr",2,{0xed,0xbb}},
};

/* ---- 組み立て ---- */

typedef struct { const Syms *syms; int final; int64_t at; } Ctx;

static _Noreturn void fail(const char *why, const char *what) {
    snprintf(asm_error, sizeof asm_error, "%s: %s", why, what);
    longjmp(on_error, 1);
}

static _Noreturn void fail_ins(const char *why, const char *op, const Arg *const *args, int count) {
    Bytes b = {0};
    show_ins(&b, 0, op, args, count);
    bytes_push(&b, 0);
    fail(why, (char *)b.p);
}

/* here は未定義ラベルに仮に与える番地 */
static int64_t eval(const Ctx *c, int64_t here, const Expr *e) {
    switch (e->kind) {
    case E_NUM: return e->n;
    case E_SYM: {
        const int64_t *v = find(c->syms, e->s);
        if (v) return *v;
        if (c->final) fail("未定義のラベル", e->s);
        return here;
    }
    case E_ADD: { int64_t x = eval(c, here, e->a); return x + eval(c, here, e->b); }
    case E_LO: return eval(c, here, e->a) & 0xff;
    case E_HI: return (eval(c, here, e->a) >> 8) & 0xff;
    case E_HERE: return c->at;
    case E_UOP: {
        int64_t x = eval(c, here, e->a);
        return !strcmp(e->s, "-") ? -x : !strcmp(e->s, "~") ? ~x : x == 0;
    }
    case E_BOP: {
        int64_t x = eval(c, here, e->a), y = eval(c, here, e->b);
        const char *o = e->s;
        if (!strcmp(o, "+")) return x + y;
        if (!strcmp(o, "-")) return x - y;
        if (!strcmp(o, "*")) return x * y;
        if (!strcmp(o, "/") || !strcmp(o, "%")) {
            if (!y) fail("0 で割った", o);
            return *o == '/' ? x / y : x % y;
        }
        if (!strcmp(o, "<<")) return (int64_t)((uint64_t)x << (y & 63));
        if (!strcmp(o, ">>")) return x >> (y & 63);
        if (!strcmp(o, "&")) return x & y;
        if (!strcmp(o, "|")) return x | y;
        if (!strcmp(o, "^")) return x ^ y;
        if (!strcmp(o, "==")) return x == y;
        if (!strcmp(o, "!=")) return x != y;
        if (!strcmp(o, "<")) return x < y;
        if (!strcmp(o, ">")) return x > y;
        if (!strcmp(o, "<=")) return x <= y;
        if (!strcmp(o, ">=")) return x >= y;
        if (!strcmp(o, "&&")) return x && y;
        if (!strcmp(o, "||")) return x || y;
        fail("知らない演算", o);
    }
    }
    return 0;
}

#define V(e) eval(c, c->at, e)
#define PUT1(a) do { bytes_push(out, (uint8_t)(a)); return; } while (0)
#define PUT2(a, b) do { bytes_push(out, (uint8_t)(a)); PUT1(b); } while (0)
#define WORD1(e, a) do { int64_t w = V(e); bytes_push(out, (uint8_t)(a)); PUT2(w, w >> 8); } while (0)
#define WORD2(e, a, b) do { int64_t w = V(e); bytes_push(out, (uint8_t)(a)); bytes_push(out, (uint8_t)(b)); PUT2(w, w >> 8); } while (0)

static uint8_t rel(const Ctx *c, int64_t pc, const Expr *e, const char *op, const Arg *const *args, int count) {
    int64_t d = V(e) - pc - 2;
    if (d < -128 || d > 127) fail_ins("相対ジャンプが届かない", op, args, count);
    return (uint8_t)d;
}

/* HL だけを考えた符号化 */
static void encode_hl(const Ctx *c, int64_t pc, const char *op, const Arg *const *args, int count, Bytes *out) {
    const Arg *x = count > 0 ? args[0] : NULL, *y = count > 1 ? args[1] : NULL;
#define OP(s) (!strcmp(op, s))
    if (count == 0)
        for (size_t i = 0; i < sizeof plain / sizeof *plain; i++)
            if (OP(plain[i].name)) {
                for (int k = 0; k < plain[i].len; k++) bytes_push(out, plain[i].b[k]);
                return;
            }
    if (OP("ld") && count == 2) {
        const Expr *e;
        if (is_reg(x, "a") && is_mreg(y, "bc")) PUT1(0x0a);
        if (is_reg(x, "a") && is_mreg(y, "de")) PUT1(0x1a);
        if (is_mreg(x, "bc") && is_reg(y, "a")) PUT1(0x02);
        if (is_mreg(x, "de") && is_reg(y, "a")) PUT1(0x12);
        if (is_reg(x, "a") && (e = mimm(y))) WORD1(e, 0x3a);
        if ((e = mimm(x)) && is_reg(y, "a")) WORD1(e, 0x32);
        if (is_reg(x, "i") && is_reg(y, "a")) PUT2(0xed, 0x47);
        if (is_reg(x, "a") && is_reg(y, "i")) PUT2(0xed, 0x57);
        if (is_reg(x, "r") && is_reg(y, "a")) PUT2(0xed, 0x4f);
        if (is_reg(x, "a") && is_reg(y, "r")) PUT2(0xed, 0x5f);
        if (is_reg(x, "hl") && (e = mimm(y))) WORD1(e, 0x2a);
        if ((e = mimm(x)) && is_reg(y, "hl")) WORD1(e, 0x22);
        if (is_reg(x, "sp") && is_reg(y, "hl")) PUT1(0xf9);
        if (rp(x) >= 0 && (e = mimm(y))) WORD2(e, 0xed, 0x4b + 16 * rp(x));
        if ((e = mimm(x)) && rp(y) >= 0) WORD2(e, 0xed, 0x43 + 16 * rp(y));
        if (rp(x) >= 0 && (e = imm(y))) WORD1(e, 0x01 + 16 * rp(x));
        if (r8(x) >= 0 && (e = imm(y))) { bytes_push(out, (uint8_t)(0x06 + 8 * r8(x))); PUT1(V(e)); }
        if (r8(x) >= 0 && r8(y) >= 0 && !(r8(x) == 6 && r8(y) == 6)) PUT1(0x40 + 8 * r8(x) + r8(y));
    } else if (OP("inc") && count == 1) {
        if (r8(x) >= 0) PUT1(0x04 + 8 * r8(x));
        if (rp(x) >= 0) PUT1(0x03 + 16 * rp(x));
    } else if (OP("dec") && count == 1) {
        if (r8(x) >= 0) PUT1(0x05 + 8 * r8(x));
        if (rp(x) >= 0) PUT1(0x0b + 16 * rp(x));
    } else if (OP("add") && count == 2 && is_reg(x, "hl") && rp(y) >= 0) PUT1(0x09 + 16 * rp(y));
    else if (OP("adc") && count == 2 && is_reg(x, "hl") && rp(y) >= 0) PUT2(0xed, 0x4a + 16 * rp(y));
    else if (OP("sbc") && count == 2 && is_reg(x, "hl") && rp(y) >= 0) PUT2(0xed, 0x42 + 16 * rp(y));
    else if (OP("mulub") && count == 2 && is_reg(x, "a") && y->kind == A_R && INDEX(y->r, "b", "c", "d", "e") >= 0)
        PUT2(0xed, 0xc1 + 8 * r8(y));
    else if (OP("muluw") && count == 2 && is_reg(x, "hl") && (is_reg(y, "bc") || is_reg(y, "sp")))
        PUT2(0xed, 0xc3 + 16 * rp(y));
    else if (OP("jp")) {
        if (count == 1 && imm(x)) WORD1(imm(x), 0xc3);
        if (count == 2 && cc(x) >= 0 && imm(y)) WORD1(imm(y), 0xc2 + 8 * cc(x));
        if (count == 1 && is_mreg(x, "hl")) PUT1(0xe9);
    } else if (OP("jr")) {
        if (count == 1 && imm(x)) { bytes_push(out, 0x18); PUT1(rel(c, pc, imm(x), op, args, count)); }
        if (count == 2 && cc(x) >= 0 && cc(x) < 4 && imm(y)) {
            bytes_push(out, (uint8_t)(0x20 + 8 * cc(x)));
            PUT1(rel(c, pc, imm(y), op, args, count));
        }
    } else if (OP("djnz") && count == 1 && imm(x)) { bytes_push(out, 0x10); PUT1(rel(c, pc, imm(x), op, args, count)); }
    else if (OP("call")) {
        if (count == 1 && imm(x)) WORD1(imm(x), 0xcd);
        if (count == 2 && cc(x) >= 0 && imm(y)) WORD1(imm(y), 0xc4 + 8 * cc(x));
    } else if (OP("ret") && count == 1 && cc(x) >= 0) PUT1(0xc0 + 8 * cc(x));
    else if (OP("rst") && count == 1 && imm(x)) PUT1(0xc7 + V(imm(x)));
    else if (OP("push") && count == 1 && rp2(x) >= 0) PUT1(0xc5 + 16 * rp2(x));
    else if (OP("pop") && count == 1 && rp2(x) >= 0) PUT1(0xc1 + 16 * rp2(x));
    else if (OP("ex") && count == 2) {
        if (is_reg(x, "de") && is_reg(y, "hl")) PUT1(0xeb);
        if (is_reg(x, "af") && is_reg(y, "af'")) PUT1(0x08);
        if (is_mreg(x, "sp") && is_reg(y, "hl")) PUT1(0xe3);
    } else if (OP("in") && count == 2) {
        if (is_reg(x, "a") && mimm(y)) { bytes_push(out, 0xdb); PUT1(V(mimm(y))); }
        if (r8(x) >= 0 && is_mreg(y, "c")) PUT2(0xed, 0x40 + 8 * r8(x));
    } else if (OP("out") && count == 2) {
        if (mimm(x) && is_reg(y, "a")) { bytes_push(out, 0xd3); PUT1(V(mimm(x))); }
        if (is_mreg(x, "c") && r8(y) >= 0) PUT2(0xed, 0x41 + 8 * r8(y));
    } else if (OP("im") && count == 1 && imm(x)) {
        int64_t m = V(imm(x));
        if (m >= 0 && m <= 2) PUT2(0xed, m == 0 ? 0x46 : m == 1 ? 0x56 : 0x5e);
    } else if ((OP("bit") || OP("res") || OP("set")) && count == 2 && imm(x) && r8(y) >= 0) {
        int64_t b = V(imm(x));
        if (b < 0 || b > 7) fail_ins("ビット番号が範囲外", op, args, count);
        PUT2(0xcb, 0x40 * (1 + INDEX(op, "bit", "res", "set")) + 8 * b + r8(y));
    }
    /* 8bit 演算（add a,b と sub b の両方の書き方）と回転・シフト */
    const Arg *v = count == 2 && is_reg(x, "a") ? y : count == 1 ? x : NULL;
    int alu = INDEX(op, "add", "adc", "sub", "sbc", "and", "xor", "or", "cp");
    if (alu >= 0 && v) {
        if (r8(v) >= 0) PUT1(0x80 + 8 * alu + r8(v));
        if (imm(v)) { bytes_push(out, (uint8_t)(0xc6 + 8 * alu)); PUT1(V(imm(v))); }
    }
    int rot = INDEX(op, "rlc", "rrc", "rl", "rr", "sla", "sra", "sll", "srl");
    if (rot >= 0 && count == 1 && r8(x) >= 0) PUT2(0xcb, 8 * rot + r8(x));
    fail_ins("命令が組み立てられない", op, args, count);
#undef OP
}

/* IX/IY は「HL の読み替え」。HL の命令を作り、前置バイトと変位を差し込む */
static void encode(const Ctx *c, int64_t pc, const char *op, const Arg *const *args, int count, Bytes *out) {
    static const Arg hl = { A_R, "hl", 0, 0 }, mhl = { A_M, 0, 0, &hl };
    const Arg *sub[2];
    int pre = 0, disp = -1;
    for (int i = 0; i < count; i++) {
        const Arg *a = args[i], *m = a->kind == A_M ? a->m : NULL;
        const char *r = NULL;
        if (a->kind == A_R && (!strcmp(a->r, "ix") || !strcmp(a->r, "iy"))) r = a->r;
        else if (m && (m->kind == A_X || (m->kind == A_R && (!strcmp(m->r, "ix") || !strcmp(m->r, "iy"))))) r = m->r;
        if (r) {
            int p = !strcmp(r, "ix") ? 0xdd : 0xfd;
            if (pre && pre != p) fail_ins("IX と IY は混ぜられない", op, args, count);
            pre = p;
            if (m) {
                if (m->kind == A_X) disp = (int)(V(m->e) & 0xff);
                else if (strcmp(op, "jp")) disp = 0;
                a = &mhl;
            } else a = &hl;
        }
        sub[i] = a;
    }
    if (!pre) { encode_hl(c, pc, op, sub, count, out); return; }
    bytes_push(out, (uint8_t)pre);
    size_t start = out->len;
    encode_hl(c, pc, op, sub, count, out);
    if (disp < 0) return;
    /* 変位は 2 バイト目の位置に差し込む（CB 命令は CB d o の順） */
    bytes_push(out, 0);
    memmove(out->p + start + 2, out->p + start + 1, out->len - start - 2);
    out->p[start + 1] = (uint8_t)disp;
}

static void pass(int final, int64_t org, const Line *lines, size_t count, Bytes *buf, Syms *syms) {
    int64_t base = org;
    buf->len = 0;
#define PC (base + (int64_t)buf->len)
    for (size_t i = 0; i < count; i++) {
        const Line *l = &lines[i];
        Ctx c = { syms, final, PC };
        switch (l->kind) {
        case L_INS: encode(&c, c.at, l->s, l->args, l->count, buf); break;
        case L_LABEL:
            if (!final && find(syms, l->s)) fail("ラベルが重複", l->s);
            insert(syms, l->s, c.at);
            break;
        case L_DB:
            for (int k = 0; k < l->count; k++) bytes_push(buf, (uint8_t)eval(&c, PC, l->es[k]));
            break;
        case L_DW:
            for (int k = 0; k < l->count; k++) {
                int64_t x = eval(&c, PC, l->es[k]);
                bytes_push(buf, (uint8_t)x);
                bytes_push(buf, (uint8_t)(x >> 8));
            }
            break;
        case L_DS: for (int64_t k = 0; k < l->n; k++) bytes_push(buf, 0); break;
        case L_ALIGN: while (PC % l->n != 0) bytes_push(buf, 0); break;
        case L_FIT:
            if ((PC & 0xff) + l->n > 256) while (PC & 0xff) bytes_push(buf, 0);
            break;
        case L_ORG: base = l->n - (int64_t)buf->len; break;
        case L_EQU: insert(syms, l->s, eval(&c, c.at, l->e)); break;
        case L_REM: break;
        }
    }
#undef PC
}

int assemble(int64_t org, const Line *lines, size_t count, Bytes *bin, Syms *syms) {
    if (setjmp(on_error)) return 0;
    pass(0, org, lines, count, bin, syms);
    pass(1, org, lines, count, bin, syms);
    return 1;
}
