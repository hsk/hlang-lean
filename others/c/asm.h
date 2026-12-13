/* Z80 アセンブラ。others/ocaml/asm.ml の移植。ノードは malloc するだけで解放しない（終了時に OS が回収する） */
#ifndef ASM_H
#define ASM_H
#include <stddef.h>
#include <stdint.h>

typedef enum { E_NUM, E_SYM, E_ADD, E_LO, E_HI, E_BOP, E_UOP, E_HERE } ExprKind;
typedef struct Expr { ExprKind kind; int64_t n; const char *s; const struct Expr *a, *b; } Expr;

typedef enum { A_R, A_I, A_M, A_X } ArgKind;
typedef struct Arg { ArgKind kind; const char *r; const Expr *e; const struct Arg *m; } Arg;

typedef enum { L_INS, L_LABEL, L_DB, L_DW, L_DS, L_ALIGN, L_FIT, L_ORG, L_EQU, L_REM } LineKind;
typedef struct Line {
    LineKind kind;
    const char *s;                    /* 命令名、ラベル名、注釈 */
    int count;                        /* args か es の数 */
    const Arg *args[2];
    const Expr *const *es;
    int64_t n;
    const Expr *e;
} Line;

typedef struct { uint8_t *p; size_t len, cap; } Bytes;
typedef struct { const char *key; int64_t value; } Sym;
typedef struct { Sym *p; size_t len, cap; } Syms;   /* 開番地法。cap は 2 の冪 */

void *xalloc(size_t n);
void show_expr(Bytes *out, const Expr *e);
void show_ins(Bytes *out, int z, const char *op, const Arg *const *args, int count);
void show_line(Bytes *out, int z, const Line *l);
void bytes_push(Bytes *b, uint8_t x);
/* 失敗したら 0 を返し、asm_error に理由を入れる */
int assemble(int64_t org, const Line *lines, size_t count, Bytes *bin, Syms *syms);
extern char asm_error[256];
#endif
