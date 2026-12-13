/* test/fixtures/instructions.tsv と突き合わせる */
#include "asm.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static char *copy(const char *s, size_t n) {
    char *p = xalloc(n + 1);
    memcpy(p, s, n);
    p[n] = 0;
    return p;
}

static int num(const char *s, int64_t *out) {
    char *end;
    if (*s < '0' || *s > '9') return 0;
    *out = strtoll(s, &end, 0);
    return !*end;
}

static Arg *operand(const char *s) {
    Arg *a = xalloc(sizeof *a);
    Expr *e = xalloc(sizeof *e);
    *e = (Expr){ E_NUM, 0, 0, 0, 0 };
    if (num(s, &e->n)) *a = (Arg){ A_I, 0, e, 0 };
    else if (s[0] == 'i' && (s[2] == '+' || s[2] == '-') && num(s + 3, &e->n)) {
        if (s[2] == '-') e->n = -e->n;
        *a = (Arg){ A_X, copy(s, 2), e, 0 };
    } else *a = (Arg){ A_R, copy(s, strlen(s)), 0, 0 };
    return a;
}

static Line parse(const char *s) {
    const char *space = strchr(s, ' ');
    Line l = { .kind = L_INS, .s = copy(s, space ? (size_t)(space - s) : strlen(s)) };
    while (space && l.count < 2) {
        const char *start = space + 1, *comma = strchr(start, ',');
        size_t n = comma ? (size_t)(comma - start) : strlen(start);
        if (start[0] == '(' && start[n - 1] == ')') {
            Arg *m = xalloc(sizeof *m);
            *m = (Arg){ A_M, 0, 0, operand(copy(start + 1, n - 2)) };
            l.args[l.count++] = m;
        } else l.args[l.count++] = operand(copy(start, n));
        space = comma;
    }
    return l;
}

int main(int argc, char **argv) {
    FILE *f = fopen(argc > 1 ? argv[1] : "test/fixtures/instructions.tsv", "rb");
    if (!f) { perror("fixtures"); return 1; }
    char row[256];
    int total = 0, bad = 0;
    while (fgets(row, sizeof row, f)) {
        row[strcspn(row, "\r\n")] = 0;
        char *src = strchr(row, '\t');
        if (!src) continue;
        *src++ = 0;
        total++;
        Line l = parse(src);
        Bytes text = {0}, bin = {0};
        Syms syms = {0};
        show_line(&text, 0, &l);
        bytes_push(&text, 0);
        char got[300] = "";
        if (assemble(0, &l, 1, &bin, &syms))
            for (size_t i = 0; i < bin.len; i++) snprintf(got + 2 * i, 3, "%02x", bin.p[i]);
        else snprintf(got, sizeof got, "%s", asm_error);
        if (strcmp(got, row) || strcmp((char *)text.p + 4, src)) {
            bad++;
            printf("NG %s: want %s, got %s\n", src, row, got);
        }
    }
    printf("asm: %d 命令、不一致 %d\n", total, bad);
    return !(bad == 0 && total > 0);
}
