/* dpow.c: helper for divisibility.py.
 *
 *   ./dpow P < terms
 *
 * Reads a Laurent polynomial E in (x, xi, eta) from stdin (a count, then one
 * line "i j k c" per term c x^i xi^j eta^k), computes E^(P-1) mod P and prints
 * the coefficients whose xi- and eta-exponents lie within 5 of a multiple of
 * P, one line "i j k c" each.  These are the only coefficients that the
 * operators Lambda_d of the paper use.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

int main(int argc, char **argv)
{
    if (argc != 2) return 1;
    int p = atoi(argv[1]), nt, ti[256], tj[256], tk[256], tv[256], dx = 0, dz = 0;
    if (scanf("%d", &nt) != 1 || nt > 256) return 1;
    for (int t = 0; t < nt; t++) {
        if (scanf("%d %d %d %d", &ti[t], &tj[t], &tk[t], &tv[t]) != 4) return 1;
        tv[t] = ((tv[t] % p) + p) % p;
        if (ti[t] > dx) dx = ti[t];
        if (abs(tj[t]) > dz) dz = abs(tj[t]);
        if (abs(tk[t]) > dz) dz = abs(tk[t]);
    }
    int m = p - 1, X = dx*m + 1, c = dz*m, Z = 2*c + 1;
    size_t size = (size_t)X*Z*Z;
    uint16_t *A = calloc(size, 2), *B = calloc(size, 2);
    if (!A || !B) return 1;
#define IDX(a, b, e) (((size_t)(a)*Z + (b))*Z + (e))
    A[IDX(0, c, c)] = 1;
    for (int t = 0; t < m; t++) {                  /* B = A*E; A has degree t */
        int h = dz*t, nh = dz*(t + 1);
        for (int a = 0; a <= dx*(t + 1); a++)
            for (int b = c - nh; b <= c + nh; b++)
                memset(&B[IDX(a, b, c - nh)], 0, 2*(2*nh + 1));
        for (int a = 0; a <= dx*t; a++)
            for (int b = c - h; b <= c + h; b++)
                for (int e = c - h; e <= c + h; e++) {
                    uint32_t v = A[IDX(a, b, e)];
                    if (!v) continue;
                    for (int q = 0; q < nt; q++) {
                        size_t i = IDX(a + ti[q], b + tj[q], e + tk[q]);
                        B[i] = (B[i] + v*tv[q]) % p;
                    }
                }
        uint16_t *s = A; A = B; B = s;
    }
    for (int a = 0; a < X; a++)
        for (int b = -c; b <= c; b++) {
            int rb = ((b % p) + p) % p;
            if (rb > 5 && rb < p - 5) continue;
            for (int e = -c; e <= c; e++) {
                int re = ((e % p) + p) % p;
                if (re > 5 && re < p - 5) continue;
                uint16_t v = A[IDX(a, b + c, e + c)];
                if (v) printf("%d %d %d %d\n", a, b, e, v);
            }
        }
    return 0;
}
