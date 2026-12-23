#!/usr/bin/env python3
"""Exact check of the nine polynomial inequalities of Appendix A (standard library only).
For each polynomial it recomputes the coefficients from the definitions of lambda, beta, K, m, theta, b
and prints the smallest coefficient in the Bernstein basis of [0, 113/5000].  All of them are positive."""
from fractions import Fraction as F
from math import comb

def add(*ps):
    n = max(map(len, ps))
    return [sum(p[i] for p in ps if i < len(p)) for i in range(n)]
def sc(c, p): return [F(c) * x for x in p]
def mul(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x * y
    return r

R = [F(0), F(1)]
lam = [F(1, 4), F(-10, 4)]
q = [F(1, 5), F(-1)]
beta = add(mul(q, lam), sc(F(-1, 2), R))
K = add([F(1, 250)], sc(-1, mul(q, R)))
m = add(beta, mul(lam, [F(1, 10), F(-2)]))
b = add(beta, sc(F(1, 2), mul(lam, [F(3, 20), F(-1)])))
u = [F(1, 10), F(-1)]
uth = add(K, sc(F(1, 20), R))          # (1/10 - r) * theta
r2 = mul(R, R)
P = {}
P["2 beta - r"] = add(sc(2, beta), sc(-1, R))
P["(1/10-r)(2 beta-r) - 2K - r^2"] = add(mul(u, P["2 beta - r"]), sc(-2, K), sc(-1, r2))
P["2m - r"] = add(sc(2, m), sc(-1, R))
P["(2m-r)^2 - 2K - r^2"] = add(mul(P["2m - r"], P["2m - r"]), sc(-2, K), sc(-1, r2))
A = add(mul(u, sc(4, beta)), sc(-3, uth))
B = add(mul(u, sc(2, beta)), sc(-1, uth), sc(-1, mul(u, R)))
P["(1/10-r)(4 beta-3 theta)"] = A
P["(1/10-r)(2 beta-theta-r)"] = B
P["(1/10-r)^2((4 beta-3 theta)(2 beta-theta-r)-K)"] = add(mul(A, B), sc(-1, mul(mul(u, u), K)))
P["b - r"] = add(b, sc(-1, R))
P["b(b-r) - K"] = add(mul(b, P["b - r"]), sc(-1, K))

top, good = F(113, 5000), True
for name, p in P.items():
    while p[-1] == 0:
        p = p[:-1]
    n = len(p) - 1
    c = [p[i] * top**i for i in range(n + 1)]
    bern = [sum(F(comb(j, i), comb(n, i)) * c[i] for i in range(j + 1)) for j in range(n + 1)]
    good &= min(bern) > 0
    print(name, "=", " + ".join(f"({x}) r^{i}" for i, x in enumerate(p)), "| min Bernstein", min(bern))
print("all positive:", good)
raise SystemExit(not good)
