#!/usr/bin/env python3
"""Exact check (rational arithmetic, standard library only) of the numerical inequalities used in
"An explicit window below independence density 2/5 for the sparse halves conjecture", Sections 3-9.
Every inequality is tested at several values of e in the allowed range, including the largest one.
The Lean development proves the same statements for all admissible values; this script is only a quick
aid for a human reader.  Usage: python3 check_constants.py"""
from fractions import Fraction as F
import sys

bad, count = [], 0
def ok(name, cond):
    global count
    count += 1
    if not cond:
        bad.append(name)

def p10(k): return F(1, 10**k)
def le_sqrt(x, y): return x <= 0 or x * x <= y          # x <= sqrt(y)
def sqrt_le(x, y): return y >= 0 and x <= y * y          # sqrt(x) <= y

# ---------- Section 3: e <= 10^-12 ----------
for e in (p10(12), p10(13), p10(20), p10(23), p10(40)):
    a, r, r1 = F(2, 5) - e, F(1, 10) + e, F(1, 10) - F(3, 2) * e
    k = a * r / 2 - F(1, 50)
    th, th2 = 100 * k, 40000 * k
    ok("kappa formula", k == F(3, 20) * e - e * e / 2 and k > 0 and k >= F(149, 1000) * e)
    ok("3.3 p<4r", a < 4 * r)
    ok("3.4 l>=r", r * r1 >= k + r * r / 4)
    ok("3.4 l^2<e", F(4, 3) * (F(15, 100) + F(5, 2) * F(11, 100)) * e < e and r < F(11, 100))
    ok("3.4 1.01", sqrt_le(e, p10(6)) and F(5, 2) * p10(6) * e < k / 100)
    ok("3.4 M", r1 + r <= a / 2)
    for t in (0, k, th, p10(3)):
        ok("3.8", (r1 + t) * (1 - a) <= F(7, 100) and a / 2 * F(101, 100) <= F(21, 100))
    ok("3.5 step1 600", 2 / (a * r) * (a * (k + r * th) + F(721, 100) * k) <= 600 * k and a * r >= F(4, 100))
    ok("3.5 step1 Z", 600 * k * a <= 1300 * k * (a / 2 - th))
    ok("3.5 step1 .45", a * (k + r * k) <= F(45, 100) * k)
    ok("3.5 step1 Y", F(73, 100) * k <= F(74, 1000) * th * (r1 - th))
    ok("3.5 step1 CS", sqrt_le(F(146, 100) * k * a, p10(6)) and a * r - p10(6) >= F(399, 10000))
    ok("3.5 step1 mass", 2 * r + 600 * k <= F(2001, 10000))
    ok("3.5 step1 end", F(21, 100) * 1300 * k + F(2, 10) * F(74, 1000) + F(2001, 10000) * (r + th) < F(36, 1000))
    ok("3.5 step2", 4 * k + r * th <= 15 * k and k < r * th)
    ok("3.5 step2 sigma", r / 2 + k / (2 * th) == r / 2 + F(1, 200))
    ok("3.5 step3", r / 2 - F(1, 200) >= F(45, 1000) and (15 * a + F(721, 100)) <= 140 * r)
    ok("3.5 step3 end", (F(2252, 10000) - a / 2) * a + 140 * k < F(101, 10000) < F(2252, 10000) * F(45, 1000))
    ok("3.5 J", a - F(2252, 10000) <= F(1748, 10000))
    ok("3.1 theta2", th2 <= 6 * p10(9) and 2 * th2 < p10(3))
    ok("3.1 T", r - F(1, 400) >= F(975, 10000) > F(874, 10000) + F(5, 1000))
    ok("3.1 windows", (F(3, 5) + e) / 5 <= F(1201, 10000) and F(1201, 10000) ** 2 / 4 <= F(361, 100000))
    ok("3.1 E(U)", F(361, 100000) + 2 * th2 <= F(365, 100000) and 1 / (2 * a) <= 2)
    ok("3.1 |U|", F(2, 5) + F(20, 3) * F(365, 100000) <= F(4244, 10000))
    ok("3.1 rest", p10(6) + F(2400, 40000) <= F(601, 10000))
    ok("3.1 |T|", F(3, 5) + e - F(4244, 10000) - F(601, 10000) > r)
    ok("3.1 4005", 4 * k + r * th2 <= 4005 * k)
    ok("3.1 1000", (2400 + 4005) * k <= 1000 * e)

# ---------- Sections 4-8: e <= 10^-23 ----------
xi, chi, rho = p10(13), 2 * p10(7), 64 * p10(8)
om, ze, lam, T = 4 * p10(9), 26 * p10(11), 2 * p10(8), 2 * p10(6)
for e in (p10(23), p10(24), p10(30), p10(60)):
    a = F(2, 5) - e
    x0 = xi - 2 * e
    ok("4 rho", rho**2 > 4 * xi)
    ok("4 X", sqrt_le(e, p10(11)) and p10(11) + 1000 * e / x0 <= chi)
    ok("4 trace", e / 2 + x0 <= xi - e)
    for v in (F(1, 10), F(3, 20), F(1, 5)):
        for eta in (0, p10(6), p10(3)):
            diff = (v - e) * (F(1, 25) + xi + 3 * eta) - (F(1, 5) + xi) * (eta + v / 5 + (F(1, 10) + v) * xi)
            ok("4.1 identity", diff == xi * (F(3, 5) * v - F(1, 50)) + eta * (3 * v - F(1, 5) - xi)
               - e * (F(1, 25) + xi + 3 * eta) - (F(1, 10) + v) * xi**2)
            ok("4.1 sign", diff > 0)
    ok("4.2 n", F(1, 25) + xi <= (F(1, 5) + 7 * xi) * (F(1, 5) - xi) and (F(3, 10) - xi) * (F(1, 5) - xi) > F(1, 25) + xi)
    ok("4.2 Pi", F(1, 25) + xi <= (F(1, 5) + 9 * xi) * (F(1, 5) - 3 * xi))
    for s in (rho, p10(5), p10(3), F(5, 100), F(1, 10), F(15, 100), F(1, 5) + 18 * xi):
        ok("4.3 a", F(1, 50) - s * s / 2 + 2 * xi < F(1, 50))
        ok("4.3 b", (F(1, 5) + s) * (F(1, 10) - s) + 2 * xi < F(1, 50))
        m = F(1, 10) + s / 2
        if F(1, 5) - s + 4 * xi > 0:
            ok("4.3 c", xi / 2 + m * (F(1, 5) - s + 4 * xi) <= F(1, 50) - s * s / 2 + 2 * xi)
    ok("5.1 E(S1)", F(1, 4) * (F(61, 100) / 20000) ** 2 <= F(24, 10) * p10(10) and F(24, 10) * p10(10) + 2 * xi <= ze)
    ok("5.1 w_k", 2 * xi * 20000 <= om and F(1, 5) - 3 * xi > (F(1, 5) + xi) / 2 + om)
    ok("5.1 lambda", 20 * xi + 30 * ze + 3 * om <= lam)
    ok("5.3 III", F(1, 10) + T + F(3, 10) - xi > F(2, 5) + lam)
    g = F(201, 1000) * chi + F(101, 1000) * lam + rho / 5 + ze + 10 * xi
    ok("5.3 gamma", g < F(171, 100) * p10(7))
    ok("5.3 case1", 10 * g + chi + 10 * xi < T and 200 * (g + 2 * xi) < F(1, 1000))
    ok("5.3 case1b", 51 * (g + xi) < p10(5) and 101 * (g + 2 * xi) < 2 * p10(5))
    u = 10 * (ze + (lam + chi) * (F(1, 5) + 7 * xi))
    ok("5.3 case2", u < F(45, 10) * p10(7) and 5 * ze + u / 2 + rho + F(51, 100) * (lam + chi) < p10(6) < T)
    # Section 6
    t, p = F(1, 5) - 2 * p10(6), F(1, 5) - p10(6)
    s1, s2 = F(2, 5) + lam - t, F(2, 5) + lam - p
    ok("6 S", max(s1, s2) <= F(1, 5) + 3 * p10(6))
    ok("6 B", 1 - a - (s1 + s2) - chi >= F(1, 5) - 7 * p10(6))
    ok("6 CI", (t + p) * (F(1, 5) - xi) >= F(799, 10000))
    ok("6 theta", 1 - (F(1, 10) - chi) / (F(1, 5) + 9 * xi) <= F(5001, 10000))
    ok("6 E(C-Pi)", ze + (s1 - t) * (F(1, 5) + 7 * xi) <= 2 * p10(6))
    ok("6 E(C)", (F(1, 50) - 2 * p10(6)) / F(5001, 10000) >= F(399, 10000))
    ok("6 c", (F(1, 10) + p10(5)) / (F(1, 5) - xi) <= F(5001, 10000))
    ok("6 BI", F(1, 50) / F(5001, 10000) - 2 * xi * F(21, 100) >= F(399, 10000))
    ok("6 total", 2 * F(799, 10000) + 4 * F(399, 10000) + 2 * F(399, 10000) == F(3992, 10000) > F(2, 5) - F(1, 250))
    # Section 7
    sg = 421 * p10(8)
    ok("7.1 lower", (F(1, 50) - ze) / (F(1, 10) + T) >= F(1, 5) - 2 * T - 10 * ze and chi + 2 * T + 10 * ze <= sg)
    ok("7.1 Pi", lam + sg <= 43 * p10(7))
    ok("7.1 deficit", (F(1, 10) + T) * (F(3, 5) + e) - (F(1, 50) - ze) * (3 - 16 * chi - F(5, 2) * e) <= 13 * p10(7))
    ok("7.1 disc", (F(21, 2) * chi) ** 2 < 10 * (chi / 10 + 8 * chi**2))
    ok("7.2 factor", (F(1, 25) + xi + 3 * ze) / (1 - F(15, 10) * p10(5)) <= F(1, 25) + p10(6) and
       (sg + e + xi) <= F(15, 10) * p10(5) * (F(3, 10) + sg + e))
    ok("7.2 F", F(1, 25) + p10(6) - (F(1, 10) + T) / 10 - (F(3, 10) - sg) / 10 + om <= 2 * p10(6))
    ok("7.2 Mid", F(1, 10) + xi + om < F(1, 8) and F(1, 5) + 2 * T + 43 * p10(7) + 16 * p10(5) <= F(1, 5) + 2 * p10(4))
    D1 = 13 * p10(7)
    ok("7.3", F(202, 100) * (F(1, 10) + T - p10(5)) > 2 * (F(1, 10) + T) and D1 / F(19, 100) < p10(5))
    C0, D2 = F(3, 5) - 2 * sg, F(202, 100) * D1
    ok("7.4 masses", C0 >= F(5999, 10000) and C0 - F(1, 5) - 4 * D2 / F(5999, 10000) - 2 * p10(4) >= F(3997, 10000)
       and C0 - F(2, 5) - 4 * D2 * (1 / F(5999, 10000) + 1 / F(3997, 10000)) - 4 * p10(4) >= F(1994, 10000))
    ok("7.4 sum", D2 * (1 / F(5999, 10000) + 1 / F(3997, 10000) + 1 / F(1994, 10000)) < 25 * p10(6))
    # Section 8
    O1 = F(171, 100) * p10(5)
    ok("8.2 disjoint", F(2, 5) - F(1, 8) - 13 * xi > F(1, 5) + xi)
    ok("8.2 missing", 43 * p10(7) - T == 23 * p10(7) and 13 * p10(7) + F(31, 100) * 23 * p10(7) <= F(202, 100) * p10(6))
    ok("8.3 d", 25 * p10(6) - 6 * T == 13 * p10(6))
    ok("8.3 .27", F(2, 5) - e - 6 * xi - F(1, 8) - 7 * xi > F(27, 100))
    ok("8.3 1/50", F(1, 50) / (F(1, 10) + T) > F(1, 5) - 2 * T)
    ok("8.3 a0", F(65, 10) * p10(6) + 2 * T < O1)
    ok("8.3 a3", 13 * p10(6) + 2 * T + 2 * e + 15 * xi < O1)
    ok("8.1 atoms", F(1, 10) + O1 + 4 * xi <= F(101, 1000) and 4 * (2 * O1 + 6 * xi) + 25 * p10(6) <= F(17, 10) * p10(4))
    ok("8.1 dead", F(3, 40) - 7 * xi - 2 * xi > 2 * O1)
    ok("8.1 missing", F(202, 100) * p10(6) + 12 * xi * F(101, 1000) <= F(35, 10) * p10(6))

# ---------- Section 9 ----------
M = F(35, 10) * p10(6)
ok("9 step1", F(998, 2000) ** 2 / 100 > M and 2 * 2 / F(998, 10000) * M < F(141, 100) * p10(4))
ok("9 Lambda", 2 * (2 * p10(4) + F(141, 100) * p10(4)) <= 7 * p10(4) < F(1, 900))
nu = F(341, 100) * p10(4)
ok("9 indep", F(1, 500) ** 2 > M)
ok("9 star", F(5, 500) + nu < F(104, 10000) and 6 * F(896, 10000) >= F(45, 100))
ok("9 triangle", F(505, 10000) + F(4, 500) + nu < F(589, 10000) and 5 * F(411, 10000) + 3 * F(896, 10000) > F(45, 100))
ok("9 end", 20 * 15 + 2 * 300 == 900 and (F(45, 100) - F(3, 10)) * 300 == 45)
ok("9 remark", (1 - 900 * 7 * p10(4)) / 600 > F(1, 1700))
pairs = [frozenset((i, j)) for i in range(5) for j in range(i + 1, 5)]
adj = lambda x, y: not (x & y)
from itertools import combinations
for m in range(11):
    for S in combinations(pairs, m):
        if all(not adj(x, y) for x, y in combinations(S, 2)):
            star = any(all(k in x for x in S) for k in range(5))
            ok("9 independent sets", star or len(frozenset().union(*S)) == 3)

print(f"{count} checks, {len(bad)} failures")
for b in bad:
    print("FAILED:", b)
sys.exit(bool(bad))
