# short_rulers2.py DIR K:LIMIT ..: like short_rulers.py, for more marks: Singer and Bose sets for q = 17, 19, 23, 25, 27, 29, 31, 32, 37 and Ruzsa sets for
# the primes among them. Writes DIR/algK, one ruler per line, mirror images included. For k = 21 and 22 we used 21:395 22:425 23:470 24:500.
import sys
from itertools import combinations, product
from math import gcd

def prime_factors(n):
    fs, d = [], 2
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        fs.append(n)
    return fs

def gf_tables(p, a):
    """Build (q, add, sub, mul) tables for GF(p^a) on 0..q-1 with 0=zero, 1=one."""
    q = p ** a
    if a == 1:
        add = [[(x + y) % p for y in range(p)] for x in range(p)]
        sub = [[(x - y) % p for y in range(p)] for x in range(p)]
        mul = [[(x * y) % p for y in range(p)] for x in range(p)]
        return q, add, sub, mul
    N, fs = q - 1, prime_factors(q - 1)
    def pmul(u, v, c):
        r = [0] * (2 * a - 1)
        for i, x in enumerate(u):
            if x:
                for j, y in enumerate(v):
                    r[i + j] = (r[i + j] + x * y) % p
        for i in range(2 * a - 2, a - 1, -1):
            k = r[i]
            if k:
                for j in range(a):
                    r[i - a + j] = (r[i - a + j] + k * c[j]) % p
        return r[:a]
    def ppow(e, c):
        r, b = [1] + [0] * (a - 1), [0, 1] + [0] * (a - 2)
        while e:
            if e & 1:
                r = pmul(r, b, c)
            b = pmul(b, b, c)
            e >>= 1
        return r
    one = [1] + [0] * (a - 1)
    c_prim = next(
        c for c in product(range(p), repeat=a)
        if c[0] and ppow(N, c) == one and all(ppow(N // f, c) != one for f in fs)
    )
    polys = [[(idx // (p ** k)) % p for k in range(a)] for idx in range(q)]
    to_int = {tuple(v): i for i, v in enumerate(polys)}
    add = [[to_int[tuple((polys[i][k] + polys[j][k]) % p for k in range(a))] for j in range(q)] for i in range(q)]
    sub = [[to_int[tuple((polys[i][k] - polys[j][k]) % p for k in range(a))] for j in range(q)] for i in range(q)]
    mul = [[to_int[tuple(pmul(polys[i], polys[j], c_prim))] for j in range(q)] for i in range(q)]
    return q, add, sub, mul

def prim_poly_ext(q, add, sub, mul, d):
    """Find c = (c0,..,c_{d-1}) such that t^d = sum c_j t^j is primitive over GF(q)."""
    N, fs = q ** d - 1, prime_factors(q ** d - 1)
    qfs = prime_factors(q - 1)
    def qpow(x, e):
        r = 1
        while e:
            if e & 1:
                r = mul[r][x]
            x = mul[x][x]
            e >>= 1
        return r
    prims_q = [x for x in range(1, q) if all(qpow(x, (q - 1) // f) != 1 for f in qfs)]
    # Norm of t is (-1)^(d-1) * c0, which must be primitive in GF(q)*
    c0_cand = [sub[0][g] for g in prims_q] if d == 2 else prims_q
    def emul(u, v, c):
        r = [0] * (2 * d - 1)
        for i in range(d):
            ui = u[i]
            if ui:
                mi = mul[ui]
                for j in range(d):
                    r[i + j] = add[r[i + j]][mi[v[j]]]
        for i in range(2 * d - 2, d - 1, -1):
            k = r[i]
            if k:
                mk = mul[k]
                for j in range(d):
                    r[i - d + j] = add[r[i - d + j]][mk[c[j]]]
        return r[:d]
    def epow(e, c):
        r, b = [1] + [0] * (d - 1), [0, 1] + [0] * (d - 2)
        while e:
            if e & 1:
                r = emul(r, b, c)
            b = emul(b, b, c)
            e >>= 1
        return r
    one = [1] + [0] * (d - 1)
    for c0 in c0_cand:
        for rest in product(range(q), repeat=d - 1):
            c = (c0,) + rest
            if epow(N, c) == one and all(epow(N // f, c) != one for f in fs):
                return c
    raise RuntimeError(f"no primitive poly for q={q}, d={d}")

def singer_set(q, add, sub, mul):
    c = prim_poly_ext(q, add, sub, mul, 3)
    v = q * q + q + 1
    x, D = [1, 0, 0], []
    for i in range(v):
        if x[2] == 0:
            D.append(i)
        x2 = x[2]
        x = [mul[x2][c[0]], add[x[0]][mul[x2][c[1]]], add[x[1]][mul[x2][c[2]]]]
    assert len(D) == q + 1 and len({(a - b) % v for a in D for b in D if a != b}) == v - 1
    return v, D

def bose_set(q, add, sub, mul):
    c = prim_poly_ext(q, add, sub, mul, 2)
    v = q * q - 1
    x, D = [1, 0], []
    for i in range(v):
        if x[1] == 1:
            D.append(i)
        x1 = x[1]
        x = [mul[x1][c[0]], add[x[0]][mul[x1][c[1]]]]
    assert len(D) == q and len({(a - b) % v for a in D for b in D if a != b}) == q * (q - 1)
    return v, D

def ruzsa_set(p):
    g = next(g for g in range(2, p) if len({pow(g, i, p) for i in range(p - 1)}) == p - 1)
    v = p * (p - 1)
    D = sorted((p * i + (p - 1) * (p - pow(g, i, p))) % v for i in range(1, p))
    assert len(D) == p - 1 and len({(a - b) % v for a in D for b in D if a != b}) == (p - 1) * (p - 2)
    return v, D

def orbit_mults(v, p, is_ruzsa):
    if is_ruzsa:
        # m1, m2 give translates iff m1 == m2 (mod p-1); pick m == r (mod p-1), m == 1 (mod p)
        return [(p * r + (p - 1) * (p - 1)) % v for r in range(1, p - 1) if gcd(r, p - 1) == 1]
    seen, res = set(), []
    for m in range(1, v):
        if gcd(m, v) > 1 or m in seen:
            continue
        res.append(m)
        x = m
        while x not in seen:
            seen.add(x)
            x = (x * p) % v
    return res

if __name__ == "__main__":
    outdir = sys.argv[1]
    LIM = {}
    for arg in sys.argv[2:]:
        k_s, l_s = arg.split(":")
        LIM[int(k_s)] = int(l_s)

    QP = [(17, 1), (19, 1), (23, 1), (5, 2), (3, 3), (29, 1), (31, 1), (2, 5), (37, 1)]
    families = []  # (v, D, p_char, is_ruzsa)
    for p, a in QP:
        q, add, sub, mul = gf_tables(p, a)
        v, D = singer_set(q, add, sub, mul)
        families.append((v, D, p, False))
        v, D = bose_set(q, add, sub, mul)
        families.append((v, D, p, False))
        if a == 1:
            v, D = ruzsa_set(p)
            families.append((v, D, p, True))

    out = {K: set() for K in LIM}
    for v, D, p, is_ruzsa in families:
        k_sz = len(D)
        for m in orbit_mults(v, p, is_ruzsa):
            E = sorted((m * x) % v for x in D)
            E2 = E + [x + v for x in E]
            for K, lim in LIM.items():
                for e in range(0, 4):
                    if K + e > k_sz:
                        continue
                    for i in range(k_sz):
                        if E2[i + K + e - 1] - E2[i] <= lim:
                            z = [x - E2[i] for x in E2[i : i + K + e]]
                            for d in combinations(range(1, K + e - 1), e):
                                out[K].add(tuple(x for j, x in enumerate(z) if j not in d))

    for K in sorted(out):
        L = sorted(out[K], key=lambda r: r[-1])
        b0 = max(220, (L[0][-1] // 10) * 10) if L else 220
        b1 = LIM[K] + 1
        print(K, len(L), [(b, sum(r[-1] <= b for r in L)) for b in range(b0, b1, 10)])
        with open(f"{outdir}/alg{K}", "w") as fp:
            fp.write("".join(" ".join(map(str, r)) + "\n" for r in L))
