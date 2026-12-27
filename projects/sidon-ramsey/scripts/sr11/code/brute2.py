import itertools, subprocess
for K, L in ((4, 24), (5, 24), (6, 26), (7, 28)):
    B = {}
    for c in itertools.combinations(range(1, L + 1), K - 1):
        m = (0,) + c; d = [b - a for a, b in itertools.combinations(m, 2)]
        if len(set(d)) == len(d): B[m[-1]] = B.get(m[-1], 0) + 1
    o = subprocess.run(["./rulcheck2", str(K), str(L), "2", "count"], capture_output=True, text=True).stdout.split("\n"); P = {int(l.split()[0]): int(l.split()[1]) for l in o if l and l[0] != "#"}
    print(K, L, "brute force", sum(B.values()), "program", sum(P.values()), "equal at every length:", B == P)
