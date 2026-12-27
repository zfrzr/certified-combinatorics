import itertools, math, subprocess
U = [100,97,92,89,84,80,75,72,68,64,60,57,54,52,48,45,42,39,37,34,31,29,27,25,24,22,19,17,16,14,12,10,8,7,5,4,3,3,2,1,0,0]
for n, K, C in ((30, 6, 250), (33, 6, 300), (27, 5, 400)):
    half = (n - 1) // 2; w = {x: U[math.floor(min(x - 1, n - x) * 40.0 / half + 0.5)] for x in range(1, n + 1)}; L = []; H = {}
    for c in itertools.combinations(range(1, n + 1), K):
        d = [b - a for a, b in itertools.combinations(c, 2)]
        if len(set(d)) == len(d): q = sum(w[x] for x in c); H[q] = H.get(q, 0) + 1; L.append((q, c)) if q <= C else None
    open("b.txt", "w").write("%d %d 0 %d %d\n" % (n, K, C, len(L)) + "".join("%d %s\n" % (q, " ".join(map(str, c))) for q, c in L))
    a = subprocess.run(["./listsums", "b.txt"], capture_output=True, text=True); r = subprocess.run(["./rulcheck3", str(K), str(n - 1), "3", "sets", str(n), str(C), "b.out"], capture_output=True, text=True)
    P = open("b.out").read().split("\n"); low = [l for l in P if l and int(l.split()[0]) <= C]; hist = {int(l.split()[0]): int(l.split()[1]) for l in P if l}
    print("[%d], %d points: %d Sidon sets, %d of cost <= %d; %s; sums equal: %s; counts by cost equal: %s" % (n, K, sum(H.values()), len(L), C, a.stderr.strip().split(": ")[-1], low == a.stdout.strip().split("\n"), hist == H))
    bad = open("b.txt").read().split("\n"); bad[5] = bad[6]; open("b.txt", "w").write("\n".join(bad)); a = subprocess.run(["./listsums", "b.txt"], capture_output=True, text=True); print("   one set replaced by another: sums equal:", low == a.stdout.strip().split("\n"))
