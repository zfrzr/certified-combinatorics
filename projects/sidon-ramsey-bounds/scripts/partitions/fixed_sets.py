# fixed_sets.py DIR n K1+K2+.. CMAX: the choices of fixed classes for mirror.cpp, cheapest first: rulers DIR/algK1, DIR/algK2, .. placed on [n],
# disjoint together with their mirror images, total cost at most CMAX. The cost of a set is the sum over its points of weight minus mean weight.
import sys
n=int(sys.argv[2]);kinds=sys.argv[3].split('+');cmax=float(sys.argv[4])
U=[100,97,92,89,84,80,75,72,68,64,60,57,54,52,48,45,42,39,37,34,31,29,27,25,24,22,19,17,16,14,12,10,8,7,5,4,3,3,2,1,0,0]
w=[0]+[U[int(min(x-1,n-x)*40.0/((n-1)//2)+.5)] for x in range(1,n+1)];m=sum(w)/n
def P(K):
    o={}
    for l in open(f'{sys.argv[1]}/alg{K}'):
        r=list(map(int,l.split()))
        for t in range(1,n-r[-1]+1):
            s=tuple(a+t for a in r);q=tuple(sorted(n+1-x for x in s))
            if set(s)&set(q):continue
            o[min(s,q)]=sum(w[x]-m for x in s)
    return [(c,s,sum(1<<min(x,n+1-x) for x in s)) for s,c in o.items()]
L=[P(K) for K in kinds];cur=[(0,(),0)]
for i,l in enumerate(L):
    cur=[(c+d,S+(s,),b|e) for c,S,b in cur for d,s,e in l if not b&e and (i==0 or kinds[i]!=kinds[i-1] or S[-1]<s)]
cur=[z for z in cur if z[0]<=cmax];cur.sort()
for c,S,_ in cur:print(round(c),':',' / '.join(' '.join(map(str,s)) for s in S))
