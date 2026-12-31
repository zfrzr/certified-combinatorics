# short_rulers.py DIR [K:LIMIT ..]: writes DIR/algK, short rulers with K marks and length at most LIMIT, one per line, mirror images included.
# Default 16:216 17:236 18:256 19:272. For k = 17 to 19 we used 18:300 19:335 20:345 21:376.
# They are windows of consecutive marks of all multiples of the Singer, Bose and Ruzsa sets for q = 17, 19, 23, with up to 3 inner marks left out.
import sys
from itertools import combinations,product
from math import gcd
def poly_field(p,d):  # GF(p^d) as a primitive element's powers; returns list of coefficient tuples
    N=p**d-1;fs=[q for q in range(2,N+1) if N%q==0 and all(q%r for r in range(2,int(q**.5)+1))]
    def mul(a,b,m):
        r=[0]*(2*d-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): r[i+j]=(r[i+j]+x*y)%p
        for i in range(2*d-2,d-1,-1):
            c=r[i]
            for j in range(d): r[i-d+j]=(r[i-d+j]-c*m[j])%p
        return r[:d]
    def pw(e,m):
        r=[1]+[0]*(d-1);b=([0,1]+[0]*(d-2))[:d]
        while e:
            if e&1:r=mul(r,b,m)
            b=mul(b,b,m);e>>=1
        return r
    one=[1]+[0]*(d-1)
    for m in product(range(p),repeat=d):
        if m[0] and pw(N,m)==one and all(pw(N//f,m)!=one for f in fs):
            x=one;o=[]
            for i in range(N):
                o.append(tuple(x));x=mul(x,([0,1]+[0]*(d-2))[:d],m)
            return o
S=[]
for q in (17,19,23):
    f=poly_field(q,3);v=q*q+q+1;S.append((v,sorted({i%v for i,x in enumerate(f) if x[2]==0})))
    f=poly_field(q,2);v=q*q-1;S.append((v,sorted(i for i,x in enumerate(f) if x[1]==1)))
    g=next(g for g in range(2,q) if len({pow(g,i,q) for i in range(q-1)})==q-1);v=q*(q-1);S.append((v,sorted((q*i+(q-1)*(q-pow(g,i,q)))%v for i in range(1,q))))
LIM={int(a.split(':')[0]):int(a.split(':')[1]) for a in sys.argv[2:]} or {16:216,17:236,18:256,19:272};out={K:set() for K in LIM}
for v,D in S:
    for m in range(1,v):
        if gcd(m,v)>1:continue
        E=sorted(m*x%v for x in D);k=len(E);E2=E+[x+v for x in E]
        for K in out:
            for e in range(0,4):
                if K+e>k:continue
                for i in range(k):
                    if E2[i+K+e-1]-E2[i]<=LIM[K]:
                        z=[x-E2[i] for x in E2[i:i+K+e]]
                        for d in combinations(range(1,K+e-1),e):out[K].add(tuple(x for j,x in enumerate(z) if j not in d))
for K in out:
    L=sorted(out[K],key=lambda r:r[-1]);print(K,len(L),[sum(r[-1]<=b for r in L) for b in range(200,385,10)]);open(f'{sys.argv[1]}/alg{K}','w').write(''.join(' '.join(map(str,r))+'\n' for r in L))
