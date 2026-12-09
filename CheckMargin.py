from math import isqrt
from fractions import Fraction
from collections import Counter
N=20000
spf=list(range(N+1))
for p in range(2,isqrt(N)+1):
    if spf[p]==p:
        for m in range(p*p,N+1,p):
            spf[m]=min(spf[m],p)
primes=[p for p in range(3,N,2) if spf[p]==p]
worst=Fraction(0)
tested=0
for n in range(502,N+1,2):
    if spf[n//2]==n//2:
        continue
    # For prime a not dividing n, no divisor prime of n-a divides n.
    # Only the least factor of a composite complement removes this a.
    loss=Counter()
    initial=0
    for a in primes:
        if 2*a>=n: break
        if n%a==0: continue
        initial+=1
        b=n-a
        if spf[b]!=b: loss[spf[b]]+=1
    live=initial
    cost=0
    num=den=1
    for d in primes:
        if d*d>n: break
        if n%d==0: continue
        excess=max(0,(d-1)*loss[d]-live)
        cost=(d-2)*cost+den*excess
        num*=d-2
        den*=d-1
        live-=loss[d]
    assert num*initial<=den*live+cost
    assert cost<num*initial,(n,cost,num*initial)
    tested+=1
    ratio=Fraction(cost,num*initial)
    if ratio>worst: worst,target=ratio,n
print(tested,target,worst,float(worst))
