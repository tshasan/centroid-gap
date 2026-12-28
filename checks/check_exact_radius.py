"""Exact-arithmetic check of the Lean instance of `Stopping.price_of_certainty_exact`.

Builds `DD` (list 0 on the u-axis, lists j on 2 e_j) and every adversarial `DavE j`
with Fractions for k = 3..12 and checks: exact means, attained radii, Voronoi
membership, distinctness, the unique nearest neighbour, and the top-(k-1) gap used by
`price_of_certainty_exact_top`.  Also prints the m = 2 counterexample to instance
optimality with exact radii and the counterexample to the cap bound without the
angle hypothesis.  Runs in under a second.
"""
from fractions import Fraction as F
import itertools, random

def ax(k, i, v): 
    x=[F(0)]*k; x[i]=F(v); return x
def add(a,b): return [p+q for p,q in zip(a,b)]
def sub(a,b): return [p-q for p,q in zip(a,b)]
def sc(a,s): return [p*s for p in a]
def n2(a): return sum(p*p for p in a)
def mean(L): 
    s=[F(0)]*len(L[0])
    for p in L: s=add(s,p)
    return sc(s,F(1,len(L)))

def centroid(k,j): return [F(0)]*k if j==0 else ax(k,j,2)
def rho0(k): return sum(F(11,10)+F(s,100*k) for s in range(1,k))
def list0(k): return [ax(k,0,-rho0(k))]+[ax(k,0,F(11,10)+F(t,100*k)) for t in range(1,k)]
def deltaD(k,t): return F(0) if t==0 else (F(t)-F(k,2))/(100*k)
def listJ(k,j,distinct):
    out=[ax(k,j,F(301,100))]
    for t in range(1,k):
        p=ax(k,j,2-F(101,100)/(k-1))
        if distinct: p[0]+=deltaD(k,t)
        out.append(p)
    return out
def delta2(k,t):  # slots 2..k-1, sums to zero
    return (F(t)-F(k+1,2))/(100*k)
def advJ(k,j,distinct):
    out=[ax(k,j,F(101,100)), ax(k,j,F(301,100))]
    for t in range(2,k):
        p=ax(k,j,2-F(2,100)/(k-2))
        if distinct: p[0]+=delta2(k,t)
        out.append(p)
    return out
def rhoD(k,j): return rho0(k) if j==0 else F(101,100)

def check_db(k,D,label):
    C=[centroid(k,j) for j in range(k)]
    for j,L in enumerate(D):
        assert len(L)==k
        assert mean(L)==C[j], (label,j)
        d=[n2(sub(p,C[j])) for p in L]
        assert max(d)==rhoD(k,j)**2, (label,j,'radius not attained/exceeded')
        for p in L:
            dj=n2(sub(p,C[j]))
            assert all(dj<=n2(sub(p,C[i])) for i in range(k)), (label,j,'voronoi')
    return True

def nn_lists(k,D):
    best=min(n2(p) for L in D for p in L)
    return [(j,t) for j,L in enumerate(D) for t,p in enumerate(L) if n2(p)==best]

for k in range(3,13):
    for distinct in (False,True):
        D=[list0(k)]+[listJ(k,j,distinct) for j in range(1,k)]
        check_db(k,D,'D')
        assert nn_lists(k,D)==[(0,1)]
        if distinct:
            pts=[tuple(p) for L in D for p in L]; assert len(set(pts))==k*k
        for j in range(1,k):
            Dav=[L if i!=j else advJ(k,j,distinct) for i,L in enumerate(D)]
            check_db(k,Dav,'Dav')
            assert nn_lists(k,Dav)==[(j,0)]
            if distinct:
                pts=[tuple(p) for L in Dav for p in L]; assert len(set(pts))==k*k, (k,j)
            # top-n extension: for n<=k-1, true top-n of Dav contains (j,0)
        # top-n of D lies in list 0 for n <= k-1
        order=sorted(((n2(p),j,t) for j,L in enumerate(D) for t,p in enumerate(L)))
        assert all(order[i][1]==0 for i in range(k-1)), k
        assert order[k-2][0] < order[k-1][0]  # strict gap after k-1 list-0 points
print("attained-radius adversary: k=3..12, plain and distinct: means, exact radii, Voronoi, distinctness, unique NN OK")

# m = 2 counterexample to instance optimality with exact radius:
# list {x, 2c-x} with mean c and attained radius rho forces ||x-c|| = rho.
c=[F(0),F(0)]; rho=F(1); q=c
x=[F(1),F(0)]; L=[x,sub(sc(c,2),x)]
assert mean(L)==c and all(n2(sub(p,c))==rho**2 for p in L)
print("m=2: every point of a 2-list with exact radius rho is ON the sphere; ball LB at q=c is 0, true LB is rho")

# general m>=3 ball-only construction: x anywhere in ball, z = c - rho*xhat, b = c + (rho-r)*xhat
random.seed(1)
for _ in range(2000):
    m=random.randint(3,7)
    r=F(random.randint(0,20),20); rho=F(1)
    xhat=[F(3,5),F(4,5)]
    c=[F(random.randint(-5,5)),F(random.randint(-5,5))]
    xx=add(c,sc(xhat,r)); z=sub(c,sc(xhat,rho))
    s=add(sub(xx,c),sub(z,c))
    b=sub(c,sc(s,F(1,m-2)))
    L=[xx,z]+[b]*(m-2)
    assert mean(L)==c
    ds=[n2(sub(p,c)) for p in L]
    assert max(ds)==rho**2
print("m>=3 ball-only exact-radius realization OK")

# hangle counterexample for Prop bounds(3)
import math
th=math.pi/3; a=1.0  # q=c, so <q,c>=1 > cos th
formula=a*math.cos(th)+math.sqrt(1-a*a)*math.sin(th)
print("cap formula without hangle at q=c:", formula, "but x=q in cap scores 1.0")
