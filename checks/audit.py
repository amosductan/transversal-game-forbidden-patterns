"""Independent endpoint test by relabeling, with an exact local obstruction cost.
No imports from six.py. Python 3.11+. Run with assertions enabled.
"""
from itertools import combinations, permutations, product
from math import comb, factorial
from collections import Counter
from memory_limit import CAP, install


def parameters(n,j):
    N=n-2
    assert n>=5 and 1<=j<N-1
    H=min(2*j*(N-j-1),2*j*N-j*(j+1)-(N-1))
    cost=H+2*j*comb(n,2)+2*comb(n,3)
    rhs=n*factorial(N)*H
    cap=(rhs-1)//cost
    assert H>0 and cost*cap<rhs<=cost*(cap+1)
    return cap,H,cost,rhs


def old_result(n):
    N=n-2
    best=0
    for a,b,c in combinations(range(3,n),3):
        ends=(2,a,b,c,n)
        vals=[factorial(y-1)//factorial(x-1) for x,y in zip(ends,ends[1:])]
        best=max(best,min(vals))
    return best-1 if N>=4 else None


def family(n):
    # Fix X's matching to be the leading diagonal of size n-2.
    # Generate every legal O set holding at most one cell of the last square.
    N=n-2
    old=list(range(N))
    new=[N,N+1]
    pool=[(i,j) for i,j in product(range(n),repeat=2) if min(i,j)<N and i!=j]
    square=list(product(new,repeat=2))
    for rows in combinations(pool,N):
        yield rows
    for rows in combinations(pool,N-1):
        for z in square:
            yield rows+(z,)


def orbits(n):
    # Same permutation on old rows and columns. New rows and new columns
    # are separately interchangeable. These preserve the X position.
    N=n-2
    last=(N,N+1)
    relabel=[(p+a,p+b) for p in permutations(range(N))
             for a in permutations(last) for b in permutations(last)]
    def key(F):
        return sum(1 << (i*n+j) for i,j in F)
    seen=set()
    count=0
    for F in family(n):
        count+=1
        if key(F) in seen:
            continue
        size=len(seen)
        for r,c in relabel:
            seen.add(key((r[i],c[j]) for i,j in F))
        yield set(F),len(seen)-size
    m=n*n-N-4
    assert len(seen)==count==comb(m,N)+4*comb(m,N-1)


def obstruction(n,F,j):
    N=n-2
    old=set(range(N))
    U={N,N+1}
    rows={x for x,y in F}
    cols={y for x,y in F}
    match=len(rows)==len(cols)==N
    border={(x,y) for x,y in F if x in U or y in U}
    single=match and len(border)==1 and not (F & set(product(U,U)))
    valid=[]
    for diag in permutations(sorted(U)):
        p=tuple(range(N))+diag
        if any((i,p[i]) in F for i in U):
            continue
        orientations=[]
        for b in U:
            d=p[b]
            if match and border and b not in rows and d not in cols:
                continue
            e=next(iter(U-{b}))
            # old rows only in the two-orientation calculation
            eligible=old|{e} if single else old
            live={i for i in eligible if (i,d) not in F and (b,p[i]) not in F}
            plan1=(d in cols or b not in rows)
            cycles={}
            for r,s in permutations(live,2):
                cross=(r,p[s]) if plan1 else (s,p[r])
                if cross in F:
                    continue
                q=list(p)
                if plan1:
                    q[b],q[r],q[s]=p[r],p[s],p[b]
                else:
                    q[b],q[r],q[s]=p[s],p[b],p[r]
                assert set(q)==set(range(n)) and tuple(q) not in cycles
                cycles[tuple(q)]={(b,r),(b,s)}
            orientations.append((live,b,cycles))
        if len(orientations)!=(1 if single else 2):
            continue
        # Skip subset sizes whose swaps alone cost at least the incumbent. Every surviving
        # ordered pair needs its own forbidden three-cycle to stop the plan.
        swaps=set()
        triples=set()
        total=0
        for live,b,cycles in orientations:
            sw=[(b,i) for i in live]
            un={frozenset(x) for x in sw}
            assert swaps.isdisjoint(un) and triples.isdisjoint(cycles)
            swaps |= un
            triples.update(cycles)
            price=len(cycles)
            for size in range(1,len(sw)+1):
                if 2*j*size>=price:
                    break
                for cut in combinations(sw,size):
                    cost=2*j*size+sum(hit.isdisjoint(cut) for hit in cycles.values())
                    price=min(price,cost)
            total+=price
        valid.append(total)
    assert valid
    # Choose the worst diagonal among those allowed by the rule.
    return min(valid),single


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    peak=install()
    print("n j H cost rhs cap share(%) Theorem6")
    for n in range(5,16):
        j=n//3
        cap,H,cost,rhs=parameters(n,j)
        print(n,j,H,cost,rhs,cap,round(cap/factorial(n)*100,6),old_result(n))
    for n in (5,6,7):
        checked=Counter()
        groups=0
        hist=Counter()
        for F,size in orbits(n):
            groups+=1
            for j in range(1,n-3):
                score,single=obstruction(n,F,j)
                assert score>=parameters(n,j)[1],(n,F,j,score)
                hist[j]=min(hist.get(j,score),score)
            checked[single]+=size
        print("side",n,"classes",groups,"positions",sum(checked.values()),
              "single",checked[True],"minimum scores by j",dict(hist),flush=True)
    print("Peak memory MiB:",round(peak()/2**20,2))
    assert 0<peak()<CAP

if __name__=='__main__':
    main()
