"""Exhaustive n=6 check of a specified X strategy. No minimax assumption about X."""
from memory_limit import install, CAP
from itertools import permutations, combinations
from collections import Counter
from functools import lru_cache
from math import factorial, comb

R = tuple(range(6))
ID = R
ALL = (1 << 36) - 1
CELL = tuple(1 << i for i in range(36))
def cell(i,j):
    return CELL[6*i+j]

def board(p):
    return sum(cell(i,j) for i,j in enumerate(p))

P = list(permutations(R))
WINS = {board(p) for p in P}
OPEN = sum(cell(i,i) for i in range(4))
H = sum(cell(i,j) for i in (4,5) for j in (4,5))
FIVE = {line ^ z:z for line in WINS for z in CELL if line & z}
assert len(WINS) == 720 and len(FIVE) == 4320

def bits(m):
    while m:
        a = m & -m
        yield a
        m ^= a

def winning_replies(o):
    # O has at most 6 stones before its final move. Any first win uses
    # a 5-subset and the new stone. Check every possible 5-subset.
    assert o not in WINS and 4 <= o.bit_count() <= 6
    if o.bit_count()==4:
        return 0
    if o.bit_count()==5:
        return FIVE.get(o,0)
    result = 0
    for z in bits(o):
        result |= FIVE.get(o^z,0)
    return result

def perm_of_bits(m):
    assert m in WINS
    return tuple((bit.bit_length()-1)%6 for bit in bits(m))

def swap(p,i,j):
    q=list(p)
    q[i],q[j]=p[j],p[i]
    return tuple(q)

def cycle_type(p,q):
    # Column relabeling by p inverse, then simultaneous row/column relabeling.
    inv = [0]*6
    for i,j in enumerate(p):
        inv[j]=i
    seen=0
    lens=[]
    for k in R:
        if seen >> k & 1:
            continue
        m=0
        while not (seen >> k & 1):
            seen |= 1 << k
            k=inv[q[k]]
            m+=1
        lens.append(m)
    return tuple(sorted(lens))

def classes():
    # Enumerate all distinct unordered pairs. Each class has a representative (ID,q).
    counts=Counter(cycle_type(p,q) for p,q in combinations(P,2))
    reps={}
    for q in P[1:]:
        reps.setdefault(cycle_type(ID,q),q)
    assert set(reps)==set(counts) and len(reps)==10
    for shape,num in counts.items():
        z=1
        for length,mult in Counter(shape).items():
            z *= length**mult * factorial(mult)
        assert num == 720*(720//z)//2
    assert sum(counts.values())==comb(720,2)
    return counts,reps

def select(F):
    # Choose a free diagonal, using both orientations whenever possible.
    match=F in MATCH4
    used=F & ~sum(cell(i,j) for i in range(4) for j in range(4))
    single=match and used.bit_count()==1 and not F&H
    for p in (ID,swap(ID,4,5)):
        if F & board(p):
            continue
        directions=[]
        for b in (4,5):
            d=p[b]
            col=any(F & cell(i,d) for i in R)
            row=any(F & cell(b,j) for j in R)
            if match and used and not (col or row):
                continue
            plan=1 if col or not row else 2
            domain=R if single else range(4)
            live=[i for i in domain if i!=b and not F & (cell(i,d)|cell(b,p[i]))]
            pairs=[]
            for r,s in permutations(live,2):
                cross=cell(r,p[s]) if plan==1 else cell(s,p[r])
                if not F & cross:
                    pairs.append((r,s))
            directions.append((b,d,plan,live,pairs))
        if len(directions)==(1 if single else 2):
            z=4-used.bit_count()
            assert sum(len(t[3]) for t in directions)>=(4 if single else 4+z)
            assert sum(len(t[4]) for t in directions)>=4
            return p,directions
    raise AssertionError('No legal diagonal')

MATCH4 = {sum(cell(i,j) for i,j in zip(rows,cols))
          for rows in combinations(R,4) for cols in permutations(R,4)}

@lru_cache(None)
def moves(p,b,d,plan,r,s):
    # After X's corner move, each tuple consists of an X cell and its
    # immediate completing cell. The last two are alternative X finishes.
    e=9-b
    a=cell(b,p[r])
    u=cell(r,d)
    v=cell(s,d)
    w=cell(b,p[s])
    cross=cell(r,p[s]) if plan==1 else cell(s,p[r])
    if plan==2:
        a,u,v,w = u,a,w,v
    x5=OPEN|cell(e,p[e])
    x6=x5|a
    x7=x6|v
    # Explicit final transversals. Only remove old marks at the rows being reassigned.
    rr,ss=cell(r,p[r]),cell(s,p[s])
    wins=(x5|cell(b,d), (x6|u)^rr, (x7|w)^a^ss, (x7|cross)^rr^ss)
    endings=tuple(perm_of_bits(t) for t in wins)
    assert endings[:3]==(p,swap(p,b,r),swap(p,b,s))
    assert sum(i!=j for i,j in zip(p,endings[3]))==3
    return (cell(e,p[e]),cell(b,d),a,u,v,w,cross),endings

def replay(F, action, wins):
    corner,block1,a,block2,v,short,long=action
    x,o=OPEN,F
    for t,(move,threat) in enumerate(((corner,block1),(a,block2),(v,short))):
        assert not (x|o)&move
        x |= move
        free=ALL ^ (x|o)
        assert free & threat and (x|threat) & wins[t]==wins[t]
        assert not (free & winning_replies(o))
        if t==2:
            assert free & long and short!=long and (x|long) & wins[3]==wins[3]
        # Exhaust O replies. Deviations end immediately, blocks continue.
        for reply in bits(free):
            if t==2:
                end=long if reply==short else short
                assert (free ^ reply) & end
            elif reply!=threat:
                assert (free ^ reply) & threat
        o |= threat

def endpoints():
    # Index normalized O sets by verified plans. A pattern is forbidden
    # precisely when its bit mask excludes a proposed ending of that plan.
    policy={}
    avoid=Counter()
    plan_ids={}
    hist=Counter()
    for Ftuple in combinations(bits(ALL ^ OPEN),4):
        F=sum(Ftuple)
        if (F&H).bit_count()>1:
            continue
        p,directions=select(F)
        hist['single' if len(directions)==1 else 'double']+=1
        if F in MATCH4 and not F & ~sum(cell(i,j) for i in range(4) for j in range(4)):
            hist['interior_matching']+=1
        triples=set()
        options=0
        for b,d,plan,live,pairs in directions:
            for r,s in pairs:
                key=(p,b,d,plan,r,s)
                action,patterns=moves(*key)
                replay(F,action,tuple(map(board,patterns)))
                assert patterns[3] not in triples
                triples.add(patterns[3])
                tag=1<<plan_ids.setdefault(key,len(plan_ids))
                options |= tag
                for pattern in patterns:
                    avoid[pattern] |= tag
        assert len(triples)>=4
        policy[F]=options
        hist['checked_plans']+=len(triples)
    assert len(policy)==comb(28,4)+4*comb(28,3)==33579
    print('Normalized endgames:',len(policy),dict(hist))
    print('O continuation lines checked across plans:',73*hist['checked_plans'])
    return policy,avoid


def unsafe_list(L):
    # Directly count the actual Hamming distances. At n=6, j=2 and H=4.
    unsafe=[]
    for p in P:
        dist=Counter(sum(i!=j for i,j in zip(t,p)) for t in L)
        if dist[0] or 4*dist[2]+dist[3]>=4:
            unsafe.append(p)
    assert 4*len(unsafe)<=104*len(L) and len(unsafe)<144
    return unsafe

@lru_cache(maxsize=8192)
def normalize(x,L):
    # Label claimed X pairs by 0..3 in row order. Unused lines are 4,5.
    pairs=[divmod(z.bit_length()-1,6) for z in bits(x)]
    rows,cols=map(list,zip(*pairs))
    rows += [i for i in R if i not in rows]
    cols += [j for j in R if j not in cols]
    assert sorted(rows)==sorted(cols)==list(R)
    cmap = [cols.index(j) for j in R]
    labels = tuple(cell(rows.index(i),cmap[j]) for i in R for j in R)
    assert sum(labels[z.bit_length()-1] for z in bits(x))==OPEN
    mapped=tuple(tuple(cmap[t[i]] for i in rows) for t in L)
    return labels,mapped

def openings(L,policy,avoid):
    # No pruning on O turns. Only X's tie-breaking is deterministic.
    unsafe=unsafe_list(L)
    @lru_cache(maxsize=8192)
    def final_data(x):
        labels,mapped=normalize(x,L)
        forbidden=0
        for p in mapped:
            forbidden |= avoid[p]
        return labels,forbidden
    def walk(rows,cols,x,o,active):
        k=6-len(rows)
        intrusion=[i for i in rows for j in cols if cell(i,j)&o]
        assert len(intrusion)<=1
        row=intrusion[0] if intrusion else rows[0]
        options=[j for j in cols if not cell(row,j)&o]
        assert len(options)>= (6 if k==0 else 5-k)
        col=min(options,key=lambda j:sum(t[row]==j for t in active))
        assert not cell(row,col)&(x|o)
        x |= cell(row,col)
        nxt=[t for t in active if t[row]==col]
        assert len(nxt)<factorial(4-k)
        ans=0
        if k==3:
            assert not nxt
            labels,forbidden=final_data(x)
            base=sum(labels[b.bit_length()-1] for b in bits(o))
            assert not base & (OPEN|H)
            for z in bits(ALL ^ (base|OPEN)):
                assert policy[base|z] & ~forbidden
                ans+=1
        else:
            rr=[i for i in rows if i!=row]
            cc=[j for j in cols if j!=col]
            for z in bits(ALL ^ (x|o)):
                ans += walk(rr,cc,x,o|z,nxt)
        return ans
    n=walk(R,R,0,0,unsafe)
    assert n==35*33*31*29
    return n

def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    peak=install()
    print('Memory limit in bytes:',CAP)
    counts,reps=classes()
    policy,avoid=endpoints()
    seen=0
    for shape,q in sorted(reps.items()):
        n=openings((ID,q),policy,avoid)
        print('Cycle type',shape,'unordered pairs',counts[shape],'opening histories',n,flush=True)
        seen+=n
    print('Deletion pairs classified:',sum(counts.values()))
    print('Representatives:',len(reps),'O histories checked through turn 4:',seen)
    print('Peak memory in MiB:',round(peak()/2**20,2))
    assert 0<peak()<CAP

if __name__=='__main__':
    main()
