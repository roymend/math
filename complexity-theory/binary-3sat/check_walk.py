"""Finite checks for the binary 3-SAT draft. Python 3.10+, standard library.

The proof uses T=2**14. The exhaustive incidence tests use T=2 so that
every actual lane of a small network can be enumerated. The constants
and inequalities are checked independently at the full proof parameters.
These are numerical and combinatorial tests, not a verification of a proof.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random


def constants():
    T = 1 << 14
    b = 2*T*T
    rho0 = F(87525,100000)
    H1 = F(1751,1000)
    assert 2*rho0 < H1
    assert F(7,8)*(1+F(3,T)) <= rho0
    assert F(2**62,64*T**3)/rho0 >= 2**14
    rho = (H1/2)/(1-F(1,2**14))
    assert rho < F(876,1000)
    for power in range(2,220):
        a, q = 2**power, 2**(power+1)
        U = b*b
        while (U-1)//(b-1) < q+1:
            U *= b
        K, n = U*q, T*U//(b*b)
        assert K <= 2**61*a*a
        assert a*K == n*8*a*a*T**3
    gamma = 4/(2*F(64,64+8))
    assert gamma == F(9,4) and 2*gamma*4/3 == 6
    refresh = 4+2*F(6005,1000)
    assert refresh == F(1601,100)
    cycle = refresh*F(876,1000)**22
    assert cycle**10 < F(1,4)
    assert (4*cycle**10)**256 < F(1,4)
    sharp = (refresh*rho**22)**10
    assert 4**13*sharp**12 < F(191,200)
    assert F(13,12)-F(27,25)==F(1,300)
    print("Sharp block coefficient <=", round(float(sharp),12),
          "  4^13 times its 12th power <=", round(float(4**13*sharp**12),12))
    assert 20*(2**22-1)*(128+64) < 2**34
    assert F(32,31)**87 < 16
    print("Exact inequalities passed at proof parameters.")
    print("One step <=", rho, " cycle <=", round(float(cycle),10),
          " block <=", round(float(cycle**10),10))


def gf8(a,b):
    p = 0
    while b:
        if b & 1:
            p ^= a
        b >>= 1
        a <<= 1
        if a & 8:
            a ^= 11  # x^3+x+1
    return p


def fields(x,u):
    # Nine projective directions for a two-dimensional vector over GF(8).
    v,w = divmod(u,8)
    s = v ^ gf8(x,w) if x < 8 else w
    return (s >> 2, (s >> 1) & 1, s & 1)


def incidence(seed, size, mode):
    rng = Random(seed)
    a, q, T, U, G = 4, 8, 2, 64, 2
    V = range(size)
    edges, adj = {}, defaultdict(list)
    for x,z in product(V, range(a)):
        step = (z//2+1 if mode == "parallel" else z+1)
        y = (x+step) % size
        assert x != y
        mask = tuple(rng.randrange(m) for m in (U,q,T,G))
        if mode == "zero":
            mask = (0,0,0,0)
        e = (x,z)
        edges[e] = (x,y,mask)
        adj[x].append(e)
        adj[y].append(e)
    for xs in adj.values():
        rng.shuffle(xs)
        assert len(xs)==q
    def other(e,x):
        v,w,_ = edges[e]
        assert x in (v,w)
        return v ^ w ^ x

    def sites(x,z,g,i,J,delta):
        e = adj[x][z]
        offset = edges[e][2][3]
        own = (x,J,g)
        move = (other(e,x),J^delta,g^offset)
        return (own,move) if i==0 else (move,own)

    fibers = [Counter(),Counter()]
    for x,u,z,j,g in product(V,range(U),range(q),range(T),range(G)):
        i,alpha,delta = fields(x,u)
        for h,y in enumerate(sites(x,z,g,i,j^alpha,delta)):
            fibers[h][y] += 1
    for row in fibers:
        assert len(row)==size*T*G and set(row.values())=={q*U}

    def reverse(key):
        e,x,z,g,i,k,I,J,d,b = key
        _,mz,_,mg = edges[e][2]
        return (e,other(e,x),z^mz,g^mg,k,i,J,I,b,d)

    def successor(key):
        e,x,z,g,i,k,I,J,d,b = key
        y = other(e,x)
        _,mz,_,mg = edges[e][2]
        f = adj[y][z^mz]
        return (f,y,adj[y].index(e),g^mg,k,i,J,J^b,I^J,d)

    def first(key):
        _,x,z,g,i,_,I,_,d,_ = key
        return sites(x,z,g,i,I,d)

    wire_count = Counter()
    for e,(x,y,(mu,mz,mj,mg)) in edges.items():
        for u,z,j,g in product(range(U),range(q),range(T),range(G)):
            i,alpha,d = fields(x,u)
            k,beta,b = fields(y,u^mu)
            key = (e,x,z,g,i,k,j^alpha,j^mj^beta,d,b)
            wire_count[key] += 1
    assert set(wire_count.values()) == {T*U//(2*T*T)**2}
    direct, mixed = [], set()
    for key,n in wire_count.items():
        inv = reverse(key)
        assert reverse(inv) == key
        if key[4]==key[5]:
            direct.append(key)
        else:
            mixed.update((key,inv))
    assert len(direct)*2==len(mixed)==len(wire_count)
    assert {successor(key) for key in mixed}==mixed

    usage = Counter()
    by_type = defaultdict(lambda: [Counter(),Counter()])
    all_count = Counter()
    equal_count = Counter()
    def slot(h,name,s,t):
        family = (h,name)
        all_count[family] += 1
        eq = s[1]==t[1]
        if eq:
            equal_count[family] += 1
            route = (s,(s[0],s[1]^1,s[2]),t)
        else:
            route = (s,t)
        for hop,(v,w) in enumerate(zip(route,route[1:])):
            assert v[:2]!=w[:2]
            counters = by_type[family,eq,hop]
            counters[0][v] += 1
            counters[1][w] += 1

    for key in direct:
        for h in (0,1):
            slot(h,("direct",key[4]),first(key)[h],first(reverse(key))[h])
    for key in mixed:
        nxt = successor(key)
        for f in (key,nxt):
            usage[min(f,reverse(f))] += 1
        idx = key[4]
        p0,p2 = first(key),first(reverse(key))
        p1,p3 = first(nxt),first(reverse(nxt))
        assert p0[idx]==p1[idx] and p2[idx]==p3[idx]
        assert p1[1-idx]==p2[1-idx]
        for h in (0,1):
            star = p0[h] if h==idx else p3[h]
            if h==idx:
                assert p0[h]==p1[h] and p2[h]==p3[h] and p0[h]==star
                slot(h,(idx,"12"),p1[h],p2[h])
                slot(h,(idx,"*3"),star,p3[h])
            else:
                assert p1[h]==p2[h] and star==p3[h]
                slot(h,(idx,"01"),p0[h],p1[h])
                slot(h,(idx,"23"),p2[h],p3[h])
                slot(h,(idx,"0*"),p0[h],star)
    assert set(usage.values())=={4} and 2*len(usage)==len(mixed)
    assert all(equal_count[t]*T == c for t,c in all_count.items())
    for src,dst in by_type.values():
        assert src==dst and len(src)==size*T*G and len(set(src.values()))==1
    print(f"Seed {seed}, {mode}, {size} bases: {sum(wire_count.values())} wires,",
          f"{len(mixed)} oriented mixed bundles, both layouts passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    constants()
    incidence(31,9,"simple")
    incidence(42,5,"parallel")
    incidence(12,9,"zero")
