#!/usr/bin/env python3
"""Checks the formulas of main.tex for one prime (default 5): python3 check.py 7
A numerical check is not a proof. The proofs are in main.tex.

A point is (z,x,y): z e1 + y e2 + x e3 in C_p^3, and x e1 + y e2 + z p e1 in C_{p^2} x C_p (with carry).
(A,B,C) is alpha1^A alpha2^B alpha3^C.  An affine map is (point, (A,B,C)).
"""
import sys
from itertools import product
from collections import Counter
import numpy as np

p = int(sys.argv[1]) if len(sys.argv) > 1 else 5
F = range(p); inv = lambda a: pow(a, -1, p); half = inv(2); tri = lambda x: x*(x-1)//2
sq = {x*x % p for x in F if x}; nu = next(x for x in F if x and x not in sq)
bads = []
def ok(c, msg):
    print("ok  " if c else "FAIL", msg)
    if not c: bads.append(msg)

def add(u, v, carry):
    return ((u[0]+v[0]+(carry and u[1]+v[1] >= p)) % p, (u[1]+v[1]) % p, (u[2]+v[2]) % p)
def act(L, v): return ((v[0]+L[0]*v[1]+L[2]*v[2]) % p, v[1], (v[2]+L[1]*v[1]) % p)
def pm(L, M): return ((L[0]+M[0]+L[2]*M[1]) % p, (L[1]+M[1]) % p, (L[2]+M[2]) % p)
def mul(g, h, carry): return (add(g[0], act(g[1], h[0]), carry), pm(g[1], h[1]))
def lam(q, x, y):
    a, b, c, s, t = q
    return ((a*x+s*y+b*(c-s)*tri(x)) % p, b*x % p, (c*x+t*y) % p)

def generate(gens, carry):
    one = ((0, 0, 0), (0, 0, 0)); S = {one}; new = [one]
    while new:
        nxt = []
        for g in new:
            for h in gens:
                k = mul(g, h, carry)
                if k not in S: S.add(k); nxt.append(k)
        new = nxt
        if len(S) > p**3: return None
    return S
def isreg(S): return S is not None and len(S) == p**3 and len({g[0] for g in S}) == p**3

params = [q for q in product(F, repeat=5) if q[1]*q[4] % p == 0]

# 1. The generators <z0, e1 X, e2 Y> give the group with the lambda of the main paper; type.
for carry, name in ((True, "C_{p^2} x C_p"), (False, "C_p^3")):
    good = True; test = params if p == 5 else params[::7]
    for q in test:
        a, b, c, s, t = q
        X = ((0, 1, 0), (a, b, c)); Y = ((0, 0, 1), (s, 0, t))
        S = generate([((1, 0, 0), (0, 0, 0)), X, Y], carry)
        good &= isreg(S) and all(g[1] == lam(q, g[0][1], g[0][2]) for g in S)
        good &= (mul(X, Y, carry) == mul(Y, X, carry)) == (c == s)
    ok(good, f"{name}: generators, lambda, abelian iff c=s")
    bad = [q for q in product(F, repeat=5) if q[1]*q[4] % p][:40]
    ok(all(not isreg(generate([((1,0,0),(0,0,0)), ((0,1,0),(a,b,c)), ((0,0,1),(s,0,t))], carry)) for a,b,c,s,t in bad), f"{name}: not regular if bt != 0")

# 2. Letters of the non-abelian group M: sigma = e1 a3^(-1/2), tau = e2 a1^(1/2)
sig = ((0, 1, 0), (0, 0, -half % p)); tau = ((0, 0, 1), (half, 0, 0)); z0 = ((1, 0, 0), (0, 0, 0))
for carry in (True, False):
    ok(mul(tau, sig, carry) == mul(z0, mul(sig, tau, carry), carry) and isreg(generate([sig, tau, z0], carry)), f"M is a regular subgroup, tau sigma = rho sigma tau (carry={carry})")
def toplus(q):   # <z0, sigma X, tau Y> in the letters of N+
    a, b, c, s, t = q
    return ((a-b*half) % p, b, (c-half) % p, (s+half) % p, t)
for carry in (True, False):
    good = True
    for q in params[::3]:
        a, b, c, s, t = q
        g = mul(sig, ((0,0,0), (a,b,c)), carry); h = mul(tau, ((0,0,0), (s,0,t)), carry)
        P = toplus(q)
        good &= g == ((0,1,0), P[:3]) and h == ((0,0,1), (P[3], 0, P[4]))
    ok(good, f"change of letters (carry={carry})")

# 3. Counts by |Theta(G)|, and by type
def order_theta(q):
    return len({lam(q, x, y) for x in F for y in F})   # in the letters of the type
def hist(delta0, w):
    H = Counter()
    for q in params:
        H[order_theta(q), "ab" if (q[2]-q[3]-delta0) % p == 0 else "non"] += w(q)
    return H
H = hist(0, lambda q: 1)
ok(H[1,"ab"] == 1 and H[p,"ab"] == (2*p+1)*(p-1) and H[p,"non"] == 2*(p-1)*p**2 and H[p*p,"ab"] == (2*p-1)*(p-1)*p and H[p*p,"non"] == (2*p-3)*(p-1)*p*p, "L12, L13: numbers for C_{p^2} x C_p")
H = hist(1, lambda q: 1)
ok(H[1,"non"] == 1 and H[p,"ab"] == 2*p*p and H[p,"non"] == 2*p**3-2*p*p-p-1 and H[p*p,"ab"] == (2*p-3)*p*p and H[p*p,"non"] == (2*p**3-5*p*p+3*p+1)*p, "L14, L15: numbers for M2")
wl = lambda q: p+1 if q[1] else 1       # the line of V/Z
H = hist(1, wl)
ok(H[1,"non"] == 1 and H[p,"ab"] == (p+1)*p*p and H[p,"non"] == p**4-p*p-p-1 and H[p*p,"ab"] == (p*p-2)*p*p and H[p*p,"non"] == (p**4-p**3-2*p*p+2*p+1)*p, "L16, L17: numbers for M1")
H = hist(0, wl); L = p*p+p+1
ok(H[p*p,"ab"]*L == (p**3-1)*(p*p+p-1)*p and H[p*p,"non"]*L == (p**3-1)*(p*p-2)*p*p, "L10: numbers for C_p^3, |Theta|=p^2")

# 4. Conjugation from the definition: alpha(z;x,y) = (e z + f1 x + f2 y ; l x + k y, m x + n y)
def conj(q, al, carry):
    """parameters of alpha G alpha^-1, or None if it is not in the family."""
    e, f1, f2, l, k, m, n = al
    d = inv((l*n-k*m) % p)
    def A(v): return ((e*v[0]+f1*v[1]+f2*v[2]) % p, (l*v[1]+k*v[2]) % p, (m*v[1]+n*v[2]) % p)
    def Ai(v):
        x = d*(n*v[1]-k*v[2]) % p; y = d*(-m*v[1]+l*v[2]) % p
        return (inv(e)*(v[0]-f1*x-f2*y) % p, x, y)
    out = []
    for u in ((0,1,0), (0,0,1)):
        w = Ai(u); La = lam(q, w[1], w[2])
        im = [A(act(La, Ai(v))) for v in ((0,1,0), (0,0,1))]   # images of e_x, e_y (linear part)
        if im[0][1] != 1 or im[1][1] != 0 or im[1][2] != 1: return None
        out.append((im[0][0], im[0][2], im[1][0]))
    if out[1][1]: return None
    r = out[0] + (out[1][0], out[1][2])
    return r if r[1]*r[4] % p == 0 else None
g = next(g for g in range(2, p) if len({pow(g, i, p) for i in range(p-1)}) == p-1)
def aut_gens(kind):
    base = [(1,1,0,1,0,0,1), (1,0,1,1,0,0,1), (1,0,0,1,0,1,1)]         # a1, a3, a2
    if kind == "A":  return base + [(g,0,0,g,0,0,1), (1,0,0,1,0,0,g)]   # C_{p^2} x C_p: e = l
    if kind == "M2": return base + [(g,0,0,g,0,0,1)]
    if kind == "V":  return base + [(g,0,0,1,0,0,1), (1,0,0,g,0,0,1), (1,0,0,1,0,0,g), (1,0,0,0,1,1,0)]
    if kind == "M1": return base + [(g,0,0,g,0,0,1), (g,0,0,1,0,0,g), (-1 % p,0,0,0,1,1,0)]
# For p-power e = l the map e1 -> l e1 of Z/p^2 has the same effect on the parameters as its class mod p.
def orbits(kind):
    par = {q: q for q in params}
    def find(q):
        while par[q] != q: par[q] = par[par[q]]; q = par[q]
        return q
    for q in params:
        for al in aut_gens(kind):
            r = conj(q, al, kind in ("A", "M2"))
            if r is not None: par[find(q)] = find(r)
    D = {}
    for q in params: D.setdefault(find(q), []).append(q)
    return find, D
F_ = {k: orbits(k) for k in ("A", "M2", "V", "M1")}
# C_p^3: abelian G with |G ∩ N| > p contain several lines; two classes can be joined by an automorphism moving <e1>.
def nT(q): return p**3 // order_theta(q)
cnt = {}
for k in F_:
    reps = list(F_[k][1])
    ab = [q for q in reps if q[2] == q[3]]; non = [q for q in reps if q[2] != q[3]]
    cnt[k] = (len(ab), len(non))
big = [q for q in F_["V"][1] if q[2] == q[3] and nT(q) == p*p]
ok(cnt["A"] == (9, 4*p+1), f"C_{{p^2}} x C_p: 9 and 4p+1 classes {cnt['A']}")
ok(cnt["M2"] == (4*p+1, (p-1)*(4*p+1)), f"M2: 4p+1 and (p-1)(4p+1) classes {cnt['M2']}")
ok(cnt["V"][0]-(len(big)-1) == 5 and cnt["V"][1] == 2*p+1, f"C_p^3: 5 and 2p+1 classes {cnt['V']}, |G∩N|=p^2 split in {len(big)} for the fixed line")
ok(cnt["M1"] == (2*p+1, (p-1)*(2*p+1)), f"M1, rho in G: 2p+1 and (p-1)(2p+1) classes {cnt['M1']}")
for k, m in (("M2", 4*p+1), ("M1", 2*p+1)):
    c = Counter((q[2]-q[3]) % p for q in F_[k][1]); ok(all(c[d] == m for d in F), f"{k}: {m} classes for every value of c-s")

# 5. Representatives of the tables in main.tex (letters of the type), each class once
def Mrep(k, L, label):
    f = F_[k][0]; S = [f(toplus(tuple(x % p for x in q))) for q in L]
    ab = [q for q in S if q[2] == q[3]]
    ok(len(set(S)) == len(S) == sum(cnt[k]), f"representatives {label}: {len(ab)}+{len(S)-len(ab)}")
def Nrep(k, L, label, tot):
    f = F_[k][0]; S = [f(tuple(x % p for x in q)) for q in L]
    ok(len(set(S)) == len(S) == tot, f"representatives {label}: {len(S)}")
def solveI(u, v):   # <u a1, v a3>: D = (B0^T)^-1, B0 = (u|v); returns (a,0,c,s,t)
    d = inv((u[0]*v[1]-u[1]*v[0]) % p)
    # u^T D = (1,0), v^T D = (0,1), D = (a c; s t)
    return tuple(x % p for x in (d*v[1], 0, -d*u[1], -d*v[0], d*u[0]))
def solveII(u2, v1, v2, d):  # <u2 e2 a1, (v1 e1+v2 e2) a2 a3^d>
    s = inv(u2); b = inv(v1); 
    # element over v = v1 e1 + v2 e2 has A=0: a v1 + s v2 + b(c-s) v1(v1-1)/2 = 0
    c = d*b % p
    a = -(s*v2 + b*(c-s)*tri(v1))*b
    return (a % p, b, c, s, 0)
E = (1, nu)
A1 = [(0,0,0,0,0), (1,0,0,0,0), (0,1,0,0,0), (0,0,0,0,1),
      (0,0,1,0,0), (0,1,1,0,0), (0,nu,1,0,0), (0,0,0,1,0), (0,0,0,1,1)]
A2 = [solveI((0,1),(1,0))] + [solveI((1,0),(0,s)) for s in E] + [solveII(1,s,0,s) for s in E]
A2 += [solveI((0,1),(t,0)) for t in range(2,p-1)] + [solveI((0,1),(-1,t)) for t in (0,1)]
A2 += [solveI((1,0),(t,s)) for t in range(1,(p-1)//2+1) for s in E] + [solveII(1,s,0,s*t) for s in E for t in F if t != 1]
Nrep("A", A1+A2, "thesis L12, L13", 4*p+10)
V = [(0,0,0,0,0), (0,1,0,0,0), (0,0,1,0,0), (0,1,1,0,0)] + [solveI((1,0),(0,s)) for s in E] + [solveII(1,1,0,1)]
V += [solveI((1,0),(1,s)) for s in range(1,p)] + [solveI((0,1),(-1,0))] + [solveII(1,1,0,d) for d in F if d != 1]
f = F_["V"][0]; cov = {f(q) for q in V}; miss = [q for q in F_["V"][1] if q not in cov]
ok(len(V) == len(cov) == 2*p+6 and len(miss) == 1 and all(q[2]==q[3] and nT(q)==p*p for q in miss), f"C_p^3 representatives {len(V)}, and one class that is joined to another by moving the line")
# M2, M1 in the letters of M, from the uniform list
def ulist2(d): return [(0,b,(S+d)*half,(S-d)*half,0) for S in F for b in E] + [(a,0,d*half,-d*half,1) for a in F] + [(0,0,(S+d)*half,(S-d)*half,0) for S in F] + [(1,0,d*half,-d*half,0)]
def ulist1(d): return [(0,1,(S+d)*half,(S-d)*half,0) for S in F] + [(1,0,d*half,-d*half,w) for w in F] + [(0,0,d*half,-d*half,0)]
fM2, fM1 = F_["M2"][0], F_["M1"][0]
for fm, ul, k in ((fM2, ulist2, "M2"), (fM1, ulist1, "M1")):
    S = [fm(tuple(x % p for x in q)) for d in F for q in ul(d)]
    ok(len(set(S)) == len(S) == sum(cnt[k]), f"{k}: uniform list of representatives, {len(S)}")

# 6. Bi-skew: check the axiom on the group tables. Predicted: b=0 or s=0 (letters of the type).
pts = list(product(F, repeat=3)); idx = {u: i for i, u in enumerate(pts)}
def tables(lamf, carry, M):
    def addM(u, v):
        w = add(u, v, carry)
        return ((w[0]+(half*(u[2]*v[1]-u[1]*v[2]) if M else 0)) % p, w[1], w[2])
    plus = np.array([[idx[addM(u, v)] for v in pts] for u in pts])
    L = [lamf(u) for u in pts]
    circ = np.array([[idx[add(u, act(L[i], v), carry)] for v in pts] for i, u in enumerate(pts)])
    return plus, circ
def biskew(plus, circ):
    o = idx[0,0,0]; n = len(pts); bar = np.argmin(np.where(circ == o, 0, 1), axis=1)
    gens = [idx[1,0,0], idx[0,1,0], idx[0,0,1]]
    for a in (gens + list(range(0, n, 7))):
        fa = circ[bar[a]][plus[a]]
        if any(not np.array_equal(fa[circ[b]], circ[fa[b]][fa]) for b in gens): return False
    return True
tot = {}
for k, carry, M, reps in (("A", True, False, [f for f in F_["A"][1]]), ("M2", True, True, list(F_["M2"][1])),
                          ("V", False, False, [tuple(x % p for x in q) for q in V]), ("M1", False, True, list(F_["M1"][1]))):
    good = True; C = Counter()
    if p > 5 and k in ("M2", "M1"): reps = reps[::5]
    for q in reps:
        pl, ci = tables(lambda u: lam(q, u[1], u[2]), carry, M)
        r = biskew(pl, ci); sM = (q[3]-(half if M else 0)) % p
        good &= r == (q[1]*sM % p == 0); C[("ab" if q[2]==q[3] else "non"), bool(r)] += 1
    tot[k] = C
    ok(good, f"{k}: bi-skew iff b s = 0 in the letters of the type; {dict(C)}")

# 7. G in Hol(M1) without rho: <u a1, v a2, w a3>, in linear letters
def fam2(uz, vz, wz, wy):
    U = ((uz, 0, -2 % p), (0, 0, 0)); Vv = ((vz, 0, -uz % p), (-uz*half % p, 1, 0)); W = ((wz, 2, wy), (wy*half % p, 0, 0))
    return [U, Vv, W]
good = True; seen = set(); cases = list(product(F, repeat=4)); cases = cases if p == 5 else cases[::11]
for q in cases:
    S = generate(fam2(*q), False); r = isreg(S)
    good &= r == ((q[1]-half*q[0]**2) % p != 0)
    if r: seen.add(frozenset(S)); good &= ((1,0,0),(0,0,0)) not in S
ok(good and (p > 5 or len(seen) == (p-1)*p**3), "M1: the groups without rho")
bs = 0
for v in E:
    for w in (0, 1):
        S = generate([((0,0,1),(0,0,0)), ((v,0,0),(0,1,0)), ((0,1,0),(w,0,0))], False); D = {g[0]: g[1] for g in S}
        ok(isreg(S) and frozenset(S) in seen or p > 5, f"M1: representative v={v}, w={w}")
        bs += biskew(*tables(lambda u: D[u], False, True))
ok(bs == 0, "M1: the four are not bi-skew")

# 8. Duality: c-s=1 for N+ corresponds to abelian groups for M, same letters
ok(all((lambda r: r[2] == r[3])(toplus(q)) for q in params if (q[2]-q[3]-1) % p == 0), "duality: <e1 X,e2 Y> with c-s=1 goes to an abelian <sigma X,tau Y>")
good = True
for kind in ("M2", "M1"):
    for q in params[::3]:
        if (q[2]-q[3]-1) % p: continue
        for al in aut_gens(kind):
            r, r2 = conj(q, al, kind == "M2"), conj(toplus(q), al, kind == "M2")
            good &= (r is None) == (r2 is None) and (r is None or toplus(r) == r2)
ok(good, "duality commutes with conjugation by Aut(M)")
if p == 5:
    b = sum(C[x, True] for C in tot.values() for x in ("ab", "non")) + 2; n = sum(sum(C.values()) for C in tot.values()) + 3 + 4
    ok(b == 3*p*p+8*p+18 and n == 6*p*p+8*p+23, f"all skew braces of order p^3: {b} bi-skew of {n}")
print("FAIL: " + "; ".join(bads) if bads else "PASS")
