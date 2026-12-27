"""Numerical checks of main.tex that check.py does not contain (a check, not a proof).
   python3 check_more.py [p]     p > 3 prime, default 5"""
import sys, random
from itertools import product
p = int(sys.argv[1]) if len(sys.argv) > 1 else 5
random.seed(1); half = (p+1)//2; F = range(p); bad = []
def inv(x, m=p): return pow(x, -1, m)
def ok(c, s):
    print("ok  " if c else "FAIL", s)
    if not c: bad.append(s)

class Ab:
    """Affine maps v -> t + M v of the abelian group with the given orders; M[j] is the image of e_j."""
    def __init__(s, orders): s.o = orders; s.k = len(orders); s.zero = (0,)*s.k
    def red(s, v): return tuple(x % m for x, m in zip(v, s.o))
    def add(s, u, v): return s.red([a+b for a, b in zip(u, v)])
    def ap(s, M, v): return s.red([sum(v[j]*M[j][i] for j in range(s.k)) for i in range(s.k)])
    def mm(s, A, B): return tuple(s.ap(A, c) for c in B)
    def mul(s, g, h): return (s.add(g[0], s.ap(g[1], h[0])), s.mm(g[1], h[1]))
    def one(s): return tuple(tuple(int(i == j) for i in range(s.k)) for j in range(s.k))
    def e(s): return (s.zero, s.one())
    def pw(s, g, n):
        r = s.e()
        while n:
            if n & 1: r = s.mul(r, g)
            g = s.mul(g, g); n >>= 1
        return r
    def inverse(s, g): return s.pw(g, s.order(g)-1)
    def order(s, g):
        r, n = g, 1
        while r != s.e(): r = s.mul(r, g); n += 1
        return n
    def gen(s, gens, cap):
        S = {s.e()}; new = [s.e()]
        while new:
            g = new.pop()
            for h in gens:
                x = s.mul(g, h)
                if x not in S: S.add(x); new.append(x)
            if len(S) > cap: return None
        return S
    def regular(s, S):
        n = 1
        for m in s.o: n *= m
        return S is not None and len(S) == n and len({g[0] for g in S}) == n
    def aut(s, M): return (s.zero, tuple(s.red(c) for c in M))
def comm(A, g, h): return A.mul(A.mul(g, h), A.inverse(A.mul(h, g)))

# --- conjugation formulas (Propositions mixconj and elemconj)
def setting(carry):
    if carry:
        A = Ab((p*p, p)); a1 = A.aut(((1+p, 0), (0, 1))); a2 = A.aut(((1, 1), (0, 1))); a3 = A.aut(((1, 0), (p, 1)))
        e, e2, z = (1, 0), (0, 1), (p, 0)
    else:
        A = Ab((p, p, p)); a1 = A.aut(((1,0,0),(0,1,0),(1,0,1))); a2 = A.aut(((1,0,0),(0,1,0),(0,1,1))); a3 = A.aut(((1,0,0),(1,1,0),(0,0,1)))
        e, e2, z = (0, 0, 1), (0, 1, 0), (1, 0, 0)
    def P(a, b, c): return A.mul(A.mul(A.pw(a1, a % p), A.pw(a2, b % p)), A.pw(a3, c % p))
    def T(v): return (v, A.one())
    def gens(q): a, b, c, s, t = q; return [T(z), A.mul(T(e), P(a, b, c)), A.mul(T(e2), P(s, 0, t))]
    return A, P, T, gens, e, e2, z
def rnd():
    q = [random.randrange(p) for _ in range(5)]; q[random.choice((1, 4))] = 0; return tuple(q)
def expo(carry, M):   # (A,B,C) from the automorphism
    return ((M[0][0]-1)//p % p, M[0][1], M[1][0]//p) if carry else (M[2][0], M[2][1], M[1][0])
def params(carry, S, e, e2):
    d = dict(S); a, b, c = expo(carry, d[e]); s, k, t = expo(carry, d[e2]); assert k == 0; return a, b, c, s, t
good = True
A, P, T, gens, e, e2, z = setting(True)
for _ in range(60):
    q = rnd(); a, b, c, s, t = q
    b1 = random.choice([x for x in range(p*p) if x % p]); b4 = random.randrange(1, p); b2, b3 = random.randrange(p), random.randrange(p)
    B = A.aut(((b1, b3), (b2*p, b4))); Bi = A.inverse(B)
    S = A.gen([A.mul(A.mul(B, g), Bi) for g in gens(q)], p**3)
    a_, b_, c_, s_, t_ = params(True, S, e, e2); i1, i4 = inv(b1 % p), inv(b4)
    good &= (b_, t_) == (b*b4*i1*i1 % p, t*b1*i4*i4 % p)
    good &= (c_, s_) == ((c*i4-t*b3*i4*i4) % p, (s*i4-t*b3*i4*i4) % p)
    if b == 0: good &= a_ == (a*i1-(c+s)*b3*i1*i4+t*b3*b3*i1*i4*i4) % p
ok(good, "conjugation formulas for C_{p^2} x C_p")
good = True
A, P, T, gens, e, e2, z = setting(False)
def m2(X, Y): return [[sum(X[i][k]*Y[k][j] for k in (0, 1)) % p for j in (0, 1)] for i in (0, 1)]
for _ in range(80):
    q = rnd(); a, b, c, s, t = q; ee = random.randrange(1, p); f2, f3 = random.randrange(p), random.randrange(p)
    while True:  # B(e3) = l e3 + g e2 + f3 e1, B(e2) = k e3 + n e2 + f2 e1
        l, g, k, n = [random.randrange(p) for _ in range(4)]
        if b: k = 0
        det = (l*n-g*k) % p
        if det: break
    B = A.aut(((ee, 0, 0), (f2, n, k), (f3, g, l))); Bi = A.inverse(B)
    S = A.gen([A.mul(A.mul(B, x), Bi) for x in gens(q)], p**3)
    a_, b_, c_, s_, t_ = params(False, S, e, e2); d = inv(det)
    if b: good &= (b_, c_, s_, t_) == (b*n*inv(l*l) % p, ee*c*d % p, ee*s*d % p, 0)
    else:
        X = [[n*d % p, -k*d % p], [-g*d % p, l*d % p]]   # X_1^{-1} for the basis e3, e2
        Xt = [[X[0][0], X[1][0]], [X[0][1], X[1][1]]]
        D = m2(m2(Xt, [[a, c], [s, t]]), X)
        good &= b_ == 0 and [[a_, c_], [s_, t_]] == [[ee*x % p for x in r] for r in D]
    good &= (c_-s_-ee*d*(c-s)) % p == 0
ok(good, "conjugation formulas for C_p^3")

# --- letters: sigma X, tau Y; the dual as mean value; formula (cancel); general theorem on the letters
for carry in (True, False):
    A, P, T, gens, e, e2, z = setting(carry); good = True
    def let(d): return A.mul(T(e), P(0, 0, -d*half)), A.mul(T(e2), P(d*half, 0, 0))
    for _ in range(40):
        q = rnd(); a, b, c, s, t = q; d = (c-s) % p
        sg, ta = let(d)
        S = A.gen([T(z), A.mul(sg, P(a, b, c)), A.mul(ta, P(s, 0, t))], p**3)
        good &= A.regular(S) and params(carry, S, e, e2) == ((a-b*d*half) % p, b, (c+s)*half % p, (c+s)*half % p, t)
        good &= A.mul(A.mul(sg, P(a, b, c)), A.mul(ta, P(s, 0, t))) == A.mul(A.mul(ta, P(s, 0, t)), A.mul(sg, P(a, b, c)))
        sg, ta = let(1); x, y = A.mul(sg, P(a, b, c)), A.mul(ta, P(s, 0, t))
        good &= comm(A, y, x) == A.pw(T(z), (s-c+1) % p)
    ok(good, "letters sigma, tau, " + ("M2" if carry else "M1"))

# --- the example at order p^4 (Proposition p4)
A = Ab((p,)*4); u = [tuple(int(i == j) for i in range(4)) for j in range(4)]
X = ((1,0,0,0),(1,1,0,0),(1,2,1,0),(0,0,0,1)); Y = ((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,1,0,1)); W = ((1,0,0,0),(0,1,0,0),(0,0,1,0),(1,0,0,1))
g, h, w, c1 = (u[3], X), (u[2], Y), (u[1], W), (u[0], A.one())
S = A.gen([g, h, w, c1], p**4)
ok(A.regular(S) and comm(A, g, h) == w and all(A.mul(x, y) == A.mul(y, x) for x in (w, c1) for y in (g, h, w, c1))
   and all(A.order(x) in (1, p) for x in S) and A.mm(X, Y) != A.mm(Y, X), "example at order p^4")

print("FAIL" if bad else "PASS"); sys.exit(bool(bad))
