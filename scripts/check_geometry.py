"""Checks for the parts of the paper on element orders (Proposition 2.4), forms (Proposition 8.4) and geometry (Section 9).
Finite checks only; they do not replace the proofs. Run: python3 scripts/check_geometry.py"""
from itertools import product
import random
random.seed(1)


def families(p, mixed):
    """The maps u -> (A,B,C) of Theorem 4.3 (mixed) or of Theorem 6.2, for points u = (z; x, y)."""
    tri = lambda x: x * (x - 1) // 2
    params = [q for q in product(range(p), repeat=5) if q[1] * q[4] % p == 0]
    for a, b, c, s, t in params if p == 3 else random.sample(params, 100):
        yield lambda u, a=a, b=b, c=c, s=s, t=t: (a*u[1] + s*u[2] + b*(c-s)*tri(u[1]), b*u[1], c*u[1] + t*u[2])
    if not mixed:
        for k, q, r, w in random.sample(list(product(range(1, p), range(p), range(p), range(p))), 40):
            def lam(u, k=pow(k, -1, p), q=q, r=r, w=w):
                j = k * (u[0] - r*u[2] - q*u[1] - w*tri(u[1])) % p
                return w*u[1] + r*j, j, 0
            yield lam


def unequal_orders(p, mixed):
    """Number of tested skew braces in which some element has two different orders."""
    half, bad, tested = pow(2, -1, p), 0, 0
    points = list(product(range(p), repeat=3))
    for lam in families(p, mixed):
        for twist in (0, half):          # additive group abelian, or its non-abelian version
            def add(u, v, w=twist):      # in C_{p^2} x C_p the first coordinate is x + p z
                carry = (u[1] + v[1]) // p if mixed else 0
                return (u[0]+v[0]+carry + w*(u[1]*v[2]-u[2]*v[1])) % p, (u[1]+v[1]) % p, (u[2]+v[2]) % p
            def circ(u, v):
                A, B, C = lam(u)
                return add(u, ((v[0]+A*v[1]+C*v[2]) % p, v[1], (v[2]+B*v[1]) % p), 0)
            def order(op, u):
                v, n = u, 1
                while any(v): v, n = op(v, u), n + 1
                return n
            tested += 1
            bad += any(order(add, u) != order(circ, u) for u in random.sample(points, 25))
    return bad, tested


for p in (5, 7):
    for mixed in (False, True):
        bad, tested = unequal_orders(p, mixed)
        assert bad == 0
        print(f"p = {p}: equal orders in {tested} skew braces")
assert unequal_orders(3, False)[0] > 0 and unequal_orders(3, True)[0] > 0
print("p = 3: orders differ in some skew braces, so n < p is needed")

# |Omega| for C_p^3, p = 3: a form is given by its values at (e1,e2), (e1,e3), (e2,e3)
p, count = 3, 0
for m in product(product(range(p), repeat=3), repeat=3):
    def w(a, b):
        d = (a[0]*b[1]-a[1]*b[0], a[0]*b[2]-a[2]*b[0], a[1]*b[2]-a[2]*b[1])
        return tuple(sum(x * v[i] for x, v in zip(d, m)) % p for i in range(3))
    basis = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    count += any(any(v) for v in m) and not any(any(w(v, e)) for v in m for e in basis)
assert count == p**3 - 1
print("p = 3: |Omega| = p^3 - 1")

# nilpotent pre-Lie products on F_p^2: p^2 of them
def mat(a, b, p): return tuple((a[2*i]*b[j] + a[2*i+1]*b[2+j]) % p for i in (0, 1) for j in (0, 1))
for p in (3, 5, 7):
    nil = [a for a in product(range(p), repeat=4) if not any(mat(a, a, p))]
    count = 0
    for L, M in product(nil, repeat=2):
        w = (L[1] - M[0]) % p, (L[3] - M[2]) % p             # e1.e2 - e2.e1
        LM, ML = mat(L, M, p), mat(M, L, p)
        if any((x - y - w[0]*l - w[1]*m) % p for x, y, l, m in zip(LM, ML, L, M)): continue
        sums = (tuple(x*l + y*m for l, m in zip(L, M)) for x in range(p) for y in range(p))
        count += not any(any(mat(a, a, p)) for a in sums)
    assert count == p**2
print("n = 2: p^2 nilpotent pre-Lie products for p = 3, 5, 7")

# n = 3, left multiplications in P: as many as regular subgroups in V x P, that is p^3(2p-1) + p^3(p-1)
def triangular(p):
    R, count = range(p), 0
    for A0, B0, C0, A1, B1, C1 in product(R, repeat=6):      # L_rho and L_sigma as (A,B,C)
        for A2, B2, C2 in product(R, repeat=3):              # L_tau
            def ok(l, m, w):
                v = [w[0]*x + w[1]*y + w[2]*z for x, y, z in ((A0, A1, A2), (B0, B1, B2), (C0, C1, C2))]
                return not ((l[2]*m[1] - m[2]*l[1] - v[0]) % p or v[1] % p or v[2] % p)
            r, s, t = (A0, B0, C0), (A1, B1, C1), (A2, B2, C2)
            count += ok(r, s, (A0, 0, B0)) and ok(r, t, (C0, 0, 0)) and ok(s, t, (C1 - A2, 0, -B2))
    return count
assert triangular(5) == 5**3 * (3*5 - 2)
print("n = 3, p = 5: 1625 triangular pre-Lie products, as many as regular subgroups")
for p in (5, 7, 11):
    a, b = (p**4 + p**3 - 1) * p**2, (p**3 - 1) * (p**2 + p - 1) * p**2
    assert a + b == p**3 * (p**4 + 2*p**3 - p - 1)
print("PASS")
