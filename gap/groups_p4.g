# Presentations of the 15 groups of order p^4 (p > 3) and the 5 of order p^3.
# Checked at p = 5 (IdGroup) and p = 7 (pairwise non-isomorphic) on 21 Dec 2026.
# Conventions: x^y = y^-1 x y, Comm(x,y) = x^-1 y^-1 x y. nu = quadratic non-residue mod p.
# Usage: Read("gap/groups_p4.g"); L := GroupsOrderP4(5); then L[k].group, L[k].name.

GroupsOrderP4 := function(p)
  local nu, F, a, b, c, d, L, mk;
  nu := First([2..p-1], k -> Legendre(k, p) = -1);
  F := FreeGroup("a","b","c","d"); a:=F.1; b:=F.2; c:=F.3; d:=F.4;
  mk := function(name, rels) return rec(name := name, group := Image(EpimorphismPGroup(F/rels, p, 8))); end;
  L := [
   mk("C_{p^4}",                 [b,c,d,a^(p^4)]),
   mk("C_{p^3} x C_p",           [c,d,a^(p^3),b^p,Comm(a,b)]),
   mk("C_{p^2} x C_{p^2}",       [c,d,a^(p^2),b^(p^2),Comm(a,b)]),
   mk("C_{p^2} x C_p x C_p",     [d,a^(p^2),b^p,c^p,Comm(a,b),Comm(a,c),Comm(b,c)]),
   mk("C_p^4",                   [a^p,b^p,c^p,d^p,Comm(a,b),Comm(a,c),Comm(a,d),Comm(b,c),Comm(b,d),Comm(c,d)]),
   mk("A1 Heis x C_p",           [a^p,b^p,c^p,d^p,Comm(a,b)/c,Comm(a,c),Comm(b,c),Comm(a,d),Comm(b,d),Comm(c,d)]),
   mk("A2 M2 x C_p",             [c,a^(p^2),b^p,d^p,a^b/a^(1+p),Comm(a,d),Comm(b,d)]),
   mk("A3 Heis o C_{p^2}",       [d,a^p,b^p,c^(p^2),Comm(a,b)/c^p,Comm(a,c),Comm(b,c)]),
   mk("A4 C_{p^3} x| C_p",       [c,d,a^(p^3),b^p,a^b/a^(1+p^2)]),
   mk("A5 C_{p^2} x| C_{p^2}",   [c,d,a^(p^2),b^(p^2),a^b/a^(1+p)]),
   mk("A6 (C_{p^2} x C_p) x| C_p",[d,a^(p^2),b^p,c^p,Comm(a,b)/c,Comm(a,c),Comm(b,c)]),
   mk("B1 C_p^3 x| C_p exp p",   [a^p,b^p,c^p,d^p,Comm(a,b),Comm(a,c),Comm(b,c),a^d/(a*b),b^d/(b*c),c^d/c]),
   mk("B2 (C_{p^2} x C_p) x| C_p residue",    [c,a^(p^2),b^p,d^p,Comm(a,b),a^d/(a*b),b^d/(b*a^p)]),
   mk("B3 (C_{p^2} x C_p) x| C_p nonresidue", [c,a^(p^2),b^p,d^p,Comm(a,b),a^d/(a*b),b^d/(b*a^(nu*p))]),
   mk("B4 maximal class, d of order p^2",     [c,a^p,b^p,d^(p^2),Comm(a,b),a^d/(a*b),b^d/(b*d^p),Comm(a,d^p)])
  ];
  return L;
end;
