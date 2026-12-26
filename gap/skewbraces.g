# Counting skew braces and Hopf-Galois structures for a group N of prime-power order.
#
# Background (thesis, Chapter 2):
#   * skew braces with additive group N  <->  regular subgroups of Hol(N) = N x| Aut(N),
#     up to conjugation by Aut(N)  (Guarnieri-Vendramin);
#   * e'(G,N) = number of regular subgroups of Hol(N) isomorphic to G;
#   * e(G,N)  = |Aut G| / |Aut N| * e'(G,N)  (Byott).
#
# Method (brute force, one prime at a time):
#   1. Build Hol(N) as a permutation group on the elements of N.
#   2. A regular subgroup has order |N| = p^n, so it is a p-group and is conjugate into
#      one Sylow p-subgroup S of Hol(N). List the subgroups of S of order p^n (up to
#      conjugacy in S) and keep the transitive ones, which are exactly the regular ones.
#   3. Merge those that are conjugate in Hol(N). To avoid testing every pair, compare only
#      subgroups with the same isomorphism type and the same normaliser order in Hol(N).
#
# This checks formulas at one prime; it cannot find them for general p (cost grows fast).

# Hol(N) acting on the elements of N: translations x -> n*x and automorphisms x -> a(x).
Holomorph := function(N)
  local elements, index, autN, translations, automorphisms;
  elements := AsSSortedList(N);
  index := x -> PositionSorted(elements, x);
  autN := AutomorphismGroup(N);
  translations := List(GeneratorsOfGroup(N),
                       n -> PermList(List(elements, x -> index(n * x))));
  automorphisms := List(GeneratorsOfGroup(autN),
                        a -> PermList(List(elements, x -> index(Image(a, x)))));
  return rec(group := Group(Concatenation(translations, automorphisms)),
             sizeAutN := Size(autN),
             degree := Length(elements));
end;

# Returns one record per multiplicative group G (as a SmallGroup id) with
# skewBraces = number of skew braces, eprime = e'(G,N), e = e(G,N).
CountSkewBraces := function(N)
  local hol, p, candidates, regular, classes, K, key, results, id, inType, eprime;
  hol := Holomorph(N);
  p := SmallestRootInt(Size(N));

  # Step 2: regular subgroups inside one Sylow p-subgroup, up to conjugacy there.
  candidates := SubgroupsSolvableGroup(SylowSubgroup(hol.group, p),
                    rec(consider := ExactSizeConsiderFunction(Size(N))));
  regular := Filtered(candidates,
                 K -> Size(K) = Size(N) and IsTransitive(K, [1 .. hol.degree]));

  # Step 3: one representative per conjugacy class in Hol(N).
  classes := [];
  for K in regular do
    key := [IdGroup(K), Size(Normalizer(hol.group, K))];
    if ForAll(classes, c -> c.key <> key or not IsConjugate(hol.group, c.rep, K)) then
      Add(classes, rec(key := key, rep := K));
    fi;
  od;

  # Totals per type G. A class whose normaliser has order m contains |Hol(N)| / m subgroups.
  results := [];
  for id in Set(List(classes, c -> c.key[1])) do
    inType := Filtered(classes, c -> c.key[1] = id);
    eprime := Sum(inType, c -> Size(hol.group) / c.key[2]);
    Add(results, rec(G := id,
                     skewBraces := Length(inType),
                     eprime := eprime,
                     e := Size(AutomorphismGroup(SmallGroup(id))) / hol.sizeAutN * eprime));
  od;
  return results;
end;

# Append one CSV row per (N, G) for every group N of order n:
# n, N_id, G_id, skew_braces, eprime, e
WriteCountsCSV := function(n, file)
  local i, row;
  for i in [1 .. NrSmallGroups(n)] do
    for row in CountSkewBraces(SmallGroup(n, i)) do
      AppendTo(file, n, ",", i, ",", row.G[2], ",", row.skewBraces, ",",
               row.eprime, ",", row.e, "\n");
    od;
    Print("order ", n, ": N = SmallGroup(", n, ", ", i, ") done\n");
  od;
end;
