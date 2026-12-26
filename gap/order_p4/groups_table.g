# Write each group of order p^4 as a table for regular_types.c.  See the end of Section 8 of the paper.
# Usage: P4:=5;; OUT:="/some/dir/";; KS:=[2..15];; Read("gap/groups_p4.g"); Read("gap/order_p4/groups_table.g");
#
# For a group N let S be a Sylow p-subgroup of Aut N.  We take a chain 1 < N_1 < .. < N_4 = N of S-invariant
# normal subgroups with factors of order p, and g_i in N_i \ N_(i-1).  The element g_4^d4 g_3^d3 g_2^d2 g_1^d1
# has the number d1 + d2 p + d3 p^2 + d4 p^3.  File: p, |S|, number of Sylow subgroups, sec, |Aut N|, and then
# the numbers of x g_i for all x and i = 1..4.  sec: if there is more than one Sylow subgroup (p + 1 of them),
# then O_p(Aut N) is the set of elements of S that are trivial on N_sec / N_(sec-2).
ExportP4 := function(p, entry, dir)
  local N, A, iso, SA, O, nS, gens, chain, C, g, els, i, d, num, sec, x, f, triv, pos;
  N := entry.group; A := AutomorphismGroup(N); iso := IsomorphismPermGroup(A); SA := SylowSubgroup(Image(iso), p);
  nS := Index(Image(iso), Normalizer(Image(iso), SA)); O := PCore(Image(iso), p);
  gens := List(GeneratorsOfGroup(SA), s -> PreImagesRepresentative(iso, s));
  chain := [TrivialSubgroup(N)];
  while Size(Last(chain)) < p^4 do
    C := Last(chain);           # next: a subgroup of order p fixed by S and central in N/C
    x := First(AsList(N), y -> not y in C and y^p in C and ForAll(GeneratorsOfGroup(N), z -> Comm(y,z) in C)
           and ForAll(gens, a -> y^-1 * Image(a, y) in C));
    Add(chain, ClosureGroup(C, x));
  od;
  g := List([1..4], i -> First(AsList(chain[i+1]), y -> not y in chain[i]));
  els := [];
  for i in [0..p^4-1] do d := List([0..3], j -> QuoInt(i, p^j) mod p); Add(els, g[4]^d[4]*g[3]^d[3]*g[2]^d[2]*g[1]^d[1]); od;
  num := ShallowCopy(els); pos := [1..p^4]; SortParallel(num, pos);
  sec := 0;
  if nS > 1 and entry.name <> "C_p^4" then
    if nS <> p+1 or Size(SA) <> p*Size(O) then Error("unexpected Sylow structure"); fi;
    triv := i -> ForAll(GeneratorsOfGroup(O), s -> g[i]^-1*Image(PreImagesRepresentative(iso, s), g[i]) in chain[i-1]);
    sec := Filtered([2..4], i -> triv(i) and not ForAll(gens, a -> g[i]^-1*Image(a, g[i]) in chain[i-1]));
    if Length(sec) = 0 then Error("no section"); fi; sec := sec[1];
  fi;
  f := OutputTextFile(Concatenation(dir, entry.file), false); SetPrintFormattingStatus(f, false);
  PrintTo(f, p, " ", Size(SA), " ", nS, " ", sec, " ", Size(A), "\n");
  for i in [1..4] do for x in els do AppendTo(f, pos[PositionSorted(num, x*g[i])]-1, " "); od; AppendTo(f, "\n"); od;
  CloseStream(f);
  Print(entry.file, "  |Aut|=", Size(A), "  |S|=", Size(SA), "  Sylow subgroups: ", nS, "  sec=", sec, "  class ", NilpotencyClassOfGroup(N),
    "  |N'|=", Size(DerivedSubgroup(N)), "  |Z|=", Size(Centre(N)), "  orders ", Collected(List(AsList(N), Order)), "\n");
end;;
names := ["C625","C125xC5","C25xC25","C25xC5xC5","C5^4","A1","A2","A3","A4","A5","A6","B1","B2","B3","B4"];;
L := GroupsOrderP4(P4);;
for k in KS do L[k].file := names[k]; ExportP4(P4, L[k], OUT); od;
QUIT;
