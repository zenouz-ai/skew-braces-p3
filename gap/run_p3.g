# From the repo root: gap -q -b --quitonbreak gap/run_p3.g
# Recompute all nonzero entries in memory. Never write the reference CSV.
Read("gap/skewbraces.g");
CheckCounts := function()
  local rows, n, i, r, expected;
  rows := [];
  for n in [8, 27, 125] do
    for i in [1 .. NrSmallGroups(n)] do
      for r in CountSkewBraces(SmallGroup(n, i)) do
        Add(rows, JoinStringsWithSeparator(
          List([n, i, r.G[2], r.skewBraces, r.eprime, r.e], String), ","));
      od;
      Print("Checked order ", n, ", additive group ", i, "\n");
    od;
  od;
  expected := SplitString(StringFile("data/computed_order_8_27_125.csv"), "\r\n");
  if Remove(expected, 1) <> "n,N_id,G_id,skew_braces,eprime,e" then
    Error("Unexpected reference CSV header");
  fi;
  Sort(rows);
  Sort(expected);
  if rows <> expected then
    Print("Computed only: ", Difference(rows, expected), "\n");
    Print("Reference only: ", Difference(expected, rows), "\n");
    Error("Count mismatch (check row multiplicities too)");
  fi;
  Print("PASS: ", Length(rows), " rows match the reference CSV\n");
end;
CheckCounts();
QUIT;
