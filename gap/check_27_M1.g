# Enumerate all conjugacy classes, independently of the Sylow shortcut.
# Run with gap -q -b --quitonbreak gap/check_27_M1.g from the repository root.
Read("gap/skewbraces.g");
N := SmallGroup(27, 3);;
hol := Holomorph(N);;
elts := AsSSortedList(N);;
translations := Group(List(GeneratorsOfGroup(N),
    n -> PermList(List(elts, x -> PositionSorted(elts, n*x)))));;
regular := Filtered(ConjugacyClassesSubgroups(hol.group),
    c -> Size(Representative(c)) = 27 and IsTransitive(Representative(c), [1..27]));;
# The projection to Aut(N) has kernel H intersect N. Group contributions by m.
CheckType := function(id)
  local inType, parts, eprime, hgs, actual, expected;
  inType := Filtered(regular, c -> IdGroup(Representative(c)) = id);
  parts := List([1,3,9,27], m -> Sum(Filtered(inType,
      c -> Size(Intersection(translations, Representative(c))) * m = 27), Size));
  eprime := Sum(inType, Size);
  hgs := Size(AutomorphismGroup(SmallGroup(id))) / hol.sizeAutN * eprime;
  actual := [Length(inType), parts, eprime, hgs];
  if id[2] = 3 then
    expected := [14, [1,44,57,216], 318, 318];
  else
    expected := [5, [0,12,39,0], 51, 1326];
  fi;
  if actual <> expected then Error("Unexpected counts for ", id, ": ", actual); fi;
  Print("G = SmallGroup", id, ": ", Length(inType), " classes, e' by m = ", parts,
        ", e' = ", eprime, ", e = ", hgs, "\n");
end;;
CheckType([27,3]);
CheckType([27,5]);
Print("PASS: order 27, Heisenberg column\n");
QUIT;
