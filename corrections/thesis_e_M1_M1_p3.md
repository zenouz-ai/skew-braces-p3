# An extra factor in the thesis value of e(M₁, M₁, p³)

Found while checking `notes/baer_duality.md`, December 2026. Lines refer to `sources/thesis_order_p3.tex`.

| Line | Printed | Should be |
|---|---|---|
| 2869 | e(M₁, M₁, p³) = (p² − 1)(p − 1)p³ | (p² − 1)p³ |

Here e(G, N, m) counts the structures whose regular subgroup has an image of order m in Aut(N).

- Lemma L18 of the thesis gives (p² − 1)p³, and this agrees with the total e(M₁, M₁) = (2p³ − 3p + 1)p² in Theorem T1.
- In node 10 the subgroups with m = p³ are those conjugate to family II. The proof counts (p² − 1)p³ of them. A direct
  computation at p = 5 gives 3000, which is (p² − 1)p³. The printed formula would give 12000, more than the total 5900.

The tables T1 and T2 are not affected.
