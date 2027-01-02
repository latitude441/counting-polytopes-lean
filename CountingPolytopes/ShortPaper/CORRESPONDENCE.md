# The statements that were new in `counting-polytopes-v1.4`, and the printed text

Paper: W. J. Cahill, *Lower bounds for the numbers of simplicial and of projectively unique polytopes*, January 2027. The numbers are those of this paper. `../CORRESPONDENCE.md` has the other statements, with the numbers of a longer text that is not published; `../../STATEMENT-MAP.tsv` joins the two.

**The author compared the formal statements of the main theorems with the printed ones. No person has compared the other formal statements.** An AI reader had the Lean statements and their definitions without the names of the theorems, the comments, the proofs and the paper, and wrote down what each one says. Another AI agent then compared this reading with the printed text. Both steps were made on 31 December 2026. SAME: the two say the same. STRONGER: the Lean statement implies the printed one and says more. WEAKER: a part is missing, and the entry names the theorem that has it.

`AXIOMS.txt` in this folder has the axioms of these 11 theorems: only `propext`, `Classical.choice` and `Quot.sound`. `bash check.sh axioms` in the root folder checks them again.

## The main theorems, in the form of `Challenge.lean`

Compared with the text of the paper. `lake comparator` also checks these four statements against their proofs.

| Printed | Lean | Verdict |
|---|---|---|
| Theorem 1.1, first bound | `PolytopeCounts.theorem_1_1` | SAME |
| Theorem 1.1, second bound | `PolytopeCounts.theorem_1_1_precise` | SAME |
| Theorem 1.2 | `PolytopeCounts.theorem_1_2` | SAME |
| Theorem 7.3 | `PolytopeCounts.theorem_7_3` | SAME |

"There are at least `x` types" is a list of `K ≥ x` polytopes, no two of them combinatorially equivalent. In Theorem 7.3 the printed bound is for `log u(d,N)`, and the Lean bound is for the length `K` of such a list. The only hypotheses are `d ≥ 4` and, where it occurs, `ε > 0`.

## The examples and the count in Section 8

Compared with drafts of the paper. The printed text of Example 2.1 has since got the words "a direct count shows that", and the paragraph in Section 8 has got one new sentence, on the case of `N` sets. That sentence has no Lean statement.

All names in the table start with `CountingPolytopes.ShortPaper.`.

| Printed | Lean | Verdict |
|---|---|---|
| Example 2.1, the cells and the point `w` | `TwelveGons.example_twelve` | WEAKER than the whole example; `example_count` and `same_region` have the rest |
| Example 2.1, the facets and the vertices after the new vertex | `TwelveGons.example_count` | STRONGER |
| Example 2.1, "they determine the region between the hyperplanes in which `w'` lies" | `TwelveGons.same_region` | SAME |
| Example 2.1, "one new tetrahedron for each side" | `NewVertex.facets_count` | STRONGER |
| Example 6.2, the pentagon | `PentagonRecursion.pentagon` | SAME |
| Example 6.2, the star polygons | `PentagonRecursion.star_polygon` | STRONGER |
| Section 8, the two counts for constructions of this kind | `ConstructionLimit.open_count` | SAME, with the number of facets as a hypothesis |

Differences and notes:

- `example_twelve`: the 144 cells, the 21 negative, 115 positive and 8 zero cells, the 61 of the 70 sets of four, the 20 sides, and the signs near `(1-s)w`. The number 143 is here only the value of `144 - 21 + 20`; that the polytope has 143 facets and 25 vertices is in `example_count`.
- `example_count`: the first part holds for each new vertex on no hyperplane of a cell, not only near `w`. The second part is the printed case near `(1-s)w`, with 21 cells, 20 sides, 143 facets and 25 vertices.
- `facets_count`: for two regular polygons with `n ≥ 7` vertices each; the print has `n = 12`.
- The last remarks of Example 2.1, on the height function and the choice of the motion, have no Lean statement.
- `pentagon`: the recursion is a hypothesis for `j ≥ 1` only; the print has it for all `j`.
- `star_polygon`: for each `m`; the print has `m ≥ 2`.
- `open_count`: **the bound `C N^k` for the number of facets is a hypothesis.** The print takes it from the order `O(N^⌊d/2⌋)` of the number of facets. `CountingPolytopes.FacetBound.facets_order` proves this order for each `d`-polytope with `N` vertices, without a hypothesis, but `open_count` does not use that theorem. In Lean `k ≥ 1` is any number, and `o(1)` is "for each `ε > 0` and all large `N`". That the construction of the paper is of this kind is a description and has no Lean statement.
