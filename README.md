# Lean proofs for "Lower bounds for the numbers of simplicial and of projectively unique polytopes"

Lean 4 proofs of the results of the paper *Lower bounds for the numbers of simplicial and of projectively unique polytopes* by W. J. Cahill (January 2027). This is the release `counting-polytopes-v1.8` of 1 January 2027. It differs from `counting-polytopes-v1.7` only in texts: they now say that the author compared the formal statements of the main theorems with the printed ones.

**To judge the claims, read one file:** `Challenge.lean`. It states the main theorems of the paper from Mathlib definitions only, and it has no proofs. `Solution.lean` has the same statements with their proofs.

## The main theorems

How many combinatorial types of `d`-polytopes with `N` vertices are there, if `d ≥ 4` is fixed and `N` is large? Let `k = ⌊d/2⌋`.

- **Theorem 1.1** (simplicial polytopes). For each `ε > 0` and all large `N` there are at least `N^((d(k-1) - ε)N)` types of simplicial `d`-polytopes with exactly `N` vertices. More precisely, there is a constant `c` that depends only on `d` such that for all large `N` there are at least `exp(d(k-1) N log N - dk N log log N - cN)` of them.
- **Theorem 1.2** (projectively unique polytopes). For each `ε > 0` and all large `N` there are at least `N^((d(k-1) - ε)N)` projectively unique `d`-polytopes with exactly `N` vertices, no two of them combinatorially equivalent.
- **Theorem 7.3.** The second bound of Theorem 1.1 also holds for the number `u(d,N)` of the types of projectively unique `d`-polytopes with `N` vertices.

By a theorem of N. Alon (1986) there are at most `N^(cN)` types of `d`-polytopes for each `c > d² - 1` and all large `N`. The best earlier lower bound by other authors that the paper knows follows from a theorem of A. Padrol, E. Philippe and F. Santos (2024): at least `N^(cN)` types for each `c < d - 3`. So the constant of the lower bound was linear in `d`, and here it is quadratic. For projectively unique polytopes, version 1 of the author's preprint *Projectively unique polytopes in every dimension at least four: their number and their fields of realization* (28 December 2026) already states the bound of Theorem 1.2 for each `d ≥ 4`, as Remark 1.3(b). It proves only the case `d = 4`, with the constant 4; for the proof in the other dimensions it cites a companion paper in preparation. The theorems of the table below have no published result as a hypothesis, with one exception: the count in Section 8 (`open_count`) has the bound `O(N^k)` for the number of facets as a hypothesis. The repository proves this bound separately (`CountingPolytopes.FacetBound.facets_order`).

**How Lean says it.** A `d`-polytope is the list of its vertices, `v : Fin N → Fin d → ℝ`. A face is the set of its vertices where an affine function that is `≥ 0` on the polytope is `0`. "There are at least `x` types" is: there is a list of `K ≥ x` such polytopes, no two of them combinatorially equivalent. "For all large `N`" is: there is an `N₀` such that for all `N ≥ N₀`. A polytope is projectively unique if each isomorphism from its face lattice to that of a `d`-polytope comes from a projective map, and it is simplicial if the vertices of each proper face are affinely independent.

## Printed statements and Lean names

"Compared" says that `lake comparator` checks the statement in `Challenge.lean` against the proof in `Solution.lean`. The other statements have Lean proofs too, but a reader must compare them with the paper in the files of the library. The same table with the file of each name and with notes is `STATEMENT-MAP.tsv`.

| Printed | Lean | Compared |
|---|---|---|
| Theorem 1.1, first bound | `PolytopeCounts.theorem_1_1`, `CountingPolytopes.Simplicial.count_simplicial_eps` | yes |
| Theorem 1.1, second bound | `PolytopeCounts.theorem_1_1_precise`, `CountingPolytopes.Simplicial.count_simplicial` | yes |
| Theorem 1.2 | `PolytopeCounts.theorem_1_2`, `CountingPolytopes.thm_count` | yes |
| Theorem 7.3 | `PolytopeCounts.theorem_7_3`, `CountingPolytopes.SecondOrder.count_second_order` | yes |
| Display (1.1) | `CountingPolytopes.TypeBounds.display_1_2_printed` | no |
| Table 1.1 | `CountingPolytopes.TableBounds.table_1_1_bounds` | no |
| Example 2.1 | `CountingPolytopes.ShortPaper.TwelveGons.example_twelve`, `CountingPolytopes.ShortPaper.TwelveGons.example_count`, `CountingPolytopes.ShortPaper.TwelveGons.same_region`, `CountingPolytopes.ShortPaper.NewVertex.facets_count` | no |
| Lemma 3.1 | `CountingPolytopes.lem_box4` | no |
| Lemma 3.2 | `CountingPolytopes.lem_box5` | no |
| Lemma 3.3 | `CountingPolytopes.lem_rays_even`, `CountingPolytopes.lem_rays_odd` | no |
| Lemma 5.1 | `CountingPolytopes.lem_holes` | no |
| Definition 5.2 | `CountingPolytopes.GeneralCaps.Admissible`, `Short.Adm.AdmPE`, `Short.Adm.AdmPO`, `PT4.Dim.AdmE`, `PT4.Dim.AdmO` | no |
| Lemma 5.3 | `CountingPolytopes.lem_cross_even`, `CountingPolytopes.lem_cross_odd` | no |
| Lemma 5.4 | `CountingPolytopes.lem_kernel_even`, `CountingPolytopes.lem_kernel_odd` | no |
| Proposition 5.5 | `CountingPolytopes.prop_vertices_even`, `CountingPolytopes.prop_vertices_odd`, `CountingPolytopes.prop_vertices_number` | no |
| Theorem 6.1 | `CountingPolytopes.thm_rigid_even`, `CountingPolytopes.thm_rigid_odd` | no |
| Example 6.2 | `CountingPolytopes.ShortPaper.PentagonRecursion.pentagon`, `CountingPolytopes.ShortPaper.PentagonRecursion.star_polygon` | no |
| Lemma 6.3 | `CountingPolytopes.lem_dim4_even`, `CountingPolytopes.lem_dim4_odd` | no |
| Lemma 6.4 | `CountingPolytopes.lem_five` | no |
| Lemma 6.5 | `CountingPolytopes.lem_level` | no |
| Lemma 6.6 | `CountingPolytopes.lem_standard` | no |
| Lemma 6.7 | `CountingPolytopes.lem_glue_even`, `CountingPolytopes.lem_glue_odd`, `CountingPolytopes.lem_glue_maps_even`, `CountingPolytopes.lem_glue_maps_odd` | no |
| Lemma 7.1 | `CountingPolytopes.lem_link` | no |
| Lemma 7.2 | `CountingPolytopes.lem_families_even`, `CountingPolytopes.lem_families_odd` | no |
| Proposition 7.4 | `CountingPolytopes.Labelled.labelled_of_type`, `CountingPolytopes.Labelled.labelled_lower`, `CountingPolytopes.Labelled.types_upper`, `CountingPolytopes.Labelled.card_aut_le`, `CountingPolytopes.Labelled.alon_bound` | no |
| Section 8: the two counts for constructions of this kind; the bound for the number of facets is a hypothesis | `CountingPolytopes.ShortPaper.ConstructionLimit.open_count` | no |

These parts of the paper have no Lean statement here: the last remarks of Example 2.1, on the choice of the motion; in Section 8, that the construction of the paper is of the kind that is counted, and the open questions; and the sentences on the history. The list is not complete for text without a number.

## Check

You need Linux with `git`, `curl` and [elan](https://github.com/leanprover/elan), and `bubblewrap` for the last command.

```bash
lake exe cache get        # compiled Mathlib, for the commit in lake-manifest.json
LEAN_NUM_THREADS=4 lake build Challenge Solution
lake comparator --config comparator.json
```

The comparison uses 54 of the 383 Lean files: `Challenge.lean`, `Solution.lean` and the 52 files that `Solution.lean` needs. `VERIFY.md` has the expected output of each command and the file hashes. `bash check.sh` does all checks in one call.

`lake build` without a name builds all 383 files. This takes longer, and the largest file (`Library/TwentyOne/RunC.lean`) needed about 18 GB of memory in an earlier release. Lean gives the axioms of a theorem with `#print axioms`; each theorem of the table uses only `propext`, `Classical.choice` and `Quot.sound`.

## Files

| Path | Content |
|---|---|
| `Challenge.lean` | the main theorems and their definitions, from Mathlib only; each proof is `sorry` |
| `Solution.lean` | the same statements with proofs |
| `comparator.json`, `formalization.yaml` | the data for the comparison program and for the registry |
| `STATEMENT-MAP.tsv` | the table above with files and notes |
| `CountingPolytopes/ShortPaper/` | the definitions of `Challenge.lean`, the two examples, and the count in Section 8; `CORRESPONDENCE.md` and `AXIOMS.txt` there are for these newer statements |
| `CountingPolytopes/Statements.lean`, `CountingPolytopes/Remarks/` | the other statements of the paper |
| `CountingPolytopes/ShortProofs/`, `Library/` | the proofs |
| `AuditExtra/` | examples for the definitions, and a second form of two theorems |

`CountingPolytopes/` was written for a longer version of the paper, which is not published. Its files `CLAIMS.tsv`, `CORRESPONDENCE.md`, `WhatTheStatementsMean.md` and `SpecificationAudit.md`, its `Challenge.lean` and `Solution.lean`, and the comments in the Lean files outside `CountingPolytopes/ShortPaper/` have the numbers of that version. `CLAIMS.tsv`, `CORRESPONDENCE.md` and `AXIOMS.txt` do not have the statements that were new in `counting-polytopes-v1.4`. The folder has further results that are not in this paper, among them projectively unique polytopes with few vertices, which use tables with long computations. The main theorems above do not use these files. Where these texts name `VERIFY.md`, `VERIFY-OTHER.md` or `check.sh`, they mean the files in the releases for the longer version, not the files of this release. The repository <https://github.com/latitude441/unique-polytopes-lean> has Lean proofs by the same author for a paper on projectively unique polytopes. 199 of the 383 Lean files here have the same code as files of its release `unique-polytopes-v2.11`, if one ignores comments, import lines and white space and does not count files without a declaration; among them are 43 of the 52 files that `Solution.lean` needs, and 7 of the 11 files of `Library/CompanionPaper/`. The other 4 files of that folder come from there too, with other code. One of the 43 files, `Library/CapsAllDims/Main.lean`, proves Theorem 1.2. Its first comment calls this statement Remark 1.3(b) of the paper *Projectively unique polytopes in every dimension at least four: their number and their fields of realization*; version 1 of that paper prints the remark under this number, without a proof for `d ≥ 5`.

## How it was made

AI systems wrote the Lean statements, the Lean proofs and the proofs in words, under the direction of the author. Other AI systems compared the library statements with the printed text of the longer version (`CountingPolytopes/CORRESPONDENCE.md`, `CountingPolytopes/Readings/`). **The author compared the formal statements of the main theorems with the printed ones. No person has compared the other formal statements.** On 31 December 2026 AI readers also compared the statements of `Challenge.lean` with the text of this paper, and those for the two examples and for Section 8 with drafts of it; `CountingPolytopes/ShortPaper/CORRESPONDENCE.md` has the verdicts.

## Versions and licence

Lean `leanprover/lean4:v4.36.0-rc1`; Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`; the other packages are in `lake-manifest.json`. The code is under the Apache License 2.0 (`LICENSE`), and the texts in `CountingPolytopes/` are under CC BY 4.0 (`CountingPolytopes/LICENSE-TEXT.md`). The comments inside the `.lean` files are under the Apache License 2.0 too, as the code is.
