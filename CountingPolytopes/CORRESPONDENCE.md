# Correspondence between the paper and the Lean statements

Paper: W. J. Cahill, *Projective uniqueness and the number of convex polytopes*, December 2026, a longer text that is not published. The paper of the present release is shorter and has other numbers: see `STATEMENT-MAP.tsv` in the root folder. The statements that were new in `counting-polytopes-v1.4` are not in this file; [`ShortPaper/CORRESPONDENCE.md`](ShortPaper/CORRESPONDENCE.md) has them.

For each numbered statement: the printed text, the Lean statement, and every difference between them that a reading of the two texts found. The full files are `VertexNumbers.lean` (19 and 20 vertices and Theorem 1.2), `Statements.lean`
(the numbered statements) and `Challenge.lean` (Theorems 1.1 and 1.2, stated from Mathlib definitions only; `Solution.lean` proves them). `SpecificationAudit.md` compares each
definition of `Challenge.lean` with the literature. `CLAIMS.tsv` is the same list as a table. The page [`WhatTheStatementsMean.md`](WhatTheStatementsMean.md) says in words what each main formal statement means. Lines that begin with `>` are the printed text of the version of December 2026, with numbers in the place of references. Sentences in quotation marks after the word "Printed" are of the same version, with the formulas in plain characters. The comments of the Lean files quote some of these sentences in the words of an earlier version; where the two differ, this file has the present text. The companion paper [CI] is W. J. Cahill, *Projectively unique polytopes in every dimension at least four: their number and their fields of realization*.
"Proved" means that the theorem compiles without `sorry` and uses the axioms
`propext`, `Classical.choice` and `Quot.sound` only; see `AXIOMS.txt`. A second reading compared the Lean statements with the paper, and its corrections are in the entries.

Hypotheses: no theorem of `CLAIMS.tsv` has a published theorem as a hypothesis. The bound of Alon (1986, Theorem 5.1) for the number of labelled types, which the paper cites for upper bounds, is proved in the form of the citation (`SignPatterns.alon`). The paper also cites a bound of Padrol, Philippe and Santos (2024, Theorem 1.1) in Section 1; Lean proves that inequality (`CountingPolytopes.TypeBounds.published_lower`).

Each numbered statement of the paper has a Lean proof or, for Definitions 3.2 and 7.1, a Lean definition. Remark 1.3 is in `AllVertexNumbers.lean`, the printed form of Definition 3.2 in
`AdmissibleCaps.lean`, and the properties of the three tables in `PrintedTables.lean`. A second reading compared these three files with the paper in the way of the next paragraph.

The folder `Remarks/` has Propositions 5.6, 5.8, 5.10, 6.1, 7.3, 9.9, 9.10, 9.11 and 9.13, Lemma 9.12 and Theorems 5.7, 5.9, 5.11 and 6.2, a stronger form of Lemmas 9.5 to 9.7, and claims in the text of the abstract, of Sections 1, 3 to 5 and 7 to 10 and of the appendices. Previously reviewed entries have a line for each Lean theorem that says what a separate AI reader found: SAME, STRONGER or WEAKER, with the
missing part. No entry has the status "proved in part".

The theorems for Lemmas 4.6, 5.2, 5.4, 5.5, 7.2, 9.2, 9.3 and 9.4 are newer than the others. In a second reading their Lean statements and definitions were read alone, without the printed
text and without the proofs, and then compared with the printed text. Each of the eight lemmas is covered in full, and the entries name the differences.

“Reader verdicts” records comparisons for unchanged statements. A reading of a revised statement carries its date. All readers were AI systems. A line with WEAKER names the part that is missing and the theorem that has it. The reader of a line did not write the proof. The folder [`Readings/`](Readings/READING.md) has a second reading of twelve theorems on Section 1 and Table 1.1, with the full text that the reader had. The folder [`Readings/MainTheorems/`](Readings/MainTheorems/READING.md) has a blind reading of Theorems 1.1 and 1.2 by two AI systems of different makers, 29 December 2026. The folder [`Readings/ChangedStatements/`](Readings/ChangedStatements/READING.md) has a blind reading, of the same day, of the thirteen statements that are new or changed in `counting-polytopes-v1.3`, by one AI system.

Proofs: Theorems 1.1 and 1.2 and most of the lemmas have a proof in `Library/`. For Lemmas 3.1, 4.3, 4.5, 4.6, 5.1 to 5.5, 7.2 and 9.2 to 9.4 the theorem of this list is the one of
`ShortProofs/`; the first comment of each file says which steps it takes from the library. For Lemma 8.3 and Theorem 4.1, and for a part of Lemmas 5.1 and 5.3,
the folder has a second proof along the printed proof, and `CLAIMS.tsv` lists it in the column `second_proof`. `ShortProofs/Admissible.lean` has Definition 3.2 in the coordinates of the proofs. The other files of
`ShortProofs/` (on Lemmas 3.1, 3.4 and 4.4, on Proposition 3.5 and on polynomials with one change of sign) are used by these proofs. Nobody has compared them with the printed proofs
yet. Where the text uses another statement of the paper, a file of `ShortProofs/` can use the proof of that statement in `Library/`.

Conventions of the Lean files:

- A `d`-polytope is the family `v : ι → Fin d → ℝ` of its vertices. The elements of `ι` are the names of the vertices.
- `PU6.ProjectivelyUnique` is the definition of Section 2 of the paper: each isomorphism of the face lattices comes from a projective map.
- In Sections 3 to 5 the number `k` of the polygons is `m + 1` with `m ≥ 1`. The first polygon has the place `0`, and the place `l` of the paper is `l.succ` for `l : Fin m`.
- `Sp k` is `(ℝ²)^k × ℝ`, with the vectors `(y; h)`. For odd `d` the space is `Sp k × ℝ` with the coordinates `((y; h - u), 2u)`. So the form of a cell with the sign `+` is `TT t` of
  the first part, and the form with the sign `-` is this plus the second part.
- `false` is the sign `+`, and `true` is the sign `-`.
- `FB s` says that the pair `s` is a rim pair, `Fr t` that the cell is in the free region, and `Vl w t`, `Vlo w s` that the cell is valid.

## Theorem 1.1

Printed text:

> Let $d\ge4$ and $\varepsilon>0$. For all sufficiently large $N$ there are at least
> \[
> N^{\,(d(\lfloor d/2\rfloor-1)-\varepsilon)\,N}
> \]
> projectively unique $d$-polytopes with exactly $N$ vertices, no two of them combinatorially equivalent.

Status: proved. Lean: `CountingPolytopes.thm_count`; in `Challenge.lean`: `Theorem_1_1`.

In `Statements.lean`:

```lean
theorem thm_count (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ K ∧
      (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ ∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')
```

Differences and notes:

- "At least" is a list of `K` polytopes, no two of them combinatorially equivalent, where `K` is at least the printed number (a real power).
- The number of types is counted without names of the vertices, as in the paper.

Reader verdicts:

- `CountingPolytopes.thm_count`: SAME, Theorem 1.1: For all N from some number on: a list of K polytopes with exactly N vertices, projectively unique and pairwise not combinatorially equivalent, where K is at least the printed power. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.Solution.theorem_1_1`: SAME, Theorem 1.1: It proves the proposition `Theorem_1_1` of `Challenge.lean`, which is the printed theorem written with Mathlib definitions only. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

Blind reading, 29 December 2026: two AI systems of different makers had the printed text and the formal statement with neutral names. Both found a match ([`READING.md`](Readings/MainTheorems/READING.md)).

## Theorem 1.2

Printed text:

> Let $d\ge4$. For each $N\ge d+15$ there is a projectively unique $d$-polytope with exactly $N$ vertices. For $d=4$ this is each $N\ge19$.

Status: proved. Lean: `CountingPolytopes.thm_every`, `CountingPolytopes.VertexNumbers.every_number`. `CountingPolytopes.thm_every` uses `CountingPolytopes.VertexNumbers.every_number`. The challenge is `CountingPolytopes.Challenge.Theorem_1_2`, with solution `CountingPolytopes.Solution.theorem_1_2`.

In `Statements.lean`:

```lean
theorem thm_every (d : ℕ) (hd : 4 ≤ d) (N : ℕ) (hN : d + 15 ≤ N) : ∃ v : Fin N → Fin d → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

In `VertexNumbers.lean` the same theorem uses the definitions from `Challenge.lean`, which unfold to those of `PU6`.

```lean
theorem every_number (d : ℕ) (hd : 4 ≤ d) (N : ℕ) (hN : d + 15 ≤ N) :
    ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v
```

Four incidence tables give 4-polytopes with 19, 20, 21 and 22 vertices. The hub family covers every larger count. Taking `d - 4` pyramids adds `d - 4` vertices, giving the bound `d + 15`.

`CountingPolytopes.thm_every`, `CountingPolytopes.Solution.theorem_1_2` with `Theorem_1_2`, and `CountingPolytopes.VertexNumbers.every_number`: SAME (second AI reader, 29 December 2026): for d ≥ 4 and N ≥ d + 15 there is a projectively unique d-polytope with exactly N vertices.

Blind reading, 29 December 2026: two AI systems of different makers had the printed text and the formal statement with neutral names. Both found a match ([`READING.md`](Readings/MainTheorems/READING.md)).

## Remark 1.3

Printed text:

> *Let $d\ge76$. Then for each $N\ge d+1$ there is a projectively unique $d$-polytope with exactly $N$ vertices.* This follows from [AZ, Theorem II] and from the constructions of McMullen [McM]; see also [BGT, Theorem 2.6]. The proof is in Section 7.

[AZ] is K. A. Adiprasito and G. M. Ziegler, *Many projectively unique polytopes*, Invent. Math. 199 (2015), doi:10.1007/s00222-014-0519-y; [McM] is P. McMullen, *Constructions for projectively unique polytopes*, Discrete Math. 14 (1976), doi:10.1016/0012-365X(76)90067-4; [BGT] is T. Bogart, J. Gouveia and J. C. Torres, *An algebraic approach to projective uniqueness with an application to order polytopes*, Discrete Comput. Geom. 67 (2022).

Status: proved. Lean: `CountingPolytopes.AllVertexNumbers.remark_1_3`, `CountingPolytopes.AllVertexNumbers.all_vertex_numbers`.

In `AllVertexNumbers.lean`:

```lean
theorem remark_1_3 (d : ℕ) (hd : 76 ≤ d) (N : ℕ) (hN : d + 1 ≤ N) : ∃ v : Fin N → Fin d → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v

theorem all_vertex_numbers (d : ℕ) (hd : 16 ≤ d) (N : ℕ) (hN : d + 1 ≤ N) : ∃ v : Fin N → Fin d → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

Differences and notes:

- `remark_1_3` is the printed sentence. `all_vertex_numbers` is stronger: it has `d ≥ 16` in place of `d ≥ 76`.
- The proof is not the printed one, and it uses no published theorem. For `N ≥ d + 15` it uses Theorem 1.2. For `d + 1 ≤ N ≤ 2d` it takes a pyramid, repeated `2d - N` times, over the prism over a
  simplex with `N - d` vertices.
- The text after the remark says that for `49 ≤ d ≤ 75` there is such a polytope for each `N` with `d + 1 ≤ N ≤ d + 84`. This is a special case of `all_vertex_numbers`.
- The sentences on the sources of the remark are not mathematical claims, and Lean does not state them. No other statement of the paper uses the remark.

Reader verdicts:

- `CountingPolytopes.AllVertexNumbers.remark_1_3`: SAME, Remark 1.3: The printed sentence for d >= 76 and N >= d+1. The sources that the remark names are not a part of the statement. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.AllVertexNumbers.all_vertex_numbers`: STRONGER, Remark 1.3: The same sentence for each d >= 16. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Section 1: display (1.1)

Printed text:

> For each $d\ge4$ there is a constant $c$ that depends only on $d$ such that for all large $N$ the logarithm of the number of types in each of two classes is at least $d(k-1)\,N\log N-dk\,N\log\log N-c\,N .$ The first class consists of the projectively unique $d$-polytopes with exactly $N$ vertices (Theorem 5.9), and the second one of the simplicial $d$-polytopes with exactly $N$ vertices (Theorem 5.11). For $N>d+2$ no polytope belongs to both classes, as we explain below, so these are two different sets of types.

Status: proved. Lean: `CountingPolytopes.SecondOrder.count_second_order`, `CountingPolytopes.Simplicial.count_simplicial`, `CountingPolytopes.MovingVertices.not_unique`.

Differences and notes:

No Lean theorem has this display as one statement. The first theorem is the bound for the projectively unique polytopes, the second one the bound for the simplicial polytopes, and each of them has its own constant `c`; a larger constant makes the bound weaker, so the larger one of the two is right for both.
The third theorem says that a simplicial `d`-polytope with more than `d + 2` vertices is not projectively unique. This gives the last sentence, because both properties depend on the type only.

Reader verdicts: the lines for these three theorems are in the entries of Theorem 5.9, of Theorem 5.11 and of "Section 1: simplicial polytopes". This display is new in the present version of the paper. A second AI reader has compared the printed text and the statement of this entry with the paper. The only fault was in the quotation of the printed text, and it is corrected.

## Section 1: display (1.2), the order N log N, and the published bounds

Status: proved. Lean: `CountingPolytopes.TypeBounds.display_1_2_printed`, `CountingPolytopes.TypeBounds.display_1_2`, `CountingPolytopes.TypeBounds.lower`, `CountingPolytopes.TypeBounds.log_order`, `CountingPolytopes.TypeBounds.constants`, `CountingPolytopes.TypeBounds.constants_quadratic`, `CountingPolytopes.TypeBounds.larger_bound`, `CountingPolytopes.TypeBounds.published_lower`, `CountingPolytopes.TypeBounds.larger_number`, `CountingPolytopes.Labelled.unique_types_upper`, `CountingPolytopes.TypeBounds.comparison`.

Hypotheses: none.

The printed sentences, the Lean theorems, and the differences:

Printed (introduction): "The constant $d(\lfloor d/2\rfloor-1)$ is $d(d-2)/2$ for even $d$ and $d(d-3)/2$ for odd $d$." The values for `d = 4, …, 11` are in Table 1.1.
* constants : the values 4, 5, 12, 14, 24, 27, 40, 44, 60, 65 for d=4,…,13, and the two formulas for each even and each odd d.
Printed (introduction): "$u(d,N)$ is the number of types of projectively unique $d$-polytopes with $N$ vertices." "For each $d\ge4$, each $\varepsilon>0$ and all large $N$ we have $N^{(d(\lfloor d/2\rfloor-1)-\varepsilon)N}\ \le\ u(d,N)\ \le\ N^{(d^2-1+\varepsilon)N} ,$ where the second inequality uses [Al, Theorem 5.1]." This is display (1.2).
* display_1_2_printed (file `Remarks/Display12.lean`) : the two printed inequalities, for each d ≥ 4, each ε > 0 and all large N, in one theorem. It has no hypothesis: the bound of Alon, which the paper cites for the second one, is proved (`SignPatterns.alon`).
* display_1_2 : these two inequalities with the larger number d² in the place of d² - 1, for each d ≥ 4, each ε > 0 and all large N. The published bound (N. Alon, The number of polytopes, configurations and real matroids, Mathematika 33 (1986), Theorem 5.1) is proved in the library (`SignPatterns.alon`).
* lower : the left inequality alone, with no hypothesis.
Printed (introduction): "Therefore $\log u(d,N)$ has the order $N\log N$ for each $d\ge4$." and "So the constant $d-3$ is replaced by $d(\lfloor d/2\rfloor-1)$, which is larger for each $d\ge4$. Like the constant $d^2-1$ in the upper bound, it grows quadratically with $d$ and not only linearly."
* log_order : for d ≥ 4, log u(d, N) = Θ(N log N) for N → ∞, and the same for the number of all types. No hypothesis.
* constants_quadratic : d²/8 ≤ d(⌊d/2⌋-1) ≤ d²/2 for each d ≥ 4.
Printed (introduction): "Each type has at most $N!$ labellings. So there are at least $N^{(d-3-\varepsilon)N}$ types without labels for all large $N$."
Printed (abstract): "These types alone improve the best lower bound by other authors that we found in print for the number of all $d$-polytopes, which has the constant $d-3$ in place of $d(\lfloor d/2\rfloor-1)$." and "In high dimensions the new constant is about half of the constant $d^2-1$ in the known upper bound."
* larger_bound : the comparison of the constants for each d ≥ 4, the two numbers for d = 4, the bound by N! labellings, and the bound N^{(d-3-ε)N} for the number of types without labels. No hypothesis.
Printed (introduction): "Padrol, Philippe and Santos proved that for each fixed $d>3$ there are at least $(N!)^{d-2-o(1)}$ labelled types [PPS, Theorem 1.1]."
* published_lower : this lower bound (A. Padrol, E. Philippe, F. Santos, Many regular triangulations and many polytopes, Math. Ann. 389 (2024), Theorem 1.1), for each d > 3, each δ > 0 and all large N, in the form `PadrolPhilippeSantos_Theorem_1_1`. No hypothesis. The formal proof is not theirs: it takes the bound from the larger count in Theorem 1.1 of this paper. Their construction from regular triangulations is not formalized.
* larger_number : for each d ≥ 4 and each ε with 0 < ε < 3/2, and all large N, N^{(d-3+ε)N} < u(d,N). No hypothesis.
Differences: (1) "The best such bound by other authors that we know" and "Apart from this we know no better published lower bound" are statements about the literature and are not stated. (2) log u(d,N) is the natural logarithm.
* unique_types_upper : the right half of (1.2), with `d² - 1`; see Proposition 5.6.
* comparison : (1.2) with the older constant `d²`, and the comparison, in one theorem. No hypothesis. It applies a theorem that comes from the Lean proofs of the companion paper (`UniquePolytopes.Remark13.remark_1_3_comparison`), with `published_lower` and `SignPatterns.alon` in the place of its two assumptions.

The verdicts under "Reader verdicts" compare the Lean theorems with an earlier version of the paper, which had some of these sentences in other words. The second reading below has the present text. It leaves out `display_1_2` and the comparison, the two theorems with the weaker constant `d²`. These two readings are older than `counting-polytopes-v1.3`. In that release the assumptions of the theorems of Alon and of Padrol, Philippe and Santos were removed from the theorems of this entry, because both are now proved. `unique_types_upper` has the condition `1 ≤ d` in the place of its assumption; the rest of the statements did not change. In the two older readings `published_lower` and `CountingPolytopes.Labelled.alon_bound` were not theorems; their statements were read as assumptions. The third reading below has the statements of `counting-polytopes-v1.3`. It has `alon_bound` in the entry of Proposition 5.6.

Reader verdicts:

- `CountingPolytopes.TypeBounds.display_1_2_printed`: SAME, Section 1, display (1.2): Both inequalities with the printed constants. When this verdict was given, the bound of Alon was a named hypothesis; now the library proves it, and nothing else in the statement changed. A separate reader read the Lean statement and its definitions alone, without the proof, and then compared them with the printed text.
- `CountingPolytopes.TypeBounds.display_1_2`: WEAKER, Section 1, display (1.2): The lower half as printed, and the upper half with the constant d^2. Missing: the upper constant d^2-1. `CountingPolytopes.TypeBounds.display_1_2_printed` has this. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.TypeBounds.lower`: SAME, Section 1, display (1.2), lower half, no hypothesis: The lower half of (1.2), also the count of Theorem 1.1; no cited hypothesis. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.TypeBounds.log_order`: SAME, Abstract and Section 1, order N log N: Log of the number of types has order N log N, for projectively unique and for all polytopes. When this verdict was given, the bound of Alon was a named hypothesis; now the library proves it, and nothing else in the statement changed. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.TypeBounds.constants`: SAME, Section 1, constants for d = 4 to 13: The ten printed values and the two formulas for even and odd d. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.TypeBounds.constants_quadratic`: SAME, Section 1 and the abstract, the constant is quadratic in d: "Quadratic in d" is given as d^2/8 <= constant <= d^2/2. The other constant of display (1.2) is d^2-1 itself. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.TypeBounds.larger_bound`: SAME, Abstract and Section 1, comparison with the published bound: d-3 < constant, 4 and 1 for d=4, N! labellings, and N^((d-3-eps)N) types; the Padrol-Philippe-Santos bound was a named hypothesis when this was read. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.TypeBounds.larger_number`: WEAKER, Abstract and Section 1, comparison with the published bound (numbers): Compares the number of types with exponent d-3+eps (eps<3/2); missing: the comparison of the two bounds and their constants. `TypeBounds.larger_bound` has it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.Labelled.unique_types_upper`: SAME, Section 1, display (1.2), upper half: The printed constant d^2-1 for u(d,N); `TypeBounds.lower` is the lower half. When this verdict was given, the bound of Alon was a named hypothesis; now the library proves it, and the condition `1 ≤ d` of the print stands in its place; nothing else in the statement changed. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.TypeBounds.comparison`, read as `UniquePolytopes.Remark13.remark_1_3_comparison`: WEAKER, Section 1, display (1.2) and the comparison: The lower half of (1.2), the upper half with the constant d^2, and the comparison with the published lower bound, with both cited bounds as named hypotheses when this was read. Missing: the upper constant d^2-1. `CountingPolytopes.Labelled.unique_types_upper` has this. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

Second reading, 28 December 2026, with the present printed text: another AI reader had only the printed text and the Lean statements with their definitions, and no proof ([`CLAIM.md`](Readings/CLAIM.md) and [`READING.md`](Readings/READING.md) in `CountingPolytopes/Readings/`). FAITHFUL-ON-SCOPE means that the theorem covers a part of the printed text, or covers it under a cited theorem.

- `CountingPolytopes.TypeBounds.display_1_2_printed` (item 6): FAITHFUL-ON-SCOPE when the theorem of Alon was assumed over both inequalities; it is now proved.
- `CountingPolytopes.TypeBounds.lower` (item 7): FAITHFUL: the first inequality, with no cited hypothesis.
- `CountingPolytopes.Labelled.unique_types_upper` (item 8): FAITHFUL-ON-SCOPE when it assumed the bound of Alon for the same `d`; it is now proved.
- `CountingPolytopes.TypeBounds.log_order` (item 9): FAITHFUL-ON-SCOPE when it assumed the theorem of Alon; it is now proved.
- `CountingPolytopes.TypeBounds.constants` (item 5): FAITHFUL: the two formulas; the values for `d = 4` to `13` are extra.
- `CountingPolytopes.TypeBounds.constants_quadratic` (item 10): FAITHFUL: "larger than `d - 3`" is not written, but it follows at once.
- `CountingPolytopes.TypeBounds.larger_bound` (item 11): FAITHFUL-ON-SCOPE: it assumed the theorem of Padrol, Philippe and Santos, which it no longer does. Not stated: that Theorem 1.1 also bounds the number of all types from below. The `N!` labellings are stated as a total, not for each type.
- `CountingPolytopes.TypeBounds.larger_number` (item 12): FAITHFUL-ON-SCOPE: the projectively unique types alone exceed the published bound. Not stated: the constant `d(⌊d/2⌋-1)` itself, which `TypeBounds.lower` has, and that the number of all types is at least the number of the projectively unique ones.

Third reading, 29 December 2026, of the statements of `counting-polytopes-v1.3`: an AI reader had the Lean statements without names and proofs, among altered statements that it had to find, wrote down what each one says, and only then compared it with the present printed text ([`READING.md`](Readings/ChangedStatements/READING.md) in `CountingPolytopes/Readings/ChangedStatements/`). MATCH means that the statement says the compared text.

- `CountingPolytopes.TypeBounds.published_lower`: MATCH with the sentence that cites the bound of Padrol, Philippe and Santos. The term `o(1)` is written with a number `δ > 0`.
- `CountingPolytopes.TypeBounds.display_1_2_printed`: MATCH, both inequalities of (1.2).
- `CountingPolytopes.Labelled.unique_types_upper`: MATCH, the second inequality of (1.2). It holds for each `d ≥ 1`.
- `CountingPolytopes.TypeBounds.display_1_2`: MATCH with (1.2) when `d²` is in the place of `d² - 1`. So it stays WEAKER than the print.
- `CountingPolytopes.TypeBounds.comparison`: MATCH with the constants, the comparison, the bound for the types without labels, and (1.2) with `d²` in the place of `d² - 1`. So it stays WEAKER than (1.2).
- `CountingPolytopes.TypeBounds.log_order`: MATCH. The same order for the number of all types is extra.
- `CountingPolytopes.TypeBounds.larger_bound`: MATCH. The `N!` labellings were compared as a total, not for each type.

## Section 1: the images of at most 3k+2 vertices determine the map

Status: proved. Lean: `PT4.Dim.CoreG.frame_odd`, `CountingPolytopes.FrameVertices.determined_even`, `CountingPolytopes.FrameVertices.determined_odd`.

The printed sentences, the Lean theorems, and the differences:

Printed (introduction): "It holds because, by the first fact, an equivalence between two of the polytopes is induced by a linear map, and the images of at most $3k+2$ vertices determine this map up to a positive factor."
For odd `d` these are three consecutive vertices of each of the `k` polygons and the two apexes.
* PT4.Dim.CoreG.frame_odd : two linear maps on `ℝ^(2k) × ℝ × ℝ` that agree up to factors at these `3k + 2` vectors agree up to one factor everywhere, if the second one is injective.

Printed text (Introduction): "It holds because, by the first fact, an equivalence between two of the polytopes is induced by a linear map, and the images of at most 3k+2 vertices determine this map up to a positive factor." (Section 4): "We claim that γ is
determined, up to a positive factor, by the images of the 3k+2δ rays of v^l_0, v^l_1, v^l_2 (1 ≤ l ≤ k), a_+, a_- (if δ=1)."
Lean: `determined_even` (d = 2k, 3k vertices) and `determined_odd` (d = 2k+1, 3k+2 vertices), with the count. `pv l j` is the vector of the vertex `v^l_j`, `ap k b` the two apexes, `Sp k` is `R^{2k+1}`. The hypothesis is that the rays of the
images are equal (positive factors); the conclusion is one positive factor for the whole space. `n ≥ 7` is weaker than the condition of the paper.

Reader verdicts:

- `PT4.Dim.CoreG.frame_odd`: STRONGER, Section 1, 3k+2 vertices, odd d: For odd d: any real factors, n >= 7, any target space. Even d is not in this theorem, so it is only half of the printed "at most 3k+2 vertices". The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.FrameVertices.determined_even`: STRONGER, Section 1, 3k+2 vertices, even d: Even d, 3k rays: n >= 7 (paper: n >= 55), any injective linear map, any target. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.FrameVertices.determined_odd`: STRONGER, Section 1, 3k+2 vertices, odd d: Odd d, 3k+2 rays: n >= 7 (paper: n >= 55), any injective linear map, any target. The two end points are the printed a_+, a_- after a linear change of coordinates and factors 2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Section 1: Table 1.1

Printed text:

> Constants $c$ in bounds $N^{(c\pm\varepsilon)N}$ for types without labels. The first two rows are lower bounds and the last one is an upper bound. The first row counts all $d$-polytopes; it is the bound of [PPS] for labelled types, divided by $N!$. The second row holds for the projectively unique types and, by Theorem 5.11, also for the simplicial ones. The last row is an upper bound for all $d$-polytopes; it follows from the theorem of Alon and Proposition 5.6.
>
> [The rows are $d-3$, from [PPS]; $d(\lfloor d/2\rfloor-1)$, Theorem 1.1; and $d^2-1$, from [Al], for $d=4,\dots,11$.]

Status: proved. Lean: `CountingPolytopes.SmallRemarks.table_1_1`, `CountingPolytopes.TableBounds.table_1_1_bounds`, `CountingPolytopes.TableBounds.bounds`.

Differences and notes:

`table_1_1`: the 24 numbers of the three rows. `TypeBounds.constant d` is `d(⌊d/2⌋-1)`. For the second row the bound itself is Theorem 1.1, and `CountingPolytopes.Limits.alpha_lower` states it with the lower limit.

`table_1_1_bounds` is the table with its caption: for each printed column, each `ε > 0` and all large `N` the three bounds with the printed numbers. `typeNumber N d` counts the types without labels of all `d`-polytopes with `N` vertices, and `uniqueNumber N d` those that are projectively unique. `bounds` has the three formulas for each `d ≥ 4`.

The first sentence on the simplicial polytopes is Theorem 5.11; it is not a part of this Lean theorem. The verdicts under "Reader verdicts" compare the theorem with an earlier wording of the caption, which made the same claims on the three rows. The second reading below has the present caption.

HYPOTHESES of `table_1_1_bounds` and `bounds`: none. The paper takes the last row from the theorem of Alon (1986, Theorem 5.1), which the library proves (`SignPatterns.alon`). It takes the first row from the theorem of Padrol, Philippe and Santos (2024, Theorem 1.1); the formal proof gets the same bound from Theorem 1.1 of the paper (`CountingPolytopes.TypeBounds.published_lower`).

Reader verdicts:

- `CountingPolytopes.SmallRemarks.table_1_1`: WEAKER, Table 1.1: All 24 numbers agree. Missing: the claim of the caption that they are constants in bounds for numbers of types. `CountingPolytopes.TableBounds.table_1_1_bounds` has the bounds. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.TableBounds.table_1_1_bounds`: SAME, Table 1.1 with its caption: All 24 numbers agree and stand as constants in the bounds; the first and the last row count all d-polytopes, the second row the projectively unique ones. The first and the last row assumed the two theorems that the paper cites for them when this was read. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.TableBounds.bounds`: SAME, Table 1.1, the three formulas: The three bounds for each d >= 4, with the same two cited theorems for the first and the last row, when this was read, and none for the second. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Second reading, 28 December 2026, with the present printed text: another AI reader had only the printed text and the Lean statements with their definitions, and no proof ([`CLAIM.md`](Readings/CLAIM.md) and [`READING.md`](Readings/READING.md) in `CountingPolytopes/Readings/`). FAITHFUL-ON-SCOPE means that the theorem covers a part of the printed text, or covers it under a cited theorem.

- `CountingPolytopes.SmallRemarks.table_1_1` (item 14): FAITHFUL: the 24 numbers, for the label "the numbers".
- `CountingPolytopes.TableBounds.table_1_1_bounds` (item 15): FAITHFUL-ON-SCOPE: the first and the last row assumed the two cited theorems when this was read; now no row has an assumption. Not stated: that the second row holds for the simplicial types; `CountingPolytopes.Simplicial.count_simplicial_eps` (Theorem 5.11) states this.
- `CountingPolytopes.TableBounds.bounds` (item 16): FAITHFUL-ON-SCOPE: the same scope as `table_1_1_bounds`.

Third reading, 29 December 2026, of the statements of `counting-polytopes-v1.3`: an AI reader had the Lean statements without names and proofs, among altered statements that it had to find, wrote down what each one says, and only then compared it with the present printed text ([`READING.md`](Readings/ChangedStatements/READING.md) in `CountingPolytopes/Readings/ChangedStatements/`). MATCH means that the statement says the compared text.

- `CountingPolytopes.TableBounds.table_1_1_bounds`: MATCH, the 24 numbers as constants in the three bounds. The words of the caption on the simplicial types were not compared.
- `CountingPolytopes.TableBounds.bounds`: MATCH, the three formulas, on the same scope.

## Section 1: the quotient of the two constants tends to one half

Printed text:

> The quotient of the constants in the second and the third row tends to $\frac12$ as $d$ grows; here $N$ goes to infinity first, for fixed $d$.

Status: proved. Lean: `CountingPolytopes.SmallRemarks.about_one_half`.

Differences and notes:

The rows are those of Table 1.1. `about_one_half`: the quotient of `d(⌊d/2⌋-1)` and `d²-1` tends to `1/2` for `d → ∞`.

Reader verdicts:

- `CountingPolytopes.SmallRemarks.about_one_half`: SAME, Section 1, "about one half" (the words of the version that the reader had): The quotient of the two constants tends to 1/2 as d grows. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Second reading, 28 December 2026, with the present printed text: another AI reader had only the printed text and the Lean statements with their definitions, and no proof ([`CLAIM.md`](Readings/CLAIM.md) and [`READING.md`](Readings/READING.md) in `CountingPolytopes/Readings/`). FAITHFUL-ON-SCOPE means that the theorem covers a part of the printed text, or covers it under a cited theorem.

- `CountingPolytopes.SmallRemarks.about_one_half` (item 13): FAITHFUL: the constants do not contain `N`, so the order of the two limits is not a part of the statement.

## Section 1: simplicial polytopes

Printed text:

> A simplicial $d$-polytope with more than $d+2$ vertices is never projectively unique: each of its $N$ vertices can move freely in a small open set, so its realizations have $dN$ parameters, and the projective transformations have only $d(d+2)$.

Status: proved. Lean: `CountingPolytopes.MovingVertices.move_freely`, `CountingPolytopes.MovingVertices.not_unique`, `CountingPolytopes.ParameterCount.numbers_of_parameters`, `CountingPolytopes.ParameterCount.transformation_parameters`.

Differences and notes:

`move_freely`: all families `w` near the family `v` in `(ℝ^d)^N` are polytopes with the same faces, with the same names of the vertices. `not_unique`: the first statement, for `d ≥ 2`.

`numbers_of_parameters` (file `Remarks/ParameterCount.lean`): for `d ≥ 1` and `N > d + 2` the realizations of the labelled type are an open subset of `(ℝ^d)^N`, which has the dimension `dN`, and their Hausdorff dimension is `dN`; the projective images of `v` are realizations, and their Hausdorff dimension is at most `d(d+2)`; `d(d+2) < dN`; and some realization is not a projective image.

`transformation_parameters` (same file): the invertible matrices with `d + 1` rows, up to a factor, are covered by charts, and each chart is a nonempty open subset of a space of dimension `d(d+2)`.

The paper does not define "parameters". For the projective images the theorem has an upper bound; the sentence needs only this.

Reader verdicts:

- `CountingPolytopes.MovingVertices.move_freely`: SAME, Section 1, "each of its N vertices can move freely": Every small motion of all vertices together keeps the labelled type. The count of dN parameters is not stated; `ParameterCount.numbers_of_parameters` states it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.MovingVertices.not_unique`: SAME, Section 1, "never projectively unique": The labelled notion is the printed definition. The condition d >= 2 loses nothing, because for d <= 1 no polytope has more than d+2 vertices. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.ParameterCount.numbers_of_parameters`: SAME, Section 1, simplicial polytopes with more than d+2 vertices, the numbers dN and d(d+2): The realizations are an open set of dimension dN, the projective images have dimension at most d(d+2) < dN, and some realization is not an image. "Never projectively unique" follows in one step, but it is not written as a conclusion; `MovingVertices.not_unique` states it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.ParameterCount.transformation_parameters`: SAME, Section 1, "the projective transformations have only d(d+2)" parameters: The invertible (d+1)x(d+1) matrices up to a factor are covered by charts, and each chart is in bijection with a nonempty open set of a space of dimension d(d+2). "Parameters" is an informal word in the paper. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Lemma 2.1

Printed text:

> A pyramid over a projectively unique $d$-polytope is a projectively unique $(d+1)$-polytope.

Status: proved. Lean: `CountingPolytopes.lem_pyr`.

In `Statements.lean`:

```lean
theorem lem_pyr {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} (hv : PU6.IsPolytope v) (hu : PU6.ProjectivelyUnique v)
    {w : Option V → Fin (d + 1) → ℝ} (h : PL.U1.IsPyramidOver v w) : PU6.IsPolytope w ∧ PU6.ProjectivelyUnique w
```

Differences and notes:

- `PL.U1.IsPyramidOver v w` says that `w` is a pyramid over `v`: the base of `w` lies in a hyperplane that does not contain the apex, and the base is an affine copy of `v`.
- Lean also proves that the pyramid is a polytope.

Reader verdicts:

- `CountingPolytopes.lem_pyr`: SAME, Lemma 2.1: For each pyramid over the polytope: it is a (d+1)-polytope, and it is projectively unique. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Section 3: the direct sum of polygons

Printed text:

> A direct sum of $k$ polygons with $n$ vertices each has $kn$ vertices and $n^k$ facets.

Status: proved. Lean: `CountingPolytopes.DirectSum.direct_sum`, `CountingPolytopes.DirectSum.polygon_edges`, `CountingPolytopes.FacetNumber.sum_facets`.

Differences and notes:

`direct_sum`: `k ≥ 1` polygons with `n` vertices each, with `0` as an interior point of each one; this is a part of the definition of a direct sum, after a translation. `sumPoint v (l, j)` is the vertex `j` of the polygon `l` in the `l`-th plane of `ℝ^(2k)`. `Duals.facetNumber` counts the maximal proper faces. `polygon_edges`: a polygon has as many facets as vertices. `sum_facets` is a second proof for regular polygons with `n ≥ 7`; it gives the facets by the cells of Section 3.1.

Reader verdicts:

- `CountingPolytopes.DirectSum.direct_sum`: SAME, Section 3, the first paragraph: Any k polygons with n vertices each, with the origin in the interior of each one; k = 1 is also allowed. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.DirectSum.polygon_edges`: WEAKER, Section 3, the first paragraph: Only the case k = 1. `direct_sum` gives the rest. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.FacetNumber.sum_facets`: WEAKER, Section 3, the first paragraph: Missing: polygons that are not regular, and n < 7. `direct_sum` gives the whole sentence. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Section 3.1: the cells are facets

Status: proved. Lean: `CountingPolytopes.SumPrinted.facet_even`, `CountingPolytopes.SumPrinted.facet_odd`.

The printed sentences, the Lean theorems, and the differences:

Printed text (Section 3.1): "Thus T_{t,sigma} is 0 exactly at the vertices v^l_{t_l-1}, v^l_{t_l} of the k polygons and at a_sigma. These d vectors are independent. Therefore each cell gives a facet of the direct sum of
the k polygons and, for delta=1, of the segment with the ends a_+-." Lean: `facet_even` and `facet_odd`. The statement is on the vectors: the form of the cell is at least 0 at all vertex vectors of the direct
sum, it is 0 exactly at the printed ones, and these are independent; their number is `d` and the space has dimension `d + 1` (`2k + 1` and `2k + 2`). The word "facet" is read as this. For odd `d` the
library uses the coordinates `((y; h - u), 2u)`; `ap false` and `ap true` are `a_+` and a positive multiple of `a_-`, and the sign `+` is `false`.

Reader verdicts:

- `CountingPolytopes.SumPrinted.facet_even`: SAME, Section 3.1, cells are facets, even d: Form >= 0 at the polygon vertices, zero at exactly the printed 2k ones, these independent, dimension 2k+1; also for n>=7. The word "facet" itself is not in the Lean text. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SumPrinted.facet_odd`: SAME, Section 3.1, cells are facets, odd d: As `SumPrinted.facet_even` with the two apexes: the form is zero at a_sigma, positive at the other apex, and the d zero vectors are independent; coordinates (h-u, 2u). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Lemma 3.1

Printed text:

> Let $w$ be one of these caps. Then $T_{t,r}(w)$ is negative, zero or positive as follows. The cells are written relative to the centre: $(a,b)$ stands for $(i+a,j+b)$.
>
> | cap | negative (the *hole*) | zero (the *rim*) |
> |---|---|---|
> | $D$ | $(0,0),(1,0)$ | $(-1,0),(2,0),(0,\pm1),(1,\pm1)$ |
> | $D'$ | $(0,0),(0,1)$ | $(0,-1),(0,2),(\pm1,0),(\pm1,1)$ |
> | $X$ | $(0,0),(\pm1,0),(0,\pm1)$ | $(\pm2,0),(1,\pm1),(-1,\pm1)$ |
> | $X'$ | $(0,0),(\pm1,0),(0,\pm1)$ | $(0,\pm2),(1,\pm1),(-1,\pm1)$ |
>
> At all other cells it is positive. The common kernel of the forms of the cells in the rim is the line of $w$.

Status: proved. Lean: `CountingPolytopes.lem_holes`.

In `Statements.lean`:

```lean
theorem lem_holes {n : ℕ} [NeZero n] (hn : 7 ≤ n) (k : Kind) (hk : k ≠ .O) (c : Cl n) :
    (∀ s : Cl n, (InHole k c s → T s (cap k c) < 0) ∧ (InBd k c s → T s (cap k c) = 0) ∧ (¬ InHole k c s → ¬ InBd k c s → 0 < T s (cap k c))) ∧
    ∀ x : E5, (∀ s : Cl n, InBd k c s → T s x = 0) ↔ ∃ r : ℝ, x = r • cap k c
```

Differences and notes:

- `InHole k c s` and `InBd k c s` are the two columns of the printed table for the cap of the kind `k` with the centre `c`.
- The library has a fifth kind `O` of caps, which the lemma does not concern. The hypothesis `k ≠ .O` excludes it.
- Lean needs only `n ≥ 7`. The paper has `n ≥ 55` and `n` prime to 3.
- The proof is in `ShortProofs/PairCaps.lean`.

Reader verdicts:

- `CountingPolytopes.lem_holes`: STRONGER, Lemma 3.1: The signs at all cells for the four caps, with the printed holes and rims, and the common kernel of the rim. It holds for each n >= 7. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Section 3.2: the classes of the holes and of the rims

Status: proved. Lean: `CountingPolytopes.SumPrinted.class_sets`, `CountingPolytopes.SumPrinted.hole_iff`, `CountingPolytopes.SumPrinted.rim_iff`, `CountingPolytopes.SumPrinted.holes_disjoint`, `CountingPolytopes.SumPrinted.thirty`.

The printed sentences, the Lean theorems, and the differences:

Printed text (Section 3.2): "the cells in the holes of these 8n caps have the classes H={0,1,5,6,10,11,15,18,20,23,25,28,32,34,35,36,38,42,44,45,46,48}, and those in the rims have the classes
B={-3,-2,-1,2,3,4,7,8,9,12,13,14,16,17,19,21,22,24,26,27,29,31,33,37,39,41,43,47,49,51}. [...] The number of such pairs is 3·2+3·2+5+5=22=|H|. [...] So the holes of different caps are
disjoint. The sets H and B are disjoint, and |B|=30. [...] each row and each column of (Z/n)^2 contains exactly 30 rim pairs. (3.4)" Lean: `holeClasses`, `rimClasses` are the printed lists; `class_sets` has their
lengths and that they are disjoint, also modulo `n`; `hole_iff` and `rim_iff` say that a pair is in a hole (a rim) of one of the caps exactly if its class is in the list; `holes_disjoint` says that the holes of
different caps are disjoint; `thirty` is (3.4), for `n ≥ 55` and `3` a unit modulo `n`.

Reader verdicts:

- `CountingPolytopes.SumPrinted.class_sets`: SAME, Section 3.2, the class sets H and B: Sizes 22 and 30, disjoint and distinct mod n, hole cells add to 22; the two lists equal the printed ones. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SumPrinted.hole_iff`: SAME, Section 3.2, classes of the holes: Hole cells are exactly the cells with class in H; holes are the lists of Lemma 3.1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SumPrinted.rim_iff`: SAME, Section 3.2, classes of the rims: Rim cells are exactly the cells with class in B; rims are the lists of Lemma 3.1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SumPrinted.holes_disjoint`: SAME, Section 3.2, holes of different caps are disjoint: All 8n caps; holes are the lists of Lemma 3.1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SumPrinted.thirty`: SAME, (3.4): Exactly 30 rim pairs in each row and in each column, n>=55 prime to 3. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Definition 3.2

Printed text:

> Vectors $w_1,\dots,w_M$ of $\mathcal E$ with $h>0$ are *admissible* if the following holds. The *hole* of $w_m$ is the set of the cells $s$ with $T_s(w_m)<0$. A cell is *valid* if it is in no hole of a pair cap or of one of the $w_m$.
>
> (i) The holes of $w_1,\dots,w_M$ are not empty, they are contained in $\Omega$, and they are disjoint.
> (ii) For each $m$ there are $d$ valid cells with independent forms that are $0$ at $w_m$.
> (iii) If $\delta=1$, then there are two of these vectors, $(y;u;h)$ and $(y';u';h')$, with $u,u'\ne0$ and with $y,y'$ independent in $\mathbb R^{2k}$, such that the following holds for each of them and for each sign $\sigma$. The forms $h-\sum_la_{t_l}\cdot y_l$ on $\mathbb R^{2k+1}$, for the valid cells $(t,\sigma)$ whose forms are $0$ at the vector, have rank $2k$.
>
> We call the vectors $w_1,\dots,w_M$ the *general caps*, and the two of them in (iii) the *linking caps*. Condition (iii) is used only in the proof of Theorem 4.1 for odd $d$, where it fixes the position of the segment.

Status: definition. Lean: `CountingPolytopes.GeneralCaps.Admissible`, `Short.Adm.AdmPE`, `Short.Adm.AdmPO`, `PT4.Dim.AdmE`, `PT4.Dim.AdmO`.

The Lean definitions, as Lean prints them:

```lean
structure CountingPolytopes.GeneralCaps.Admissible (n : ℕ) {m δ M : ℕ}
  (w : Fin M → CountingPolytopes.GeneralCaps.Space (m + 1) δ) : Prop
number of parameters: 5
fields:
  CountingPolytopes.GeneralCaps.Admissible.height : ∀ (a : Fin M), 0 < (w a).2.2
  CountingPolytopes.GeneralCaps.Admissible.hole_nonempty : ∀ (a : Fin M),
      (CountingPolytopes.GeneralCaps.hole n (w a)).Nonempty
  CountingPolytopes.GeneralCaps.Admissible.hole_free : ∀ (a : Fin M),
      CountingPolytopes.GeneralCaps.hole n (w a) ⊆ CountingPolytopes.GeneralCaps.freeRegion m δ n
  CountingPolytopes.GeneralCaps.Admissible.hole_disjoint : ∀ (a b : Fin M),
      a ≠ b → Disjoint (CountingPolytopes.GeneralCaps.hole n (w a)) (CountingPolytopes.GeneralCaps.hole n (w b))
  CountingPolytopes.GeneralCaps.Admissible.rim : ∀ (a : Fin M),
      ∃ (s : Fin (2 * (m + 1) + δ) → CountingPolytopes.GeneralCaps.Cell (m + 1) δ n),
        (∀ (i : Fin (2 * (m + 1) + δ)),
            CountingPolytopes.GeneralCaps.Valid w (s i) ∧ (CountingPolytopes.GeneralCaps.cellForm (s i)) (w a) = 0) ∧
          LinearIndependent ℝ fun (i : Fin (2 * (m + 1) + δ)) ↦ CountingPolytopes.GeneralCaps.cellForm (s i)
  CountingPolytopes.GeneralCaps.Admissible.link : δ = 1 →
      ∃ (a : Fin M) (b : Fin M),
        (w a).2.1 ≠ 0 ∧
          (w b).2.1 ≠ 0 ∧
            LinearIndependent ℝ ![(w a).1, (w b).1] ∧
              ∀ (c : Fin M),
                c = a ∨ c = b →
                  ∀ (σ : Fin δ → ℤˣ),
                    Module.finrank ℝ
                        ↥(Submodule.span ℝ
                            {f : Module.Dual ℝ ((Fin (m + 1) → Fin 2 → ℝ) × ℝ) |
                              ∃ (t : Fin (m + 1) → ZMod n),
                                CountingPolytopes.GeneralCaps.Valid w (t, σ) ∧
                                  (CountingPolytopes.GeneralCaps.cellForm (t, σ)) (w c) = 0 ∧
                                    f = CountingPolytopes.GeneralCaps.planeForm t}) =
                      2 * (m + 1)
constructor:
  CountingPolytopes.GeneralCaps.Admissible.mk {n m δ M : ℕ} {w : Fin M → CountingPolytopes.GeneralCaps.Space (m + 1) δ}
    (height : ∀ (a : Fin M), 0 < (w a).2.2)
    (hole_nonempty : ∀ (a : Fin M), (CountingPolytopes.GeneralCaps.hole n (w a)).Nonempty)
    (hole_free :
      ∀ (a : Fin M), CountingPolytopes.GeneralCaps.hole n (w a) ⊆ CountingPolytopes.GeneralCaps.freeRegion m δ n)
    (hole_disjoint :
      ∀ (a b : Fin M),
        a ≠ b → Disjoint (CountingPolytopes.GeneralCaps.hole n (w a)) (CountingPolytopes.GeneralCaps.hole n (w b)))
    (rim :
      ∀ (a : Fin M),
        ∃ (s : Fin (2 * (m + 1) + δ) → CountingPolytopes.GeneralCaps.Cell (m + 1) δ n),
          (∀ (i : Fin (2 * (m + 1) + δ)),
              CountingPolytopes.GeneralCaps.Valid w (s i) ∧ (CountingPolytopes.GeneralCaps.cellForm (s i)) (w a) = 0) ∧
            LinearIndependent ℝ fun (i : Fin (2 * (m + 1) + δ)) ↦ CountingPolytopes.GeneralCaps.cellForm (s i))
    (link :
      δ = 1 →
        ∃ (a : Fin M) (b : Fin M),
          (w a).2.1 ≠ 0 ∧
            (w b).2.1 ≠ 0 ∧
              LinearIndependent ℝ ![(w a).1, (w b).1] ∧
                ∀ (c : Fin M),
                  c = a ∨ c = b →
                    ∀ (σ : Fin δ → ℤˣ),
                      Module.finrank ℝ
                          ↥(Submodule.span ℝ
                              {f : Module.Dual ℝ ((Fin (m + 1) → Fin 2 → ℝ) × ℝ) |
                                ∃ (t : Fin (m + 1) → ZMod n),
                                  CountingPolytopes.GeneralCaps.Valid w (t, σ) ∧
                                    (CountingPolytopes.GeneralCaps.cellForm (t, σ)) (w c) = 0 ∧
                                      f = CountingPolytopes.GeneralCaps.planeForm t}) =
                        2 * (m + 1)) :
    CountingPolytopes.GeneralCaps.Admissible n w

structure Short.Adm.AdmPE (n : ℕ) {m : ℕ} {κ : Type} (w : κ → PT4.Dim.Sp (m + 1)) : Prop
number of parameters: 4
fields:
  Short.Adm.AdmPE.height : ∀ (a : κ), 0 < (w a).2
  Short.Adm.AdmPE.hole_ne : ∀ (a : κ), ∃ (t : PT4.Dim.Ce (m + 1) n), (PT4.Dim.TT t) (w a) < 0
  Short.Adm.AdmPE.hole_free : ∀ (a : κ) (t : PT4.Dim.Ce (m + 1) n), (PT4.Dim.TT t) (w a) < 0 → PT4.Dim.Fr t
  Short.Adm.AdmPE.hole_disj : ∀ (a b : κ) (t : PT4.Dim.Ce (m + 1) n),
      (PT4.Dim.TT t) (w a) < 0 → (PT4.Dim.TT t) (w b) < 0 → a = b
  Short.Adm.AdmPE.rim : ∀ (a : κ),
      ∃ (s : Fin (2 * (m + 1)) → PT4.Dim.Ce (m + 1) n),
        (∀ (i : Fin (2 * (m + 1))), PT4.Dim.Vl w (s i) ∧ (PT4.Dim.TT (s i)) (w a) = 0) ∧
          LinearIndependent ℝ fun (i : Fin (2 * (m + 1))) ↦ PT4.Dim.TT (s i)
constructor:
  Short.Adm.AdmPE.mk {n m : ℕ} {κ : Type} {w : κ → PT4.Dim.Sp (m + 1)} (height : ∀ (a : κ), 0 < (w a).2)
    (hole_ne : ∀ (a : κ), ∃ (t : PT4.Dim.Ce (m + 1) n), (PT4.Dim.TT t) (w a) < 0)
    (hole_free : ∀ (a : κ) (t : PT4.Dim.Ce (m + 1) n), (PT4.Dim.TT t) (w a) < 0 → PT4.Dim.Fr t)
    (hole_disj : ∀ (a b : κ) (t : PT4.Dim.Ce (m + 1) n), (PT4.Dim.TT t) (w a) < 0 → (PT4.Dim.TT t) (w b) < 0 → a = b)
    (rim :
      ∀ (a : κ),
        ∃ (s : Fin (2 * (m + 1)) → PT4.Dim.Ce (m + 1) n),
          (∀ (i : Fin (2 * (m + 1))), PT4.Dim.Vl w (s i) ∧ (PT4.Dim.TT (s i)) (w a) = 0) ∧
            LinearIndependent ℝ fun (i : Fin (2 * (m + 1))) ↦ PT4.Dim.TT (s i)) :
    Short.Adm.AdmPE n w

structure Short.Adm.AdmPO (n : ℕ) {m : ℕ} {κ : Type} (w : κ → PT4.Dim.Sp (m + 1) × ℝ) : Prop
number of parameters: 4
fields:
  Short.Adm.AdmPO.height : ∀ (a : κ), 0 < 2 * (w a).1.2 + (w a).2
  Short.Adm.AdmPO.hole_ne : ∀ (a : κ), ∃ (s : PT4.Dim.Ce (m + 1) n × Bool), (PT4.Dim.TO s) (w a) < 0
  Short.Adm.AdmPO.hole_free : ∀ (a : κ) (s : PT4.Dim.Ce (m + 1) n × Bool), (PT4.Dim.TO s) (w a) < 0 → PT4.Dim.Fr s.1
  Short.Adm.AdmPO.hole_disj : ∀ (a b : κ) (s : PT4.Dim.Ce (m + 1) n × Bool),
      (PT4.Dim.TO s) (w a) < 0 → (PT4.Dim.TO s) (w b) < 0 → a = b
  Short.Adm.AdmPO.rim : ∀ (a : κ),
      ∃ (s : Fin (2 * (m + 1) + 1) → PT4.Dim.Ce (m + 1) n × Bool),
        (∀ (i : Fin (2 * (m + 1) + 1)), PT4.Dim.Vlo w (s i) ∧ (PT4.Dim.TO (s i)) (w a) = 0) ∧
          LinearIndependent ℝ fun (i : Fin (2 * (m + 1) + 1)) ↦ PT4.Dim.TO (s i)
  Short.Adm.AdmPO.link : ∃ (a : κ) (b : κ),
      Short.Adm.LkP n w a ∧ Short.Adm.LkP n w b ∧ LinearIndependent ℝ ![(w a).1.1, (w b).1.1]
constructor:
  Short.Adm.AdmPO.mk {n m : ℕ} {κ : Type} {w : κ → PT4.Dim.Sp (m + 1) × ℝ}
    (height : ∀ (a : κ), 0 < 2 * (w a).1.2 + (w a).2)
    (hole_ne : ∀ (a : κ), ∃ (s : PT4.Dim.Ce (m + 1) n × Bool), (PT4.Dim.TO s) (w a) < 0)
    (hole_free : ∀ (a : κ) (s : PT4.Dim.Ce (m + 1) n × Bool), (PT4.Dim.TO s) (w a) < 0 → PT4.Dim.Fr s.1)
    (hole_disj :
      ∀ (a b : κ) (s : PT4.Dim.Ce (m + 1) n × Bool), (PT4.Dim.TO s) (w a) < 0 → (PT4.Dim.TO s) (w b) < 0 → a = b)
    (rim :
      ∀ (a : κ),
        ∃ (s : Fin (2 * (m + 1) + 1) → PT4.Dim.Ce (m + 1) n × Bool),
          (∀ (i : Fin (2 * (m + 1) + 1)), PT4.Dim.Vlo w (s i) ∧ (PT4.Dim.TO (s i)) (w a) = 0) ∧
            LinearIndependent ℝ fun (i : Fin (2 * (m + 1) + 1)) ↦ PT4.Dim.TO (s i))
    (link :
      ∃ (a : κ) (b : κ), Short.Adm.LkP n w a ∧ Short.Adm.LkP n w b ∧ LinearIndependent ℝ ![(w a).1.1, (w b).1.1]) :
    Short.Adm.AdmPO n w

structure PT4.Dim.AdmE (n : ℕ) {m : ℕ} {κ : Type} (w : κ → PT4.Dim.Sp (m + 1)) : Prop
number of parameters: 4
fields:
  PT4.Dim.AdmE.ht : ∀ (a : κ), 0 < (w a).2
  PT4.Dim.AdmE.ne : ∀ (a : κ), ∃ (t : PT4.Dim.Ce (m + 1) n), (PT4.Dim.TT t) (w a) < 0
  PT4.Dim.AdmE.dj : ∀ (a b : κ) (t : PT4.Dim.Ce (m + 1) n), (PT4.Dim.TT t) (w a) < 0 → (PT4.Dim.TT t) (w b) < 0 → a = b
  PT4.Dim.AdmE.fr : ∀ (a : κ) (t : PT4.Dim.Ce (m + 1) n), (PT4.Dim.TT t) (w a) < 0 → PT4.Dim.Fr t
  PT4.Dim.AdmE.ker : ∀ (a : κ) (x : PT4.Dim.Sp (m + 1)),
      (∀ (t : PT4.Dim.Ce (m + 1) n), PT4.Dim.Vl w t → (PT4.Dim.TT t) (w a) = 0 → (PT4.Dim.TT t) x = 0) →
        ∃ (c : ℝ), x = c • w a
constructor:
  PT4.Dim.AdmE.mk {n m : ℕ} {κ : Type} {w : κ → PT4.Dim.Sp (m + 1)} (ht : ∀ (a : κ), 0 < (w a).2)
    (ne : ∀ (a : κ), ∃ (t : PT4.Dim.Ce (m + 1) n), (PT4.Dim.TT t) (w a) < 0)
    (dj : ∀ (a b : κ) (t : PT4.Dim.Ce (m + 1) n), (PT4.Dim.TT t) (w a) < 0 → (PT4.Dim.TT t) (w b) < 0 → a = b)
    (fr : ∀ (a : κ) (t : PT4.Dim.Ce (m + 1) n), (PT4.Dim.TT t) (w a) < 0 → PT4.Dim.Fr t)
    (ker :
      ∀ (a : κ) (x : PT4.Dim.Sp (m + 1)),
        (∀ (t : PT4.Dim.Ce (m + 1) n), PT4.Dim.Vl w t → (PT4.Dim.TT t) (w a) = 0 → (PT4.Dim.TT t) x = 0) →
          ∃ (c : ℝ), x = c • w a) :
    PT4.Dim.AdmE n w

structure PT4.Dim.AdmO (n : ℕ) {m : ℕ} {κ : Type} (w : κ → PT4.Dim.Sp (m + 1) × ℝ) : Prop
number of parameters: 4
fields:
  PT4.Dim.AdmO.ht : ∀ (a : κ), 0 < 2 * (w a).1.2 + (w a).2
  PT4.Dim.AdmO.ne : ∀ (a : κ), ∃ (s : PT4.Dim.Ce (m + 1) n × Bool), (PT4.Dim.TO s) (w a) < 0
  PT4.Dim.AdmO.dj : ∀ (a b : κ) (s : PT4.Dim.Ce (m + 1) n × Bool),
      (PT4.Dim.TO s) (w a) < 0 → (PT4.Dim.TO s) (w b) < 0 → a = b
  PT4.Dim.AdmO.fr : ∀ (a : κ) (s : PT4.Dim.Ce (m + 1) n × Bool), (PT4.Dim.TO s) (w a) < 0 → PT4.Dim.Fr s.1
  PT4.Dim.AdmO.ker : ∀ (a : κ) (x : PT4.Dim.Sp (m + 1) × ℝ),
      (∀ (s : PT4.Dim.Ce (m + 1) n × Bool), PT4.Dim.Vlo w s → (PT4.Dim.TO s) (w a) = 0 → (PT4.Dim.TO s) x = 0) →
        ∃ (c : ℝ), x = c • w a
  PT4.Dim.AdmO.lk : ∃ (a : κ) (b : κ),
      PT4.Dim.Lk n w a ∧ PT4.Dim.Lk n w b ∧ ∀ (r s : ℝ), r • (w a).1.1 = s • (w b).1.1 → r = 0 ∧ s = 0
constructor:
  PT4.Dim.AdmO.mk {n m : ℕ} {κ : Type} {w : κ → PT4.Dim.Sp (m + 1) × ℝ} (ht : ∀ (a : κ), 0 < 2 * (w a).1.2 + (w a).2)
    (ne : ∀ (a : κ), ∃ (s : PT4.Dim.Ce (m + 1) n × Bool), (PT4.Dim.TO s) (w a) < 0)
    (dj : ∀ (a b : κ) (s : PT4.Dim.Ce (m + 1) n × Bool), (PT4.Dim.TO s) (w a) < 0 → (PT4.Dim.TO s) (w b) < 0 → a = b)
    (fr : ∀ (a : κ) (s : PT4.Dim.Ce (m + 1) n × Bool), (PT4.Dim.TO s) (w a) < 0 → PT4.Dim.Fr s.1)
    (ker :
      ∀ (a : κ) (x : PT4.Dim.Sp (m + 1) × ℝ),
        (∀ (s : PT4.Dim.Ce (m + 1) n × Bool), PT4.Dim.Vlo w s → (PT4.Dim.TO s) (w a) = 0 → (PT4.Dim.TO s) x = 0) →
          ∃ (c : ℝ), x = c • w a)
    (lk :
      ∃ (a : κ) (b : κ),
        PT4.Dim.Lk n w a ∧ PT4.Dim.Lk n w b ∧ ∀ (r s : ℝ), r • (w a).1.1 = s • (w b).1.1 → r = 0 ∧ s = 0) :
    PT4.Dim.AdmO n w
```

Differences and notes:

- `Admissible` in `AdmissibleCaps.lean` is the printed definition with the printed formulas, in the coordinates `(y; u; h)` and for both parities. `δ` is a natural number, and `u` and `σ` are functions
  on a set with `δ` elements. The hypotheses `n ≥ 55`, `n` prime to 3 and `k ≥ 2` are not a part of the definition; they are in the theorems. The same file proves for `n ≥ 7` that the definition
  is equivalent to `AdmE` for `δ = 0` and to `AdmO` for `δ = 1`.
- `AdmPE` (even `d`) and `AdmPO` (odd `d`) in `ShortProofs/Admissible.lean` are the same definition in the coordinates of the proofs. "Rank `2k`" in (iii) is written as: `2k` of these forms are independent. A larger rank is not
  possible, because the forms are 0 at a vector that is not 0.
- `AdmE` and `AdmO` are the forms that the theorems use as a hypothesis. They write (ii) and (iii) with kernels: "the common kernel of the valid forms that are 0 at `w_m` is the line of `w_m`".
- `Short.Adm.admE_iff` and `Short.Adm.admO_iff` prove that the two forms are equivalent.
- For odd `d` the coordinates are `((y; h - u), 2u)`.

Reader verdicts:

- `CountingPolytopes.GeneralCaps.Admissible`: SAME, Definition 3.2: The holes, the free region, the valid cells and the conditions (i), (ii), (iii), for both values of delta, with the printed coordinates. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `Short.Adm.AdmPE`: SAME, Definition 3.2, even d: The printed conditions for delta = 0 in the coordinates of the proofs. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `Short.Adm.AdmPO`: SAME, Definition 3.2, odd d: The printed conditions for delta = 1 in the coordinates ((y; h-u), 2u). The rank 2k in (iii) is given as 2k independent forms, and the rank cannot be larger. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `PT4.Dim.AdmE`: SAME, Definition 3.2, even d: Condition (ii) is written with the common kernel: it is the line of the vector. This is equivalent, because the vector is not 0. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `PT4.Dim.AdmO`: SAME, Definition 3.2, odd d: Conditions (ii) and (iii) are written with common kernels, which are lines. This is equivalent, because the vectors are not 0. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Lemma 3.3

Printed text:

> All cells of a cross are valid.

Status: proved. Lean: `CountingPolytopes.lem_cross_even`, `CountingPolytopes.lem_cross_odd`.

In `Statements.lean`:

```lean
theorem lem_cross_even {n m : ℕ} [NeZero n] (hn : 55 ≤ n) (hm : 1 ≤ m) {κ : Type} {w : κ → Sp (m + 1)} (hw : AdmE n w) (l : Fin m) {t r c : ZMod n} (h : FB (t, r))
    (hc : t - 3 * c = 16) {e : Fin m → ZMod n} (he : ∀ j, e j = 0 ∨ e j = 1 ∨ e j = -1) : Vl w (crs l t r c e)

theorem lem_cross_odd {n m : ℕ} [NeZero n] (hn : 55 ≤ n) (hm : 1 ≤ m) {κ : Type} {w : κ → Sp (m + 1) × ℝ} (hw : AdmO n w) (l : Fin m) {t r c : ZMod n} (h : FB (t, r))
    (hc : t - 3 * c = 16) {e : Fin m → ZMod n} (he : ∀ j, e j = 0 ∨ e j = 1 ∨ e j = -1) (b : Bool) : Vlo w (crs l t r c e, b)
```

Differences and notes:

- The cells of a cross have at most one place with `c ± 1`. Lean permits a step at each place, so the statement is more general.
- The case `c` with `t₁ - 3c = 16` is the hypothesis `hc`.

Reader verdicts:

- `CountingPolytopes.lem_cross_even`: STRONGER, Lemma 3.3, even d: Every place may deviate by +-1, not only one. "Hole of a pair cap" is the list of Lemma 3.1, not the sign of the form. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.lem_cross_odd`: STRONGER, Lemma 3.3, odd d: Every place may deviate by +-1, not only one; both signs. "Hole of a pair cap" is the list of Lemma 3.1, not the sign of the form. Empty for n=55, 56, as in the paper (free region empty). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Lemma 3.4

Printed text:

> Let $x$ be a listed vector. If $x^*\in\mathcal E$ satisfies $T_s(x^*)=0$ for all valid cells $s$ with $T_s(x)=0$, then $x^*$ is a multiple of $x$.

Status: proved. Lean: `CountingPolytopes.lem_kernel_even`, `CountingPolytopes.lem_kernel_odd`.

In `Statements.lean`:

```lean
theorem lem_kernel_even {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1)} (hw : AdmE n w) (a : Vd m n κ) (y : Sp (m + 1))
    (h : ∀ t : Ce (m + 1) n, Vl w t → TT t (gd n w a) = 0 → TT t y = 0) : ∃ r : ℝ, y = r • gd n w a

theorem lem_kernel_odd {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1) × ℝ} (hw : AdmO n w) (a : Vo m n κ) (y : Sp (m + 1) × ℝ)
    (h : ∀ s : Ce (m + 1) n × Bool, Vlo w s → TO s (go n w a) = 0 → TO s y = 0) : ∃ r : ℝ, y = r • go n w a
```

Differences and notes:

- `gd n w` and `go n w` are the families of the listed vectors for even and for odd `d`.
- "`n` prime to 3" is the hypothesis that 3 is invertible in `ℤ/n`.

Reader verdicts:

- `CountingPolytopes.lem_kernel_even`: SAME, Lemma 3.4, even d: For each listed vector: polygon vertex, pair cap or general cap. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.lem_kernel_odd`: SAME, Lemma 3.4, odd d: For each listed vector, with the two apexes. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Proposition 3.5

Printed text:

> $\mathcal P$ is a $d$-polytope. Its vertices are the $kn+2\delta+8(k-1)n+M$ listed points, and these are different.

Status: proved. Lean: `CountingPolytopes.prop_vertices_even`, `CountingPolytopes.prop_vertices_odd`, `CountingPolytopes.prop_vertices_number`.

In `Statements.lean`:

```lean
theorem prop_vertices_even {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1)} (hw : AdmE n w) : PU6.HPoly (gd n w)

theorem prop_vertices_odd {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1) × ℝ} (hw : AdmO n w) : PU6.HPoly (go n w)

theorem prop_vertices_number {n m M : ℕ} [NeZero n] : Fintype.card (Vd m n (Fin M)) = (m + 1) * n + 8 * m * n + M ∧
    Fintype.card (Vo m n (Fin M)) = (m + 1) * n + 2 + 8 * m * n + M
```

Differences and notes:

- `PU6.HPoly` is the vector form of "these are the vertices of a polytope": the vectors span the space, one form is positive at all of them, and for each of them there is a form that is 0 at it and positive at all others. So the points are different.
- `prop_vertices_number` counts the names of the listed vectors.

Reader verdicts:

- `CountingPolytopes.prop_vertices_even`: SAME, Proposition 3.5, even d: The listed vectors span the space, a form is positive at all of them, and each has a form that is 0 at it and positive at all others. So they are the different vertices of a d-polytope. The number is in `prop_vertices_number`. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.prop_vertices_odd`: SAME, Proposition 3.5, odd d: The same for odd d, with the two apexes. The number is in `prop_vertices_number`. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.prop_vertices_number`: SAME, Proposition 3.5, the number: kn + 8(k-1)n + M for even d and two more for odd d, with k = m+1. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Theorem 4.1

Printed text:

> Let $w_1,\dots,w_M$ be admissible vectors. Then $\mathcal P(w_1,\dots,w_M)$ is projectively unique.

Status: proved. Lean: `CountingPolytopes.thm_rigid_even`, `CountingPolytopes.thm_rigid_odd`.

In `Statements.lean`:

```lean
theorem thm_rigid_even {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) (w : κ → Sp (m + 1)) (hw : AdmE n w) :
    PU6.HPoly (gd n w) ∧ PU6.HPU (gd n w)

theorem thm_rigid_odd {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) (w : κ → Sp (m + 1) × ℝ) (hw : AdmO n w) :
    PU6.HPoly (go n w) ∧ PU6.HPU (go n w)
```

Differences and notes:

- The statement also contains Proposition 3.5.
- `PU6.HPU` is projective uniqueness for families of vectors, as in Section 2. The library goes from this form to polytopes with `PU6.affine_of_homog`.
- Second proof: `Short.Cap.rigid_even_short`, `Short.Cap.rigid_odd_short` in `ShortProofs/Rigidity.lean`, with the same statements. It follows the printed proof, and the first comment of the file names the steps that differ.

Reader verdicts:

- `CountingPolytopes.thm_rigid_even`: SAME, Theorem 4.1, even d: For all admissible vectors the listed vectors are the vertices of a d-polytope, and it is projectively unique in the vector form of Section 2. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.thm_rigid_odd`: SAME, Theorem 4.1, odd d: The same for odd d, with the two apexes and the linking caps. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `Short.Cap.rigid_even_short`: SAME, Theorem 4.1, even d: The same statement as `thm_rigid_even`. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `Short.Cap.rigid_odd_short`: SAME, Theorem 4.1, odd d: The same statement as `thm_rigid_odd`. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Lemma 4.2

Printed text:

> $\dim Z(t_1,r)\le4$.

Status: proved. Lean: `CountingPolytopes.lem_dim4_even`, `CountingPolytopes.lem_dim4_odd`.

In `Statements.lean`:

```lean
theorem lem_dim4_even {n m : ℕ} [NeZero n] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (hn : 55 ≤ n) (hd : finrank ℝ E = 2 * (m + 1) + 1) (x : Bs m n → E)
    (F : Ce (m + 1) n → Dual ℝ E) (H : ∀ t : Ce (m + 1) n, (∀ l : Fin m, FB (t 0, t l.succ)) → ∀ a, 0 ≤ F t (x a) ∧ (F t (x a) = 0 ↔ TT t (bs a) = 0))
    (l : Fin m) {t r c : ZMod n} (hs : FB (t, r)) (hc : t - 3 * c = 16) (Z : Submodule ℝ E)
    (hZ : ∀ z ∈ Z, F (crs l t r c 0) z = 0 ∧ ∀ j : Fin m, j ≠ l → ∀ b, F (crs l t r c (off n j b)) z = 0) : finrank ℝ Z ≤ 4

theorem lem_dim4_odd {n m : ℕ} [NeZero n] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (hn : 55 ≤ n) (hd : finrank ℝ E = 2 * (m + 1) + 2) (x : Bs m n → E)
    (F : Ce (m + 1) n × Bool → Dual ℝ E) (A : E)
    (H : ∀ t : Ce (m + 1) n, (∀ l : Fin m, FB (t 0, t l.succ)) → ∀ b a, 0 ≤ F (t, b) (x a) ∧ (F (t, b) (x a) = 0 ↔ TT t (bs a) = 0))
    (hA : ∀ t : Ce (m + 1) n, (∀ l : Fin m, FB (t 0, t l.succ)) → F (t, false) A = 0 ∧ 0 < F (t, true) A)
    (l : Fin m) {t r c : ZMod n} (hs : FB (t, r)) (hc : t - 3 * c = 16) (Z : Submodule ℝ E)
    (hZ : ∀ z ∈ Z, (∀ s, F (crs l t r c 0, s) z = 0) ∧ ∀ j : Fin m, j ≠ l → ∀ b s, F (crs l t r c (off n j b), s) z = 0) : finrank ℝ Z ≤ 4
```

Differences and notes:

- The hypotheses on `x`, `F` and `A` are (4.1) at the cells of the crosses. This is all that the printed proof uses.
- Lean states the bound for each subspace `Z` on which all forms of the cross are 0. The common kernel is the largest one.

Reader verdicts:

- `CountingPolytopes.lem_dim4_even`: STRONGER, Lemma 4.2, even d: Same bound 4 for the same cross; needs the forms only at cells with all pairs in the rims, and no vectors w_m, no condition that n is prime to 3. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.lem_dim4_odd`: STRONGER, Lemma 4.2, odd d: Same bound 4 with both signs and one apex; needs the forms only at cells with all pairs in the rims, and no vectors w_m, no condition that n is prime to 3. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Lemma 4.3

Printed text:

> The span of all $V_i,U_j,W_w$ has dimension $5$. There are subspaces $\mathcal V$ and $\mathcal U$ of dimension $3$ that contain all $V_i$ and all $U_j$, respectively, and $\mathcal V\cap\mathcal U=\langle o^*\rangle$ has dimension $1$. Each three consecutive $V_i$ are a basis of $\mathcal V$, and each three consecutive $U_j$ are a basis of $\mathcal U$. After a change of the sign of $o^*$ we have $F_{t,r}(o^*)>0$ for all rim pairs $(t,r)$.

Status: proved. Lean: `CountingPolytopes.lem_five`.

In `Statements.lean`:

```lean
theorem lem_five {n : ℕ} [NeZero n] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (x : V4 n → E)
    (F : Cl n → Dual ℝ E) (Z : Cl n → Submodule ℝ E)
    (H : ∀ s, FB s → ∀ a, 0 ≤ F s (x a) ∧ (F s (x a) = 0 ↔ I4 s a)) (hZ : ∀ s, FB s → finrank ℝ (Z s) ≤ 4) (hx : ∀ s, FB s → ∀ a, I4 s a → x a ∈ Z s) :
    finrank ℝ (Submodule.span ℝ (Set.range x)) = 5 ∧
    ∃ (𝒱 𝒰 : Submodule ℝ E) (o : E), finrank ℝ 𝒱 = 3 ∧ finrank ℝ 𝒰 = 3 ∧ (∀ i, x (.inl (.inl i)) ∈ 𝒱) ∧ (∀ j, x (.inl (.inr j)) ∈ 𝒰) ∧
      (∀ i, LinearIndependent ℝ ![x (.inl (.inl (i - 1))), x (.inl (.inl i)), x (.inl (.inl (i + 1)))] ∧
        Submodule.span ℝ {x (.inl (.inl (i - 1))), x (.inl (.inl i)), x (.inl (.inl (i + 1)))} = 𝒱) ∧
      (∀ j, LinearIndependent ℝ ![x (.inl (.inr (j - 1))), x (.inl (.inr j)), x (.inl (.inr (j + 1)))] ∧
        Submodule.span ℝ {x (.inl (.inr (j - 1))), x (.inl (.inr j)), x (.inl (.inr (j + 1)))} = 𝒰) ∧
      o ≠ 0 ∧ 𝒱 ⊓ 𝒰 = Submodule.span ℝ {o} ∧ 𝒱 ⊔ 𝒰 = Submodule.span ℝ (Set.range x) ∧ ∀ s, FB s → 0 < F s o
```

Differences and notes:

- The spaces `Z s` are data with the two properties that Lemma 4.2 and the sentence after it give: dimension at most 4, and `Z s` contains the vectors at which the form of `s` is 0.
- The lemma holds in any real vector space of finite dimension.
- Lean also states `𝒱 + 𝒰` = the span of all vectors.
- The proof is in `ShortProofs/FiveSpace.lean`; it follows the printed proof.

Reader verdicts:

- `CountingPolytopes.lem_five`: STRONGER, Lemma 4.3: All printed claims, for any vectors and forms with the zeros and signs of the rim pairs and with spaces of dimension at most 4 as in Lemma 4.2. The vectors and forms of the paper have these properties. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Lemma 4.4

Printed text:

> There are numbers $\varsigma_i>0$ with $\ell_t(V_i)=\varsigma_i\,A(t-i)$ for all $t,i\in\mathbb Z/n$, where $A$ is the function in (3.2). In the same way $m_r(U_j)=\varsigma'_jA(r-j)$ with $\varsigma'_j>0$.

Status: proved. Lean: `CountingPolytopes.lem_level`.

In `Statements.lean`:

```lean
theorem lem_level {n : ℕ} [NeZero n] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {V U : ZMod n → E} {F : ZMod n → ZMod n → Dual ℝ E}
    {ok : ZMod n → ZMod n → Prop} (hn : 10 ≤ n) (hd : finrank ℝ E = 5) (h : Side V U F ok) (h' : Side U V (fun r t => F t r) (fun r t => ok t r))
    (pU : ∀ j k : ZMod n, ∃ a b c : ℝ, U k = a • U (j - 1) + b • U j + c • U (j + 1))
    (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1))
    (o : E) (o1 : o ∈ Submodule.span ℝ (Set.range V)) (o2 : o ∈ Submodule.span ℝ (Set.range U)) (o3 : ∀ t r, ok t r → 0 < F t r o)
    (o4 : ∀ x : E, ∃ y ∈ Submodule.span ℝ (Set.range V), ∃ w ∈ Submodule.span ℝ (Set.range U), x = y + w) :
    ∀ i, ∃ s : ℝ, 0 < s ∧ ∀ t r, ok t r → F t r (V i) = F t r o * (s * A (t - i))
```

Differences and notes:

- The forms are not scaled, so the formula has the factor `F t r o`. The values are given for rim pairs `(t, r)`.
- `Side V U F ok` collects the zeros and signs of the forms and the caps `D` and `X` that the proof uses. The hypotheses `pU`, `pV`, `o1` to `o4` are Lemma 4.3.
- The second formula is the same theorem with the two polygons exchanged.

Reader verdicts:

- `CountingPolytopes.lem_level`: SAME, Lemma 4.4: The formula for the first polygon, with the form divided by its value at o*. The hypotheses are symmetric in the two polygons, so the theorem with the polygons exchanged is the second sentence. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Section 4.3: the eigenvector of the path

Printed text:

> In other words, $(h(1),\dots,h(n-1))$ is a positive eigenvector of the adjacency matrix of a path with $n-1$ vertices, and only the largest eigenvalue $2\cos(\pi/n)$ has such an eigenvector.

Status: proved. Lean: `CountingPolytopes.SmallRemarks.path_eigenvector`, `CountingPolytopes.PathVector.positive_eigenvector_iff`.

Differences and notes:

`path_eigenvector`, with `m = n - 1 ≥ 1`: the vector `h(j) = sin(jπ/n)/sin(π/n)` is positive and has the eigenvalue `2cos(π/n)`; each eigenvalue is at most `2cos(π/n)` in absolute value; an eigenvalue with a positive eigenvector is `2cos(π/n)`.

Reader verdicts:

- `CountingPolytopes.SmallRemarks.path_eigenvector`: SAME, Section 4.3, the proof of Lemma 4.4: h is positive, it has the eigenvalue 2cos(pi/n), this is the largest eigenvalue, and only it has a positive eigenvector. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.PathVector.positive_eigenvector_iff`: WEAKER, Section 4.3, the proof of Lemma 4.4: Missing: 2cos(pi/n) is the largest eigenvalue. `CountingPolytopes.SmallRemarks.path_eigenvector` has it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Lemma 4.5

Printed text:

> There is a linear bijection $g_l$ from $\mathbb R^5=\mathbb R^2\times\mathbb R^2\times\mathbb R$ to $\mathcal V+\mathcal U$ with $g_l(o)=o^*$ and
> \[
> F_{t,r}(g_l(y,z,h))=h-a_t\cdot y-a_r\cdot z
> \]
> for all rim pairs. It maps the vectors $(a_{i+1/2},0,\cos\frac\theta2)$, $(0,a_{j+1/2},\cos\frac\theta2)$ and $w$ to positive multiples of $V_i$, $U_j$ and $W_w$, for all $i$, $j$ and all $8n$ caps $w$.

Status: proved. Lean: `CountingPolytopes.lem_standard`.

In `Statements.lean`:

```lean
theorem lem_standard {n : ℕ} [NeZero n] (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (x : V4 n → E)
    (F : Cl n → Dual ℝ E) (Z : Cl n → Submodule ℝ E)
    (H : ∀ s, FB s → ∀ a, 0 ≤ F s (x a) ∧ (F s (x a) = 0 ↔ I4 s a)) (hZ : ∀ s, FB s → finrank ℝ (Z s) ≤ 4) (hx : ∀ s, FB s → ∀ a, I4 s a → x a ∈ Z s) :
    ∃ (o : E) (g : E5 →ₗ[ℝ] E), Function.Injective g ∧ LinearMap.range g = Submodule.span ℝ (Set.range x) ∧ g ctr = o ∧
      (∀ s, FB s → 0 < F s o ∧ ∀ y, F s (g y) = F s o * T s y) ∧ ∀ a, ∃ c : ℝ, 0 < c ∧ x a = c • g (g4 n a)
```

Differences and notes:

- The forms are not scaled: `F s (g y) = F s o * T s y`. With `F s o = 1` this is the printed formula.
- `g` is an injective linear map with the image `𝒱 + 𝒰`, which is the span of the vectors by Lemma 4.3.
- The hypotheses are those of Lemma 4.3.
- The proof is in `ShortProofs/StandardForm.lean`; it follows the printed proof.

Reader verdicts:

- `CountingPolytopes.lem_standard`: STRONGER, Lemma 4.5: The linear bijection onto the span, the values of the forms and the positive multiples, for any vectors and forms with the properties that the text has at this place. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Lemma 4.6

Printed text:

> (a) For each valid cell $(t,\sigma)$ there is a number $\mu>0$ with $F_{t,\sigma}\circ g=\mu\,T_t$.
> (b) If $x\in\mathcal E$ and $T_s(x)=0$ for all valid cells $s$, then $x=0$. In particular, $g$ is injective.

Status: proved. Lean: `CountingPolytopes.lem_glue_even`, `CountingPolytopes.lem_glue_odd`, `CountingPolytopes.lem_glue_maps_even`, `CountingPolytopes.lem_glue_maps_odd`.

In `Statements.lean`:

```lean
theorem lem_glue_even {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1)} (hw : AdmE n w)
    {E : Type} [AddCommGroup E] [Module ℝ E] (X : Vd m n κ → E) (F : Ce (m + 1) n → Dual ℝ E)
    (hF : ∀ t, Vl w t → ∀ a, 0 ≤ F t (X a) ∧ (F t (X a) = 0 ↔ TT t (gd n w a) = 0))
    (g : Fin m → E5 →ₗ[ℝ] E) (hg : ∀ l a, ∃ c : ℝ, 0 < c ∧ g l (g4 n a) = c • X (.inl (pr l a)))
    (hc : ∀ l l' (y : E5), y 2 = 0 → y 3 = 0 → g l y = g l' y) :
    (∀ t, Vl w t → ∃ μ : ℝ, 0 < μ ∧ (F t).comp (glueMap hm g) = μ • TT t) ∧
    (∀ x : Sp (m + 1), (∀ t : Ce (m + 1) n, Vl w t → TT t x = 0) → x = 0) ∧
    Function.Injective (glueMap hm g)

theorem lem_glue_odd {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1) × ℝ} (hw : AdmO n w)
    {E : Type} [AddCommGroup E] [Module ℝ E] (X : Vo m n κ → E) (F : Ce (m + 1) n × Bool → Dual ℝ E)
    (hF : ∀ s, Vlo w s → ∀ a, 0 ≤ F s (X a) ∧ (F s (X a) = 0 ↔ TO s (go n w a) = 0))
    (g : Fin m → E5 →ₗ[ℝ] E) (hg : ∀ l a, ∃ c : ℝ, 0 < c ∧ g l (g4 n a) = c • X (.inl (.inr (pr l a))))
    (hc : ∀ l l' (y : E5), y 2 = 0 → y 3 = 0 → g l y = g l' y) :
    (∀ t σ, Vlo w (t, σ) → ∃ μ : ℝ, 0 < μ ∧ (F (t, σ)).comp (glueMap hm g) = μ • TT t) ∧
    (∀ x : Sp (m + 1) × ℝ, (∀ s : Ce (m + 1) n × Bool, Vlo w s → TO s x = 0) → x = 0) ∧
    Function.Injective (glueMap hm g)

theorem lem_glue_maps_even {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1)} (hw : AdmE n w)
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (hd : finrank ℝ E = 2 * (m + 1) + 1) (X : Vd m n κ → E) (F : Ce (m + 1) n → Dual ℝ E)
    (hF : ∀ t, Vl w t → ∀ a, 0 ≤ F t (X a) ∧ (F t (X a) = 0 ↔ TT t (gd n w a) = 0)) :
    ∃ g : Fin m → E5 →ₗ[ℝ] E, (∀ l a, ∃ c : ℝ, 0 < c ∧ g l (g4 n a) = c • X (.inl (pr l a))) ∧ ∀ l l' (y : E5), y 2 = 0 → y 3 = 0 → g l y = g l' y

theorem lem_glue_maps_odd {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1) × ℝ} (hw : AdmO n w)
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (hd : finrank ℝ E = 2 * (m + 1) + 2) (X : Vo m n κ → E) (F : Ce (m + 1) n × Bool → Dual ℝ E)
    (hF : ∀ s, Vlo w s → ∀ a, 0 ≤ F s (X a) ∧ (F s (X a) = 0 ↔ TO s (go n w a) = 0)) :
    ∃ g : Fin m → E5 →ₗ[ℝ] E, (∀ l a, ∃ c : ℝ, 0 < c ∧ g l (g4 n a) = c • X (.inl (.inr (pr l a)))) ∧ ∀ l l' (y : E5), y 2 = 0 → y 3 = 0 → g l y = g l' y
```

Differences and notes:

- The three parts of the conclusion of `lem_glue_even` and `lem_glue_odd` are (a), (b), and "`g` is injective". `glueMap hm g` is the map `g` of the paper, with the printed formula
  (`Short.Glue.glueMap_apply` in `ShortProofs/GlueMap.lean`).
- The paper takes the vectors and forms from a polytope with the same face lattice. Lean takes each family `X` of vectors and each family `F` of forms with the property that the paper uses: for a
  valid cell the form is `≥ 0` at all vectors, and it is 0 exactly where the standard form is 0.
- The maps `g_l` are given, with two properties: they take the standard vectors to positive multiples of the vectors `X`, and they agree on the vectors `(y, 0, h)`. `lem_glue_maps_even` and
  `lem_glue_maps_odd` prove that such maps exist. In the paper this is Lemma 4.5 and the text before Lemma 4.6.
- `pr l a` is the name, in the list of all vectors, of the vector `a` of the pair `(1, l + 2)` (`l` counts from 0), and `g4 n a` is the standard vector with the name `a` in `ℝ⁵`.
- For odd `d` the form on the right side of (a) is `T_t` on `ℝ^(2k+1)`, as in the paper.

Reader verdicts:

- `CountingPolytopes.lem_glue_even`: SAME, Lemma 4.6, even d: Parts (a) and (b), and the map g is injective, for the printed map g. The maps g_l are given; `lem_glue_maps_even` proves that they exist. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.lem_glue_odd`: SAME, Lemma 4.6, odd d: Parts (a) and (b), and the map g is injective, for the printed map g and both signs. The maps g_l are given; `lem_glue_maps_odd` proves that they exist. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.lem_glue_maps_even`: SAME, Section 4.4, the text before Lemma 4.6, even d: Maps g_l that take the standard vectors to positive multiples of the given ones and agree on the vectors (y, 0, h). The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.lem_glue_maps_odd`: SAME, Section 4.4, the text before Lemma 4.6, odd d: The same for odd d. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Lemma 5.1

Printed text:

> There is exactly one ray of vectors $w=(y;h)\in\mathbb R^{2k+1}$ with $T_p(w)=0$ for the $2k$ points $p$ in (5.1) and $T_c(w)<0$. The $2k$ forms $T_p$ are independent. For the vector $w$ of this ray with $T_c(w)=-1$ we have:
>
> (a) $T_t(w)>0$ for each $t\notin Q(c)$;
> (b) $a_{t_m}\cdot y_m>0$ for each $t\in Q(c)$ and each $m$;
> (c) $T_t(w)<0$ for $t=c+a$ if all $|a_m|\le\eta R$;
> (d) $h>0$.

Status: proved. Lean: `CountingPolytopes.lem_box4`.

In `Statements.lean`:

```lean
theorem lem_box4 {k n R : ℕ} [NeZero n] (hk : 1 ≤ k) (hR : 1 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * k)) (c : Ce k n) (e : Of k)
    (he : ∀ l b i, |(e l b i : ℝ)| ≤ 1 / (100 * k) * R) :
    LinearIndependent ℝ (fun p : Fin k × Bool => TT (Short.Box.pt R c e p.1 p.2)) ∧
    ∃ w : Sp k, TT c w = -1 ∧ (∀ l b, TT (Short.Box.pt R c e l b) w = 0) ∧
      (∀ x : Sp k, (∀ l b, TT (Short.Box.pt R c e l b) x = 0) → ∃ r : ℝ, x = r • w) ∧
      (∀ x : Sp k, (∀ l b, TT (Short.Box.pt R c e l b) x = 0) → TT c x < 0 → ∃ r : ℝ, 0 < r ∧ x = r • w) ∧
      (∀ t : Ce k n, ¬ Short.Box.InBox R c t → 0 < TT t w) ∧
      (∀ t : Ce k n, Short.Box.InBox R c t → ∀ i, 0 < dt (t i) (w.1 i)) ∧
      (∀ a : Fin k → ℤ, (∀ i, |(a i : ℝ)| ≤ 1 / (100 * k) * R) → TT (fun i => c i + (a i : ZMod n)) w < 0) ∧
      0 < w.2
```

Differences and notes:

- A cell is written as `c` plus an integer vector modulo `n`.
- "Exactly one ray" is stated as: `T_c(w) = -1`, and each common zero with `T_c < 0` is a positive multiple of `w`.
- The proof is in `ShortProofs/BoxCaps.lean`; it follows the printed proof. Second proof: `Short.Box.box_even_short` in the same file. It is the form of the lemma that the count uses; the library has another proof of it.

Reader verdicts:

- `CountingPolytopes.lem_box4`: SAME, Lemma 5.1: Exactly one ray, the independence of the 2k forms, and parts (a) to (d) for the vector with the value -1 at the centre. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `Short.Box.box_even_short`: WEAKER, Lemma 5.1: The ray and parts (a) to (d) for R = 100kq with an integer q >= 1. Missing: the other values of R, and the sentence that the 2k forms are independent. `CountingPolytopes.lem_box4` has this. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Lemma 5.2

Printed text:

> Let $\delta=1$. Let the points (5.1) be given, and let $p'=c+a'$ with $|a'_m|\le\eta R$ for all $m$. There is exactly one ray of vectors $w=(y;u;h)\in\mathcal E$ with $T_{p,1}(w)=0$ for the $2k$ points $p$, $T_{p',-1}(w)=0$ and $T_{c,1}(w)<0$. These $d$ forms are independent. Each cell $(t,\sigma)$ with $T_{t,\sigma}(w)\le0$ has $t\in Q(c)$. We have $h>0$, and $y$ is a positive multiple of the $y$ in Lemma 5.1.

Status: proved. Lean: `CountingPolytopes.lem_box5`.

In `Statements.lean`:

```lean
theorem lem_box5 {n k R : ℕ} [NeZero n] (hk : 1 ≤ k) (hR : 1 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * k)) (c : Ce k n) (e : Of k)
    (he : ∀ l b i, |(e l b i : ℝ)| ≤ 1 / (100 * k) * R) (e' : Fin k → ℤ) (he' : ∀ i, |(e' i : ℝ)| ≤ 1 / (100 * k) * R) :
    LinearIndependent ℝ (fun o : Option (Fin k × Bool) => TO (ptO R c e e' o)) ∧
    ∃ w : Sp k × ℝ, TO (c, false) w = -1 ∧ (∀ o, TO (ptO R c e e' o) w = 0) ∧
      (∀ x : Sp k × ℝ, (∀ o, TO (ptO R c e e' o) x = 0) → ∃ r : ℝ, x = r • w) ∧
      (∀ x : Sp k × ℝ, (∀ o, TO (ptO R c e e' o) x = 0) → TO (c, false) x < 0 → ∃ r : ℝ, 0 < r ∧ x = r • w) ∧
      (∀ s : Ce k n × Bool, TO s w ≤ 0 → InBox R c s.1) ∧
      0 < w.2 ∧ 0 < 2 * w.1.2 + w.2 ∧
      ∀ w0 : Sp k, w0 ∈ capRay R c e → ∃ r : ℝ, 0 < r ∧ w.1.1 = r • w0.1
```

Differences and notes:

- `ptO R c e e'` gives the `d` signed cells: the `2k` points with the sign `+`, and `p'` with the sign `-`. `capRay R c e` is the ray of Lemma 5.1 for the same points.
- "Exactly one ray" is stated as: `T_(c,1)(w) = -1`, and each common zero with `T_(c,1) < 0` is a positive multiple of `w`.
- In the coordinates `((y; h - u), 2u)` the number `w.2` is `2u` and `2 * w.1.2 + w.2` is `2h`. Lean also states `u > 0`, which is in the printed proof.
- Lean allows `k = 1`. It does not need that `n` is prime to 3.
- The proof is in `ShortProofs/BoxCapsOdd.lean`; it follows the printed proof.

Reader verdicts:

- `CountingPolytopes.lem_box5`: SAME, Lemma 5.2: Exactly one ray, the independence of the d forms, the cells with a value at most 0 lie over the box, h > 0, and y is a positive multiple of the y in Lemma 5.1. It adds u > 0. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Lemma 5.3

Printed text:

> We have $u>0$, $h>0$ and
> \[
> T_{t,1}(b_c)=\sum_mB_0(t_m-c_m)-B_0(2),\qquad T_{t,-1}(b_c)=\sum_mB_0(t_m-c_m)-B_0(1).
> \]
> The hole of $b_c$ contains $(c,\pm1)$, and each cell with $T_{t,\sigma}(b_c)\le0$ has $|t_m-c_m|\le2$ for all $m$. The forms $T_t$ with $t=c\pm2e_m$, $1\le m\le k$, have rank $2k$, and so have the forms $T_t$ with $t=c\pm e_m$. There are $d$ cells with independent forms that are $0$ at $b_c$. If $c\ne c'$, then the vectors $y$ of $b_c$ and $b_{c'}$ are independent.

Status: proved. Lean: `CountingPolytopes.lem_link`.

In `Statements.lean`:

```lean
theorem lem_link {k n : ℕ} [NeZero n] (hk : 1 ≤ k) (hn : 55 ≤ n) (ho : Odd n) :
    (∀ c : Ce k n,
      0 < (Short.Link.cap c).2 ∧ 0 < 2 * (Short.Link.cap c).1.2 + (Short.Link.cap c).2 ∧
      (∀ t : Ce k n, TO (t, false) (Short.Link.cap c) = ∑ m, V n (t m - c m).valMinAbs - V n 2 ∧
        TO (t, true) (Short.Link.cap c) = ∑ m, V n (t m - c m).valMinAbs - V n 1) ∧
      (∀ s : Bool, TO (c, s) (Short.Link.cap c) < 0) ∧
      (∀ (t : Ce k n) (s : Bool), TO (t, s) (Short.Link.cap c) ≤ 0 → ∀ m, |(t m - c m).valMinAbs| ≤ 2) ∧
      LinearIndependent ℝ (fun p : Fin k × Bool => TT (cu c p.1 (if p.2 then 2 else -2))) ∧
      LinearIndependent ℝ (fun p : Fin k × Bool => TT (cu c p.1 (if p.2 then 1 else -1))) ∧
      (∀ (m : Fin k) (b : Bool), TO (cu c m (if b then 2 else -2), false) (Short.Link.cap c) = 0 ∧ TO (cu c m (if b then 1 else -1), true) (Short.Link.cap c) = 0) ∧
      LinearIndependent ℝ (fun p : Option (Fin k × Bool) =>
        p.elim (TO (cu c ⟨0, hk⟩ 1, true)) fun p => TO (cu c p.1 (if p.2 then 2 else -2), false))) ∧
    ∀ c c' : Ce k n, c ≠ c' → ∀ r s : ℝ, r • (Short.Link.cap c).1.1 = s • (Short.Link.cap c').1.1 → r = 0 ∧ s = 0
```

Differences and notes:

- "Rank `2k`" is written as the independence of the `2k` forms.
- The proof is in `ShortProofs/LinkingCaps.lean`; it follows the printed proof. Second proof: `Short.Link.link_caps_short` in the same file. It is the form of the lemma that the count uses; the library has another proof of it.

Reader verdicts:

- `CountingPolytopes.lem_link`: STRONGER, Lemma 5.3: Every printed clause is there, in the coordinates z = h - u and v = 2u. Lean names the d independent forms that are 0 at b_c, where the paper says that they exist, and it allows k = 1 also. No printed clause is missing. A separate AI reader read the Lean statement and its definitions alone, without the printed text and the proof, and then compared them with the printed text.
- `Short.Link.link_caps_short`: WEAKER, Lemma 5.3: For n >= 64 there are vectors, one for each centre, whose cells with a value at most 0 lie in a box, with the kernels that Definition 3.2 needs and with independent y. Missing: that the vectors are the printed b_c, the display (5.4), the bound 2, and the printed cells that give the ranks. `CountingPolytopes.lem_link` has this. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Lemma 5.4

Printed text:

> Let $n$ be a prime number with $n>(d+1)!$, let $R$ and $c$ be as above, and let $\bar q=\lfloor\eta R\rfloor$. The $(2\bar q+1)^{kd}$ choices of the $d$ vectors $a_{m,\pm}$ (and $a'$ if $\delta=1$) in Lemma 5.1 or Lemma 5.2 give at least $(2\bar q+1)^{kd}/C_d$ different rays. The number $C_d$ depends only on $d$.

Status: proved. Lean: `CountingPolytopes.lem_rays_even`, `CountingPolytopes.lem_rays_odd`.

In `Statements.lean`:

```lean
theorem lem_rays_even {n k R : ℕ} [Fact n.Prime] (hk : 1 ≤ k) (hn : (2 * k + 1).factorial < n) (hR : 1 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * k)) (c : Ce k n) :
    (Ch k R).ncard = (2 * qb k R + 1) ^ (k * (2 * k)) ∧
    (∀ e ∈ Ch k R, ∃ w, capRay R c e = {x | ∃ r : ℝ, 0 < r ∧ x = r • w}) ∧
    ((2 * qb k R + 1 : ℕ) : ℝ) ^ (k * (2 * k)) / Cd (2 * k) ≤ (((fun e => capRay R c e) '' Ch k R).ncard : ℝ)

theorem lem_rays_odd {n k R : ℕ} [Fact n.Prime] (hk : 1 ≤ k) (hn : (2 * k + 2).factorial < n) (hR : 1 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * k)) (c : Ce k n) :
    (ChO k R).ncard = (2 * qb k R + 1) ^ (k * (2 * k + 1)) ∧
    (∀ e ∈ ChO k R, ∃ w, capRayO R c e.1 e.2 = {x | ∃ r : ℝ, 0 < r ∧ x = r • w}) ∧
    ((2 * qb k R + 1 : ℕ) : ℝ) ^ (k * (2 * k + 1)) / Cd (2 * k + 1) ≤ (((fun e : Of k × (Fin k → ℤ) => capRayO R c e.1 e.2) '' ChO k R).ncard : ℝ)
```

Differences and notes:

- The three parts of the conclusion: the number of the choices is `(2q̄+1)^(kd)`; each choice gives a ray; the number of the different rays of all choices is at least `(2q̄+1)^(kd) / C_d`, as an inequality
  of real numbers.
- `Ch k R` and `ChO k R` are the sets of the choices for even and for odd `d`, `qb k R` is `q̄ = ⌊ηR⌋`, and `capRay` and `capRayO` are the rays of Lemmas 5.1 and 5.2, as sets of vectors.
- `C_d` is the explicit number `Cd d`, a function of `d` only. It is smaller than the number in the printed proof, because Lean counts the cells without their signs.
- Lean allows `k = 1`.
- The proof is in `ShortProofs/RaysInBox.lean`. It takes the step "few cells on one ray" from the library.

Reader verdicts:

- `CountingPolytopes.lem_rays_even`: SAME, Lemma 5.4, even d: The number of choices, each choice gives one ray, and the lower bound for the number of different rays with a constant that depends only on d. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.lem_rays_odd`: SAME, Lemma 5.4, odd d: The same for odd d, with the additional vector a'. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Lemma 5.5

Printed text:

> Let $R\theta\le1/(10k)$ and $M\le\lfloor L/(3R)\rfloor^k$. If $\delta=1$, let also $R\ge2$ and $M\ge2$. We take $M$ of these boxes. For $\delta=0$ we choose a vector as in Lemma 5.1 in each box. For $\delta=1$ we take the linking caps $b_c$ in the first two boxes $Q(c)$ and choose a vector as in Lemma 5.2 in each other box. These $M$ vectors are admissible.

Status: proved. Lean: `CountingPolytopes.lem_families_even`, `CountingPolytopes.lem_families_odd`.

In `Statements.lean`:

```lean
theorem lem_families_even {n m : ℕ} [NeZero n] (hn : 200 ≤ n) {R : ℕ} (hR : 1 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * ((m + 1 : ℕ) : ℝ))) :
    ∃ c : Fin ((n / 16 / (3 * R)) ^ (m + 1)) → Ce (m + 1) n,
      (∀ i t, InBox R (c i) t → Om0 t) ∧ (∀ i j t, InBox R (c i) t → InBox R (c j) t → i = j) ∧
      ∀ (M : ℕ) (σ : Fin M → Fin ((n / 16 / (3 * R)) ^ (m + 1))), Function.Injective σ → ∀ w : Fin M → Sp (m + 1),
        (∀ i, ∃ e ∈ Ch (m + 1) R, w i ∈ capRay R (c (σ i)) e) → AdmPE n w ∧ AdmE n w

theorem lem_families_odd {n m : ℕ} [NeZero n] (hn : 200 ≤ n) (ho : Odd n) {R : ℕ} (hR : 2 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * ((m + 1 : ℕ) : ℝ))) :
    ∃ c : Fin ((n / 16 / (3 * R)) ^ (m + 1)) → Ce (m + 1) n,
      (∀ i t, InBox R (c i) t → Om0 t) ∧ (∀ i j t, InBox R (c i) t → InBox R (c j) t → i = j) ∧
      ∀ (M : ℕ) (hM : 2 ≤ M) (σ : Fin M → Fin ((n / 16 / (3 * R)) ^ (m + 1))), Function.Injective σ → ∀ w : Fin M → Sp (m + 1) × ℝ,
        w ⟨0, by omega⟩ = Short.Link.cap (c (σ ⟨0, by omega⟩)) → w ⟨1, by omega⟩ = Short.Link.cap (c (σ ⟨1, by omega⟩)) →
        (∀ i : Fin M, 2 ≤ (i : ℕ) → ∃ e ∈ ChO (m + 1) R, w i ∈ capRayO R (c (σ i)) e.1 e.2) → AdmPO n w ∧ AdmO n w
```

Differences and notes:

- `n / 16` is `L`, and `Om0` is the printed set `Ω₀`. The paper fixes `⌊L/(3R)⌋^k` disjoint boxes in `Ω₀`. Lean says that such boxes exist, and it proves the lemma for each choice of `M` of them. The
  choice is the injective map `σ`; it exists exactly if `M ≤ ⌊L/(3R)⌋^k`.
- The vector is chosen separately in each box. For odd `d` the first two boxes have the numbers 0 and 1, and `Short.Link.cap c` is the linking cap `b_c`.
- The conclusion is Definition 3.2 in the printed form (`AdmPE`, `AdmPO`) and in the kernel form (`AdmE`, `AdmO`).
- The paper has `n` prime. Lean uses only `n ≥ 200`, and for odd `d` that `n` is odd. Lean allows `k = 1` for even and for odd `d`.
- The proof is in `ShortProofs/BoxFamilies.lean`; it follows the printed proof.

Reader verdicts:

- `CountingPolytopes.lem_families_even`: SAME, Lemma 5.5, even d: The disjoint boxes are fixed first; then each choice of M of them and of a ray in each gives admissible vectors. It does not need that n is a prime number. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.lem_families_odd`: SAME, Lemma 5.5, odd d: The same for odd d with R >= 2, M >= 2 and the linking caps in the first two boxes. It needs only that n is odd. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Proposition 5.6

Printed text:

> (a) Each combinatorial type of $d$-polytopes with $N$ vertices has at least $N!/N^d$ labelled types.
>
> (b) Let $d\ge4$ and $\varepsilon>0$. For all sufficiently large $N$ there are at least
> \[
> N^{(d(\lfloor d/2\rfloor-1)+1-\varepsilon)N}
> \]
> labelled types of projectively unique $d$-polytopes with $N$ vertices.
>
> (c) Let $d\ge1$ and $\varepsilon>0$. For all sufficiently large $N$ there are at most $N^{(d^2-1+\varepsilon)N}$ combinatorial types of $d$-polytopes with $N$ vertices.

Status: proved. Lean: `CountingPolytopes.Labelled.labelled_of_type`, `CountingPolytopes.Labelled.labelled_lower`, `CountingPolytopes.Labelled.types_upper`, `CountingPolytopes.Labelled.card_aut_le`.

Hypotheses: none.

The Lean statements, as Lean prints them:

```lean
theorem CountingPolytopes.Labelled.labelled_of_type {N d : ℕ} {v : Fin N → Fin d → ℝ} (hv : PU6.IsPolytope v) :
  ↑N.factorial / ↑N ^ d ≤
    ↑(Nat.card (CountingPolytopes.Labelled.LabelledTypes d N fun (w : Fin N → Fin d → ℝ) ↦ PU6.CombEquiv v w))

theorem CountingPolytopes.Labelled.labelled_lower (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ↑N ^ ((↑d * (↑(d / 2) - 1) + 1 - ε) * ↑N) ≤
          ↑(Nat.card (CountingPolytopes.Labelled.LabelledTypes d N PU6.ProjectivelyUnique))

theorem CountingPolytopes.Labelled.types_upper (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ↑(Nat.card (CountingPolytopes.Labelled.Types d N fun (x : Fin N → Fin d → ℝ) ↦ True)) ≤
          ↑N ^ ((↑d ^ 2 - 1 + ε) * ↑N)

theorem CountingPolytopes.Labelled.card_aut_le {N d : ℕ} {v : Fin N → Fin d → ℝ} (hv : PU6.IsPolytope v) :
  Nat.card { σ : Equiv.Perm (Fin N) // PU6.IsCombIso v v σ } ≤ N ^ d
```

Differences and notes:

Printed display (1.2): "$u(d,N)$ is the number of types of projectively unique $d$-polytopes with $N$ vertices." "For each $d\ge4$, each $\varepsilon>0$ and all large $N$ we have $N^{(d(\lfloor d/2\rfloor-1)-\varepsilon)N} \le u(d,N) \le N^{(d^2-1+\varepsilon)N}$, where the second inequality uses [Al, Theorem 5.1]."
* LabelledTypes d N P : the sets of the vertex sets of the faces of the d-polytopes with the vertices v 0, ..., v (N-1) and the property P. So two polytopes have the same labelled type exactly if the identity of the labels is an isomorphism of the face lattices. Types d N P : the classes of these polytopes up to combinatorial equivalence. Both are finite, so `Nat.card` is the true number.
* card_aut_le : a d-polytope with N vertices has at most N^d combinatorial automorphisms.
* labelled_of_type : part (a). The labelled types of the type of v are those of the polytopes that are combinatorially equivalent to v.
* labelled_lower : part (b), with no hypothesis.
* alon_bound : the bound of Alon (The number of polytopes, configurations and real matroids, 1986, Theorem 5.1), for each d ≥ 1, as the paper cites it: "the number of labelled types is at most $N^{(d^2+\varepsilon)N}$ for each $\varepsilon>0$ and all large $N$". No hypothesis.
* types_upper : part (c), with no hypothesis.
* unique_types_upper : the same bound for u(d, N). With Theorem 1.1 it is display (1.2) with d² - 1 in the place of d².
Differences from the text: (1) The library counts a labelled type by its set of faces. (2) In the proof the d vertices come from successive quotients by rays, not from a complete flag that is chosen first.

Reader verdicts:

- `CountingPolytopes.Labelled.labelled_of_type`: SAME, Proposition 5.6 (a): Every d-polytope with N vertices, no hypothesis; at least N!/N^d labelled face systems are realized by polytopes of its type. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.Labelled.labelled_lower`: SAME, Proposition 5.6 (b): The same exponent, labelled projectively unique types, the bound on N after epsilon; d >= 4 is the printed range. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.Labelled.types_upper`: SAME, Proposition 5.6 (c): The same exponent, all unlabelled types. When this verdict was given, the bound of Alon was a named hypothesis; now the library proves it, and the condition `1 ≤ d` of the print stands in its place; nothing else in the statement changed. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.Labelled.card_aut_le`: SAME, the step |Aut| <= N^d in the proof of Proposition 5.6 (a): For all N and d, at most N^d permutations of the labels keep the faces. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Third reading, 29 December 2026, of the statements of `counting-polytopes-v1.3`: an AI reader had the Lean statements without names and proofs, among altered statements that it had to find, wrote down what each one says, and only then compared it with the present printed text ([`READING.md`](Readings/ChangedStatements/READING.md) in `CountingPolytopes/Readings/ChangedStatements/`). MATCH means that the statement says the compared text.

- `CountingPolytopes.Labelled.alon_bound`: MATCH with the sentence of Section 1 that cites the bound of Alon. It holds for each `d ≥ 1`.
- `CountingPolytopes.Labelled.types_upper`: MATCH, the whole of part (c).

## Theorem 5.7

Printed text:

> Let $d\ge4$ and $\varepsilon>0$. There is a number $c>0$ with the following property. For all sufficiently large $N$ there is a prime number $n\ge cN$ such that at least $N^{(d(\lfloor d/2\rfloor-1)-\varepsilon)N}$ combinatorial types of projectively unique $d$-polytopes with exactly $N$ vertices satisfy:
>
> (a) the least field of the type is $\mathbb Q\bigl(\cos\frac{2\pi}n\bigr)$, and this field has degree $\frac{n-1}2$ over $\mathbb Q$;
>
> (b) no polytope of the type has all its vertices on a sphere.

Status: proved. Lean: `CountingPolytopes.OneLeast.count_one_field`, `CountingPolytopes.CountLaws.count_large_fields`.

In `Remarks/OneLeastField.lean`:

```lean
theorem count_one_field (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ n : ℕ, n.Prime ∧ c * N ≤ n ∧ 2 * finrank ℚ ℚ⟮Real.cos (2 * Real.pi / n)⟯ + 1 = n ∧
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ K ∧
      (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧
      ∀ t, IsLeastField (v t) ℚ⟮Real.cos (2 * Real.pi / n)⟯ ∧
        ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ), PU6.IsPolytope w → PU6.CombEquiv (v t) w → ∀ (z : Fin d → ℝ) (R : ℝ), ¬ ∀ i, ∑ j, (w i j - z j) ^ 2 = R
```

Differences and notes:

* count_one_field : the theorem. The types are given as a list of `K` polytopes, no two of them combinatorially equivalent, with `K` at least the printed number. The degree `f` is stated as `2 f + 1 = n`. `IsLeastField v K` is the definition of Section 2: for each subfield `L` of `ℝ`, some polytope of the type has all vertex coordinates in `L` if and only if `K ⊆ L`. No published result is assumed.
* For the vectors in boxes the Lean proof applies an `L`-linear projection of `ℝ` onto `L` to the coordinates. The print takes each vertex as the common kernel of the valid forms (Lemma 3.4), whose coefficients are in `L`. For odd `d` Lean divides by another positive form of the same kind.
* count_large_fields : an earlier form of (a): each number field `L ⊂ ℝ` that contains all vertex coordinates of a polytope of one of the types has degree at least `cN` over `ℚ`. It follows from the printed (a), with another `c`. The entry on the slack ideals uses this form.

Reader verdicts:

- `CountingPolytopes.OneLeast.count_one_field`: SAME, Theorem 5.7: c depends on d and epsilon, as printed; both (a) and (b) are there. The Lean statement was read without its proof and compared with the printed text.
- `CountingPolytopes.CountLaws.count_large_fields`: SAME, Theorem 5.7: c is chosen after d and epsilon and before N; the count, the degree >= cN and "not on a sphere" hold for every equivalent polytope. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

The verdict on `count_large_fields` is older: it compares with an earlier printed text, in which (a) was the lower bound for the degree. No reader repeated it.

## Section 5.7: the slack ideals of the types of Theorem 5.7

Printed text:

> More generally, each number field $L\subset\mathbb R$ that contains all vertex coordinates of a polytope of these types has degree at least $\frac{n-1}2$, so at least $\frac c3N$. The slack ideals of these types are not toric, by [GMTW, Corollary 5.1].

Status: proved. Lean: `CountingPolytopes.ToricRational.not_toric_of_degree`, `CountingPolytopes.ToricRational.rational_of_toric`, `CountingPolytopes.SlackLargeFields.large_types_not_toric`, `CountingPolytopes.LargeFieldTypes.large_field_types`.

Differences and notes:

`not_toric_of_degree`: if each combinatorially equivalent polytope with coordinates in a number field `L` has `c N ≤ [L:ℚ]`, which is the earlier form of part (a) of Theorem 5.7 (see the entry on this theorem), and `N > 1/c`, then the slack ideal is not toric. `rational_of_toric` is the step for which the paper cites [GMTW]; it is proved for projectively unique polytopes and is not a hypothesis. `large_types_not_toric` gives, for large `N`, a family of the size of Theorem 5.7 without rational coordinates and without toric slack ideals.

`large_field_types` (file `Remarks/LargeFieldTypes.lean`) has the earlier form of Theorem 5.7 and both sentences for one family of types and one number `c`. In this form (a) is only the lower bound `c N ≤ [L:ℚ]`; the prime number `n`, the least field and its degree are in `CountingPolytopes.OneLeast.count_one_field`. The theorem has, for each polytope that is combinatorially equivalent to one of the family, this lower bound, part (b), and, if `N > 1/c`, "not all coordinates are rational" and "the slack ideal is not toric". The condition `N > 1/c` holds for all sufficiently large `N`. The corollary that the paper cites is not a hypothesis. The first printed sentence is `count_large_fields` of the entry on Theorem 5.7, with some constant in the place of `c/3`.

Reader verdicts:

- `CountingPolytopes.ToricRational.not_toric_of_degree`: SAME, after Theorem 5.7, the slack ideals are not toric: Its hypotheses are projective uniqueness, part (a) with the same c, and N > 1/c. The printed sentence on rational coordinates is not a conclusion. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.ToricRational.rational_of_toric`: WEAKER, Sections 9 and 5, the cited step from a toric slack ideal to rational coordinates: Missing: polytopes that are not projectively unique. It is enough for both uses in the paper. `CountingPolytopes.SlackIdealsNotToric.slack_not_toric` and `CountingPolytopes.LargeFieldTypes.large_field_types` are the two uses. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SlackLargeFields.large_types_not_toric`: WEAKER, after Theorem 5.7: Missing: that its types are those of Theorem 5.7. It gives a family of the same size with both conclusions, but without part (a) and part (b), so its c is not tied to the printed one. `LargeFieldTypes.large_field_types` has all of this for one family. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.LargeFieldTypes.large_field_types`: SAME, Theorem 5.7 and the two sentences after its proof: c depends on d and epsilon only and comes before N; the count, exactly N vertices, uniqueness, inequivalence, (a), (b), and for N > 1/c no rational coordinates and a slack ideal that is not toric. "Toric" is the definition of the cited paper. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

The verdicts on `not_toric_of_degree`, `large_types_not_toric` and `large_field_types` are older: they compare with an earlier printed text, in which part (a) of Theorem 5.7 was the lower bound for the degree. No reader repeated them.

## Proposition 5.8

Printed text:

> Let $d\ge4$ and $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(d(\lfloor d/2\rfloor-1)-\varepsilon)N}$ projectively unique $d$-polytopes with exactly $N$ vertices and with one and the same flag vector, no two of them combinatorially equivalent.

Status: proved. Lean: `CountingPolytopes.CountLaws.count_same_flags`.

The Lean statement, as Lean prints it:

```lean
theorem CountingPolytopes.CountLaws.count_same_flags (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
          ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑K ∧
            (∀ (t : Fin K), PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧
              (∀ (t t' : Fin K), t ≠ t' → ¬PU6.CombEquiv (v t) (v t')) ∧
                ∀ (t t' : Fin K),
                  CountingPolytopes.SameFlags.flagVector (v t) = CountingPolytopes.SameFlags.flagVector (v t')
```

Differences and notes:

* count_same_flags : for d ≥ 4 and ε > 0 there is N0 so that for all N ≥ N0 there are K ≥ N^((d(⌊d/2⌋-1)-ε)N) projectively unique d-polytopes with exactly N vertices, pairwise not combinatorially equivalent, all with the same flag vector.
* flagVector v S : for a set S of dimensions in {0, ..., d-1}, the number of chains of faces with exactly the dimensions of S. A face is a set Z of vertices with `PU6.IsFace v Z`, and its dimension is the rank of the vectors (1, v i), i in Z, minus one.

Reader verdicts:

- `CountingPolytopes.CountLaws.count_same_flags`: SAME, Proposition 5.8: The same count, one flag vector for all listed polytopes, all sets S of dimensions. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Theorem 5.9

Printed text:

> Let $d\ge4$ and $k=\lfloor d/2\rfloor$. There is a constant $c$ that depends only on $d$ such that for all sufficiently large $N$
> \[
> \log u(d,N)\ \ge\ d(k-1)\,N\log N\;-\;dk\,N\log\log N\;-\;c\,N .
> \]

Status: proved. Lean: `CountingPolytopes.SecondOrder.count_second_order`.

The Lean statement, as Lean prints it:

```lean
theorem CountingPolytopes.SecondOrder.count_second_order (d : ℕ) (hd : 4 ≤ d) :
  ∃ (c : ℝ) (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
          Real.exp (↑d * (↑(d / 2) - 1) * ↑N * Real.log ↑N - ↑d * ↑(d / 2) * ↑N * Real.log (Real.log ↑N) - c * ↑N) ≤
              ↑K ∧
            (∀ (t : Fin K), PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧
              ∀ (t t' : Fin K), t ≠ t' → ¬PU6.CombEquiv (v t) (v t')
```

Differences and notes:

Difference from the text: the paper has the number `u(d,N)` of the types, and Lean gives a list of `K` polytopes, no two of them combinatorially equivalent, with `K` at least the bound.
* count_second_order : for d ≥ 4 there are a real c and an N0 so that for all N ≥ N0 there are K ≥ exp(d(⌊d/2⌋-1) N log N - d⌊d/2⌋ N log log N - c N) projectively unique d-polytopes with exactly N vertices, pairwise not combinatorially equivalent. The constant c depends only on d. No hypothesis.
In Lean `N * Real.log N` is the product, and `Real.log (Real.log N)` is log log N.

Reader verdicts:

- `CountingPolytopes.SecondOrder.count_second_order`: SAME, Theorem 5.9: K inequivalent projectively unique polytopes with K >= the exponential is the bound for log u(d,N); c depends on d only. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Text after Theorem 5.9

Printed text:

> [...] there is a constant $c'>0$ that depends only on $d$ such that for all sufficiently large $N$ there is a prime number $n\ge N/(c'\log N)$ with the following property. The bound of Theorem 5.9 holds for the number of the types of projectively unique $d$-polytopes with exactly $N$ vertices that have two further properties. They have the least field $\mathbb Q(\cos\frac{2\pi}n)$, of degree $\frac{n-1}2$ over $\mathbb Q$, and they have no realization with all vertices on a sphere.

Status: proved. Lean: `CountingPolytopes.OneLeast.second_one_field`.

In `Remarks/OneLeastField.lean`:

```lean
theorem second_one_field (d : ℕ) (hd : 4 ≤ d) : ∃ c c' : ℝ, 0 < c' ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ n : ℕ, n.Prime ∧ (N : ℝ) / (c' * Real.log N) ≤ n ∧ 2 * finrank ℚ ℚ⟮Real.cos (2 * Real.pi / n)⟯ + 1 = n ∧
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
      Real.exp ((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) * N * Real.log N - (d : ℝ) * ((d / 2 : ℕ) : ℝ) * N * Real.log (Real.log N) - c * N) ≤ K ∧
      (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧
      ∀ t, IsLeastField (v t) ℚ⟮Real.cos (2 * Real.pi / n)⟯ ∧
        ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ), PU6.IsPolytope w → PU6.CombEquiv (v t) w → ∀ (z : Fin d → ℝ) (R : ℝ), ¬ ∀ i, ∑ j, (w i j - z j) ^ 2 = R
```

Differences and notes:

* The constant `c` of the bound is a new constant for this family; Lean does not say that it is the `c` of Theorem 5.9. Both constants depend only on `d`. No published result is assumed.

Reader verdicts:

- `CountingPolytopes.OneLeast.second_one_field`: SAME, the text after Theorem 5.9. The Lean statement was read without its proof and compared with the printed text.

## Section 5.10: the order of the number of facets

Printed text:

> By the Upper Bound Theorem a $d$-polytope with $N$ vertices has at most a constant times $N^{\lfloor d/2\rfloor}$ facets, where the constant depends only on $d$. The next proposition shows that very many projectively unique polytopes reach this order.

Status: proved. Lean: `CountingPolytopes.FacetBound.facets_order`, `CountingPolytopes.FacetBound.facets_le`.

Differences and notes:

`facets_order`: the first sentence, with the constant `2^(⌊d/2⌋+1)`. `facets_le`: at most `2 ∑_(j ≤ ⌊d/2⌋) C(N, j)` facets. Both have a proof of their own; the Upper Bound Theorem, which gives the exact maximum, is not stated and not used. The second sentence is Proposition 5.10.

Reader verdicts:

- `CountingPolytopes.FacetBound.facets_order`: SAME, Section 5.10, the first sentence: The constant depends only on d. That the order is reached is not stated. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.FacetBound.facets_le`: STRONGER, Section 5.10, the first sentence: An explicit bound, 2 times the sum of C(N,j) for j <= floor(d/2). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Proposition 5.10

Printed text:

> Let $d\ge4$ and $\varepsilon>0$. There is a number $c>0$ such that for all sufficiently large $N$ there are at least $N^{(d(\lfloor d/2\rfloor-1)-\varepsilon)N}$ projectively unique $d$-polytopes with exactly $N$ vertices and at least $c\,N^{\lfloor d/2\rfloor}$ facets, no two of them combinatorially equivalent.

Status: proved. Lean: `CountingPolytopes.ManyFacets.count_many_facets`.

The Lean statement, as Lean prints it:

```lean
theorem CountingPolytopes.ManyFacets.count_many_facets (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (c : ℝ),
    0 < c ∧
      ∃ (N0 : ℕ),
        ∀ (N : ℕ),
          N0 ≤ N →
            ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
              ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑K ∧
                (∀ (t : Fin K), PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧
                  (∀ (t t' : Fin K), t ≠ t' → ¬PU6.CombEquiv (v t) (v t')) ∧
                    ∀ (t : Fin K), c * ↑N ^ (d / 2) ≤ ↑(CountingPolytopes.ManyFacets.facets (v t))
```

Differences and notes:

* facets v : the number of the faces Z of v for which the vectors (1, v i), i in Z, have the rank d. For a d-polytope these are the faces of dimension d - 1.
* count_many_facets : for d ≥ 4 and ε > 0 there are c > 0 and N0 so that for all N ≥ N0 there are K ≥ N^((d(⌊d/2⌋-1)-ε)N) projectively unique d-polytopes with exactly N vertices, pairwise not combinatorially equivalent, each with at least c N^⌊d/2⌋ facets. The constant c depends on d and ε. No hypothesis.

Reader verdicts:

- `CountingPolytopes.ManyFacets.count_many_facets`: SAME, Proposition 5.10: The same count, each polytope has at least c N^floor(d/2) facets, c chosen before N. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Section 5.10: the dual polytopes

Printed text:

> The dual of a projectively unique polytope is projectively unique [McMullen, Theorem 3.3]. So Theorem 1.1, and also Theorem 1.2, which is proved in Sections 7 to 9, are true with the number of facets in the place of the number of vertices.

Status: proved. Lean: `CountingPolytopes.Duals.dual_unique`, `CountingPolytopes.Duals.exists_dual`, `CountingPolytopes.Duals.theorem_1_1_facets` and `CountingPolytopes.Duals.theorem_1_2_facets`.

Differences and notes:

`Faces v` is the face lattice, and `IsDual v w` says that there is an order-reversing bijection of the face lattices. `facetNumber v` counts the maximal proper faces. The theorem that the paper cites is proved here and is not a hypothesis.

For each `d ≥ 4` and `N ≥ d + 15`, apply `exists_dual` to the polytope from Theorem 1.2. Its dual is projectively unique by `dual_unique` and has exactly `N` facets, one per original vertex.

```lean
theorem theorem_1_2_facets (d : ℕ) (hd : 4 ≤ d) (N : ℕ) (hN : d + 15 ≤ N) :
    ∃ (n : ℕ) (w : Fin n → Fin d → ℝ), IsPolytope w ∧ ProjectivelyUnique w ∧ facetNumber w = N
```

Reader verdicts:

- `CountingPolytopes.Duals.dual_unique`: SAME, Section 5.10, the first sentence of the last paragraph: Every combinatorial dual of a projectively unique d-polytope is projectively unique. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.Duals.exists_dual`: WEAKER, Section 5.10, the first sentence of the last paragraph: Missing: the projective uniqueness of the dual, which `dual_unique` gives. Given: each d-polytope has a dual, with the numbers of vertices and facets exchanged. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.Duals.theorem_1_2_facets` — WEAKER (second AI reader, 29 December 2026): the statement is the facet form of Theorem 1.2 alone. It does not state the facet form of the counting theorem or the duality of projective uniqueness in general.
- `CountingPolytopes.Duals.theorem_1_1_facets`: SAME, Section 5.10, Theorem 1.1 for facets: The same d, exponent and large N, exactly N facets, pairwise not equivalent. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Theorem 5.11

Printed text:

> Let $d\ge4$ and $k=\lfloor d/2\rfloor$. There is a constant $c$ that depends only on $d$ such that for all sufficiently large $N$ there are at least
> \[
> \exp\bigl(d(k-1)\,N\log N-dk\,N\log\log N-c\,N\bigr)
> \]
> combinatorial types of simplicial $d$-polytopes with exactly $N$ vertices. In particular, for each $\varepsilon>0$ there are at least $N^{(d(k-1)-\varepsilon)N}$ types for all large $N$.

Status: proved. Lean: `CountingPolytopes.Simplicial.count_simplicial`, `CountingPolytopes.Simplicial.count_simplicial_eps`.

The Lean statements, as Lean prints them:

```lean
theorem CountingPolytopes.Simplicial.count_simplicial (d : ℕ) (hd : 4 ≤ d) :
  ∃ (c : ℝ) (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
          Real.exp (↑d * (↑(d / 2) - 1) * ↑N * Real.log ↑N - ↑d * ↑(d / 2) * ↑N * Real.log (Real.log ↑N) - c * ↑N) ≤
              ↑K ∧
            (∀ (t : Fin K), PU6.IsPolytope (v t) ∧ CountingPolytopes.Simplicial.IsSimplicial (v t)) ∧
              ∀ (t t' : Fin K), t ≠ t' → ¬PU6.CombEquiv (v t) (v t')

theorem CountingPolytopes.Simplicial.count_simplicial_eps (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
          ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑K ∧
            (∀ (t : Fin K), PU6.IsPolytope (v t) ∧ CountingPolytopes.Simplicial.IsSimplicial (v t)) ∧
              ∀ (t t' : Fin K), t ≠ t' → ¬PU6.CombEquiv (v t) (v t')
```

Differences and notes:

* count_simplicial : for d ≥ 4 there are a real c and an N0 so that for all N ≥ N0 there are K ≥ exp(d(⌊d/2⌋-1) N log N - d⌊d/2⌋ N log log N - c N) simplicial d-polytopes with exactly N vertices, pairwise not combinatorially equivalent.
* count_simplicial_eps : for d ≥ 4 and ε > 0 there are for all large N at least N^((d(⌊d/2⌋-1)-ε)N) such polytopes.
No hypothesis. Projective uniqueness is not claimed; for d ≥ 4 these polytopes are not projectively unique for large N, by `CountingPolytopes.MovingVertices.not_unique` (file `Remarks/MovingVertices.lean`). `IsSimplicial` is in SimplicialBase.
* IsSimplicial v : for each proper face Z of the family v the points v i, i in Z, are affinely independent. For a d-polytope with the vertices v i this says that each proper face is a simplex. The statement of the other results on simplicial polytopes uses it.

Reader verdicts:

- `CountingPolytopes.Simplicial.count_simplicial`: SAME, Theorem 5.11, the first bound: The same exponential bound, simplicial, inequivalent, exactly N vertices, c depends on d only. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.Simplicial.count_simplicial_eps`: SAME, Theorem 5.11, "In particular": The same epsilon bound for simplicial types; with `count_simplicial` it covers the whole theorem. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Proposition 6.1

Printed text:

> Let $d\ge4$, let $F\subset\mathbb R$ be a number field, and let $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(4-\varepsilon)N}$ combinatorial types of projectively unique $d$-polytopes with exactly $N$ vertices and with the least field $F$. For $F=\mathbb Q$ each of these types has a realization with rational coordinates.

Status: proved. Lean: `CountingPolytopes.FieldTypes.types_with_field`, `CountingPolytopes.FieldTypes.rational_types`.

In `Remarks/GivenLeastField.lean`:

```lean
theorem types_with_field (d : ℕ) (hd : 4 ≤ d) (F : Subfield ℝ) (hF : FiniteDimensional ℚ F) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (k : ℕ) (v : Fin k → Fin N → Fin d → ℝ), (N : ℝ) ^ ((4 - ε) * N) ≤ k ∧
      (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t) ∧
        ∀ L : Subfield ℝ, (∃ (κ : Type) (_ : Fintype κ) (y : κ → Fin d → ℝ), PU6.IsPolytope y ∧ PU6.CombEquiv (v t) y ∧ ∀ i j, y i j ∈ L) ↔ F ≤ L) ∧
      ∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')
theorem rational_types (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (k : ℕ) (v : Fin k → Fin N → Fin d → ℝ), (N : ℝ) ^ ((4 - ε) * N) ≤ k ∧
      (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t) ∧
        ∃ (κ : Type) (_ : Fintype κ) (q : κ → Fin d → ℚ), PU6.IsPolytope (fun i j => (q i j : ℝ)) ∧ PU6.CombEquiv (v t) (fun i j => (q i j : ℝ))) ∧
      ∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')
```

Differences and notes:

* The types are given as a list of `k` polytopes, no two of them combinatorially equivalent, with `k` at least the printed number. The least field is written out as in Section 2.
* `rational_types` is the second sentence as a count: at least `N^((4-ε)N)` types with a polytope whose coordinates are rational numbers.
* Proposition 11.6 of the companion paper [CI] is used as a proved theorem (`UniquePolytopes.Strength.field_count_four`); it is not a hypothesis.

Reader verdicts:

- `CountingPolytopes.FieldTypes.types_with_field`: SAME, the first sentence. The Lean statement was read without its proof and compared with the printed text.
- `CountingPolytopes.FieldTypes.rational_types`: SAME, the second sentence. The Lean statement was read without its proof and compared with the printed text.

## Theorem 6.2

Printed text:

> Let $d\ge4$, and let
> \[
> e=d(\lfloor d/2\rfloor-1).
> \]
> Let $F\subset\mathbb R$ be a number field, and let $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(e-\varepsilon)N}$ combinatorial types of projectively unique $d$-polytopes with exactly $N$ vertices and with the least field $F$. For $F=\mathbb Q$ each of these types has a realization with rational coordinates.

Status: proved. Lean: `UniquePolytopes.Seg.every_dimension`, `UniquePolytopes.Product.even_dimensions`, `UniquePolytopes.Seg.odd_dimensions`.

`UniquePolytopes.Seg.every_dimension` in `Remarks/GivenField/OddFieldCount.lean`:

```lean
theorem every_dimension (d : ℕ) (hd : 4 ≤ d) (F : Subfield ℝ) (hF : FiniteDimensional ℚ F) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (k : ℕ) (v : Fin k → Fin N → Fin d → ℝ), (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ k ∧
      (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ F ≤ L) ∧
      ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t')
```

Differences and notes:

* `every_dimension` is the whole theorem. Its proof has two cases: `even_dimensions` (file `Remarks/GivenField/GivenFieldCount.lean`) is the same statement for even `d`, and `odd_dimensions` (file `Remarks/GivenField/OddFieldCount.lean`) is the same statement for odd `d ≥ 5`.
* The types are given as a list of `k` polytopes, no two of them combinatorially equivalent, with `k` at least the printed number. The least field is written out as in Section 2; `Challenge` is the namespace `UniquePolytopes.Challenge`. `d / 2` between natural numbers is `⌊d/2⌋`.
* The sentence on `F = ℚ` has no theorem of its own. It is the case `F = L = ℚ` of the last property: the type has a polytope with all coordinates in the smallest subfield of `ℝ`.
* The hand proof is in the comments of the 24 modules of `Remarks/GivenField/`. The printed proof takes the same way; nobody has compared the two line by line.
* For `d = 4` the theorem uses Proposition 6.1. No published result is a hypothesis.
* `UniquePolytopes.Product.odd_dimensions` in `GivenFieldCount.lean` is a weaker bound for odd `d`, with the exponent `(d-1)(⌊d/2⌋-1)`. The paper does not state it.

Reader verdicts:

- `UniquePolytopes.Seg.every_dimension`: SAME, Theorem 6.2, for all `d ≥ 4`, with the sentence on `F = ℚ`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `UniquePolytopes.Product.even_dimensions`: SAME, the statement for even `d`, with the sentence on `F = ℚ`. The Lean statement was read without its proof and compared with a text for all `d ≥ 4` that has the exponent `2⌊d/2⌋(⌊d/2⌋-1)`, which is `d(⌊d/2⌋-1)` for even `d`.
- `UniquePolytopes.Seg.odd_dimensions`: WEAKER, Theorem 6.2: only odd `d`. For odd `d` it is the same statement, and `every_dimension` has all `d`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Definition 7.1

Printed text:

> An *incidence table* $\mathcal T$ consists of a finite set of *vertices* and a finite list of *rows*, and each row is a set of vertices. We say that a vertex is *on* a row or *off* it. A *realization* of $\mathcal T$ in $\mathbb R^{d+1}$ consists of a vector $x_v$ for each vertex $v$ and a form $h_f$ for each row $f$ such that the vectors $x_v$ span $\mathbb R^{d+1}$ and
> \[
> h_f(x_v)=0\ \text{ if $v$ is on $f$},\qquad h_f(x_v)>0\ \text{ if $v$ is off $f$.}
> \]
> The table is *separating* if for each ordered pair of different vertices $v,w$ there is a row that $v$ is on and $w$ is off. It is *rigid* if for each two realizations $(x,h)$ and $(x',h')$ in $\mathbb R^{d+1}$ there are a linear bijection $g$ and numbers $c_v>0$ with $x'_v=c_v\,g(x_v)$ for all $v$.

Status: definition. Lean: `Short.Table.IncidenceTable`, `Short.Table.Realization`, `Short.Table.Separating`, `Short.Table.Rigid`; for the tables of the paper
`CountingPolytopes.PrintedTables.hub_table`, `CountingPolytopes.PrintedTables.table21_properties`, `CountingPolytopes.PrintedTables.table22_properties`.

In `PrintedTables.lean`, the properties of the tables `ℋ_n`, `𝒯₂₁` and `𝒯₂₂` that Sections 8 and 9 claim:

```lean
theorem hub_table {n : ℕ} (hn : 6 ≤ n) : Nat.card {v // PT4.HubN.Ok n v} = n + 17 ∧ Separating (hubTable n) ∧ Rigid (hubTable n) 4 ∧ ∃ x h, Realization (hubTable n) 4 x h

theorem table21_properties : Separating table21 ∧ Rigid table21 4 ∧ ∃ x h, Realization table21 4 x h

theorem table22_properties : Separating table22 ∧ Rigid table22 4 ∧ ∃ x h, Realization table22 4 x h
```

Differences and notes:

- The definitions are in `ShortProofs/TableCriterion.lean`. `V` is the set of the vertices, `F` the index set of the rows, and `T f` the set of the vertices on the row `f`. Two rows can be equal, as
  in a list.
- `Realization T d x h` and `Rigid T d` are the printed notions in `ℝ^(d+1)`. That the sets of vertices and rows are finite is a hypothesis of Lemma 7.2.
- The library has the condition (7.1) for the tables of the paper also in its own words: `PT4.HubS.Real n x h` for `ℋ_n`, and `PT4.T21.Re T nv fs x h` for a finite table `T` with `nv` vertices and
  the rows `fs`. These two do not ask that the vectors `x_v` span the space. `PrintedTables.lean` proves for the three tables
  that they are the same as `Realization`.
- `hubTable n`, `table21` and `table22` have the printed rows. The vertices and the rows of `ℋ_n` are the names that are present for `n`. The vertices of `𝒯₂₁` and `𝒯₂₂` are the numbers 0 to 20 and
  0 to 21, and `𝒯₂₂` is `𝒯₂₁` without the row 21 and with the vertex 21 on the rows 14, 18, 22 and 24.

Reader verdicts:

- `Short.Table.IncidenceTable`: SAME, Definition 7.1, the table: A family of sets of vertices, so a row can occur twice, as in a list. That there are finitely many vertices and rows is a hypothesis of the theorems. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `Short.Table.Realization`: SAME, Definition 7.1, a realization: The vectors span the space, and the form of a row is 0 on the row and positive off it. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `Short.Table.Separating`: SAME, Definition 7.1, separating: For each ordered pair of different vertices there is a row that the first is on and the second is off. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `Short.Table.Rigid`: SAME, Definition 7.1, rigid: For each two realizations there are a linear bijection and positive factors, as printed. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.PrintedTables.hub_table`: SAME, Sections 8.1 to 8.5, the table H_n: For each n >= 6 the table has n+17 vertices, is separating, is rigid and has a realization. The 21 fixed rows and the rows L, M, J, W, U agree with the printed ones. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.PrintedTables.table21_properties`: SAME, Section 9, the table T_21: Separating, rigid, and a realization; the 25 rows agree with Table 9.1. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.PrintedTables.table22_properties`: SAME, Section 9.5, the table T_22: Separating, rigid, and a realization; the row F_21 is removed and the vertex 21 is on F_14, F_18, F_22, F_24, as printed. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Section 7: triangular patterns

Status: proved. Lean: `CountingPolytopes.PatternRules.pattern`, `CountingPolytopes.PatternRules.pattern_forms`, `CountingPolytopes.PatternRules.vertex_of_rows`, `CountingPolytopes.PatternRules.row_of_vertices`, `CountingPolytopes.PatternRules.span_of_vertices`, `CountingPolytopes.PatternRules.span_of_rows`, `CountingPolytopes.PatternRules.factor_pos`.

The printed sentences, the Lean theorems, and the differences:

Printed text (Section 7, "Triangular patterns"): "Let v_1,...,v_m be vertices and f_1,...,f_m rows such that v_i is off f_i and v_j is on f_i for all j>i. Then x_{v_1},...,x_{v_m} are
independent, and h_{f_1},...,h_{f_m} are independent. [...] If only the independence of f_1,...,f_m is needed, then the last vertex v_m can be any vertex off f_m. If a vertex v is on d rows with
independent forms, then these forms determine x_v up to a factor. If d independent vertices are on a row, then they determine the form of the row up to a factor. Sometimes we know only two rows that contain v. Suppose that two rows with
independent forms contain v and d-1 vertices with independent vectors. The common kernel of the two forms contains the span of these d-1 vectors, and both have dimension d-1. So the two spaces are equal, and x_v is in the span. [...] The same statement holds with vertices and rows exchanged. In each
case a value that is known to be positive gives the sign of the factor."
Lean: `E` is a real vector space of dimension `d + 1`, `x` the vectors, `h` the forms, for each `d`. "On" is the value 0 and "off" is a value that is not 0 (in a realization it is positive, so
the Lean hypothesis is weaker). `pattern` is the first statement, `pattern_forms` the same for the pattern `f_i / v_i` (the printed "in the other direction"). `vertex_of_rows`, `row_of_vertices`,
`span_of_vertices`, `span_of_rows` are the three rules and the exchanged rule, and `factor_pos` is the sign. In `span_of_vertices` the number `d - 1` is `m` with `d = m + 1`.

Reader verdicts:

- `CountingPolytopes.PatternRules.pattern`: STRONGER, Section 7, triangular pattern v/f: Any real vector space and any vectors and forms with this zero pattern; both independence claims. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.PatternRules.pattern_forms`: STRONGER, Section 7, triangular pattern f/v: Any real vector space; both independence claims. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.PatternRules.vertex_of_rows`: SAME, Section 7, rule 1: d independent forms fix the vertex vector up to a factor. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.PatternRules.row_of_vertices`: SAME, Section 7, rule 2: d independent vertices on a row fix its form up to a factor. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.PatternRules.span_of_vertices`: SAME, Section 7, rule 3: Two independent forms, d-1 independent vertices, dimension d+1: the printed rule. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.PatternRules.span_of_rows`: SAME, Section 7, rule 3 with vertices and rows exchanged: Two independent vertices on d-1 independent rows and on one more row put that row in their span. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.PatternRules.factor_pos`: SAME, Section 7, sign of the factor: A positive value at both vectors gives a positive factor. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Lemma 7.2

Printed text:

> Let $\mathcal T$ be separating and rigid, and let it have a realization in $\mathbb R^{d+1}$, where $d\ge1$. Then there is a projectively unique $d$-polytope with exactly as many vertices as $\mathcal T$.

Status: proved. Lean: `Short.Table.lem_criterion`.

In `ShortProofs/TableCriterion.lean`:

```lean
theorem lem_criterion [Finite V] [Finite F] (T : IncidenceTable V F) {d : ℕ} (hd : 1 ≤ d) (hs : Separating T) (hr : Rigid T d)
    (hx : ∃ x h, Realization T d x h) : ∃ v : Fin (Nat.card V) → Fin d → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

Differences and notes:

- The conclusion is the printed one: a list of points of `ℝ^d`, as many as the table has vertices, which are the vertices of a projectively unique `d`-polytope.
- `Short.Table.criterion_named` in the same file says more: the vertices have the names of the vertices of the table, and the polytope is an affine chart of the given realization.
- For the tables of the paper the library makes the same argument without this lemma: `PT4.HubS.hpoly` and `PT4.HubS.hpu` for `ℋ_n`, and `PT4.T21.hpoly` and `PT4.T21.hpu` for the two finite
  tables. For the table `𝒯₂₁` the last example of `ShortProofs/SixNumbers.lean` gets Proposition 9.1 from Lemma 7.2.

Reader verdicts:

- `Short.Table.lem_criterion`: SAME, Lemma 7.2: A finite table that is separating and rigid and has a realization, d >= 1: a projectively unique d-polytope with as many vertices as the table. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Section 7: the excess

Status: proved. Lean: `CountingPolytopes.SimplexExcess.product_hpoly_hpu`, `CountingPolytopes.SimplexExcess.product_excess`, `CountingPolytopes.SimplexExcess.second_hpoly_hpu`, `CountingPolytopes.SimplexExcess.second_excess`, `CountingPolytopes.SimplexExcess.pyramid_excess`, `CountingPolytopes.SimplexExcess.excess_1_to_12`, `CountingPolytopes.SimplexExcess.excess_0_to_83`, `CountingPolytopes.SecondConstruction.second_construction`, `CountingPolytopes.SecondConstruction.pyramid_excess_printed`, `CountingPolytopes.ProductDual.product_is_dual`, `CountingPolytopes.VertexSum.vertex_sum`, `CountingPolytopes.VertexSum.IsVertexSum.hull`, `CountingPolytopes.VertexSum.excess_add`, `CountingPolytopes.SimplexSum.direct_sum`, `CountingPolytopes.SimplexSum.IsDirectSum.of_intrinsic`, `CountingPolytopes.SimplexSum.IsDirectSum.hull`, `CountingPolytopes.ExcessSentences.excess_0_to_83_by_vertex_sums`, `CountingPolytopes.ExcessSentences.family_exists`, `CountingPolytopes.ExcessSentences.excess_from_83`.

The printed sentences, the Lean theorems, and the differences:

Printed: "We call the number e=N-d-1 the excess of a d-polytope with N vertices."
* HasExcess d e : there is a projectively unique d-polytope with d + 1 + e vertices.
Printed: "A pyramid is a join with a point. Hence a pyramid over a projectively unique polytope is projectively unique (…), and it has the same excess as its base."
* pyramid_excess : HasExcess d e implies HasExcess (d + 1) e, for each d.
Printed: "The product of simplices of dimensions a and b is the dual of their direct sum. So it is projectively unique; it has dimension a+b and excess ab."
* product_hpoly_hpu, product_excess : for all natural numbers a, b (also for a = 0 or b = 0, where the product is a simplex). No cited theorem.
* product_is_dual (file `Remarks/ProductDual.lean`) : both sentences, for a, b ≥ 1. The direct sum has the vertex vectors D_o, F_p of two simplices whose linear spans meet in one line, the line of the sum of all D_o, which is also the sum of all F_p. The cone of the product is the set where all of them are nonnegative, and conversely.
Printed: "For a,b≥2 consider the prisms over simplices of dimensions a-1 and b-1. We take the duals of the two prisms. Then we take the vertex sum of these duals at the vertices that correspond to a base of each prism. The dual of this vertex sum is a projectively unique polytope with a+b+ab vertices and dimension a+b [McMullen 1976, Section 6], so its excess is ab-1."
* second_hpoly_hpu, second_excess : for a, b ≥ 1 (the paper has a, b ≥ 2). No cited theorem.
Printed: "For the products we take (a,b)=(1,1),(1,2),(1,3),(2,2),(2,3),(2,4),(3,3),(2,5),(3,4), and for the second construction (a,b)=(2,3),(2,4),(3,4). Together they give each excess from 1 to 12 in a dimension at most 7."
* excess_1_to_12 : for each e with 1 ≤ e ≤ 12 there is a dimension d ≤ 7 with HasExcess d e; the proof uses these twelve pairs.
Printed: "Vertex sums of at most seven of these polytopes and pyramids give each excess from 0 to 83 in each dimension d≥49."
* excess_0_to_83 : HasExcess d e for d ≥ 49 and e ≤ 83. The Lean proof uses Theorem 1.2 and prisms, not vertex sums. The printed way, with the number of the summands, is `excess_0_to_83_by_vertex_sums`; see (5).
Differences: (1) The words "is the dual of their direct sum" are in `product_is_dual`. For the second polytope the words "we take the vertex sum of these duals … The dual of this vertex sum" are in `second_construction`. (2) The product is given by the vertex vectors (e_o, e_p, 1).

(1) Printed text (Section 7): "For a,b≥2 consider the prisms over simplices of dimensions a-1 and b-1. We take the duals of the two prisms. Then we take the vertex sum of these duals at the vertices that correspond to a base of each prism. The dual of this vertex sum is a projectively unique
polytope with a+b+ab vertices and dimension a+b [McM, Section 6], so its excess is ab-1." and "The vertex sum of P and Q at a vertex of P and a vertex of Q is the convex hull of copies of P and Q whose affine spans meet in exactly one point,
and this point is the chosen vertex of both copies." Lean: `second_construction`. The polytope with the vertex vectors `SimplexExcess.second a b` is the one of `SimplexExcess.second_excess` (dimension, number of vertices, projective uniqueness).
Polytopes are given by vertex vectors and cones: `Cone v` is the set of the nonnegative combinations, and the dual of the polytope of the forms `f` is the set where all `f` are nonnegative. In this form "affine spans meet in exactly one
point" is "linear spans meet in the line of the common vector".
(2) Printed text (Section 7): "a pyramid over a projectively unique polytope is projectively unique (Lemma 2.1 [...]), and it has the same excess as its base." Lean: `pyramid_excess_printed`, for each pyramid `w` over `v`.

(3) Printed text (Section 7): "The vertex sum of P and Q at a vertex of P and a vertex of Q is the convex hull of copies of P and Q whose affine spans meet in exactly one point, and this point is the chosen vertex of both copies.
If P and Q are projectively unique, then so is their vertex sum [McM, Theorem 5.2]; its dimension is the sum of the two dimensions, and its excess is the sum of the two excesses." Lean: `vertex_sum` (file `Remarks/VertexSum.lean`), for polytopes that are given by points.
`IsVertexSum` is the printed definition. A copy is the image under an injective affine map, so it can also be an affine image that is not congruent. `IsVertexSum.hull` says that the listed points span the convex hull of the two copies. `vertex_sum`: for each choice of the two vertices,
(1) each vertex sum in `ℝ^(d+e)` is a polytope with exactly the listed vertices, and it is projectively unique; (2) a vertex sum exists; (3) its dimension is `d + e` in each `ℝ^n`; (4) its excess is `e₁ + e₂`. `excess_add` is the consequence for `HasExcess`.
The paper cites McMullen for this theorem. Here it is proved, and it is not a hypothesis.
(4) Printed text (Section 7): "the direct sum of two simplices is projectively unique [McM, Theorem 5.1]". Lean: `direct_sum` (file `Remarks/SimplexSum.lean`), for dimensions `a, b ≥ 1`; it is proved, not cited. The paper does not print a definition of the direct sum. Here it is the usual one: the convex hull of two
simplices whose affine spans meet in exactly one point, and this point is in the relative interior of both (`IsDirectSum`, `IsDirectSum.of_intrinsic`, `IsDirectSum.hull`). For `a = 0` the common point is the only vertex of the first simplex, and it is not a vertex of the convex hull. `direct_sum` also gives that a direct sum
exists and that its excess is 1.

The other cited sentence, "The dual of a projectively unique polytope is projectively unique", is `Duals.dual_unique`; see the entry on Section 5.10.

(5) The two passages on how the paper gets the excesses (file `Remarks/ExcessSentences.lean`):

- Printed text: "Vertex sums of at most seven of these polytopes and pyramids give each excess from 0 to 83 in each dimension d≥49." Lean: `excess_0_to_83_by_vertex_sums`. `Listed` is the list of the polytopes: the products for the nine printed pairs and the second construction for the three printed pairs,
  given by their vertex vectors up to an invertible linear map and positive factors. `Sums m d I u` says that `u` comes from the point by `m` successive vertex sums with listed polytopes, and `Pyramids` that a polytope comes from another one by successive pyramids. The theorem has `m ≤ 7`, the dimension of the sum
  is at most 49, and the pyramids are taken over the sum. For the excess 0 the sum is the point (`m = 0`). The paper does not say at which vertices the sums are taken; here some choice is made.
- Printed text: "The polytopes in [Adiprasito and Ziegler, Theorem II] for the dimension 69 have the excesses 83,95,107,…." Lean: `family_exists`, read as existence: for each `j` there is a projectively unique 69-polytope with the excess `83 + 12j`. It is proved from Remark 1.3, not from the cited theorem.
  Lean does not state that the polytopes of that article have these excesses.
- Printed text: "Their vertex sums with a polytope of excess at most 11 and dimension at most 7 have each excess from 83 on in a dimension at most 76." Lean: `excess_from_83`, for each family of projectively unique 69-polytopes with the excesses `83 + 12j`, for each choice of the two vertices, and for each vertex sum in
  `ℝ^(69+q)`; a vertex sum exists. The second polytope is the point for the excess 0, and otherwise a listed one.
- The next sentences of the paper, on the pyramids for `d ≥ 76` and on each excess, are Remark 1.3; see its entry. The Lean proofs of the companion paper have the same way with the theorem of Adiprasito and Ziegler and two results of McMullen as named hypotheses; this is not needed here.

Reader verdicts:

- `CountingPolytopes.SimplexExcess.product_hpoly_hpu`: STRONGER, Section 7, product of simplices: Product of simplices, all a,b >= 0; uniqueness holds under a one-way face condition, which is weaker than the printed hypothesis. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SimplexExcess.product_excess`: SAME, Section 7, excess ab: Dimension a+b and excess ab. The polytope is named as the product in `SimplexExcess.product_hpoly_hpu`, not here. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SimplexExcess.second_hpoly_hpu`: WEAKER, Section 7, second construction: The explicit points are the vertices of a projectively unique polytope; missing: that this polytope is the printed one (dual of a vertex sum of duals of prisms). `CountingPolytopes.SecondConstruction.second_construction` has this. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SimplexExcess.second_excess`: STRONGER, Section 7, excess ab-1: Existence with a+b+ab vertices in dimension a+b, also for a=1 or b=1 (printed: a,b >= 2). It does not name the printed construction. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SimplexExcess.pyramid_excess`: WEAKER, Section 7, a pyramid keeps the excess: Excess e in dimension d gives excess e in dimension d+1; missing: that the new polytope is the pyramid over the given one. `CountingPolytopes.SecondConstruction.pyramid_excess_printed` has this. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SimplexExcess.excess_1_to_12`: SAME, Section 7, excesses 1 to 12 in dimension at most 7: Each excess 1 to 12 in some dimension at most 7. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SimplexExcess.excess_0_to_83`: SAME, Section 7, excesses 0 to 83 for d >= 49: Each excess 0 to 83 in each dimension d >= 49 (another proof than printed). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SecondConstruction.second_construction`: SAME, Section 7, the second construction: In the language of cones: prisms, duals joined in one common line, the dual cone, projectively unique, dimension a+b, a+b+ab vertices, excess ab-1, for a,b >= 2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SecondConstruction.pyramid_excess_printed`: SAME, Section 7, a pyramid keeps the excess: Each pyramid over a projectively unique polytope is one again and has the same excess; a pyramid exists. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.ProductDual.product_is_dual`: SAME, Section 7, the product of two simplices is the dual of their direct sum: Duality of the cones both ways, the product is projectively unique, dimension a+b, a+b+1+ab vertices (excess ab), for all a, b >= 1. This is all of the two printed sentences. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.VertexSum.vertex_sum`: SAME, Section 7, vertex sum: For every choice of the two vertices the vertex sum is projectively unique, has the dimension d+e and the excess e1+e2, and a vertex sum exists. This is all of the printed sentence. A separate AI reader read the Lean statement and its definitions alone, without the printed text and the proof, and then compared them with the printed text.
- `CountingPolytopes.VertexSum.IsVertexSum.hull`: SAME, Section 7, vertex sum: The vertex sum is the convex hull of the two copies, as in the printed definition. The clause that the affine spans meet in one point is in the definition `IsVertexSum`. A separate AI reader read the Lean statement and its definitions alone, without the printed text and the proof, and then compared them with the printed text.
- `CountingPolytopes.VertexSum.excess_add`: WEAKER, Section 7, vertex sum: There is a projectively unique polytope with the added dimension and the added excess. Missing: that it is the vertex sum of P and Q; `VertexSum.vertex_sum` gives this. A separate AI reader read the Lean statement and its definitions alone, without the printed text and the proof, and then compared them with the printed text.
- `CountingPolytopes.SimplexSum.direct_sum`: SAME, Section 7, direct sum of two simplices: Each direct sum of a simplex of dimension a and one of dimension b is projectively unique, and one exists, for a, b >= 1. For a = 0 or b = 0 the direct sum is only a simplex. The paper prints no definition and no range. A separate AI reader read the Lean statement and its definitions alone, without the printed text and the proof, and then compared them with the printed text.
- `CountingPolytopes.SimplexSum.IsDirectSum.of_intrinsic`: SAME, Section 7, direct sum of two simplices: The link to the usual meaning: the affine spans meet in one point, and it is in the relative interior of both simplices. It has one direction only, and this is the one that is needed. The paper prints no definition. A separate AI reader read the Lean statement and its definitions alone, without the printed text and the proof, and then compared them with the printed text.
- `CountingPolytopes.SimplexSum.IsDirectSum.hull`: SAME, Section 7, direct sum of two simplices: The direct sum is the convex hull of the two simplices. The hypothesis is not used, so this theorem alone says nothing about direct sums. A separate AI reader read the Lean statement and its definitions alone, without the printed text and the proof, and then compared them with the printed text.
- `CountingPolytopes.ExcessSentences.excess_0_to_83_by_vertex_sums`: SAME, Section 7, at most seven of these polytopes, vertex sums and pyramids: Each excess 0 to 83 in each dimension d >= 49; the lists of pairs agree with the paper. A separate reader read the Lean statement and its definitions alone, without the proof, and then compared them with the printed text.
- `CountingPolytopes.ExcessSentences.family_exists`: SAME, Section 7, the 69-dimensional polytopes, read as existence: A projectively unique 69-polytope with the excess 83+12j for each j, with no hypothesis. It does not identify them as the polytopes of the cited theorem. A separate reader read the Lean statement and its definitions alone, without the proof, and then compared them with the printed text.
- `CountingPolytopes.ExcessSentences.excess_from_83`: SAME, Section 7, the vertex sums of these polytopes: Each excess from 83 on in a dimension at most 76. The 69-dimensional family is a premise, and `family_exists` gives one. It holds for every choice of the vertices and every vertex sum. A separate reader read the Lean statement and its definitions alone, without the proof, and then compared them with the printed text.

## Section 7: the products do not give every small excess, and the second construction supplies the missing ones

Status: proved. Lean: `CountingPolytopes.ProductsMissExcess.second_construction_supplies_missing`, `CountingPolytopes.ProductsMissExcess.product_excesses_to_twelve`, `CountingPolytopes.ProductsMissExcess.products_miss_seven_eleven`, `CountingPolytopes.ProductsMissExcess.products_miss_an_excess`, `CountingPolytopes.ProductsMissExcess.second_supplies_missing`, `CountingPolytopes.SecondConstruction.second_construction`.

Printed text: "In small dimensions the products do not give every small excess, and a second construction supplies the missing ones."

The first five theorems are in the file `Remarks/ProductsMissExcess.lean`. `second_construction_supplies_missing` has both halves: (1) there is an excess from 1 to 12 that no product of two simplices of dimension at most 7 has; (2) for each such excess there are `a, b ≥ 2` with `a + b ≤ 7` for which the dual of the vertex sum of the printed second construction is a projectively unique polytope of dimension `a + b` with this excess. `product_excesses_to_twelve` and `products_miss_seven_eleven` say that the missing excesses are 7 and 11. `products_miss_an_excess` is a form for each bound on the dimension.

Differences:

- The paper does not name the dimensions or the excesses. "Small dimensions" is read as at most 7 and "small excess" as 1 to 12, the numbers of the next paragraphs of the paper.
- The paper also uses the second construction with (2,3) for the excess 5. The product with (1,5) has this excess in dimension 6, so 5 is not missing in dimensions at most 7.
- That `vsum a b` is the vertex sum of the duals of the two prisms is a part of `SecondConstruction.second_construction`; `second_construction_supplies_missing` does not repeat it. See the entry before this one.
- No published theorem is assumed.

Reader verdicts:

- `CountingPolytopes.ProductsMissExcess.second_construction_supplies_missing`: SAME, Section 7, "In small dimensions the products do not give every small excess, and a second construction supplies the missing ones": both halves, with "small" read as dimension at most 7 and excess 1 to 12.
- `CountingPolytopes.ProductsMissExcess.product_excesses_to_twelve`: STRONGER, Section 7, "In small dimensions the products do not give every small excess, and a second construction supplies the missing ones": Of the excesses 1 to 12, the products with a+b <= 7 give all but 7 and 11. The paper does not print the list 7, 11. The excess is written as the number ab, and no polytope is named. A separate reader read the Lean statement and its definitions alone, without the proof, and then compared them with the printed text.
- `CountingPolytopes.ProductsMissExcess.products_miss_seven_eleven`: STRONGER, Section 7, "In small dimensions the products do not give every small excess, and a second construction supplies the missing ones": In dimension at most 7 the products, and the pyramids over them, do not have the excesses 7 and 11. Added: the two values, the bound 7 and the pyramids. It counts vertices and dimensions. A separate reader read the Lean statement and its definitions alone, without the proof, and then compared them with the printed text.
- `CountingPolytopes.ProductsMissExcess.products_miss_an_excess`: STRONGER, Section 7, "In small dimensions the products do not give every small excess, and a second construction supplies the missing ones": The same for each bound D >= 1, with a missing number e, D < e <= 2D. For D <= 7 the number e = 2D is larger than each product, so for these D this theorem alone shows no gap; the two theorems above do. A separate reader read the Lean statement and its definitions alone, without the proof, and then compared them with the printed text.
- `CountingPolytopes.ProductsMissExcess.second_supplies_missing`: WEAKER, Section 7, "In small dimensions the products do not give every small excess, and a second construction supplies the missing ones": Projectively unique polytopes with the excess 7 in dimension 6 and the excess 11 in dimension 7. Missing: that they come from the second construction. `ProductsMissExcess.second_construction_supplies_missing` has this. A separate reader read the Lean statement and its definitions alone, without the proof, and then compared them with the printed text.
- `CountingPolytopes.SecondConstruction.second_construction`: SAME; its line is in the entry before this one.

## Proposition 7.3

Printed text:

> Let $d\ge8$. For each $N\ge d+1$ there is a projectively unique $d$-polytope with exactly $N$ vertices.

Status: proved. Lean: `CountingPolytopes.FromEight.all_from_eight`, `CountingPolytopes.FromEight.four_numbers`.

The Lean statements, as Lean prints them:

```lean
theorem CountingPolytopes.FromEight.all_from_eight (d : ℕ) (hd : 8 ≤ d) (N : ℕ) (hN : d + 1 ≤ N) :
  ∃ (v : Fin N → Fin d → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v

theorem CountingPolytopes.FromEight.four_numbers (a b c e d : ℕ) (hb : 1 ≤ b) (he : 1 ≤ e) (hd : a + b + c + e ≤ d) :
  ∃ (v : Fin (d + 1 + (a * b + a * c + c * e)) → Fin d → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

Differences and notes:

The parameter `e` in `four_numbers` is the paper’s `f`. The proof uses pyramids over prisms for `N ≤ 2d` below the bound of Theorem 1.2. The remaining excesses from 8 through 13 use Table 7.1. The 21 pairs in dimensions 4 through 7 are treated separately in `DimsFourToSeven.lean`.
* four_numbers : for natural numbers a, c ≥ 0, b, e ≥ 1 and d ≥ a + b + c + e there is a projectively unique d-polytope with exactly d + 1 + (ab + ac + ce) vertices.
* all_from_eight : for each d ≥ 8 and each N ≥ d + 1 there is a projectively unique d-polytope with exactly N vertices. No hypothesis.
`PU6.IsPolytope v`: the points v i span ℝ^d affinely and are in convex position, so they are the vertices of a d-polytope. `Fin N` has N elements, and the points are different.

Reader verdicts:

- `CountingPolytopes.FromEight.all_from_eight`: SAME, Proposition 7.3: d >= 8, every N >= d+1, a projectively unique d-polytope with exactly N vertices. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.FromEight.four_numbers`: SAME, Proposition 7.3, the first claim of the proof: a,c >= 0, b,e >= 1, d >= a+b+c+e, excess ab+ac+ce, so N = d+1+ab+ac+ce. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Section 7: dimensions four to seven

Printed text:

> Together with Theorem 1.2 this gives all $N\ge d+1$ except for the $21$ pairs $(d,N)$ given by
> $d=4$: $10\le N\le18$, $d=5$: $13\le N\le19$, $d=6$: $17\le N\le20$, $d=7$: $N=21$. (7.2)

Status: proved. In `CountingPolytopes.DimsFourToSeven` the statements are

```lean
def openPairs : Finset (ℕ × ℕ) :=
  {4} ×ˢ Finset.Icc 10 18 ∪ {5} ×ˢ Finset.Icc 13 19 ∪ {6} ×ˢ Finset.Icc 17 20 ∪ ({7} : Finset ℕ) ×ˢ ({21} : Finset ℕ)

theorem mem_openPairs (d N : ℕ) : (d, N) ∈ openPairs ↔
    (d = 4 ∧ 10 ≤ N ∧ N ≤ 18) ∨ (d = 5 ∧ 13 ≤ N ∧ N ≤ 19) ∨
    (d = 6 ∧ 17 ≤ N ∧ N ≤ 20) ∨ (d = 7 ∧ N = 21)

theorem card_openPairs : openPairs.card = 21

theorem four_to_seven (d N : ℕ) (h4 : 4 ≤ d) (h7 : d ≤ 7) (hN : d + 1 ≤ N) (h : (d, N) ∉ openPairs) :
    ∃ v : Fin N → Fin d → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

The four disjoint rows contain 9, 7, 4 and 1 pairs. For `4 ≤ d ≤ 7` and `N ≥ d + 1`, `four_to_seven` gives a projectively unique `d`-polytope with exactly `N` vertices whenever `(d, N) ∉ openPairs`. Existence for the listed pairs is left undecided.

STRONGER (second AI reader, 29 December 2026): the 21 pairs agree with display (7.2), and `four_to_seven` also gives a polytope for every other pair with d from 4 to 7.

## Proposition 8.1

Printed text:

> For each $n\ge6$ there is a projectively unique $4$-polytope with $n+17$ vertices.

Status: proved. Lean: `CountingPolytopes.prop_hub`.

In `Statements.lean`:

```lean
theorem prop_hub (n : ℕ) (hn : 6 ≤ n) : ∃ v : Fin (n + 17) → Fin 4 → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

Differences and notes:

- None.

Reader verdicts:

- `CountingPolytopes.prop_hub`: SAME, Proposition 8.1: For each n >= 6 a projectively unique 4-polytope with n+17 vertices. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Lemma 8.2

Printed text:

> The table $\mathcal H_n$ is separating.

Status: proved. Lean: `CountingPolytopes.lem_hubsep`.

In `Statements.lean`:

```lean
theorem lem_hubsep {n : ℕ} (hn : 6 ≤ n) (v w : PT4.HubN.V) (hv : PT4.HubN.Ok n v) (hw : PT4.HubN.Ok n w) (ne : v ≠ w) :
    ∃ f, PT4.HubN.OkF n f ∧ PT4.HubS.Inc n f v = true ∧ PT4.HubS.Inc n f w = false
```

Differences and notes:

- `Inc n f v` is the table: the vertices `h₁, h₂, k₁, k₂, y₂, …, y₁₂` have the numbers 0 to 14, and the 21 fixed rows have the numbers 0 to 20 in the order of the printed table (left column first). The rows `L`, `M`, `Om` (the printed `J`), `W` and `U` are the others.

Reader verdicts:

- `CountingPolytopes.lem_hubsep`: SAME, Lemma 8.2: For each ordered pair of different vertices of H_n there is a row that contains the first and not the second. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Section 8.3: Steps 1 to 14

Status: proved. Lean: `CountingPolytopes.HubSteps.normal_form`, `CountingPolytopes.HubSteps.steps_4_to_6`, `CountingPolytopes.HubSteps.step_7`, `CountingPolytopes.HubSteps.step_7_end`, `CountingPolytopes.HubSteps.steps_8_to_10`, `CountingPolytopes.HubSteps.steps_11_12`, `CountingPolytopes.HubSteps.printed_equations`, `PT4.HubS.Real.step1`, `PT4.HubS.Real.step2`, `PT4.HubS.Real.step3`, `PT4.HubS.Real.step13`, `PT4.HubS.Real.step14`, `CountingPolytopes.HubStepsThreeToSix.steps_3_to_6`, `CountingPolytopes.HubStepsThreeFour.form_Z_and_y4`, `CountingPolytopes.HubStepsTogether.steps_1_to_14`.

Two theorems cover the section: `steps_1_to_14` has all fourteen steps, and `normal_form` has the sentence after Step 14. The other theorems are older and have single steps.

The printed sentences, the Lean theorems, and the differences:

Printed (Appendix A): "The following triangular patterns, in the notation of Section 7, are listed by the place where Section 8.2 or Section 8.3 uses them. In the first two patterns z is any chain vertex [...] So all patterns hold for all n>=6."
* patterns : the 42 patterns without z, with the same text as in the source of the paper. patterns_hold : they are triangular patterns in H_n for each n. patterns_chain : the two patterns with z, for each vertex A_k and Z_k.
Printed (Appendix A): the vectors k2, y4, ..., y8, y10 and the forms A', G1, G2, G3, E1, E2, P; display (8.13): e1, e2, e3.
* printed_points, printed_forms, printed_equations : these are the vectors, forms and polynomials of the library, with the same text as in the source of the paper.
Printed (Step 4): "y4=(HT^2-2HD-D^2)Z2-(H^2+HD-D)Z3+(T^2-D)y3=((H-1)(T^2-D);-G,0;-(G+HD^2),D^2)." (Step 6): "The coordinate q1 of the right side is D^4(H-K)>0"
* steps_4_to_6.
Printed (Step 7): "We multiply χ(y6) by t-K-D and eliminate E with (8.5). The result is D(D^2+T-t)(H-K)(HK+DK-tK-D+t-K)(T^2-D)=0." "This gives (K(T-E)-D)(t-K-D)=-D(HK+DK-tK-D+t-K)." "Then E=H+sD/(1+s), and (8.5) becomes K=κ_1=H-D^2s. The second inequality of (8.4) becomes Lambda:=H-1-s(D^2+1)>0."
* step_7 : the value of χ at the printed right side for D^2 y6, times t-K-D, is D^2 times the printed product; and the second identity. step_7_end : the last two sentences, for D > 0 and s > 0.
Printed (Steps 8 to 10): the values G3(k1)=s Lambda (T^2-D)D^4, E1(Z1)=Lambda D^3, E2(Z1)=Lambda(T^2+H)D^3, G3(y8)=s Lambda (T^2-D)^2D^5, A'(k1)=(H+2D)s^2D^4, P(k1)=(T+1)(T^2-D)s^2D^4, the formula (8.10) for y9, and "A'(Z2)P(Z3)-A'(Z3)P(Z2)=-s(T^2-D)D^3 e1(H,D,s)".
* steps_8_to_10 : these eight formulas.
Printed (Steps 11, 12): "Its value there is -s Lambda (T^2-D)^3D^5(Lambda e1+e2)."; "r=(T;T+D,0;T+D,0)=-DA0+(T+D)A1=(T+1)A2-A3"; the formulas for y11, p2 and y12; "f3(y11)=0, f3(p2)=D>0"; "G1(y12)=-Lambda(T^2-D)D^3 e3(H,D,s)".
* steps_11_12 : these formulas.
Printed (Section 8.3): "in each realization of H_n there are a basis of R^5 and numbers H,D,s with (8.9) and e1=e2=e3=0 such that each vertex is a positive multiple of a vector that depends only on (H,D,s)."
* normal_form : this sentence, for n >= 6, and also: each fixed row different from E3, and E3 if n >= 8, is a positive multiple of the form of Appendix A. The forms Z, Z', f5, f6, f7, X, O, E3, Q are the library forms fm2, fm3, fm8, fm9, fm10, fm14, fm18, fm17, fm20.
Differences: (1) The labels of the displays can differ by one from those of the text. (2) The sentences of the steps that say why a vertex is determined are proof steps of the library theorem normal; in `normal_form` only their result is stated; `steps_1_to_14` has the spans and the forms of these sentences too. (3) The printed text does not say that E3 is not determined by its own vertices for n = 6, 7; it does not claim the contrary.
* PT4.HubS.Real.step1, step2, step3, step13, step14 : the steps with these numbers, in the file of `Library/` that has the coordinates of the fixed vertices.

Printed text (Section 8.3, Step 3): "The rows f_1 and J contain h_2,k_1,y_2,y_3,y_7,y_8. So y_3,y_7,y_8 are in the span of h_2,k_1,y_2. The form (0; T-E,K(T-E); -D,-DE) vanishes at h_2, k_1 and y_2, and so also at y_3, y_7 and y_8. At y_3 this gives
(T-E)(K-t)+D(t-E)=0." (Step 7): "Let c be the number such that the form χ=(c; T-E,K(T-E); -D,-DE) vanishes at Z_3. By Step 3, χ vanishes at y_7 and y_8, because α=0 there."
(Step 4): "With G=T^2(t-T)+T^2-D(t-T)-D+D^3 this gives y_4 = [...] = ((H-1)(T^2-D); -G, 0; -(G+HD^2), D^2)."
(Step 5): "G_2=(0;0,0;D^2,G+HD^2). [...] y_5=((H-1)(T^2-D)-D^2(H-K); -(G+HD^2), D^2; -(G+HD^2), D^2)."
(Step 6): "With V=G+HD^2+(H-1)(T^2-D)-D^2(H-K) we get D^2 y_6=(H-K)D^2(D^2+G+HD^2) Z_1 - V y_4 + (V+D^2(H-K)) y_5. The coordinate q_1 of the right side is D^4(H-K)>0, so the sign is correct."
Lean: `steps_3_to_6`: in each realization of `H_n` (`n ≥ 6`) with the coordinates of the paper (`Fr x`: the chain vertices `A₀, Z₀, A₁, Z₁, A₂` are positive multiples of the printed vectors) there are such numbers, and the
vertices and the form are positive multiples of the printed vectors (`Pm u P`: `u = r P` with `r > 0`). The library names are `s 0 = h₁`, `s 1 = h₂`, `s 2 = k₁`, `s 3 = k₂`, `s j = y_{j-2}` for `4 ≤ j ≤ 14`, `f 12 = G₂`.
The coordinates `0, …, 4` are `α, p₀, p₁, q₀, q₁`. The number `c` is arbitrary, so the statement on the form `χ` (the Lean comments and the reader lines call it `C`) contains the one of Step 7.

Lean: `steps_1_to_14` (file `Remarks/HubStepsTogether.lean`): in each realization of `H_n` (`n ≥ 6`) with the coordinates of Section 8.2 (`Fr x`) there is one list of numbers `H, D, s, E, K, K', t, T, G, V, c, Λ, Θ` for which the statements of all fourteen steps hold. The conclusion is the structure `Steps`, with one field for each step, and the comment of the field says what it contains.
In Lean `V` is `W`, `Λ` is `L` and `Θ` is `Th`. `In3 v a b c` says that `v` is in the span of `a, b, c`. That a row contains a vertex is a part of the hypothesis (the table), so the conclusion does not repeat it.

What the older theorems on single steps do not have is in their reader lines, and `steps_1_to_14` has it. The sentence after Step 14, "in each realization of H_n there are a basis of R^5 and numbers H,D,s with (8.9) and e1=e2=e3=0 such that each vertex is a positive multiple of a vector that depends only on (H,D,s)", is `normal_form`; there the basis is a part of the conclusion, and all chain vertices are included.

Reader verdicts:

- `CountingPolytopes.HubSteps.normal_form`: STRONGER, Section 8.3, conclusion: All seven inequalities of (8.9), e1=e2=e3=0 and all vertices as printed; also the fixed forms, and no span condition is assumed. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubSteps.steps_4_to_6`: WEAKER, Section 8.3, Steps 4 to 6: The y4 display and the q1 coordinate of D^2 y6; missing: that the vertices are these vectors, the displays for y5 and G2, and the formula for D^2 y6. `CountingPolytopes.HubStepsThreeToSix.steps_3_to_6` has these. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubSteps.step_7`: WEAKER, Section 8.3, Step 7, display (8.6): It gives the elimination behind the display of Step 7 and the identity for K(T-E)-D exactly. Missing: C(y6) = 0, hence "= 0", and the claim t = D^2+T; `normal_form` gives both results. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubSteps.step_7_end`: SAME, Section 8.3, Step 7, last part: (8.5) is equivalent to K=H-D^2 s, and the second inequality of (8.4) becomes Lambda>0. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubSteps.steps_8_to_10`: WEAKER, Section 8.3, Steps 8 to 10: All 8 printed values and formulas; missing: the zeros of the forms, the positions of y7, y8, y9, the signs, and e1=0. `HubSteps.normal_form` gives these. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubSteps.steps_11_12`: WEAKER, Section 8.3, Steps 11 and 12: All printed values and formulas for y9, r, y11, p2, y12; missing: the positions of the vertices, G3(y11)>0, e2=0 and e3=0. `HubSteps.normal_form` gives these. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubSteps.printed_equations`: SAME, Section 8.3, polynomials e1, e2, e3: e1, e2, e3 with c0, c1, c2 as printed. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PT4.HubS.Real.step1`: WEAKER, Section 8.3, Step 1: y2, T=H+D and D>0 as printed; missing: the printed form A=(0;1,H;-1,-H). `HubSteps.normal_form` gives it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PT4.HubS.Real.step2`: SAME, Section 8.3, Step 2: y3=(0;-t,1;-t,1) for some t. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PT4.HubS.Real.step3`: WEAKER, Section 8.3, Step 3: E>H, H>K, both inequalities (8.4) and equation (8.5); missing: the printed form Z (`HubSteps.normal_form` gives it) and that the form C is 0 at y7 and y8. `CountingPolytopes.HubStepsThreeToSix.steps_3_to_6` has the zeros at y7 and y8. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PT4.HubS.Real.step13`: SAME, Section 8.3, Step 13: k2 with the printed coordinates; kappa_2 is the printed quotient. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PT4.HubS.Real.step14`: SAME, Section 8.3, Step 14: y10 is a positive multiple of the printed vector. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubStepsThreeToSix.steps_3_to_6`: WEAKER, Section 8.3, Steps 3 to 6; the form C at y_7 and y_8: Missing: the form Z of Step 3 (`HubSteps.normal_form` gives it) and in Step 4 the expression of y_4 by Z_2, Z_3 and y_3 (`HubSteps.steps_4_to_6` gives it). All other results of Steps 3 to 6 and the form C at y_7, y_8 are there, in the basis of Section 8.2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubStepsThreeFour.form_Z_and_y4`: SAME, Section 8.3, the form Z of Step 3 and y_4 of Step 4: The form Z, its two inequalities, G and both printed expressions of y_4 agree, up to positive factors. The frame is a hypothesis. E > H > K and the equation of Step 3 for t are not stated. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubStepsTogether.steps_1_to_14`: SAME, Section 8.3, Steps 1 to 14 with the same numbers: All displayed vectors, forms, identities, signs and e_1 = e_2 = e_3 = 0 of the fourteen steps, with one list of numbers. The coordinates of Section 8.2 are a hypothesis, as in the text. The sentence after Step 14 ("in each realization ... there are a basis ... and numbers ...") is not covered by this theorem alone; `HubSteps.normal_form` states it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Lemma 8.3

Printed text:

> There is at most one triple $(H,D,s)$ with $H>1$, $D>0$, $\Theta>0$ and $e_1=e_2=e_3=0$.

Status: proved. Lean: `CountingPolytopes.lem_state`.

In `Statements.lean`:

```lean
theorem lem_state {H D s H' D' s' : ℝ} (h1 : 1 < H) (h2 : 0 < D) (h3 : 0 < H * (H + D) ^ 2 - 2 * H * D - D ^ 2)
    (h1' : 1 < H') (h2' : 0 < D') (h3' : 0 < H' * (H' + D') ^ 2 - 2 * H' * D' - D' ^ 2)
    (e1 : E1 H D s = 0) (e2 : E2 H D s = 0) (e3 : E3 H D s = 0) (e1' : E1 H' D' s' = 0) (e2' : E2 H' D' s' = 0) (e3' : E3 H' D' s' = 0) :
    H = H' ∧ D = D' ∧ s = s'
```

Differences and notes:

- `E1`, `E2`, `E3` are the printed polynomials `e₁`, `e₂`, `e₃`, and `Θ` is written out.
- Second proof: `Short.Hub.state_short` in `ShortProofs/UniqueState.lean`, with the same statement. It follows the printed proof, and the first comment of the file names the steps that differ.

Reader verdicts:

- `CountingPolytopes.lem_state`: SAME, Lemma 8.3: Two triples with H > 1, D > 0, Theta > 0 and e_1 = e_2 = e_3 = 0 are equal; the three polynomials agree with the printed ones term by term. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `Short.Hub.state_short`: SAME, Lemma 8.3: The same statement as `lem_state`. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Lemma 8.4

Printed text:

> There is a common zero $(H,D,s)$ of $e_1,e_2,e_3$ in the box
> \[\begin{aligned}
> |H-1.942419299156577680341142159189528980|&\le10^{-24},\\
> |D-4.204526622318936838237428782330401619|&\le10^{-18},\\
> |s-0.049204835667406831726009447094337453|&\le10^{-17}.
> \end{aligned}\]

Status: proved. Lean: `CountingPolytopes.lem_box`.

In `Statements.lean`:

```lean
theorem lem_box : ∃ H D s : ℝ, |H - 1.942419299156577680341142159189528980| ≤ 1 / 10 ^ 24 ∧ |D - 4.204526622318936838237428782330401619| ≤ 1 / 10 ^ 18 ∧
    |s - 0.049204835667406831726009447094337453| ≤ 1 / 10 ^ 17 ∧ E1 H D s = 0 ∧ E2 H D s = 0 ∧ E3 H D s = 0
```

Differences and notes:

- None. The numbers of the box are the printed ones.

Reader verdicts:

- `CountingPolytopes.lem_box`: SAME, Lemma 8.4: A common zero with the three printed centres and the three printed bounds. Proposition 9.11 uses this triple. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Lemma 8.5

Printed text:

> (a) Let $f_{j+2}=Tf_{j+1}-Df_j+y$ for all $j\ge i$. If $f_{i+1}>0$, $f_i\le f_{i+1}$ and $\omega f_{i+1}+y\ge0$, then $f_j>0$ for all $j>i$.
> (b) Let $f_{j+2}=Tf_{j+1}-Df_j+yD^{j+1}$ for all $j\ge i$. If $f_{i+1}>0$, $Df_i\le f_{i+1}$ and $\omega f_{i+1}+yD^{i+1}\ge0$, then $f_j>0$ for all $j>i$.
> (c) The second coordinate of $\Delta_k$ is positive for $k\ge1$. If $0<a\le b$, then $a(\Delta_k)_1+b(\Delta_k)_2>0$ for all $k\ge0$.

Status: proved. Lean: `CountingPolytopes.lem_growth_a`, `CountingPolytopes.lem_growth_b`, `CountingPolytopes.lem_growth_c`.

In `Statements.lean`:

```lean
theorem lem_growth_a {T D y : ℝ} {f : ℕ → ℝ} (hD : 0 < D) (hw : 0 ≤ T - D - 1) (i : ℕ) (r : ∀ j, i ≤ j → f (j + 2) = T * f (j + 1) - D * f j + y)
    (p : 0 < f (i + 1)) (q : f i ≤ f (i + 1)) (s : 0 ≤ (T - D - 1) * f (i + 1) + y) : ∀ j, i < j → 0 < f j

theorem lem_growth_b {T D y : ℝ} {f : ℕ → ℝ} (hD : 0 < D) (hw : 0 ≤ T - D - 1) (i : ℕ) (r : ∀ j, i ≤ j → f (j + 2) = T * f (j + 1) - D * f j + y * D ^ (j + 1))
    (p : 0 < f (i + 1)) (q : D * f i ≤ f (i + 1)) (s : 0 ≤ (T - D - 1) * f (i + 1) + y * D ^ (i + 1)) : ∀ j, i < j → 0 < f j

theorem lem_growth_c {T D : ℝ} (hD : 0 < D) (hw : 0 ≤ T - D - 1) : (∀ k, 1 ≤ k → 0 < (PT4.HubN.ck T D k).2) ∧
    ∀ a b : ℝ, 0 < a → a ≤ b → ∀ k, 0 < a * (PT4.HubN.ck T D k).1 + b * (PT4.HubN.ck T D k).2
```

Differences and notes:

- `ω` is written as `T - D - 1`. The hypotheses are `D > 0` and `ω ≥ 0`; in the paper `D > 0` and `ω > 0`.
- `ck T D k` is the vector `Δ_k`.

Reader verdicts:

- `CountingPolytopes.lem_growth_a`: STRONGER, Lemma 8.5 (a): The hypotheses and the conclusion agree, with every real T and D with D > 0 and omega >= 0; the paper has omega > 0. No printed clause is missing. A separate AI reader first read the Lean statement alone and then compared it with the printed text.
- `CountingPolytopes.lem_growth_b`: STRONGER, Lemma 8.5 (b): The hypotheses and the conclusion agree, with every real T and D with D > 0 and omega >= 0; the paper has omega > 0. No printed clause is missing. A separate AI reader first read the Lean statement alone and then compared it with the printed text.
- `CountingPolytopes.lem_growth_c`: STRONGER, Lemma 8.5 (c): Both clauses agree, with every real T and D with D > 0 and omega >= 0; the paper has omega > 0. The sequence is defined by its recurrence. No printed clause is missing. A separate AI reader read the Lean statement and its definitions alone, without the printed text and the proof, and then compared them with the printed text.

## Sections 8.4 and 8.5: the identities (8.14), the separators, and Table 8.2

Status: proved. Lean: `CountingPolytopes.HubPrinted.identities`, `CountingPolytopes.HubPrinted.system_iff`, `CountingPolytopes.HubPrinted.separators`, `CountingPolytopes.HubPrinted.table_differences`, `CountingPolytopes.HubPrinted.table_coefficients`, `CountingPolytopes.OneSolutionText.equivalent_system`, `CountingPolytopes.OneSolutionText.table`.

The printed sentences, the Lean theorems, and the differences:

Printed text (proof of Lemma 8.3): "Put omega=H-1>0 and write e_i=a_i s-b_i for i=1,2. Then a_1=D^4(T^2+H+1)>0. Expansion of (8.13) gives, with Phi,Psi of lists (A1) and (A2),
a_2b_1-a_1b_2=D^2 Phi(omega,D), c_2b_1^2-c_1a_1b_1-c_0a_1^2=D^3 Theta Psi(omega,D). (8.14) At s=b_1/a_1 the left sides are a_1e_2 and a_1^2e_3. Thus the system is equivalent to s=b_1/a_1 and
Phi=Psi=0." Lean: `F5`, `F6` are `Φ`, `Ψ`; the lists `N5`, `N6` of the library are the printed lists (A1), (A2). `E1, E2, E3, c0, c1, c2` are the printed `e₁, e₂, e₃, c₀, c₁, c₂`.
`a1, b1, a2, b2` below are defined by the printed (8.13). `system_iff` is stated for `D > 0`, `Θ > 0`, `H > 1`.
Printed text (same proof): "The last column gives the separators, one for each pair of adjacent rows of the block, in the same order. If we substitute a separator, then the first row of its pair is
positive and the second one is negative." Lean: `separators`, for the four printed lines of the table (the block of list (A1) has one row and no separator).
Lean: `equivalent_system` (file `Remarks/OneSolutionText.lean`) has the whole first passage in one theorem: `a₁ = D⁴(T²+H+1) > 0`, the values `D²Φ` of `a₁e₂` and `D³ΘΨ` of `a₁²e₃` at `s = b₁/a₁`, and the equivalence.
Printed text (same proof): "In the blocks below the coefficients of each row have the indicated single sign change, if we ignore zeros." and "Rows preceding each block are positive and those following it negative." Lean: `table` (same file), for the four lists with the columns "List and rows", "Change" and "Separators".
A row is a finite list of integers, and the kernel of Lean compares its signs. "Positive" for a row before a block means that all its coefficients are `≥ 0` and one is `> 0`; "negative" is the same with the other sign.
Printed text (Table 8.2): the five differences with `i`, `a`, `b`, and "have the form a(Delta_i)_1+b(Delta_i)_2 with i=j or i=j+1 and 0<a<=b". Lean: `table_differences` gives the five equations for all
`H, D, s`, and `table_coefficients` the inequalities `0 < a ≤ b` for `H > 1`, `D > 0`, `s > 0`, `Λ > 0`, which are part of (8.9). `chi`, `cw`, `cu` are `χ_J`, `χ_W`, `χ_U`; `PA`, `PZ` are `A_k`, `Z_k` of (8.3);
`ck T D k` is `Δ_k`.

Reader verdicts:

- `CountingPolytopes.HubPrinted.identities`: SAME, (8.14): Both identities; e_1, e_2, c_0, c_1, c_2, a_1 and lists (A1), (A2) equal the printed ones (exact check). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubPrinted.system_iff`: SAME, Section 8.4, equivalent system: a_1>0 and the printed equivalence; the hypothesis Theta>0 is redundant but is also printed. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubPrinted.separators`: SAME, Section 8.4, the separators: All 29 printed separators, with the printed rows and signs. The "Change" column is not part of it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubPrinted.table_differences`: SAME, Table 8.2, the differences (8.15): All five rows, with the printed i, a, b, for every j; Delta_k enters through the printed recursion Delta_{k+1}=M Delta_k. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubPrinted.table_coefficients`: SAME, Table 8.2 and the text after (8.15), 0<a<=b: All pairs a, b of the five rows, under H>1, D>0, s>0, Lambda>0 from (8.9). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.OneSolutionText.equivalent_system`: SAME, Section 8.4, proof of Lemma 8.3, a_1 > 0 and the equivalent system: a_1 = D^4(T^2+H+1) > 0, both identities in the form a_1 e_2 and a_1^2 e_3 at s = b_1/a_1, and the equivalence, for H > 1, D > 0, Theta > 0 as in the lemma. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.OneSolutionText.table`: SAME, Section 8.4, the table in the proof of Lemma 8.3: All four lines (rows, change, separators) and the signs of the rows before and after each block; the four lists of integers are the printed ones. The rule of Descartes, property (S) and the link of the lists (A3), (A4) to Phi and Psi are not part of it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Section 8.4: property (S) of the lists, the zeros of the rows, and the rays

Printed text:

> Say $p(t)$ has property (S) if its coefficients in ascending order are first positive ($m\ge1$ terms) and then nonpositive.
>
> By Descartes' rule each such row has one positive zero. The zeros of two adjacent rows lie on different sides of their separator. Hence from row to row the zeros increase strictly in the $-\to+$ blocks and decrease strictly in the $+\to-$ block. [...] Hence a nonpositive row forces every subsequent row to be negative. This gives (S) in all four lists [...]
>
> At a common zero $(\omega_1,D_1)$ take $c=D_1/(2\omega_1+1)$. [...] Along this ray (S) gives $\Phi<0<\Psi$ for every $\omega>\omega_1$. But at any fixed $\omega$ admitting a common positive zero in $D$, property (S) in $D$ gives $\Phi,\Psi$ identical signs everywhere on $D>0$. [...] Thus $\omega$ is unique.

Status: proved. Lean: `PT4.HubN.desN6`, `PT4.HubN.desM5`, `PT4.HubN.desM6`, `CountingPolytopes.HubAppendix.property_S`, `CountingPolytopes.HubAppendix.expansion`, `Short.Hub.propS`, `CountingPolytopes.PropertySign.strictAnti`, `CountingPolytopes.PropertySign.term_antitoneOn`, `CountingPolytopes.PropertySign.constant_term_strictAntiOn`, `CountingPolytopes.PropertySign.strictAnti_by_terms`, `CountingPolytopes.PropertySign.separates`, `Short.Hub.Block.zeros`, `Short.Hub.ray`, `Short.Hub.agree`, `CountingPolytopes.HubZeros.printed_zeros`, `CountingPolytopes.HubZeros.descartes_up`, `CountingPolytopes.HubZeros.descartes_down`, `CountingPolytopes.HubZeros.identical_signs`.

Differences and notes:

- The theorems `desN6`, `desM5`, `desM6` are for the lists (A2), (A3), (A4) of the coefficients: after an entry `≤ 0` all later entries are `≤ 0`.

- Printed text (proof of Lemma 8.3): "write e_i = a_i s - b_i for i = 1, 2. Then a_1 = D⁴(T²+H+1) > 0. Expansion of (8.13) gives, with Φ, Ψ of lists (A1) and (A2), a_2 b_1 - a_1 b_2 = D² Φ(ω,D),
c_2 b_1² - c_1 a_1 b_1 - c_0 a_1² = D³ Θ Ψ(ω,D)." Lean: `expansion`, with `ω = H - 1`, `T = H + D`.
- Printed text (proof of Lemma 8.3): "Say p(t) has property (S) if its coefficients in ascending order are first positive (m ≥ 1 terms) and then nonpositive." and "Hence a nonpositive row forces every
subsequent row to be negative. This gives (S) in all four lists except when the first coefficient of -Ψ on a ray is nonpositive, in which case -Ψ < 0 throughout that ray." Lean: `PropS`, `property_S`.
- `Short.Hub.propS`, in `ShortProofs/UniqueState.lean`: for a list with a positive first entry in which each entry after one that is `≤ 0` is negative, `p(t)/t^m` decreases strictly on `t > 0` for some `m`.

- Printed text (proof of Lemma 8.3): "Then p(t)/t^m decreases strictly on t>0. [...] Thus any positive zero separates positive from negative values." Lean: `strictAnti` and `separates`, for each polynomial with property (S), where `m` is the number of the positive terms. `Short.Hub.propS` is an earlier theorem with less.

- `Short.Hub.ray` (file `ShortProofs/UniqueState.lean`): the sentence "Along this ray (S) gives Φ < 0 < Ψ for every ω > ω₁", for each common zero with `ω₁, D₁ > 0`.
- `Short.Hub.agree` (same file): if `Φ` and `Ψ` have a common zero in `D > 0` for the fixed `ω > 0`, then `Φ < 0 < Ψ` holds for no `D > 0`. With `ray` this gives "Thus ω is unique".
- `Short.Hub.Block.zeros` (same file): for any list of rows with the change `-→+` and with separators, each row has one positive zero, and the zeros increase strictly. The change `+→-` is this statement for the negatives of the rows in the reversed order.
- Printed text (proof of Lemma 8.3): "By Descartes' rule each such row has one positive zero. The zeros of two adjacent rows lie on different sides of their separator. Hence from row to row the zeros increase strictly in the -→+ blocks and decrease strictly in the +→- block."
Lean: `printed_zeros` (file `Remarks/HubZeros.lean`), for the rows of the four printed lists: (A1) row 6; (A2) rows 5 to 11, increasing; (A3) rows 2 to 10, decreasing; (A4) rows 0 to 15, increasing. Each row has exactly one positive zero, and the printed separators are strictly between the zeros of adjacent rows.
`descartes_up` and `descartes_down` are the rule of Descartes for each row with one change of sign; it is proved, not cited. The multiplicity of the zero is not stated.
- Printed text (proof of Lemma 8.3): "If ω is fixed and there is a common zero for this ω, then Φ and Ψ have the same sign for each D>0." and "But at any fixed ω admitting a common positive zero in D, property (S) in D gives Φ,Ψ identical signs everywhere on D>0."
Lean: `identical_signs` (same file), for `ω > 0`: both signs are positive before the common zero, both values are 0 at it, and both signs are negative after it. So this zero is the only positive zero of `Φ` in `D` ("Property (S) for Φ determines D").

The sentences of the proof that are in other entries, or that follow from more than one theorem:

- `a₁ > 0`, (8.14) at `s = b₁/a₁`, the equivalent system, the table of the separators, and "Rows preceding each block are positive and those following it negative": `OneSolutionText.equivalent_system` and `OneSolutionText.table`, in the entry before this one.
- "and e₁ determines s": `equivalent_system` has `a₁ > 0`, and `e₁ = a₁s - b₁`, so `e₁ = 0` is `s = b₁/a₁`.
- "It remains to show that Φ and Ψ have at most one common zero with ω,D>0", "Thus there is no second common zero with a larger ω" and "Thus ω is unique": from `ray` and `identical_signs`. At a second common zero with a larger `ω` the ray through the first one has a point with `Φ < 0 < Ψ`, and the signs there are equal.
- Lemma 8.3 itself is `lem_state`; see its entry.
- Figure 8.3 is a picture for this proof. The rounded numbers and the signs in its caption are not part of this entry.

- Printed text (proof of Lemma 8.3): "Indeed, no term increases, and the term that comes from the positive constant term of p decreases strictly." Lean: `term_antitoneOn` and `constant_term_strictAntiOn` (file `Remarks/PropertySignTerms.lean`). The terms are `a_i t^(i-m)`, one for each natural number `i`, on `t > 0`;
  `p(t)/t^m` is their sum (`div_pow_eq_sum_terms`, a step). `strictAnti_by_terms` is the statement of `strictAnti`, and its proof is the printed one.

Reader verdicts:

- `PT4.HubN.desN6`: WEAKER, Section 8.4, property (S) for list (A2), Psi in D: Says only: after an entry <= 0 all later entries are <= 0. Missing: the first coefficient is positive (clear from row 0) and "negative" (strict). `CountingPolytopes.HubAppendix.property_S` has both. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PT4.HubN.desM5`: WEAKER, Section 8.4, property (S) for list (A3), Phi on rays: Says only: after an entry <= 0 all later entries are <= 0. Missing: the first coefficient is positive (clear from row 0), "negative" (strict), and the link of the list to Phi(w,c(2w+1)). `CountingPolytopes.HubAppendix.property_S` has the first two, and `CountingPolytopes.HubAppendix.rays` has the link. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PT4.HubN.desM6`: WEAKER, Section 8.4, property (S) for list (A4), -Psi on rays: Says only: after an entry <= 0 all later entries are <= 0. Missing: "negative" (strict), so -Psi<0 on rays with nonpositive first coefficient does not follow; the link of the list to -Psi(w,c(2w+1)). `CountingPolytopes.HubAppendix.property_S` has the strict signs and -Psi < 0 on these rays, and `CountingPolytopes.HubAppendix.rays` has the link. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubAppendix.property_S`: SAME, Section 8.4, proof of Lemma 8.3, property (S): Property (S) for the four lists for all omega > 0 and c > 0, with the printed exception (first coefficient of -Psi nonpositive, then -Psi < 0 on the ray). The table of separators is not in it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubAppendix.expansion`: SAME, Section 8.4, proof of Lemma 8.3, the two expansions: Both expansions, a_1 and the shape of e_3; e_1, e_2, c_0, c_1, c_2 equal the printed polynomials. "a_1 > 0" is not stated; `OneSolutionText.equivalent_system` states it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `Short.Hub.propS`: WEAKER, Section 8.4, proof of Lemma 8.3, p(t)/t^m decreases strictly: Missing: lists that have (S) but have a zero entry followed by a zero, for example (1,0,0); and that m is the number of the positive terms (Lean: some m). It is enough for the four lists of `CountingPolytopes.HubAppendix.property_S`. `CountingPolytopes.PropertySign.strictAnti` has the printed property in general. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.PropertySign.strictAnti`: SAME, Section 8.4, proof of Lemma 8.3: Property (S) as printed, and p(t)/t^m decreases strictly on t > 0. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.PropertySign.term_antitoneOn`: SAME, Section 8.4, proof of Lemma 8.3, "no term increases": This clause only. A separate reader read the Lean statement and its definitions alone, without the proof, and then compared them with the printed text.
- `CountingPolytopes.PropertySign.constant_term_strictAntiOn`: SAME, Section 8.4, proof of Lemma 8.3, "the term that comes from the positive constant term of p decreases strictly": The constant term is positive, and its term decreases strictly on t > 0. A separate reader read the Lean statement and its definitions alone, without the proof, and then compared them with the printed text.
- `CountingPolytopes.PropertySign.strictAnti_by_terms`: SAME, Section 8.4, proof of Lemma 8.3, "Then p(t)/t^m decreases strictly on t>0": This sentence, for each polynomial with property (S). A separate reader read the Lean statement and its definitions alone, without the proof, and then compared them with the printed text.
- `CountingPolytopes.PropertySign.separates`: SAME, Section 8.4, proof of Lemma 8.3, "any positive zero separates positive from negative values": Positive before the zero and negative after it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubZeros.printed_zeros`: SAME, Section 8.4, the zeros of the rows: One positive zero in each row of the four printed blocks, all 29 printed separators strictly between the zeros of adjacent rows, and the increase and the decrease as printed. A separate AI reader read the Lean statement and its definitions alone, without the printed text and the proof, and then compared them with the printed text.
- `CountingPolytopes.HubZeros.descartes_up`: STRONGER, Section 8.4, the zeros of the rows: The rule of Descartes for the change - to +, for every list of integers, with the sign on each side of the zero. The paper uses it only for the printed rows. A separate AI reader read the Lean statement and its definitions alone, without the printed text and the proof, and then compared them with the printed text.
- `CountingPolytopes.HubZeros.descartes_down`: STRONGER, Section 8.4, the zeros of the rows: The rule of Descartes for the change + to -, for every list of integers, with the sign on each side of the zero. The paper uses it only for the printed rows. A separate AI reader read the Lean statement and its definitions alone, without the printed text and the proof, and then compared them with the printed text.
- `CountingPolytopes.HubZeros.identical_signs`: STRONGER, Section 8.4, equal signs of Φ and Ψ: Equal signs for every D > 0 under the printed condition, a common positive zero at this omega. It also gives the sign before the zero and after it. A separate AI reader read the Lean statement and its definitions alone, without the printed text and the proof, and then compared them with the printed text.
- `Short.Hub.ray`: SAME, Section 8.4, proof of Lemma 8.3: Phi < 0 < Psi on the ray D = c(2 omega + 1) with c = D_1/(2 omega_1 + 1), for every omega > omega_1. A separate AI reader read the Lean statement and its definitions alone, without the printed text and the proof, and then compared them with the printed text.
- `Short.Hub.agree`: WEAKER, Section 8.4, proof of Lemma 8.3: It excludes only the signs Phi < 0 < Psi. Missing: equal signs for every D > 0; `CountingPolytopes.HubZeros.identical_signs` gives this. A separate AI reader read the Lean statement and its definitions alone, without the printed text and the proof, and then compared them with the printed text.
- `Short.Hub.Block.zeros`: WEAKER, Section 8.4, proof of Lemma 8.3: In a general list of rows with the change - to + the zeros increase strictly. Missing: the decreasing block with the change + to -, the place of the zeros between the separators, and the printed lists; `CountingPolytopes.HubZeros.printed_zeros` gives these. A separate AI reader read the Lean statement and its definitions alone, without the printed text and the proof, and then compared them with the printed text.

## Proposition 9.1

Printed text:

> There is a projectively unique $4$-polytope with $21$ vertices.

Status: proved. Lean: `CountingPolytopes.prop_21`.

In `Statements.lean`:

```lean
theorem prop_21 : ∃ v : Fin 21 → Fin 4 → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

Differences and notes:

- None.

Reader verdicts:

- `CountingPolytopes.prop_21`: SAME, Proposition 9.1: A projectively unique 4-polytope with 21 vertices. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Lemma 9.2

Printed text:

> After a linear change of coordinates and positive or negative factors for the vectors,
> \[
> v_1=e_1,\quad v_7=e_2,\quad v_{14}=e_3,\quad v_3=e_4,\quad v_0=e_5,\quad v_{15}=(1,1,1,1,1),
> \]
> where $e_1,\dots,e_5$ is the standard basis. There are unique numbers $x,q,a,u,k,C$ such that, up to factors,
> \begin{gather*}
> F_7=(1,-x,0,0,x-1),\qquad F_{10}=(0,0,0,-q,1),\qquad v_{16}=(a,a,1,k,a),\\
> F_5=(-x,\;x^2-xu+x+C,\;x(u-x),\;0,\;0).
> \end{gather*}

Status: proved. Lean: `Short.Six.lem_frame21`, `CountingPolytopes.lem_frame21`.

In `ShortProofs/SixNumbers.lean`, for realizations `(x, h)` and `(x', h')` of the table `T21`, coordinates `g` and `g'`, and lists of six numbers `p` and `p'`:

```lean
theorem lem_frame21 (R : Realization T21 4 x h) : (∃ g, Frame g x) ∧ ∃ p : Numbers, ∀ g, Frame g x → ∀ p' : Numbers, Shape g x h p' ↔ p' = p
```

In `Statements.lean`, the form that the library uses:

```lean
theorem lem_frame21 {X : ℕ → E5} (G : Geo X) : ∃ (g : E5 ≃ₗ[ℝ] E5) (x q a u k C : ℝ), Raw (pl g X) x q a u k C
```

Differences and notes:

- `T21` is the printed table, and `Realization` is Definition 7.1. `Frame g x` is the first display of the lemma and `Shape g x h p` the second one, up to factors that are not 0. The map `g` is
  the inverse of the printed change of coordinates.
- `Short.Six.lem_frame21` says more than the paper: the six numbers are also the same for all such coordinates.
- `T21_realization`, `T21_separating` and `T21_rigid` in the same file say that the table has a realization, is separating and is rigid. So the hypothesis of the lemma can be satisfied.
- The theorem in `Statements.lean` gives the existence of the numbers only. `Geo X` says that the family `X` has the zeros and signs of the table: `X i` is the vector of the vertex `i`, and
  `X (50 + j)` is the form of the row `F_j`. The row `F₂₁` is not used, so the hypothesis is weaker. `pl g X` is the family in the frame `g`. The fields of the structure `Raw` are the printed
  formulas and the forms `F₀`, `F₃`, `F₄` that the proof uses.

Reader verdicts:

- `Short.Six.lem_frame21`: SAME, Lemma 9.2: The coordinates exist, and there is exactly one choice of the six numbers. It adds that the numbers are the same for all such coordinates. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.lem_frame21`: WEAKER, Lemma 9.2: It has the coordinates and the existence of the six numbers. Missing: the six numbers are unique. `Short.Six.lem_frame21` has this. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Lemma 9.3

Printed text:

> The numbers $x,q,a,u,k,C$ determine all vectors $v_i$ and all forms $F_j$ up to factors.

Status: proved. Lean: `Short.Six.lem_steps21`, `CountingPolytopes.lem_steps21`.

In `ShortProofs/SixNumbers.lean`, for realizations `(x, h)` and `(x', h')` of the table `T21`, coordinates `g` and `g'`, and lists of six numbers `p` and `p'`:

```lean
theorem lem_steps21 (R : Realization T21 4 x h) (R' : Realization T21 4 x' h') (hg : Frame g x) (hg' : Frame g' x') (hs : Shape g x h p) (hs' : Shape g' x' h' p) :
    (∀ v, ∃ s : ℝ, s ≠ 0 ∧ g'.symm (x' v) = s • g.symm (x v)) ∧ ∀ f, ∃ s : ℝ, s ≠ 0 ∧ ∀ y, h' f (g' y) = s * h f (g y)
```

In `Statements.lean`, the form that the library uses:

```lean
theorem lem_steps21 {X : ℕ → E5} (G : Geo X) : ∃ (g : E5 ≃ₗ[ℝ] E5) (x P Y u : ℝ), Cell x P Y u ∧
    ∀ i < 44, ∃ s : ℝ, s ≠ 0 ∧ pl g X (ob Cc.KN i) = s • evV (rr x P Y u 0 0) (vc Cc.KN i)
```

Differences and notes:

- "Determine" is written for two realizations with the same six numbers: in the coordinates of Lemma 9.2 each vector and each form of the second one is a multiple, not 0, of that of the first one.
  This is for all 21 vectors and all 25 forms.
- The theorem in `Statements.lean` gives formulas for 44 of the 46 objects: all 21 vertices and 23 of the 25 forms. The forms `F₂₁` and `F₂₂` are not in this list. The formulas are those after the
  two eliminations, in the numbers `x`, `P`, `Y`, `u`. `ob` gives the number of an object in the list, `vc` its coordinates as polynomials, and `evV (rr x P Y u 0 0)` their values.
- The proof makes the two eliminations of Lemma 9.4 first and then finds all objects. So its steps are not in the order of the printed table.

Reader verdicts:

- `Short.Six.lem_steps21`: SAME, Lemma 9.3: Two realizations with the same six numbers have the same 21 vectors and the same 25 forms in these coordinates, up to factors that are not 0. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.lem_steps21`: WEAKER, Lemma 9.3: It gives 44 of the 46 vectors and forms as polynomial vectors in the four numbers x, P, Y, u, for one choice of coordinates. Missing: that the six numbers x, q, a, u, k, C determine all 46 objects, in each choice of the coordinates. `Short.Six.lem_steps21` has this. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Lemma 9.4

Printed text:

> We have $C=u$, and $k$ is a rational function of $x,q,a,u$.

Status: proved. Lean: `Short.Six.lem_two21`, `CountingPolytopes.lem_two21`.

In `ShortProofs/SixNumbers.lean`, for realizations `(x, h)` and `(x', h')` of the table `T21`, coordinates `g` and `g'`, and lists of six numbers `p` and `p'`:

```lean
theorem lem_two21 (R : Realization T21 4 x h) (hg : Frame g x) (hs : Shape g x h p) :
    p.C = p.u ∧ p.x * p.u * p.q * (p.u - 1) ≠ 0 ∧
      p.k = (p.x * p.u * p.q * (p.u - 1) - (1 - p.a) * (p.x ^ 2 * p.u * p.q - p.x * p.u * p.q - p.x ^ 2 + p.u ^ 2)) / (p.x * p.u * p.q * (p.u - 1))
```

In `Statements.lean`, the form that the library uses:

```lean
theorem lem_two21 {Y : ℕ → E5} {x q a u k C : ℝ} (R : Raw Y x q a u k C) : C = u
```

Differences and notes:

- Lean states the rational function, and that its denominator is not 0. The paper does not print the formula.
- The theorem in `Statements.lean` is the equation `C = u` only.

Reader verdicts:

- `Short.Six.lem_two21`: SAME, Lemma 9.4: C = u, and k is written out as a quotient in x, q, a, u with a denominator that is not 0. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.lem_two21`: WEAKER, Lemma 9.4: It has C = u. Missing: k is a rational function of x, q, a, u. `Short.Six.lem_two21` has this. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Section 9.2: the 46 objects and the incidences

Status: proved. Lean: `CountingPolytopes.SixPrinted.objects46`, `CountingPolytopes.SixPrinted.examples`, `CountingPolytopes.SixPrinted.incidences`, `CountingPolytopes.SixPrinted.others_not_zero`, `CountingPolytopes.SixPrinted.five`, `CountingPolytopes.SixPrinted.five_zero`, `CountingPolytopes.SixPrinted.factors_divide`, `CountingPolytopes.NoCommonFactor.no_common_factor`.

The printed sentences, the Lean theorems, and the differences:

Printed text (Section 9.2): "all 46 vectors and forms are polynomial vectors in the four numbers x,u,P,Y. We take the coordinates without common factor. For example, F_5=(-x, x^2-xu+x+u, x(u-x), 0, 0),
F_14=(xu, 0, xu-x-u+P, -xu-P, x+u-xu), v_8=-(xu+P, xu+P, 0, xu, 0), v_10=(2xu-x-u, xu-x, xu-x-u, xu-x-u, xu-x-u). The file table21.txt gives all of them." Lean: `W` is the table of that file, `examples` the
four printed vectors, `objects46` the statement for each realization, in the coordinates and with the numbers of Lemma 9.2, `P = xu(q-1)`, `Y = (u-1)/(1-a)`. "Without common factor" is `no_common_factor`: a polynomial with integer coefficients that divides the five coordinates of one of the 46 vectors is `1` or `-1`.

Printed text: "Table 9.1 has 160 incidences. The value F_j(v) is 0 as a polynomial for 155 of them. The other five values are products of polynomials that divide values off the table, times one of
four polynomials R_0,R_1,R_2,R_3 [...] F_19(v_2) and F_23(v_2) give R_0=0, F_19(v_5) gives R_1=0, F_19(v_4) gives R_2=0, F_17(v_20) gives R_3=0. (9.1)" Lean, in Incidences and FiveValues: `incidences` (the count, and the value 0 for all
real `x, u, P, Y`, which is the same as the polynomial 0), `five` (the products in factored form, for the printed `R0` to `R3` of Appendix B), `five_zero` (in each realization the factors are not 0 and `R0 = R1 = R2 = R3 = 0`).

Printed text (Section 9.2): "The other five values are products of polynomials that divide values off the table, times one of four polynomials R_0,R_1,R_2,R_3". Lean: `factors_divide`, for the eleven factors that occur in `five`. `IsP φ` says
that the function `φ` of `x, u, P, Y` is given by a polynomial with integer coefficients (a term of the type `H` of the library).

The theorems do not name the numbers and the frame of Lemma 9.2 as existing; that lemma gives them.

The polynomials `R0` to `R3` of these theorems are the printed ones; see the entry "Appendix B: the polynomials R_0 to R_3".

Reader verdicts:

- `CountingPolytopes.SixPrinted.objects46`: WEAKER, Section 9.2, the 46 objects: Missing: "We take the coordinates without common factor". The part "all 46 vectors and forms are polynomial vectors in the four numbers x,u,P,Y", up to factors, is complete, and the 46 vectors are those of the file with the data of the paper. `CountingPolytopes.NoCommonFactor.no_common_factor` has this for the same 46 vectors. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.examples`: SAME, Section 9.2, the four printed examples: F_5, F_14, v_8, v_10 as printed. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.incidences`: SAME, Section 9.2, 160 incidences, 155 identities: 160 incidences, the value 0 for all but the five named ones, so 155; the rows equal Table 9.1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.others_not_zero`: WEAKER, Section 9.2, the five other values are not the polynomial 0: Missing: the link from the encoded product to the value F(v); the statement is only on the encoded coefficients. The printed sentence itself is given by `incidences`, `five` and `factors_divide`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.five`: SAME, Section 9.2, display (9.1), the five values as products: The five values as explicit products times R_0, R_0, R_1, R_2, R_3, in the printed assignment; `factors_divide` is on the factors. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.five_zero`: SAME, Section 9.2, display (9.1): R_0 = R_1 = R_2 = R_3 = 0 at (x,u,P,Y) in each realization, in the coordinates and with the numbers of Lemma 9.2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.factors_divide`: SAME, Section 9.2, the factors divide values off the table: All 11 factors that occur in `five` divide a value off the table, as polynomials with integer coefficients. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.NoCommonFactor.no_common_factor`: SAME, Section 9.2, "without common factor": All 46 vectors have only the common factors 1 and -1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Lemma 9.5

Printed text:

> We have $x>1$, $u>x$, $P>0$, $x>P$, $Y>0$ and $Y>u-1$.

Status: proved. Lean: `CountingPolytopes.lem_chain21`, `CountingPolytopes.SixNumbersPrinted.lem_end21`.

In `Statements.lean`:

```lean
theorem lem_chain21 {X : ℕ → E5} (G : Geo X) : ∃ (g : E5 ≃ₗ[ℝ] E5) (x P Y u : ℝ),
    (1 < x ∧ x < u ∧ 0 < P ∧ P < x ∧ 0 < Y ∧ u - 1 < Y) ∧
    (P = x * u ^ 2 - u ^ 3 - x * u + x + u ∧ x * u * Y = x * u * P - x ^ 2 + x * P - u * P + u ^ 2 - P ∧
      (2 * u ^ 5 - 4 * u ^ 3 - 2 * u ^ 2 + 4 * u - 1) * x = -u ^ 6 + 2 * u ^ 5 + u ^ 4 - 2 * u ^ 3 - 2 * u ^ 2 + u ∧
      0 = 3 * u ^ 10 - 9 * u ^ 8 - 12 * u ^ 7 + 16 * u ^ 6 + 23 * u ^ 5 - 5 * u ^ 4 - 21 * u ^ 3 - u ^ 2 + 6 * u - 1) ∧
    (1 < u ∧ u < 5 / 4) ∧ ∀ i < 44, ∃ s : ℝ, s ≠ 0 ∧ pl g X (ob Cc.KN i) = s • evV (rr x P Y u 0 0) (vc Cc.KN i)
```

Differences and notes:

- One theorem states Lemmas 9.5 and 9.6 and the bounds of Lemma 9.7, for the four numbers of one realization. The first line of the conclusion is Lemma 9.5.
- `SixNumbersPrinted.lem_end21` has the four numbers for each realization and each choice of the coordinates of Lemma 9.2; so the inequalities hold for each choice.

Reader verdicts:

- `CountingPolytopes.lem_chain21`: WEAKER, Lemma 9.5: All six inequalities, but only for one choice of coordinates. Missing: every choice; `SixNumbersPrinted.lem_end21` supplies it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixNumbersPrinted.lem_end21`: STRONGER, Lemma 9.7 with the decimals after it: One set of values for every realization and every choice of coordinates, 1<u<5/4, the decimals, and also C=u of Lemma 9.4; that coordinates exist comes from `CountingPolytopes.lem_chain21`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Section 9.3: the rule of four and Table 9.2

Status: proved. Lean: `CountingPolytopes.SixPrinted.rule_of_four`, `CountingPolytopes.SixPrinted.table92`, `CountingPolytopes.SixPrinted.table92_conclusions`, `CountingPolytopes.SixPrinted.signs21`.

The printed sentences, the Lean theorems, and the differences:

Printed text (Section 9.3): "For vertices v,w and rows F,F' with v and w off both rows, the product F(v)F(w)F'(w)F'(v) has a sign that does not depend on these factors, because each factor occurs in it twice. Hence it is positive by (7.1)." and
Table 9.2 with its twelve lines. Lean, in ObjectsTwentyOne and RuleOfFour: `rule_of_four`, `table92` (the 48 printed values), `table92_conclusions` (all conclusions, from the twelve products alone), `signs21` (in each realization).

`signs21` is for a realization in the coordinates and with the numbers of Lemma 9.2.

Reader verdicts:

- `CountingPolytopes.SixPrinted.rule_of_four`: SAME, Section 9.3, the rule of four: For any representatives with nonzero factors of either sign. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.table92`: SAME, Section 9.3, Table 9.2, the 48 values: All 48 printed values, line by line. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.table92_conclusions`: SAME, Section 9.3, Table 9.2, the conclusions: The 12 printed quadruples and all 12 conclusions; the lines are used together, not one by one. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.signs21`: SAME, Section 9.3, Table 9.2 and Lemma 9.5, the signs in each realization: All inequalities of Lemma 9.5 and of the last column of Table 9.2 in each realization, in the coordinates and with the numbers of Lemma 9.2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Lemma 9.6

Printed text:

> In each realization of $\mathcal T_{21}$,
> \[\begin{aligned}
> P&=xu^2-u^3-xu+x+u,\\
> xuY&=xuP-x^2+xP-uP+u^2-P,\\
> q_1(u)\,x&=-u^6+2u^5+u^4-2u^3-2u^2+u,\qquad q_1(u)=2u^5-4u^3-2u^2+4u-1,\\
> 0&=3u^{10}-9u^8-12u^7+16u^6+23u^5-5u^4-21u^3-u^2+6u-1.
> \end{aligned}\]

Status: proved. Lean: `CountingPolytopes.lem_chain21`, `CountingPolytopes.SixNumbersPrinted.lem_chain21`.

The Lean statements, as Lean prints them:

```lean
theorem CountingPolytopes.lem_chain21 {X : ℕ → Fin 5 → ℝ} (G : PT4.T21.Geo X) :
  ∃ (g : (Fin 5 → ℝ) ≃ₗ[ℝ] Fin 5 → ℝ) (x : ℝ) (P : ℝ) (Y : ℝ) (u : ℝ),
    (1 < x ∧ x < u ∧ 0 < P ∧ P < x ∧ 0 < Y ∧ u - 1 < Y) ∧
      (P = x * u ^ 2 - u ^ 3 - x * u + x + u ∧
          x * u * Y = x * u * P - x ^ 2 + x * P - u * P + u ^ 2 - P ∧
            (2 * u ^ 5 - 4 * u ^ 3 - 2 * u ^ 2 + 4 * u - 1) * x =
                -u ^ 6 + 2 * u ^ 5 + u ^ 4 - 2 * u ^ 3 - 2 * u ^ 2 + u ∧
              0 =
                3 * u ^ 10 - 9 * u ^ 8 - 12 * u ^ 7 + 16 * u ^ 6 + 23 * u ^ 5 - 5 * u ^ 4 - 21 * u ^ 3 - u ^ 2 +
                    6 * u -
                  1) ∧
        (1 < u ∧ u < 5 / 4) ∧
          ∀ i < 44,
            ∃ (s : ℝ),
              s ≠ 0 ∧
                PT4.T21.pl g X (PT4.T21.ob PT4.T21.Cc.KN i) =
                  s • PT4.T21.evV (PT4.T21.rr x P Y u 0 0) (PT4.T21.vc PT4.T21.Cc.KN i)

theorem CountingPolytopes.SixNumbersPrinted.lem_chain21 {x : Fin 21 → PT4.E5} {h : Fin 25 → Module.Dual ℝ PT4.E5}
  {g : PT4.E5 ≃ₗ[ℝ] PT4.E5} {p : Short.Six.Numbers} (R : Short.Table.Realization Short.Six.T21 4 x h)
  (hg : Short.Six.Frame g x) (hs : Short.Six.Shape g x h p) :
  CountingPolytopes.SixNumbersPrinted.Eqs p.x p.u (p.x * p.u * (p.q - 1)) ((p.u - 1) / (1 - p.a))
```

Differences and notes:

- See Lemma 9.5. The four equations are the second part of the conclusion, with `q₁(u)` written out.
- `SixNumbersPrinted.lem_chain21` has the four equations in the coordinates of Lemma 9.2 that are given, so for each choice of them. `CountingPolytopes.lem_chain21` shows that such coordinates exist.

Reader verdicts:

- `CountingPolytopes.lem_chain21`: WEAKER, Lemma 9.6: All four equations, but only for one choice of coordinates. Missing: every choice; `SixNumbersPrinted.lem_chain21` supplies it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixNumbersPrinted.lem_chain21`: SAME, Lemma 9.6, in the coordinates of Lemma 9.2: All four equations (9.2)-(9.5) with the printed P and Y; that such coordinates exist is a hypothesis here and comes from `CountingPolytopes.lem_chain21`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Lemma 9.7

Printed text:

> The numbers $x,u,P,Y$ are the same in all realizations of $\mathcal T_{21}$, and $1<u<\frac54$.

Status: proved. Lean: `CountingPolytopes.lem_end21`, `CountingPolytopes.lem_chain21`, `CountingPolytopes.SixNumbersPrinted.lem_end21`, `CountingPolytopes.SixNumbersPrinted.u_lt`, `CountingPolytopes.SixNumbersPrinted.decimals`.

In `Statements.lean`:

```lean
theorem lem_end21 {X X' : ℕ → E5} (G : Geo X) (G' : Geo X') : ∃ (g g' : E5 ≃ₗ[ℝ] E5) (x P Y u : ℝ), ∀ i < 44,
    (∃ s : ℝ, s ≠ 0 ∧ pl g X (ob Cc.KN i) = s • evV (rr x P Y u 0 0) (vc Cc.KN i)) ∧
      ∃ s : ℝ, s ≠ 0 ∧ pl g' X' (ob Cc.KN i) = s • evV (rr x P Y u 0 0) (vc Cc.KN i)

theorem lem_chain21 {X : ℕ → E5} (G : Geo X) : ∃ (g : E5 ≃ₗ[ℝ] E5) (x P Y u : ℝ),
    (1 < x ∧ x < u ∧ 0 < P ∧ P < x ∧ 0 < Y ∧ u - 1 < Y) ∧
    (P = x * u ^ 2 - u ^ 3 - x * u + x + u ∧ x * u * Y = x * u * P - x ^ 2 + x * P - u * P + u ^ 2 - P ∧
      (2 * u ^ 5 - 4 * u ^ 3 - 2 * u ^ 2 + 4 * u - 1) * x = -u ^ 6 + 2 * u ^ 5 + u ^ 4 - 2 * u ^ 3 - 2 * u ^ 2 + u ∧
      0 = 3 * u ^ 10 - 9 * u ^ 8 - 12 * u ^ 7 + 16 * u ^ 6 + 23 * u ^ 5 - 5 * u ^ 4 - 21 * u ^ 3 - u ^ 2 + 6 * u - 1) ∧
    (1 < u ∧ u < 5 / 4) ∧ ∀ i < 44, ∃ s : ℝ, s ≠ 0 ∧ pl g X (ob Cc.KN i) = s • evV (rr x P Y u 0 0) (vc Cc.KN i)
```

Differences and notes:

- `lem_end21` takes two realizations and gives one quadruple `x, P, Y, u` for both. `lem_chain21` gives `1 < u < 5/4`.
- `SixNumbersPrinted.lem_end21`: there are four numbers with these decimals (and `1 < u < 5/4`, and the four equations of Lemma 9.6) such that in each realization, in all coordinates of Lemma 9.2, the numbers are these. `u_lt` is the printed argument for the bound: it uses only `1 < x < u` and the third equation of Lemma 9.6.
- `decimals` has the sentence after the lemma: The values are $u=1.206892\ldots$, $x=1.073790\ldots$, $P=0.790858\ldots$ and $Y=0.333618\ldots$.

Reader verdicts:

- `CountingPolytopes.lem_end21`: WEAKER, Lemma 9.7: Two realizations have coordinates with common x, u, P, Y. Missing: 1<u<5/4, and every choice of coordinates; `SixNumbersPrinted.lem_end21` supplies both. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.lem_chain21`: WEAKER, Lemma 9.7: Gives 1<u<5/4 for one choice of coordinates. Missing: x, u, P, Y are the same in all realizations; `SixNumbersPrinted.lem_end21` supplies it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixNumbersPrinted.lem_end21`: STRONGER, Lemma 9.7 with the decimals after it: One set of values for every realization and every choice of coordinates, 1<u<5/4, the decimals, and also C=u of Lemma 9.4; that coordinates exist comes from `CountingPolytopes.lem_chain21`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixNumbersPrinted.u_lt`: SAME, Lemma 9.7, the bound u<5/4: This bound only, from 1<x<u and (9.4), as in the printed proof; the bound u>1 is immediate from the hypotheses. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixNumbersPrinted.decimals`: SAME, Section 9.4, decimals of u, x, P, Y: All four printed values, from 1<x<u and (9.2)-(9.5). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Proposition 9.8

Printed text:

> There is a projectively unique $4$-polytope with $22$ vertices.

Status: proved. Lean: `CountingPolytopes.prop_22`.

In `Statements.lean`:

```lean
theorem prop_22 : ∃ v : Fin 22 → Fin 4 → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

Differences and notes:

- None.

Reader verdicts:

- `CountingPolytopes.prop_22`: SAME, Proposition 9.8: A projectively unique 4-polytope with 22 vertices. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Section 9.5: the new vertex

Status: proved. Lean: `CountingPolytopes.SixNewVertex.new_vertex`.

The printed sentences, the Lean theorems, and the differences:

Printed text (Section 9.5): "In the polytope, the new vertex is beyond the tetrahedral facet F_21 and on the hyperplanes of its four neighbouring facets." and "z=(1, 0.548171..., -1.278531..., 3.239091..., 5.296396...).
Interval arithmetic shows that, for the correct sign of z, the form of F_21 is negative at z and the forms of the other 20 rows are positive at z." Lean: `new_vertex`, for one realization of `𝒯₂₁` in the
coordinates of Lemma 9.2 (the realization is unique up to the coordinates by the rigidity).

Reader verdicts:

- `CountingPolytopes.SixNewVertex.new_vertex`: SAME, Section 9.5, the new vertex: One realization in the printed frame, z with the four printed decimals, zero on the four rows, negative on F21, positive on the other 20. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Section 9. Twenty vertices (`prop:20`)

> There is a projectively unique $4$-polytope with $20$ vertices.

`CountingPolytopes.VertexNumbers.twenty` in `VertexNumbers.lean` uses the definitions of `Challenge.lean`.

```lean
theorem twenty : ∃ v : Fin 20 → Fin 4 → ℝ, IsPolytope v ∧ ProjectivelyUnique v
```

## Section 9. Nineteen vertices (`prop:19`)

> There is a projectively unique $4$-polytope with $19$ vertices. Its facets have the vertex sets of [the table `tab:19`](../VERIFY-OTHER.md#def-pt4-r19-tab19).

In `CountingPolytopes.VertexNumbers`, `nineteen` states existence. `nineteen_facets` adds the complete facet list to the existence statement.

```lean
theorem nineteen : ∃ v : Fin 19 → Fin 4 → ℝ, IsPolytope v ∧ ProjectivelyUnique v

theorem nineteen_facets :
    ∃ v : Fin 19 → Fin 4 → ℝ, IsPolytope v ∧ ProjectivelyUnique v ∧
      ∀ Z : Set (Fin 19), (IsFace v Z ∧ Module.finrank ℝ (vectorSpan ℝ (v '' Z)) = 3) ↔
        ∃ f < 26, ∀ i : Fin 19, i ∈ Z ↔ (i : ℕ) ∈ PT4.R19.Tab19.getD f []
```

The labels are 0 through 18. A facet is a face whose affine span has dimension three. The equivalence tests both directions against rows 0 through 25 of [`PT4.R19.Tab19`](../Library/Nineteen/Table.lean).

Both propositions have no hypotheses. Readings (second AI reader, 29 December 2026): `CountingPolytopes.VertexNumbers.twenty` SAME; `nineteen` with `nineteen_facets` FAITHFUL (the same witness has exactly the 26 facet vertex sets; the printed table itself was not given to the reader).

## Proposition 9.9

Printed text:

> Let $u$ be the zero of the polynomial in (9.5) in the interval $(1,\frac54)$. The field $\mathbb{Q}(u)$ has degree ten over $\mathbb{Q}$. Let $P$ be a $4$-polytope that Lemma 7.2 gives for a realization of $\mathcal T_{21}$ or of $\mathcal T_{22}$. Then $\mathbb{Q}(u)$ is the least field of $P$.

Status: proved. Lean: `CountingPolytopes.LeastField.least_field_21`, `CountingPolytopes.LeastField.least_field_22`, `CountingPolytopes.LeastField.existsUnique_u`, `CountingPolytopes.LeastField.degree`.

The Lean statements, as Lean prints them:

```lean
theorem CountingPolytopes.LeastField.least_field_21 {u : ℝ} (hu : CountingPolytopes.LeastField.IsU u) :
  (∃ (v : { v : ℕ // v < 21 } → Fin 4 → ℝ),
      CountingPolytopes.LeastField.IsPolytopeOf CountingPolytopes.PrintedTables.table21 v) ∧
    ∀ (v : { v : ℕ // v < 21 } → Fin 4 → ℝ),
      CountingPolytopes.LeastField.IsPolytopeOf CountingPolytopes.PrintedTables.table21 v →
        PU6.ProjectivelyUnique v ∧
          ∀ (L : Subfield ℝ),
            (∃ (κ : Type) (x : Fintype κ) (w : κ → Fin 4 → ℝ),
                PU6.IsPolytope w ∧ PU6.CombEquiv v w ∧ ∀ (i : κ) (j : Fin 4), w i j ∈ L) ↔
              ℚ⟮u⟯.toSubfield ≤ L

theorem CountingPolytopes.LeastField.least_field_22 {u : ℝ} (hu : CountingPolytopes.LeastField.IsU u) :
  (∃ (v : { v : ℕ // v < 22 } → Fin 4 → ℝ),
      CountingPolytopes.LeastField.IsPolytopeOf CountingPolytopes.PrintedTables.table22 v) ∧
    ∀ (v : { v : ℕ // v < 22 } → Fin 4 → ℝ),
      CountingPolytopes.LeastField.IsPolytopeOf CountingPolytopes.PrintedTables.table22 v →
        PU6.ProjectivelyUnique v ∧
          ∀ (L : Subfield ℝ),
            (∃ (κ : Type) (x : Fintype κ) (w : κ → Fin 4 → ℝ),
                PU6.IsPolytope w ∧ PU6.CombEquiv v w ∧ ∀ (i : κ) (j : Fin 4), w i j ∈ L) ↔
              ℚ⟮u⟯.toSubfield ≤ L

theorem CountingPolytopes.LeastField.existsUnique_u : ∃! u : ℝ, CountingPolytopes.LeastField.IsU u

theorem CountingPolytopes.LeastField.degree {u : ℝ} (h : CountingPolytopes.LeastField.IsU u) : Module.finrank ℚ ↥ℚ⟮u⟯ = 10
```

Differences and notes:

Section 2 defines the least field: a subfield $K$ of $\mathbb R$ is the least field of $P$ if for each subfield $L$ of $\mathbb R$ there is a polytope that is combinatorially equivalent to $P$ and has all its vertex coordinates in $L$ if and only if $K\subseteq L$. The Lean statements write this out.

Printed equation (9.5): "$0=3u^{10}-9u^8-12u^7+16u^6+23u^5-5u^4-21u^3-u^2+6u-1$."
* IsU u : u is in (1, 5/4) and satisfies (9.5). existsUnique_u : there is exactly one such u.
* degree : ℚ(u) has degree ten over ℚ.
* IsPolytopeOf T v : v is a 4-polytope whose vertices are the points of a realization of the table T in ℝ⁵ in an affine chart (the polytope of Lemma 7.2).
* least_field_21, least_field_22 : the tables table21 and table22 have such polytopes, and each of them is projectively unique. For each such polytope and each subfield L of ℝ: some 4-polytope with all vertex coordinates in L is combinatorially equivalent to it exactly if ℚ(u) ⊆ L.
Differences from the text: (1) The polytopes of one table are all projectively equivalent. (2) "A polytope with all vertex coordinates in L" is the statement that Theorem 1.4 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization" uses in Lean: a polytope of the same combinatorial type with all vertex coordinates in L. (3) The chart uses a rational form and not the sum of the facet forms.

Reader verdicts:

- `CountingPolytopes.LeastField.least_field_21`: STRONGER, Proposition 9.9 for 21 vertices: Q(u) is the least field, with the definition of Section 2 written out, for every polytope of the table. It adds the existence and the projective uniqueness. The degree is in `LeastField.degree`. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.LeastField.least_field_22`: STRONGER, Proposition 9.9 for 22 vertices: The same for the table with 22 vertices. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.LeastField.existsUnique_u`: SAME, the root u of (9.5) in Proposition 9.9: Exactly one root in (1,5/4); the polynomial agrees with (9.5) term by term. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.LeastField.degree`: SAME, Proposition 9.9, the degree ten: Q(u) has the degree 10 over Q for this root u. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Section 9: the slack ideals of the two types

Printed text:

> In particular, neither of the two types has a realization with rational coordinates. Thus the slack ideals of these two types are not toric, by [GMTW, Corollary 5.1].

Status: proved. Lean: `CountingPolytopes.SlackIdealsNotToric.slack_not_toric`.

Differences and notes:

`slack_not_toric`: for each polytope of the table `T₂₁` and for each polytope of the table `T₂₂`. `slackIdeal v` is the saturation of the ideal of the `(d+2)`-minors of the symbolic slack matrix, over `ℂ`. `IsToric I`: `I` is the kernel of a map that sends each variable to a Laurent monomial. The cited corollary is not a hypothesis. The first sentence is Proposition 9.9 for `L = ℚ`. The theorem does not say that the two types exist; Propositions 9.1 and 9.8 say it.

Reader verdicts:

- `CountingPolytopes.SlackIdealsNotToric.slack_not_toric`: SAME, Section 9, after Proposition 9.9: For every polytope that realizes one of the two tables. That such polytopes exist is not in the theorem. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Proposition 9.10

Printed text:

> There is a number field $L\subset\mathbb R$ such that for each $d\ge4$ and each $N\ge d+17$ there is a projectively unique $d$-polytope with exactly $N$ vertices and with all vertex coordinates in $L$.

Status: proved. Lean: `CountingPolytopes.OneField.one_field`.

The Lean statement, as Lean prints it:

```lean
theorem CountingPolytopes.OneField.one_field :
  ∃ (K : Subfield ℝ),
    FiniteDimensional ℚ ↥K ∧
      ∀ (d : ℕ),
        4 ≤ d →
          ∀ (N : ℕ),
            d + 17 ≤ N →
              ∃ (v : Fin N → Fin d → ℝ),
                PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ ∀ (i : Fin N) (j : Fin d), v i j ∈ K
```

Differences and notes:

Difference from the text: the proof takes algebraic coordinates for 21 and 22 vertices from the general theorem on polynomial systems, and the paper takes the field of Proposition 9.9.
* one_field : there is a subfield K of ℝ of finite degree over ℚ so that for each d ≥ 4 and each N ≥ d + 17 there is a projectively unique d-polytope with exactly N vertices and with all vertex coordinates in K. The field K does not depend on d or N. The degree of K is not stated. No hypothesis.

Reader verdicts:

- `CountingPolytopes.OneField.one_field`: SAME, Proposition 9.10: One number field in R, chosen before d and N, for all d >= 4 and N >= d+17. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Proposition 9.11

Printed text:

> Let $(H,D,s)$ be the triple in Lemma 8.4, and let $\omega=H-1$.
>
> (a) The field $\mathbb Q(\omega)$ has degree $55$ over $\mathbb Q$, and it contains $D$ and $s$.
>
> (b) Let $n\ge6$, and let $P$ be a $4$-polytope that Lemma 7.2 gives for a realization of $\mathcal H_n$. Then $\mathbb Q(\omega)$ is the least field of $P$.
>
> (c) For each $d\ge4$ and each $N\ge d+19$ there is a projectively unique $d$-polytope with exactly $N$ vertices whose least field is $\mathbb Q(\omega)$.

Status: proved. Lean: `CountingPolytopes.HubField.hub_field`, `CountingPolytopes.HubField.least_field_hub`, `CountingPolytopes.HubField.least_fields`, `CountingPolytopes.HubField.degree`, `CountingPolytopes.HubField.existsUnique_omega`, `CountingPolytopes.LeastField.existsUnique_u`, `CountingPolytopes.lem_box`.

The Lean statements, as Lean prints them:

```lean
theorem CountingPolytopes.HubField.hub_field {H D s : ℝ} (h1 : 1 < H) (h2 : 0 < D)
  (h3 : 0 < H * (H + D) ^ 2 - 2 * H * D - D ^ 2) (e1 : PT4.HubN.E1 H D s = 0) (e2 : PT4.HubN.E2 H D s = 0)
  (e3 : PT4.HubN.E3 H D s = 0) :
  CountingPolytopes.HubField.IsOmega (H - 1) ∧ Module.finrank ℚ ↥ℚ⟮H - 1⟯ = 55 ∧ D ∈ ℚ⟮H - 1⟯ ∧ s ∈ ℚ⟮H - 1⟯

theorem CountingPolytopes.HubField.least_field_hub {w : ℝ} (hw : CountingPolytopes.HubField.IsOmega w) {n : ℕ} (hn : 6 ≤ n) :
  (∃ (v : { v : PT4.HubN.V // PT4.HubN.Ok n v } → Fin 4 → ℝ),
      CountingPolytopes.LeastField.IsPolytopeOf (CountingPolytopes.PrintedTables.hubTable n) v) ∧
    ∀ (v : { v : PT4.HubN.V // PT4.HubN.Ok n v } → Fin 4 → ℝ),
      CountingPolytopes.LeastField.IsPolytopeOf (CountingPolytopes.PrintedTables.hubTable n) v →
        PU6.ProjectivelyUnique v ∧
          ∀ (L : Subfield ℝ),
            (∃ (κ : Type) (x : Fintype κ) (y : κ → Fin 4 → ℝ),
                PU6.IsPolytope y ∧ PU6.CombEquiv v y ∧ ∀ (i : κ) (j : Fin 4), y i j ∈ L) ↔
              ℚ⟮w⟯.toSubfield ≤ L

theorem CountingPolytopes.HubField.least_fields {u w : ℝ} (hu : CountingPolytopes.LeastField.IsU u)
  (hw : CountingPolytopes.HubField.IsOmega w) :
  Module.finrank ℚ ↥ℚ⟮u⟯ = 10 ∧
    Module.finrank ℚ ↥ℚ⟮w⟯ = 55 ∧
      ∀ (d : ℕ),
        4 ≤ d →
          (∀ (N : ℕ),
              N = d + 17 ∨ N = d + 18 →
                ∃ (v : Fin N → Fin d → ℝ),
                  PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ CountingPolytopes.HubField.IsLeastField v ℚ⟮u⟯) ∧
            ∀ (N : ℕ),
              d + 19 ≤ N →
                ∃ (v : Fin N → Fin d → ℝ),
                  PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ CountingPolytopes.HubField.IsLeastField v ℚ⟮w⟯

theorem CountingPolytopes.HubField.degree {w : ℝ} (h : PT4.HubN.evZ CountingPolytopes.HubField.R55 w = 0) :
  Module.finrank ℚ ↥ℚ⟮w⟯ = 55

theorem CountingPolytopes.HubField.existsUnique_omega : ∃! w : ℝ, CountingPolytopes.HubField.IsOmega w

theorem CountingPolytopes.LeastField.existsUnique_u : ∃! u : ℝ, CountingPolytopes.LeastField.IsU u

theorem CountingPolytopes.lem_box :
  ∃ (H : ℝ) (D : ℝ) (s : ℝ),
    |H - 1.942419299156577680341142159189528980| ≤ 1 / 10 ^ 24 ∧
      |D - 4.204526622318936838237428782330401619| ≤ 1 / 10 ^ 18 ∧
        |s - 49204835667406831726009447094337453e-36| ≤ 1 / 10 ^ 17 ∧
          PT4.HubN.E1 H D s = 0 ∧ PT4.HubN.E2 H D s = 0 ∧ PT4.HubN.E3 H D s = 0
```

Differences and notes:

Section 2 defines the least field: a subfield $K$ of $\mathbb R$ is the least field of $P$ if for each subfield $L$ of $\mathbb R$ there is a polytope that is combinatorially equivalent to $P$ and has all its vertex coordinates in $L$ if and only if $K\subseteq L$. The Lean statements write this out.

`hub_field` is part (a) for each triple `(H, D, s)` with `H > 1`, `D > 0`, `Θ > 0` and `e₁ = e₂ = e₃ = 0`; the triple of Lemma 8.4 is one, and `lem_box` gives it. It says also that `ω = H - 1` is the positive zero of the polynomial `R55` with the 56 printed coefficients (list (A5)).
`degree`: `ℚ(w)` has degree 55 for each real zero `w` of this polynomial.
`least_field_hub` is part (b). There `ω` is given as the positive zero of the polynomial, and `hub_field` joins it to `H - 1`. The theorem adds that the polytope exists and is projectively unique.
`least_fields` is part (c) for all `d ≥ 4` and `N ≥ d + 19`. It adds the types with `d + 17` and `d + 18` vertices and the least field `ℚ(u)` of Proposition 9.9. The number `u` is an argument of the theorem, and `LeastField.existsUnique_u` gives it.
`existsUnique_omega` is a helper without a printed statement: the polynomial has exactly one positive zero.
Differences in the proofs: the paper proves the irreducibility modulo 283, and Lean uses a prime value; the paper finds `H` from two linear forms, and Lean uses seven chain vertices.

Reader verdicts:

- `CountingPolytopes.HubField.hub_field`: STRONGER, Proposition 9.11 (a): Degree 55, and D and s in Q(omega), for each triple with the named properties; the triple of Lemma 8.4 is one. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubField.degree`: STRONGER, Proposition 9.11 (a), the degree: Degree 55 for every real zero of the polynomial. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubField.least_field_hub`: STRONGER, Proposition 9.11 (b): Q(omega) is the least field, with the definition of Section 2 written out, for each n >= 6 and every polytope of the table. It adds the existence and the projective uniqueness. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.HubField.least_fields`: STRONGER, Proposition 9.11 (c): All d >= 4 and N >= d+19, with the least field Q(omega); it adds N = d+17 and d+18 with the least field Q(u). The number u is a hypothesis here, and `LeastField.existsUnique_u` gives it. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.HubField.existsUnique_omega`: no printed statement corresponds to it; it gives the number for the other theorems. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Lemma 9.12

Printed text:

> Let $p$ and $q$ be two different vertices of a polytope $P\subset\mathbb R^d$. Suppose that for each face of $P$ that contains $p$ but not $q$, the point $p$ is not in the affine hull of the other vertices of the face. Then there is a number $r\in(0,1)$ such that $P$ stays in its combinatorial type if $p$ moves to $(1-r)p+rq$ and the other vertices stay. If also $d+2$ of the vertices other than $p$ are in general position, that is, each $d+1$ of them are affinely independent, then $P$ is not projectively unique.

Status: proved. Lean: `CountingPolytopes.Slide.same_faces`, `CountingPolytopes.Slide.not_unique`, `CountingPolytopes.Slide.frame_of_general_position`, `CountingPolytopes.Slide.not_unique_printed`.

In `Remarks/NonrationalExamples.lean`:

```lean
theorem same_faces (wz : w ≠ z) (F : Free x Finset.univ w z) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ Y : Finset ι, FaceOn x Finset.univ Y ↔ FaceOn (slide x w z r) Finset.univ Y
theorem not_unique [DecidableEq ι] {v : ι → Fin d → ℝ} (hv : PU6.IsPolytope v) {w z : ι} (wz : w ≠ z) (F : Free (fun i => ((1, v i) : ℝ × (Fin d → ℝ))) Finset.univ w z)
    (frame : ∀ g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ × (Fin d → ℝ), (∀ i, i ≠ w → ∃ k : ℝ, g (1, v i) = k • ((1, v i) : ℝ × (Fin d → ℝ))) → ∃ r : ℝ, ∀ y, g y = r • y) :
    ¬ PU6.ProjectivelyUnique v
theorem frame_of_general_position {κ : Type} {v : κ → Fin d → ℝ} {T : Finset κ} (card : T.card = d + 2)
    (general : ∀ S ⊆ T, S.card = d + 1 → AffineIndependent ℝ fun i : S => v i) (g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ × (Fin d → ℝ))
    (hg : ∀ i ∈ T, ∃ k : ℝ, g (1, v i) = k • ((1, v i) : ℝ × (Fin d → ℝ))) : ∃ r : ℝ, ∀ y, g y = r • y
theorem not_unique_printed {v : ι → Fin d → ℝ} (hv : PU6.IsPolytope v) {w z : ι} (wz : w ≠ z)
    (hull : ∀ Z : Set ι, PU6.IsFace v Z → w ∈ Z → z ∉ Z → v w ∉ affineSpan ℝ (v '' (Z \ {w}))) {T : Finset ι} (hT : w ∉ T) (card : T.card = d + 2)
    (general : ∀ S ⊆ T, S.card = d + 1 → AffineIndependent ℝ fun i : S => v i) : ¬ PU6.ProjectivelyUnique v
```

Differences and notes:

* The vertices `p` and `q` of the print are `w` and `z` in Lean, and `wz` says that they are different.
* `not_unique_printed` is the second claim with the printed hypotheses: the condition on the affine hulls for the faces, and a set `T` of `d + 2` vertices other than `w`, each `d + 1` of which are affinely independent.
* In `same_faces` and `not_unique` the hypothesis on the faces is written with linear forms (`Free`): a face is the zero set of a form that is nonnegative at the vertices, and a form `k` with `k(w) > 0` that is zero at the other vertices of the face says that `w` is not in their affine hull. `free_of_hull` in the same file proves that the printed condition gives this one.
* In `not_unique` the points in general position are replaced by the property that the proof uses: a linear map that takes each `(1, v i)`, `i ≠ w`, to a multiple of itself is a multiple of the identity. `frame_of_general_position` proves that `d + 2` points in general position have this property.
* The printed proof uses facets and induction on the dimension; the Lean proof uses linear forms and a limit argument. It is the hand proof at the head of the file.

Reader verdicts:

- `CountingPolytopes.Slide.same_faces`: STRONGER, the first claim: for any finite family of vectors in a finite-dimensional real space. The Lean statement was read without its proof and compared with the printed text.
- `CountingPolytopes.Slide.not_unique`: STRONGER, the second claim: the hypothesis on the general position is weaker. The Lean statement was read without its proof and compared with the printed text.
- `CountingPolytopes.Slide.frame_of_general_position`: STRONGER, the step from general position to the hypothesis `frame` of `not_unique`, which the print does not state. The Lean statement was read without its proof and compared with the printed text.
- `CountingPolytopes.Slide.not_unique_printed`: SAME, the second claim of Lemma 9.12. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

## Proposition 9.13

Printed text:

> The $4$-polytopes of Folkerts with $15$ vertices [Fo, Proposition 2] and the $4$-polytope of Xu with $13$ vertices, given by the exact model in [Xu, Table 3], are not projectively unique.

Status: proved. Lean: `CountingPolytopes.Slide.xu_not_unique`, `CountingPolytopes.Slide.folkerts_not_unique`.

In `Remarks/NonrationalExamples.lean`:

```lean
theorem xu_not_unique : PU6.IsPolytope xuPoint ∧ ∀ (κ : Type) (_ : Fintype κ) (y : κ → Fin 4 → ℝ), PU6.IsPolytope y → PU6.CombEquiv xuPoint y → ¬ PU6.ProjectivelyUnique y
theorem folkerts_not_unique {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} (P : FoPar gold a₁ a₂ b₁ b₂ c₁ c₂) : PU6.IsPolytope (foPoint a₁ a₂ b₁ b₂ c₁ c₂) ∧
    ∀ (κ : Type) (_ : Fintype κ) (y : κ → Fin 4 → ℝ), PU6.IsPolytope y → PU6.CombEquiv (foPoint a₁ a₂ b₁ b₂ c₁ c₂) y → ¬ PU6.ProjectivelyUnique y
```

Differences and notes:

* The points are written out in the file: those of Table 3 (exact model) of the preprint of Xu, and those of Proposition 2 of the preprint of Folkerts for all values of the six parameters that it permits. Lean proves that they are the vertices of a 4-polytope, and says the claim for each polytope of the combinatorial type.
* On 28 December 2026 another AI reader compared the coordinates with the public PDF files of the two preprints. The 13 vectors of `xuVec` are the left block of Table 3 of the preprint of Xu (doi:10.5281/zenodo.25666451, version 1). The 15 vectors of `foVec` and the intervals of the parameters agree with (2.2), (3.3), (3.5) and (3.7) to (3.9) of the preprint of Folkerts (doi:10.5281/zenodo.25635089, version 3).
* That the polytopes have no realization with rational coordinates is a theorem of the two preprints. It is not used and not stated here.

Reader verdicts:

- `CountingPolytopes.Slide.xu_not_unique`: SAME, the polytope of Xu. The Lean statement was read without its proof and compared with the printed text. This reader did not have the preprint; for the coordinates see the note above.
- `CountingPolytopes.Slide.folkerts_not_unique`: SAME, the polytopes of Folkerts. The Lean statement was read without its proof and compared with the printed text. This reader did not have the preprint; for the coordinates see the note above.

## Section 10: the number of types

Printed text:

> Let $\alpha_d=\liminf_{N\to\infty}\frac{\log u(d,N)}{N\log N},\qquad\beta_d=\limsup_{N\to\infty}\frac{\log u(d,N)}{N\log N}.$ By (1.2), $d(\lfloor d/2\rfloor-1)\le\alpha_d\le\beta_d\le d^2-1\qquad(d\ge4)$.

Status: proved. Lean: `CountingPolytopes.Limits.alpha_lower`, `CountingPolytopes.Limits.limits`.

Differences and notes:

`typeCount d N` is `u(d,N)`, and both limits are taken on the extended real line. Neither theorem has a hypothesis; the upper bound comes from `CountingPolytopes.Labelled.unique_types_upper`.

Reader verdicts:

- `CountingPolytopes.Limits.alpha_lower`: SAME, Section 10, the first inequality: d >= 4, no hypothesis. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.Limits.limits`: SAME, Section 10, the whole display: All three inequalities for d >= 4. When this verdict was given, the bound of Alon was a named hypothesis, for the last inequality only; now the library proves it, and nothing else in the statement changed. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Third reading, 29 December 2026, of the statements of `counting-polytopes-v1.3`: an AI reader had the Lean statements without names and proofs, among altered statements that it had to find, wrote down what each one says, and only then compared it with the present printed text ([`READING.md`](Readings/ChangedStatements/READING.md) in `CountingPolytopes/Readings/ChangedStatements/`). MATCH means that the statement says the compared text.

- `CountingPolytopes.Limits.limits`: MATCH, the two definitions and the three inequalities.
- `CountingPolytopes.Limits.beta_upper` (the last inequality alone): MATCH. It holds for each `d ≥ 1`.

## Section 10: the eigenvector of the path

Printed text:

> In the proof of Lemma 4.4 the numbers $h(1),\dots,h(n-1)$ are a positive eigenvector of the adjacency matrix of a path with $n-1$ vertices. The incidences give the recursion, and positivity selects this eigenvector.

Status: proved. Lean: `CountingPolytopes.SmallRemarks.path_eigenvector`, `CountingPolytopes.PathVector.positive_eigenvector_iff`.

Differences and notes:

`path_eigenvector` is the theorem of the entry on Section 4.3.

`positive_eigenvector_iff`: `x` is a positive eigenvector with the eigenvalue `κ` if and only if `κ = 2cos(π/n)` and `x` is a positive multiple of `(h(1), …, h(n-1))`. The words on the incidences refer to the proof of Lemma 4.4 and are not stated here.

Reader verdicts:

- `CountingPolytopes.SmallRemarks.path_eigenvector`: WEAKER, Section 10, "positivity selects this eigenvector": Missing: a positive eigenvector is a multiple of h. The theorem fixes only the eigenvalue. `CountingPolytopes.PathVector.positive_eigenvector_iff` has this. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.PathVector.positive_eigenvector_iff`: SAME, Section 10, "positivity selects this eigenvector": The positive eigenvectors are exactly the positive multiples of h, with the eigenvalue 2cos(pi/n). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Appendix A: the patterns, the vectors, the forms and the lists

Status: proved. Lean: `CountingPolytopes.HubSteps.patterns_hold`, `CountingPolytopes.HubSteps.patterns_chain`, `CountingPolytopes.HubSteps.printed_points`, `CountingPolytopes.HubSteps.printed_forms`, `CountingPolytopes.HubAppendix.printed_other_forms`, `CountingPolytopes.HubAppendix.list_A1`, `CountingPolytopes.HubAppendix.list_A2`, `CountingPolytopes.HubAppendix.list_A3`, `CountingPolytopes.HubAppendix.list_A4`, `CountingPolytopes.HubAppendix.rays`.

The printed sentences, the Lean theorems, and the differences:

Printed (Appendix A): "The following triangular patterns, in the notation of Section 7, are listed by the place where Section 8.2 or Section 8.3 uses them. In the first two patterns z is any chain vertex [...] So all patterns hold for all n>=6."
* patterns : the 42 patterns without z, with the same text as in the source of the paper. patterns_hold : they are triangular patterns in H_n for each n. patterns_chain : the two patterns with z, for each vertex A_k and Z_k.
Printed (Appendix A): the vectors k2, y4, ..., y8, y10 and the forms A', G1, G2, G3, E1, E2, P; display (8.13): e1, e2, e3.
* printed_points, printed_forms, printed_equations : these are the vectors, forms and polynomials of the library, with the same text as in the source of the paper.

Printed text (Appendix A): "We write y_{i,α}, y_{i,0}, y_{i,1} and y'_{i,0}, y'_{i,1} for the coordinates α, p_0, p_1 and q_0, q_1 of y_i, and P_0, P_1, P'_0, P'_1 for the last four coordinates of P. Let
τ = y'_{11,0} - y_{11,α}, δ = (H+2D) y_{11,α} - (H+D) y_{11,0} - D y_{11,1}, μ = (H+D) y'_{8,0} + D y'_{8,1}, λ = (P_1 + P'_1) y'_{8,1}. Then Z = (1; -1, -(1+s); 1+s, H(1+s)+Ds), Z' = (D²+1; -(D²+1), -(D²+H); D²+H,
HD²+HT-D), f_5 = (y'_{11,1}; 0, 0; -y'_{11,1}, y'_{11,0} - y_{11,α}), f_6 = (y'_{11,0} - y'_{11,1}; 0, 0; y'_{11,1} - y_{11,α}, y_{11,α} - y'_{11,0}), f_7 = (H+2D; 0, 0; -(H+D), -D),
X = ((H+2D)τ+δ; -(H+D)τ, -Dτ; -δ, 0), O = ((H+2D)λ; -P_0 μ, -P_1 μ; P_0 μ - (H+D)λ, P_1 μ - Dλ), E_3 = (χ_J(Z_4) - χ_J(Z_3)) E_2 + E_2(Z_4) (χ_J(Z_3) α - χ_J), Q = P(y_5)(G_1 - α) - (G_1 - α)(y_5) P."
Lean: `printed_other_forms`. The library names are `fm2 = Z`, `fm3 = Z'`, `fm8 = f₅`, `fm9 = f₆`, `fm10 = f₇`, `fm14 = X`, `fm18 = O`, `fm17 = E₃`, `fm20 = Q`, `fm19 = P`, `fm16 = E₂`, `fm11 = G₁`, `fm4 = α`,
`pt7 = y₅`, `pt10 = y₈`, `pt13 = y₁₁`, `chi = χ_J`, `z3 = Z₃`, `z4 = Z₄`; the coordinates `0, …, 4` are `α, p₀, p₁, q₀, q₁`. That these vectors are the rows of a realization is `HubSteps.normal_form` (another module).
Printed text (Appendix A): the lists (A1) "The polynomial Φ(ω,D)", (A2) "The polynomial Ψ(ω,D)", (A3) "The polynomial Φ(ω,c(2ω+1))", (A4) "The polynomial -Ψ(ω,c(2ω+1))". Lean: `list_A1` to `list_A4` (copied by a
script from the source of the paper), and `rays`. The function `evL l t` is `∑ l_i t^i`, and `evZ` is the same for integers.

Reader verdicts:

- `CountingPolytopes.HubSteps.patterns_hold`: SAME, Appendix A, independent sets: The other 42 printed patterns, in the printed order of entries, for every n. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubSteps.patterns_chain`: SAME, Appendix A, independent sets, chain vertices: The two printed patterns with an arbitrary chain vertex z. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubSteps.printed_points`: SAME, Appendix A, 7 printed vectors: The 7 printed vectors k2, y4 to y8, y10 agree with the theorem and with the definitions. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubSteps.printed_forms`: SAME, Appendix A, 7 printed forms: The 7 printed forms A', G1, G2, G3, E1, E2, P agree with the theorem and with the definitions. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubAppendix.printed_other_forms`: SAME, Appendix A, Z, Z', f_5 to f_7, X, O, E_3, Q: Z, Z', f_5, f_6, f_7, X, O, E_3, Q and chi_J as printed; tau, delta, mu, lambda as printed; the objects y_5, y_8, G_1, E_2, P that they use equal the printed data. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubAppendix.list_A1`: SAME, Appendix A, list (A1): 9 rows, equal entry by entry. It is true by definition; the meaning of the list is in `rays`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubAppendix.list_A2`: SAME, Appendix A, list (A2): 14 rows, equal entry by entry. It is true by definition; the meaning of the list is in `rays`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubAppendix.list_A3`: SAME, Appendix A, list (A3): 11 rows, equal entry by entry. It is true by definition; the meaning of the list is in `rays`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubAppendix.list_A4`: SAME, Appendix A, list (A4): 16 rows, equal entry by entry. It is true by definition; the meaning of the list is in `rays`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubAppendix.rays`: SAME, Appendix A, what the lists (A1) to (A4) are: What the rows of (A1) to (A4) are, with the substitution D = c(2 omega + 1) and the minus sign of (A4). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Appendix B: Table B.1

Status: proved. Lean: `CountingPolytopes.StepOrder.table_checked`, `CountingPolytopes.StepOrder.two_spans`, `CountingPolytopes.StepOrder.table_B1`.

The printed sentences, the Lean theorems, and the differences:

Printed (proof of Lemma 9.3): "Table B.1 in Appendix B gives an order of the 36 remaining objects. In each line the new object satisfies four independent linear conditions; the triangular pattern in the last column shows the independence. Two of these conditions can come from objects that are not yet known. Then the third column gives three known objects. By Section 7 the new object is in their span, and the other two conditions are known. Thus the new object is determined up to a factor."
Printed (Appendix B): "In the third column there are three known objects whose span contains the new object, with a triangular pattern. The last column gives four independent conditions for the new object, with a triangular pattern. If the third column is not empty, then two of these four conditions are incidences that the new object has in common with the three objects. In lines 26 and 34 the new object is in the intersection of two spans, and each span gives two of the conditions."
* steps : the 36 lines of Table B.1, with the same text as in the source of the paper.
* table_checked : each line has the printed properties, for the objects that are known at that line; the 10 objects of Lemma 9.2 and the 36 new objects are all 46 objects, without repetition.
* two_spans : lines 26 and 34 are the two lines with two triples.
* table_B1 : if two realizations of T_21 agree up to factors different from 0 at the vertices 1, 7, 14, 3, 0, 15, 16 and at the rows F7, F10, F5, then they agree up to such factors at all 21 vertices and all 25 rows. The proof goes through the lines in the printed order.
Remark: the paper says that two of the conditions can come from objects that are not yet known. The check has "at most two". In some lines with a third column (for example line 20) all four conditions are known, and in others (for example line 6) one of them is not known; a check with "exactly two for each triple" fails.
Difference: the printed Lemma 9.3 says this with the six numbers x, q, a, u, k, C in place of the ten objects; by Lemma 9.2 the ten objects are determined by these numbers. The formulas of the lemma are not part of this module.

Reader verdicts:

- `CountingPolytopes.StepOrder.table_checked`: SAME, Appendix B, Table B.1, the 36 lines: All 36 printed lines in the printed order; patterns, spans of three known objects and the four incidences are tested. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.StepOrder.two_spans`: SAME, Appendix B, Table B.1, lines with two spans: Exactly lines 26 and 34 have two spans. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.StepOrder.table_B1`: SAME, Appendix B, Table B.1, conclusion: The ten start objects determine all 21 vectors and 25 forms up to nonzero factors; the six numbers x,q,a,u,k,C are exactly the coordinates of these ten. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Appendix B: the polynomials R_0 to R_3

Status: proved. Lean: `CountingPolytopes.SixPrinted.r0`, `CountingPolytopes.SixPrinted.r1`, `CountingPolytopes.SixPrinted.r2`, `CountingPolytopes.SixPrinted.r3`.

The printed sentences, the Lean theorems, and the differences:

Printed (Appendix B): the four polynomials $R_0$, $R_1$, $R_2$, $R_3$ in $x,u,P,Y$, with 45, 121, 141 and 146 terms.
* r0, r1, r2, r3 : for all real `x`, `u`, `P`, `Y` the polynomials that the library uses, `Cc.Z0`, `Cc.Z3`, `Cc.Z2`, `Cc.Z1`, have the values of `R0`, `R1`, `R2`, `R3`. These are the printed polynomials, in the printed order, in parts of at most 40 terms.
The link of the polynomials to the five values of display (9.1) is not in these theorems; it is `CountingPolytopes.SixPrinted.five` in the entry on Section 9.2.

Reader verdicts:

- `CountingPolytopes.SixPrinted.r0`: SAME, Appendix B, the polynomial R_0: For all real x, u, P, Y the library polynomial equals `R0`, and `R0` is the printed polynomial, all 45 terms; no hypothesis. That it comes from the values in (9.1) is `CountingPolytopes.SixPrinted.five`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.r1`: SAME, Appendix B, the polynomial R_1: For all real x, u, P, Y the library polynomial equals `R1`, and `R1` is the printed polynomial, all 121 terms; no hypothesis. That it comes from the values in (9.1) is `CountingPolytopes.SixPrinted.five`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.r2`: SAME, Appendix B, the polynomial R_2: For all real x, u, P, Y the library polynomial equals `R2`, and `R2` is the printed polynomial, all 141 terms; no hypothesis. That it comes from the values in (9.1) is `CountingPolytopes.SixPrinted.five`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.r3`: SAME, Appendix B, the polynomial R_3: For all real x, u, P, Y the library polynomial equals `R3`, and `R3` is the printed polynomial, all 146 terms; no hypothesis. That it comes from the values in (9.1) is `CountingPolytopes.SixPrinted.five`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Text of the paper that has no Lean theorem of its own

This list names claims that a reader could look for. It is not complete for text without a number.

- Section 5, the paragraph "The count in short": a sketch of the count, before the proofs. Theorems 1.1 and 5.9 are the exact statements, and they have Lean proofs.
- Section 10, the count for new vertices that are determined by facets from disjoint sets of facets of one fixed polytope. The paper gives it as a remark on this kind of construction. The count has a Lean statement in this release, `CountingPolytopes.ShortPaper.ConstructionLimit.open_count`, with the bound for the number of facets as a hypothesis; see [`ShortPaper/CORRESPONDENCE.md`](ShortPaper/CORRESPONDENCE.md).
- Table B.4, the 25 products with positive integer coefficients in the proof of Lemma 9.6. The table itself has no Lean statement. Lemma 9.6 has a Lean proof.
- Table B.3, the values that show that the first 15 factors in the proof of Lemma 9.6 are not 0. The table itself has no Lean statement. Lemma 9.6 has a Lean proof.
- The open questions of Section 10, and the sentences on published results and on the history.
