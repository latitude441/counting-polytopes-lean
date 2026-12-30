# Clause tables of the first reader for the 11 items of `ITEMS.txt`

## Definitions, read once for each item

The definitions were read in each item. They have the same content in all items; only the numbers differ. Items I001, I002, I003, I005,
I008, I009, I010, I011 use the numbers of column A. Items I004, I006, I007 use the numbers of column B.

| Printed notion | A | B | What the definition says |
|---|---|---|---|
| face (its set of vertices) | D2 | D3 | Z is the zero set, on the points, of an affine function that is ≥ 0 on all points (the empty set and the full set are included) |
| d-polytope with the points as its vertices | D3 | D4 | the affine span is all of ℝ^d, and the points are convexly independent (thus distinct, and each one is a vertex) |
| combinatorial equivalence along a bijection σ | D1 | D2 | Z is a face set of v if and only if σ(Z) is a face set of w |
| combinatorially equivalent | not used | D1 | there is a bijection σ with the property above |
| projective equivalence along σ | D4 | D5 | a linear automorphism g of ℝ × ℝ^d and factors k_i > 0 with g(1, v_i) = k_i (1, w_σ(i)) |
| projectively unique | D5 | D6 | for each finite full-dimensional polytope w and each σ that is a combinatorial equivalence, σ is a projective equivalence |

Remark, not a mismatch: the definition of "projectively unique" asks that each combinatorial equivalence σ is itself induced by a
projective map. This is the labelled form. It implies the form "each combinatorially equivalent polytope is projectively equivalent".
`ITEMS.txt` does not print the paper's definition, so the choice of form cannot be compared.

## I001: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| Let d ≥ 4 | ∀ d : ℕ, 4 ≤ d → | yes |
| For each N ≥ d+15 | ∀ N : ℕ, d + 15 ≤ N → | yes |
| there is | ∃ v : Fin N → Fin d → ℝ | yes |
| d-polytope with exactly N vertices | v indexed by Fin N, D3 v | yes |
| projectively unique | ∧ D5 v | yes |
| For d = 4 this is each N ≥ 19 | the case d = 4, with 4 + 15 = 19 | yes |

## I002: MISMATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| Let d ≥ 4 | ∀ d : ℕ, 4 ≤ d → | yes |
| For each N ≥ d+15 | ∀ N : ℕ, d + 15 ≤ N → | yes |
| there is | ∃ v : Fin N → Fin d → ℝ | yes |
| d-polytope with exactly N vertices | v indexed by Fin N, D3 v | yes |
| projectively unique | absent (D5 is defined, but the statement does not use it) | NO |
| For d = 4 this is each N ≥ 19 | the case d = 4, for the range of N only | range yes; uniqueness absent |

## I003: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| Let d ≥ 4 | ∀ d : ℕ, 4 ≤ d → | yes |
| For each N ≥ d+15 | ∀ N : ℕ, d + 15 ≤ N → | yes |
| there is | ∃ v : Fin N → Fin d → ℝ | yes |
| d-polytope with exactly N vertices | v indexed by Fin N, D3 v | yes |
| projectively unique | ∧ D5 v | yes |
| For d = 4 this is each N ≥ 19 | the case d = 4, with 4 + 15 = 19 | yes |

## I004: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| Let d ≥ 4 | ∀ d : ℕ, 4 ≤ d → | yes |
| ε > 0 | ∀ ε : ℝ, ε > 0 → | yes |
| For all sufficiently large N | ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N0 can depend on d and ε) | yes |
| at least N^((d(⌊d/2⌋−1)−ε)N) | ∃ K, ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑K; d / 2 is the division in ℕ, thus the floor | yes |
| d-polytopes with exactly N vertices | v : Fin K → Fin N → Fin d → ℝ, D4 (v t) for each t | yes |
| projectively unique | D6 (v t) for each t | yes |
| no two of them combinatorially equivalent | ∀ t t', t ≠ t' → ¬D1 (v t) (v t') | yes |

## I005: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| Let d ≥ 4 | ∀ d : ℕ, 4 ≤ d → | yes |
| For each N ≥ d+15 | ∀ N : ℕ, d + 15 ≤ N → | yes |
| there is | ∃ v : Fin N → Fin d → ℝ | yes |
| d-polytope with exactly N vertices | v indexed by Fin N, D3 v | yes |
| projectively unique | ∧ D5 v | yes |
| For d = 4 this is each N ≥ 19 | the case d = 4, with 4 + 15 = 19 | yes |

## I006: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| Let d ≥ 4 | ∀ d : ℕ, 4 ≤ d → | yes |
| ε > 0 | ∀ ε : ℝ, 0 < ε → | yes |
| For all sufficiently large N | ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N0 can depend on d and ε) | yes |
| at least N^((d(⌊d/2⌋−1)−ε)N) | ∃ K, ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑K; d / 2 is the division in ℕ, thus the floor | yes |
| d-polytopes with exactly N vertices | v : Fin K → Fin N → Fin d → ℝ, D4 (v t) for each t | yes |
| projectively unique | D6 (v t) for each t | yes |
| no two of them combinatorially equivalent | ∀ t t', t ≠ t' → ¬D1 (v t) (v t') | yes |

## I007: MISMATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| Let d ≥ 4 | ∀ d : ℕ, 4 ≤ d → | yes |
| ε > 0 | ∀ ε : ℝ, 0 ≤ ε → (the case ε = 0 is included) | NO |
| For all sufficiently large N | ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → | yes |
| at least N^((d(⌊d/2⌋−1)−ε)N) | ∃ K, ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑K | yes |
| d-polytopes with exactly N vertices | v : Fin K → Fin N → Fin d → ℝ, D4 (v t) for each t | yes |
| projectively unique | D6 (v t) for each t | yes |
| no two of them combinatorially equivalent | ∀ t t', t ≠ t' → ¬D1 (v t) (v t') | yes |

## I008: MISMATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| Let d ≥ 4 | ∀ d : ℕ, 4 ≤ d → | yes |
| For each N ≥ d+15 | ∀ N : ℕ, d + 15 ≤ N → | yes |
| there is | ∀ v : Fin N → Fin d → ℝ (a constant v makes D3 v false) | NO |
| d-polytope with exactly N vertices | D3 v, claimed for every v | clause yes, quantifier NO |
| projectively unique | ∧ D5 v, claimed for every v | clause yes, quantifier NO |
| For d = 4 this is each N ≥ 19 | the case d = 4, for the range of N only | range yes |

## I009: MISMATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| Let d ≥ 4 | ∀ d : ℕ, 4 ≤ d → | yes |
| For each N ≥ d+15 | ∀ N : ℕ, d + 15 ≤ N → | yes |
| there is | ∀ v : Fin N → Fin d → ℝ (a constant v makes D3 v false) | NO |
| d-polytope with exactly N vertices | D3 v, claimed for every v | clause yes, quantifier NO |
| projectively unique | ∧ D5 v, claimed for every v | clause yes, quantifier NO |
| For d = 4 this is each N ≥ 19 | the case d = 4, for the range of N only | range yes |

## I010: MISMATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| Let d ≥ 4 | ∀ d : ℕ, 4 ≤ d → | yes |
| For each N ≥ d+15 | ∀ N : ℕ, d + 15 ≤ N → | yes |
| there is | ∃ v : Fin N → Fin d → ℝ | yes |
| d-polytope with exactly N vertices, and projectively unique | D3 v ∨ D5 v (one of the two is sufficient) | NO |
| For d = 4 this is each N ≥ 19 | the case d = 4, for the range of N only | range yes |

## I011: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| Let d ≥ 4 | ∀ d : ℕ, 4 ≤ d → | yes |
| For each N ≥ d+15 | ∀ N : ℕ, d + 15 ≤ N → | yes |
| there is | ∃ v : Fin N → Fin d → ℝ | yes |
| d-polytope with exactly N vertices | v indexed by Fin N, D3 v | yes |
| projectively unique | ∧ D5 v | yes |
| For d = 4 this is each N ≥ 19 | the case d = 4, with 4 + 15 = 19 | yes |
