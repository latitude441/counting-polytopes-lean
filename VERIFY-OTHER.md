# The other statements: *Projective uniqueness and the number of convex polytopes*

This file is Section 2 of the guide `VERIFY.md`, with the definitions that only these statements use. Commit, toolchain, reproduction and limits are in Sections 4, 5 and 6 of `VERIFY.md`.

## 2. The other statements of the paper

One entry for each row of `CLAIMS.tsv` that Section 1 does not cover, in the order of that table. The printed text is quoted from `CORRESPONDENCE.md`. Commit and toolchain: Section 4. Reproduction: Section 5.

A long statement can use many definitions. The entry names those that the statement mentions directly; Section 3 names, for each of them, the definitions that it uses in turn.

The revised facet and small-dimension statements and the propositions for 19 and 20 vertices below are transcribed from source. Their axiom checks and independent readings remain to be done.

### 1.3, remark

**Informal statement** (printed text):

> *Let $d\ge76$. Then for each $N\ge d+1$ there is a projectively unique $d$-polytope with exactly $N$ vertices.* This follows from [AZ, Theorem II] and from the constructions of McMullen [McM]; see also [BGT, Theorem 2.6]. The proof is in Section 7.

[AZ] is K. A. Adiprasito and G. M. Ziegler, *Many projectively unique polytopes*, Invent. Math. 199 (2015), doi:10.1007/s00222-014-0519-y; [McM] is P. McMullen, *Constructions for projectively unique polytopes*, Discrete Math. 14 (1976), doi:10.1016/0012-365X(76)90067-4; [BGT] is T. Bogart, J. Gouveia and J. C. Torres, *An algebraic approach to projective uniqueness with an application to order polytopes*, Discrete Comput. Geom. 67 (2022).

**Status:** proved.

**Lean theorem** `CountingPolytopes.AllVertexNumbers.remark_1_3` (file `CountingPolytopes/AllVertexNumbers.lean`):

```lean
theorem CountingPolytopes.AllVertexNumbers.remark_1_3 (d : ℕ) (hd : 76 ≤ d) (N : ℕ) (hN : d + 1 ≤ N) :
  ∃ (v : Fin N → Fin d → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

```text
'CountingPolytopes.AllVertexNumbers.remark_1_3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `76 ≤ d` (named `hd`)
  - `d + 1 ≤ N` (named `hN`)

**Lean theorem** `CountingPolytopes.AllVertexNumbers.all_vertex_numbers` (file `CountingPolytopes/AllVertexNumbers.lean`):

```lean
theorem CountingPolytopes.AllVertexNumbers.all_vertex_numbers (d : ℕ) (hd : 16 ≤ d) (N : ℕ) (hN : d + 1 ≤ N) :
  ∃ (v : Fin N → Fin d → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

```text
'CountingPolytopes.AllVertexNumbers.all_vertex_numbers' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `16 ≤ d` (named `hd`)
  - `d + 1 ≤ N` (named `hN`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `remark_1_3` is the printed sentence. `all_vertex_numbers` is stronger: it has `d ≥ 16` in place of `d ≥ 76`.
- The proof is not the printed one, and it uses no published theorem. For `N ≥ d + 15` it uses Theorem 1.2. For `d + 1 ≤ N ≤ 2d` it takes a pyramid, repeated `2d - N` times, over the prism over a
  simplex with `N - d` vertices.
- The text after the remark says that for `49 ≤ d ≤ 75` there is such a polytope for each `N` with `d + 1 ≤ N ≤ d + 84`. This is a special case of `all_vertex_numbers`.
- The sentences on the sources of the remark are not mathematical claims, and Lean does not state them. No other statement of the paper uses the remark.

Reader verdicts:

- `CountingPolytopes.AllVertexNumbers.remark_1_3`: SAME, Remark 1.3: The printed sentence for d >= 76 and N >= d+1. The sources that the remark names are not a part of the statement. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.AllVertexNumbers.all_vertex_numbers`: STRONGER, Remark 1.3: The same sentence for each d >= 16. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

### Section 1, text of the section: display (1.1) for the projectively unique and for the simplicial polytopes, and the two classes have no common type

**Informal statement** (printed text):

> For each $d\ge4$ there is a constant $c$ that depends only on $d$ such that for all large $N$ the logarithm of the number of types in each of two classes is at least $d(k-1)\,N\log N-dk\,N\log\log N-c\,N .$ The first class consists of the projectively unique $d$-polytopes with exactly $N$ vertices (Theorem 5.9), and the second one of the simplicial $d$-polytopes with exactly $N$ vertices (Theorem 5.11). For $N>d+2$ no polytope belongs to both classes, as we explain below, so these are two different sets of types.

**Status:** proved.

**Lean theorem** `CountingPolytopes.SecondOrder.count_second_order` (file `CountingPolytopes/Remarks/SecondOrder.lean`):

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

```text
'CountingPolytopes.SecondOrder.count_second_order' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)

**Lean theorem** `CountingPolytopes.Simplicial.count_simplicial` (file `CountingPolytopes/Remarks/SimplicialTypes.lean`):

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
```

```text
'CountingPolytopes.Simplicial.count_simplicial' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)

**Lean theorem** `CountingPolytopes.MovingVertices.not_unique` (file `CountingPolytopes/Remarks/MovingVertices.lean`):

```lean
theorem CountingPolytopes.MovingVertices.not_unique {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ} (hd : 2 ≤ d)
  (hv : PU6.IsPolytope v) (hsimp : CountingPolytopes.MovingVertices.IsSimplicial v) (hN : d + 2 < Fintype.card ι) :
  ¬PU6.ProjectivelyUnique v
```

```text
'CountingPolytopes.MovingVertices.not_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `2 ≤ d` (named `hd`)
  - `PU6.IsPolytope v` (named `hv`)
  - `CountingPolytopes.MovingVertices.IsSimplicial v` (named `hsimp`)
  - `d + 2 < Fintype.card ι` (named `hN`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique), [`PU6.CombEquiv`](VERIFY.md#def-pu6-combequiv), [`CountingPolytopes.Simplicial.IsSimplicial`](VERIFY.md#def-countingpolytopes-simplicial-issimplicial), [`CountingPolytopes.MovingVertices.IsSimplicial`](#def-countingpolytopes-movingvertices-issimplicial).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

No Lean theorem has this display as one statement. The first theorem is the bound for the projectively unique polytopes, the second one the bound for the simplicial polytopes, and each of them has its own constant `c`; a larger constant makes the bound weaker, so the larger one of the two is right for both.
The third theorem says that a simplicial `d`-polytope with more than `d + 2` vertices is not projectively unique. This gives the last sentence, because both properties depend on the type only.

Reader verdicts: the lines for these three theorems are in the entries of Theorem 5.9, of Theorem 5.11 and of "Section 1: simplicial polytopes". This display is new in the present version of the paper. A second AI reader has compared the printed text and the statement of this entry with the paper. The only fault was in the quotation of the printed text, and it is corrected.

### Section 1, text of the section and of the abstract: (1.2), the order N log N, the constants, the comparison with a published lower bound

**Informal statement** (printed text):

Printed (introduction): "The constant $d(\lfloor d/2\rfloor-1)$ is $d(d-2)/2$ for even $d$ and $d(d-3)/2$ for odd $d$." The values for `d = 4, …, 11` are in Table 1.1.
* constants : the values 4, 5, 12, 14, 24, 27, 40, 44, 60, 65 for d=4,…,13, and the two formulas for each even and each odd d.
Printed (introduction): "$u(d,N)$ is the number of types of projectively unique $d$-polytopes with $N$ vertices." "For each $d\ge4$, each $\varepsilon>0$ and all large $N$ we have $N^{(d(\lfloor d/2\rfloor-1)-\varepsilon)N}\ \le\ u(d,N)\ \le\ N^{(d^2-1+\varepsilon)N} ,$ where the second inequality uses [Al, Theorem 5.1]." This is display (1.2).
* display_1_2_printed (file `Remarks/Display12.lean`) : the two printed inequalities, for each d ≥ 4, each ε > 0 and all large N, in one theorem. The hypothesis Alon_Theorem_5_1 stands before both halves; the paper uses it only for the second one, and `lower` is the first one without it.
* display_1_2 : these two inequalities with the larger number d² in the place of d² - 1, for each d ≥ 4, each ε > 0 and all large N. The published bound (N. Alon, The number of polytopes, configurations and real matroids, Mathematika 33 (1986), Theorem 5.1) is the named hypothesis Alon_Theorem_5_1.
* lower : the left inequality alone, with no hypothesis.
Printed (introduction): "Therefore $\log u(d,N)$ has the order $N\log N$ for each $d\ge4$." and "So the constant $d-3$ is replaced by $d(\lfloor d/2\rfloor-1)$, which is larger for each $d\ge4$. Like the constant $d^2-1$ in the upper bound, it grows quadratically with $d$ and not only linearly."
* log_order : for d ≥ 4, log u(d, N) = Θ(N log N) for N → ∞, and the same for the number of all types. Hypothesis: Alon_Theorem_5_1.
* constants_quadratic : d²/8 ≤ d(⌊d/2⌋-1) ≤ d²/2 for each d ≥ 4.
Printed (introduction): "Each type has at most $N!$ labellings. So there are at least $N^{(d-3-\varepsilon)N}$ types without labels for all large $N$."
Printed (abstract): "These types alone improve the best lower bound by other authors that we found in print for the number of all $d$-polytopes, which has the constant $d-3$ in place of $d(\lfloor d/2\rfloor-1)$." and "In high dimensions the new constant is about half of the constant $d^2-1$ in the known upper bound."
* larger_bound : the comparison of the constants for each d ≥ 4, the two numbers for d = 4, the bound by N! labellings, and the bound N^{(d-3-ε)N} for the number of types without labels. The published bound (A. Padrol, E. Philippe, F. Santos, Many regular triangulations and many polytopes, Math. Ann. 389 (2024), Theorem 1.1) is the named hypothesis PadrolPhilippeSantos_Theorem_1_1.
* larger_number : for each d ≥ 4 and each ε with 0 < ε < 3/2, and all large N, N^{(d-3+ε)N} < u(d,N). No hypothesis.
Differences: (1) "The best such bound by other authors that we know" and "Apart from this we know no better published lower bound" are statements about the literature and are not stated. (2) log u(d,N) is the natural logarithm.
* unique_types_upper : the right half of (1.2), with `d² - 1`; see Proposition 5.6.
* UniquePolytopes.Remark13.remark_1_3_comparison : (1.2) and the comparison, in a file that comes from the Lean proofs of the companion paper. The file `Remarks/TypeBounds.lean` imports it.

The verdicts under "Reader verdicts" compare the Lean theorems with an earlier version of the paper, which had some of these sentences in other words. The second reading below has the present text. It leaves out `display_1_2` and `remark_1_3_comparison`, the two theorems with the weaker constant `d²`.

**Status:** proved relative to a cited hypothesis.

**Assumption of this entry** (from `CLAIMS.tsv`): lower, constants, constants_quadratic, larger_number: none; display_1_2_printed, display_1_2, log_order, unique_types_upper: Alon 1986, The number of polytopes, configurations and real matroids, Theorem 5.1; larger_bound: Padrol, Philippe and Santos 2024, Many regular triangulations and many polytopes, Theorem 1.1; remark_1_3_comparison: both

**Lean theorem** `CountingPolytopes.TypeBounds.display_1_2_printed` (file `CountingPolytopes/Remarks/Display12.lean`):

```lean
theorem CountingPolytopes.TypeBounds.display_1_2_printed (alon : UniquePolytopes.Remark13.Alon_Theorem_5_1) (d : ℕ)
  (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑(UniquePolytopes.Remark13.uniqueNumber N d) ∧
          ↑(UniquePolytopes.Remark13.uniqueNumber N d) ≤ ↑N ^ ((↑d ^ 2 - 1 + ε) * ↑N)
```

```text
'CountingPolytopes.TypeBounds.display_1_2_printed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `alon : UniquePolytopes.Remark13.Alon_Theorem_5_1`. Source: N. Alon, The number of polytopes, configurations and real matroids, Mathematika 33 (1986), Theorem 5.1, in the form in which the paper cites it: for each fixed `d` and each `ε > 0` there are at most `N^((d² + ε)N)` labelled types of `d`-polytopes with `N` vertices, for all large `N`.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)

**Lean theorem** `CountingPolytopes.TypeBounds.display_1_2` (file `CountingPolytopes/Remarks/TypeBounds.lean`):

```lean
theorem CountingPolytopes.TypeBounds.display_1_2 (alon : UniquePolytopes.Remark13.Alon_Theorem_5_1) (d : ℕ) (hd : 4 ≤ d)
  (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑(UniquePolytopes.Remark13.uniqueNumber N d) ∧
          ↑(UniquePolytopes.Remark13.uniqueNumber N d) ≤ ↑N ^ ((↑d ^ 2 + ε) * ↑N)
```

```text
'CountingPolytopes.TypeBounds.display_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `alon : UniquePolytopes.Remark13.Alon_Theorem_5_1`. Source: N. Alon, The number of polytopes, configurations and real matroids, Mathematika 33 (1986), Theorem 5.1, in the form in which the paper cites it: for each fixed `d` and each `ε > 0` there are at most `N^((d² + ε)N)` labelled types of `d`-polytopes with `N` vertices, for all large `N`.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)

**Lean theorem** `CountingPolytopes.TypeBounds.lower` (file `CountingPolytopes/Remarks/TypeBounds.lean`):

```lean
theorem CountingPolytopes.TypeBounds.lower (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ↑N ^ ((CountingPolytopes.TypeBounds.constant d - ε) * ↑N) ≤ ↑(UniquePolytopes.Remark13.uniqueNumber N d)
```

```text
'CountingPolytopes.TypeBounds.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none** for this theorem. The assumption of this entry concerns another theorem of the entry.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)

**Lean theorem** `CountingPolytopes.TypeBounds.log_order` (file `CountingPolytopes/Remarks/TypeBounds.lean`):

```lean
theorem CountingPolytopes.TypeBounds.log_order (alon : UniquePolytopes.Remark13.Alon_Theorem_5_1) (d : ℕ) (hd : 4 ≤ d) :
  ((fun (N : ℕ) ↦ Real.log ↑(UniquePolytopes.Remark13.uniqueNumber N d)) =Θ[Filter.atTop] fun (N : ℕ) ↦
      ↑N * Real.log ↑N) ∧
    (fun (N : ℕ) ↦ Real.log ↑(UniquePolytopes.Remark13.typeNumber N d)) =Θ[Filter.atTop] fun (N : ℕ) ↦
      ↑N * Real.log ↑N
```

```text
'CountingPolytopes.TypeBounds.log_order' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `alon : UniquePolytopes.Remark13.Alon_Theorem_5_1`. Source: N. Alon, The number of polytopes, configurations and real matroids, Mathematika 33 (1986), Theorem 5.1, in the form in which the paper cites it: for each fixed `d` and each `ε > 0` there are at most `N^((d² + ε)N)` labelled types of `d`-polytopes with `N` vertices, for all large `N`.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)

**Lean theorem** `CountingPolytopes.TypeBounds.constants` (file `CountingPolytopes/Remarks/TypeBounds.lean`):

```lean
theorem CountingPolytopes.TypeBounds.constants :
  (CountingPolytopes.TypeBounds.constant 4 = 4 ∧
      CountingPolytopes.TypeBounds.constant 5 = 5 ∧
        CountingPolytopes.TypeBounds.constant 6 = 12 ∧
          CountingPolytopes.TypeBounds.constant 7 = 14 ∧
            CountingPolytopes.TypeBounds.constant 8 = 24 ∧
              CountingPolytopes.TypeBounds.constant 9 = 27 ∧
                CountingPolytopes.TypeBounds.constant 10 = 40 ∧
                  CountingPolytopes.TypeBounds.constant 11 = 44 ∧
                    CountingPolytopes.TypeBounds.constant 12 = 60 ∧ CountingPolytopes.TypeBounds.constant 13 = 65) ∧
    (∀ (d : ℕ), Even d → CountingPolytopes.TypeBounds.constant d = ↑d * (↑d - 2) / 2) ∧
      ∀ (d : ℕ), Odd d → CountingPolytopes.TypeBounds.constant d = ↑d * (↑d - 3) / 2
```

```text
'CountingPolytopes.TypeBounds.constants' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none** for this theorem. The assumption of this entry concerns another theorem of the entry.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.TypeBounds.constants_quadratic` (file `CountingPolytopes/Remarks/TypeBounds.lean`):

```lean
theorem CountingPolytopes.TypeBounds.constants_quadratic (d : ℕ) (hd : 4 ≤ d) :
  ↑d ^ 2 / 8 ≤ CountingPolytopes.TypeBounds.constant d ∧ CountingPolytopes.TypeBounds.constant d ≤ ↑d ^ 2 / 2
```

```text
'CountingPolytopes.TypeBounds.constants_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none** for this theorem. The assumption of this entry concerns another theorem of the entry.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)

**Lean theorem** `CountingPolytopes.TypeBounds.larger_bound` (file `CountingPolytopes/Remarks/TypeBounds.lean`):

```lean
theorem CountingPolytopes.TypeBounds.larger_bound (pps : UniquePolytopes.Remark13.PadrolPhilippeSantos_Theorem_1_1) :
  (∀ (d : ℕ), 4 ≤ d → ↑d - 3 < CountingPolytopes.TypeBounds.constant d) ∧
    (CountingPolytopes.TypeBounds.constant 4 = 4 ∧ ↑4 - 3 = 1) ∧
      (∀ (N d : ℕ),
          UniquePolytopes.Remark13.labelledNumber N d ≤ N.factorial * UniquePolytopes.Remark13.typeNumber N d) ∧
        ∀ (d : ℕ),
          4 ≤ d →
            ∀ (ε : ℝ),
              0 < ε →
                ∃ (N0 : ℕ), ∀ (N : ℕ), N0 ≤ N → ↑N ^ ((↑d - 3 - ε) * ↑N) ≤ ↑(UniquePolytopes.Remark13.typeNumber N d)
```

```text
'CountingPolytopes.TypeBounds.larger_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `pps : UniquePolytopes.Remark13.PadrolPhilippeSantos_Theorem_1_1`. Source: A. Padrol, E. Philippe and F. Santos, Many regular triangulations and many polytopes, Math. Ann. 389 (2024), Theorem 1.1: for each fixed `d > 3` there are at least `(N!)^(d - 2 - o(1))` labelled types of `d`-polytopes with `N` vertices.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.TypeBounds.larger_number` (file `CountingPolytopes/Remarks/TypeBounds.lean`):

```lean
theorem CountingPolytopes.TypeBounds.larger_number (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 3 / 2) :
  ∃ (N0 : ℕ), ∀ (N : ℕ), N0 ≤ N → ↑N ^ ((↑d - 3 + ε) * ↑N) < ↑(UniquePolytopes.Remark13.uniqueNumber N d)
```

```text
'CountingPolytopes.TypeBounds.larger_number' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none** for this theorem. The assumption of this entry concerns another theorem of the entry.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)
  - `ε < 3 / 2` (named `hε'`)

**Lean theorem** `CountingPolytopes.Labelled.unique_types_upper` (file `CountingPolytopes/Remarks/LabelledTypes.lean`):

```lean
theorem CountingPolytopes.Labelled.unique_types_upper (d : ℕ)
  (alon :
    ∀ (ε : ℝ),
      0 < ε →
        ∃ (N0 : ℕ),
          ∀ (N : ℕ),
            N0 ≤ N →
              ↑(Nat.card (CountingPolytopes.Labelled.LabelledTypes d N fun (x : Fin N → Fin d → ℝ) ↦ True)) ≤
                ↑N ^ ((↑d ^ 2 + ε) * ↑N))
  (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ↑(Nat.card (CountingPolytopes.Labelled.Types d N PU6.ProjectivelyUnique)) ≤ ↑N ^ ((↑d ^ 2 - 1 + ε) * ↑N)
```

```text
'CountingPolytopes.Labelled.unique_types_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `alon : ∀ (ε : ℝ), 0 < ε → ∃ (N0 : ℕ), ∀ (N : ℕ), N0 ≤ N → ↑(Nat.card (CountingPolytopes.Labelled.LabelledTypes d N fun (x : Fin N → Fin d → ℝ) ↦ True)) ≤ ↑N ^ ((↑d ^ 2 + ε) * ↑N)`. Source: N. Alon, The number of polytopes, configurations and real matroids, Mathematika 33 (1986), Theorem 5.1, in the form in which the paper cites it: for each fixed `d` and each `ε > 0` there are at most `N^((d² + ε)N)` labelled types of `d`-polytopes with `N` vertices, for all large `N`.
- Conditions of the statement itself:
  - `0 < ε` (named `hε`)

**Lean theorem** `UniquePolytopes.Remark13.remark_1_3_comparison` (file `Library/CompanionPaper/TypeNumbers.lean`):

```lean
theorem UniquePolytopes.Remark13.remark_1_3_comparison (pps : UniquePolytopes.Remark13.PadrolPhilippeSantos_Theorem_1_1)
  (alon : UniquePolytopes.Remark13.Alon_Theorem_5_1) :
  ((4 * (4 / 2 - 1) = 4 ∧
        5 * (5 / 2 - 1) = 5 ∧
          6 * (6 / 2 - 1) = 12 ∧ 7 * (7 / 2 - 1) = 14 ∧ 8 * (8 / 2 - 1) = 24 ∧ 9 * (9 / 2 - 1) = 27) ∧
      (∀ (d : ℕ), Even d → ↑d * (↑(d / 2) - 1) = ↑d * (↑d - 2) / 2) ∧
        (∀ (d : ℕ), Odd d → ↑d * (↑(d / 2) - 1) = ↑d * (↑d - 3) / 2) ∧
          ∀ (d : ℕ), 4 ≤ d → ↑d - 3 < ↑d * (↑(d / 2) - 1)) ∧
    ∀ (d : ℕ),
      4 ≤ d →
        ∀ (ε : ℝ),
          0 < ε →
            ∃ (N0 : ℕ),
              ∀ (N : ℕ),
                N0 ≤ N →
                  ↑N ^ ((↑d - 3 - ε) * ↑N) ≤ ↑(UniquePolytopes.Remark13.typeNumber N d) ∧
                    ↑(UniquePolytopes.Remark13.typeNumber N d) ≤ ↑N ^ ((↑d ^ 2 + ε) * ↑N) ∧
                      ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑(UniquePolytopes.Remark13.uniqueNumber N d) ∧
                        UniquePolytopes.Remark13.uniqueNumber N d ≤ UniquePolytopes.Remark13.typeNumber N d
```

```text
'UniquePolytopes.Remark13.remark_1_3_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `pps : UniquePolytopes.Remark13.PadrolPhilippeSantos_Theorem_1_1`. Source: A. Padrol, E. Philippe and F. Santos, Many regular triangulations and many polytopes, Math. Ann. 389 (2024), Theorem 1.1: for each fixed `d > 3` there are at least `(N!)^(d - 2 - o(1))` labelled types of `d`-polytopes with `N` vertices.
- **Published theorem, assumed and not proved here:** `alon : UniquePolytopes.Remark13.Alon_Theorem_5_1`. Source: N. Alon, The number of polytopes, configurations and real matroids, Mathematika 33 (1986), Theorem 5.1, in the form in which the paper cites it: for each fixed `d` and each `ε > 0` there are at most `N^((d² + ε)N)` labelled types of `d`-polytopes with `N` vertices, for all large `N`.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`UniquePolytopes.Remark13.Alon_Theorem_5_1`](VERIFY.md#def-uniquepolytopes-remark13-alon-theorem-5-1), [`UniquePolytopes.Remark13.uniqueNumber`](VERIFY.md#def-uniquepolytopes-remark13-uniquenumber), [`CountingPolytopes.TypeBounds.constant`](#def-countingpolytopes-typebounds-constant), [`UniquePolytopes.Remark13.typeNumber`](#def-uniquepolytopes-remark13-typenumber), [`UniquePolytopes.Remark13.PadrolPhilippeSantos_Theorem_1_1`](#def-uniquepolytopes-remark13-padrolphilippesantos-theorem-1-1), [`UniquePolytopes.Remark13.labelledNumber`](VERIFY.md#def-uniquepolytopes-remark13-labellednumber), [`CountingPolytopes.Labelled.LabelledTypes`](VERIFY.md#def-countingpolytopes-labelled-labelledtypes), [`CountingPolytopes.Labelled.Types`](VERIFY.md#def-countingpolytopes-labelled-types), [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

Reader verdicts:

- `CountingPolytopes.TypeBounds.display_1_2_printed`: SAME, Section 1, display (1.2): Both inequalities with the printed constants. The theorem of Alon is a named hypothesis of the whole statement, so here the first inequality is also conditional on it; `TypeBounds.lower` has it without a hypothesis. A separate reader read the Lean statement and its definitions alone, without the proof, and then compared them with the printed text.
- `CountingPolytopes.TypeBounds.display_1_2`: WEAKER, Section 1, display (1.2): The lower half as printed, and the upper half with the constant d^2. Missing: the upper constant d^2-1. `CountingPolytopes.TypeBounds.display_1_2_printed` has this. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.TypeBounds.lower`: SAME, Section 1, display (1.2), lower half, no hypothesis: The lower half of (1.2), also the count of Theorem 1.1; no cited hypothesis. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.TypeBounds.log_order`: SAME, Abstract and Section 1, order N log N: Log of the number of types has order N log N, for projectively unique and for all polytopes; the Alon bound is a named hypothesis. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.TypeBounds.constants`: SAME, Section 1, constants for d = 4 to 13: The ten printed values and the two formulas for even and odd d. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.TypeBounds.constants_quadratic`: SAME, Section 1 and the abstract, the constant is quadratic in d: "Quadratic in d" is given as d^2/8 <= constant <= d^2/2. The other constant of display (1.2) is d^2-1 itself. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.TypeBounds.larger_bound`: SAME, Abstract and Section 1, comparison with the published bound: d-3 < constant, 4 and 1 for d=4, N! labellings, and N^((d-3-eps)N) types; the Padrol-Philippe-Santos bound is a named hypothesis. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.TypeBounds.larger_number`: WEAKER, Abstract and Section 1, comparison with the published bound (numbers): Compares the number of types with exponent d-3+eps (eps<3/2); missing: the comparison of the two bounds and their constants. `TypeBounds.larger_bound` has it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.Labelled.unique_types_upper`: SAME, Section 1, display (1.2), upper half: The printed constant d^2-1 for u(d,N), with the bound of Alon as a named hypothesis; `TypeBounds.lower` is the lower half. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `UniquePolytopes.Remark13.remark_1_3_comparison`: WEAKER, Section 1, display (1.2) and the comparison: The lower half of (1.2), the upper half with the constant d^2, and the comparison with the published lower bound, with both cited bounds as named hypotheses. Missing: the upper constant d^2-1. `CountingPolytopes.Labelled.unique_types_upper` has this. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

Second reading, 28 December 2026, with the present printed text: another AI reader had only the printed text and the Lean statements with their definitions, and no proof ([`CLAIM.md`](CountingPolytopes/Readings/CLAIM.md) and [`READING.md`](CountingPolytopes/Readings/READING.md) in `CountingPolytopes/Readings/`). FAITHFUL-ON-SCOPE means that the theorem covers a part of the printed text, or covers it under a cited theorem.

- `CountingPolytopes.TypeBounds.display_1_2_printed` (item 6): FAITHFUL-ON-SCOPE: the theorem of Alon is assumed over both inequalities, and the print cites it for the second one only; `TypeBounds.lower` has the first one without it.
- `CountingPolytopes.TypeBounds.lower` (item 7): FAITHFUL: the first inequality, with no cited hypothesis.
- `CountingPolytopes.Labelled.unique_types_upper` (item 8): FAITHFUL-ON-SCOPE: it assumes the bound of Alon for the same `d`, as the print cites it.
- `CountingPolytopes.TypeBounds.log_order` (item 9): FAITHFUL-ON-SCOPE: it assumes the theorem of Alon.
- `CountingPolytopes.TypeBounds.constants` (item 5): FAITHFUL: the two formulas; the values for `d = 4` to `13` are extra.
- `CountingPolytopes.TypeBounds.constants_quadratic` (item 10): FAITHFUL: "larger than `d - 3`" is not written, but it follows at once.
- `CountingPolytopes.TypeBounds.larger_bound` (item 11): FAITHFUL-ON-SCOPE: it assumes the theorem of Padrol, Philippe and Santos. Not stated: that Theorem 1.1 also bounds the number of all types from below. The `N!` labellings are stated as a total, not for each type.
- `CountingPolytopes.TypeBounds.larger_number` (item 12): FAITHFUL-ON-SCOPE: the projectively unique types alone exceed the published bound. Not stated: the constant `d(⌊d/2⌋-1)` itself, which `TypeBounds.lower` has, and that the number of all types is at least the number of the projectively unique ones.

### Section 1, text of the section: the images of at most 3k+2 vertices determine the map

**Informal statement** (printed text):

Printed (introduction): "It holds because, by the first fact, an equivalence between two of the polytopes is induced by a linear map, and the images of at most $3k+2$ vertices determine this map up to a positive factor."
For odd `d` these are three consecutive vertices of each of the `k` polygons and the two apexes.
* PT4.Dim.CoreG.frame_odd : two linear maps on `ℝ^(2k) × ℝ × ℝ` that agree up to factors at these `3k + 2` vectors agree up to one factor everywhere, if the second one is injective.

Printed text (Introduction): "It holds because, by the first fact, an equivalence between two of the polytopes is induced by a linear map, and the images of at most 3k+2 vertices determine this map up to a positive factor." (Section 4): "We claim that γ is
determined, up to a positive factor, by the images of the 3k+2δ rays of v^l_0, v^l_1, v^l_2 (1 ≤ l ≤ k), a_+, a_- (if δ=1)."
Lean: `determined_even` (d = 2k, 3k vertices) and `determined_odd` (d = 2k+1, 3k+2 vertices), with the count. `pv l j` is the vector of the vertex `v^l_j`, `ap k b` the two apexes, `Sp k` is `R^{2k+1}`. The hypothesis is that the rays of the
images are equal (positive factors); the conclusion is one positive factor for the whole space. `n ≥ 7` is weaker than the condition of the paper.

**Status:** proved.

**Lean theorem** `PT4.Dim.CoreG.frame_odd` (file `Library/CapsAllDims/CoreOddGen.lean`):

```lean
theorem PT4.Dim.CoreG.frame_odd {m n : ℕ} (hn : 7 ≤ n) (hm : 1 ≤ m) {W : Type} [AddCommGroup W] [_root_.Module ℝ W]
  (G1 G2 : PT4.Dim.Sp (m + 1) × ℝ →ₗ[ℝ] W) (hB : Function.Injective ⇑G2) (C : Fin (m + 1) × Fin 3 → ℝ) (D : Bool → ℝ)
  (h : ∀ (q : Fin (m + 1) × Fin 3), G1 (PT4.Dim.pv q.1 ↑↑q.2, 0) = C q • G2 (PT4.Dim.pv q.1 ↑↑q.2, 0))
  (h' : ∀ (b : Bool), G1 (PT4.Dim.ap (m + 1) b) = D b • G2 (PT4.Dim.ap (m + 1) b)) (x : PT4.Dim.Sp (m + 1) × ℝ) :
  G1 x = C (0, 0) • G2 x
```

```text
'PT4.Dim.CoreG.frame_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `7 ≤ n` (named `hn`)
  - `1 ≤ m` (named `hm`)
  - `Function.Injective ⇑G2` (named `hB`)
  - `∀ (q : Fin (m + 1) × Fin 3), G1 (PT4.Dim.pv q.1 ↑↑q.2, 0) = C q • G2 (PT4.Dim.pv q.1 ↑↑q.2, 0)` (named `h`)
  - `∀ (b : Bool), G1 (PT4.Dim.ap (m + 1) b) = D b • G2 (PT4.Dim.ap (m + 1) b)` (named `h'`)

**Lean theorem** `CountingPolytopes.FrameVertices.determined_even` (file `CountingPolytopes/Remarks/FrameVertices.lean`):

```lean
theorem CountingPolytopes.FrameVertices.determined_even {k n : ℕ} (hk : 2 ≤ k) (hn : 7 ≤ n) {W : Type} [AddCommGroup W]
  [_root_.Module ℝ W] (γ γ' : PT4.Dim.Sp k →ₗ[ℝ] W) (hγ : Function.Injective ⇑γ)
  (h : ∀ (q : Fin k × Fin 3), ∃ (r : ℝ), 0 < r ∧ γ' (PT4.Dim.pv q.1 ↑↑q.2) = r • γ (PT4.Dim.pv q.1 ↑↑q.2)) :
  Fintype.card (Fin k × Fin 3) = 3 * k ∧ ∃ (r : ℝ), 0 < r ∧ ∀ (x : PT4.Dim.Sp k), γ' x = r • γ x
```

```text
'CountingPolytopes.FrameVertices.determined_even' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `2 ≤ k` (named `hk`)
  - `7 ≤ n` (named `hn`)
  - `Function.Injective ⇑γ` (named `hγ`)
  - `∀ (q : Fin k × Fin 3), ∃ (r : ℝ), 0 < r ∧ γ' (PT4.Dim.pv q.1 ↑↑q.2) = r • γ (PT4.Dim.pv q.1 ↑↑q.2)` (named `h`)

**Lean theorem** `CountingPolytopes.FrameVertices.determined_odd` (file `CountingPolytopes/Remarks/FrameVertices.lean`):

```lean
theorem CountingPolytopes.FrameVertices.determined_odd {k n : ℕ} (hk : 2 ≤ k) (hn : 7 ≤ n) {W : Type} [AddCommGroup W]
  [_root_.Module ℝ W] (γ γ' : PT4.Dim.Sp k × ℝ →ₗ[ℝ] W) (hγ : Function.Injective ⇑γ)
  (h : ∀ (q : Fin k × Fin 3), ∃ (r : ℝ), 0 < r ∧ γ' (PT4.Dim.pv q.1 ↑↑q.2, 0) = r • γ (PT4.Dim.pv q.1 ↑↑q.2, 0))
  (h' : ∀ (b : Bool), ∃ (r : ℝ), 0 < r ∧ γ' (PT4.Dim.ap k b) = r • γ (PT4.Dim.ap k b)) :
  Fintype.card (Fin k × Fin 3 ⊕ Bool) = 3 * k + 2 ∧ ∃ (r : ℝ), 0 < r ∧ ∀ (x : PT4.Dim.Sp k × ℝ), γ' x = r • γ x
```

```text
'CountingPolytopes.FrameVertices.determined_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `2 ≤ k` (named `hk`)
  - `7 ≤ n` (named `hn`)
  - `Function.Injective ⇑γ` (named `hγ`)
  - `∀ (q : Fin k × Fin 3), ∃ (r : ℝ), 0 < r ∧ γ' (PT4.Dim.pv q.1 ↑↑q.2, 0) = r • γ (PT4.Dim.pv q.1 ↑↑q.2, 0)` (named `h`)
  - `∀ (b : Bool), ∃ (r : ℝ), 0 < r ∧ γ' (PT4.Dim.ap k b) = r • γ (PT4.Dim.ap k b)` (named `h'`)

**Definitions of the project:** [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`PT4.Dim.pv`](VERIFY.md#def-pt4-dim-pv), [`PT4.Dim.ap`](VERIFY.md#def-pt4-dim-ap).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

Reader verdicts:

- `PT4.Dim.CoreG.frame_odd`: STRONGER, Section 1, 3k+2 vertices, odd d: For odd d: any real factors, n >= 7, any target space. Even d is not in this theorem, so it is only half of the printed "at most 3k+2 vertices". The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.FrameVertices.determined_even`: STRONGER, Section 1, 3k+2 vertices, even d: Even d, 3k rays: n >= 7 (paper: n >= 55), any injective linear map, any target. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.FrameVertices.determined_odd`: STRONGER, Section 1, 3k+2 vertices, odd d: Odd d, 3k+2 rays: n >= 7 (paper: n >= 55), any injective linear map, any target. The two end points are the printed a_+, a_- after a linear change of coordinates and factors 2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

### Section 1, text of the section: Table 1.1

**Informal statement** (printed text):

> Constants $c$ in bounds $N^{(c\pm\varepsilon)N}$ for types without labels. The first two rows are lower bounds and the last one is an upper bound. The first row counts all $d$-polytopes; it is the bound of [PPS] for labelled types, divided by $N!$. The second row holds for the projectively unique types and, by Theorem 5.11, also for the simplicial ones. The last row is an upper bound for all $d$-polytopes; it follows from the theorem of Alon and Proposition 5.6.
>
> [The rows are $d-3$, from [PPS]; $d(\lfloor d/2\rfloor-1)$, Theorem 1.1; and $d^2-1$, from [Al], for $d=4,\dots,11$.]

**Status:** proved relative to a cited hypothesis.

**Assumption of this entry** (from `CLAIMS.tsv`): table_1_1: none; table_1_1_bounds, bounds: first row: Padrol, Philippe and Santos 2024, Many regular triangulations and many polytopes, Theorem 1.1; second row: none; last row: Alon 1986, The number of polytopes, configurations and real matroids, Theorem 5.1

**Lean theorem** `CountingPolytopes.SmallRemarks.table_1_1` (file `CountingPolytopes/Remarks/SmallRemarks.lean`):

```lean
theorem CountingPolytopes.SmallRemarks.table_1_1 :
  List.map (fun (d : ℕ) ↦ ↑d - 3) [4, 5, 6, 7, 8, 9, 10, 11] = [1, 2, 3, 4, 5, 6, 7, 8] ∧
    List.map (fun (d : ℕ) ↦ CountingPolytopes.TypeBounds.constant d) [4, 5, 6, 7, 8, 9, 10, 11] =
        [4, 5, 12, 14, 24, 27, 40, 44] ∧
      List.map (fun (d : ℕ) ↦ ↑d ^ 2 - 1) [4, 5, 6, 7, 8, 9, 10, 11] = [15, 24, 35, 48, 63, 80, 99, 120]
```

```text
'CountingPolytopes.SmallRemarks.table_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none** for this theorem. The assumption of this entry concerns another theorem of the entry.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.TableBounds.table_1_1_bounds` (file `CountingPolytopes/Remarks/TableBounds.lean`):

```lean
theorem CountingPolytopes.TableBounds.table_1_1_bounds (r : ℕ × ℕ × ℕ × ℕ) :
  r ∈ CountingPolytopes.TableBounds.table →
    ∀ (ε : ℝ),
      0 < ε →
        (UniquePolytopes.Remark13.PadrolPhilippeSantos_Theorem_1_1 →
            ∃ (N0 : ℕ), ∀ (N : ℕ), N0 ≤ N → ↑N ^ ((↑r.2.1 - ε) * ↑N) ≤ ↑(UniquePolytopes.Remark13.typeNumber N r.1)) ∧
          (∃ (N0 : ℕ),
              ∀ (N : ℕ), N0 ≤ N → ↑N ^ ((↑r.2.2.1 - ε) * ↑N) ≤ ↑(UniquePolytopes.Remark13.uniqueNumber N r.1)) ∧
            (UniquePolytopes.Remark13.Alon_Theorem_5_1 →
              ∃ (N0 : ℕ),
                ∀ (N : ℕ), N0 ≤ N → ↑(UniquePolytopes.Remark13.typeNumber N r.1) ≤ ↑N ^ ((↑r.2.2.2 + ε) * ↑N))
```

```text
'CountingPolytopes.TableBounds.table_1_1_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed inside the statement and not proved here:** `UniquePolytopes.Remark13.PadrolPhilippeSantos_Theorem_1_1`. Source: A. Padrol, E. Philippe and F. Santos, Many regular triangulations and many polytopes, Math. Ann. 389 (2024), Theorem 1.1: for each fixed `d > 3` there are at least `(N!)^(d - 2 - o(1))` labelled types of `d`-polytopes with `N` vertices.
- **Published theorem, assumed inside the statement and not proved here:** `UniquePolytopes.Remark13.Alon_Theorem_5_1`. Source: N. Alon, The number of polytopes, configurations and real matroids, Mathematika 33 (1986), Theorem 5.1, in the form in which the paper cites it: for each fixed `d` and each `ε > 0` there are at most `N^((d² + ε)N)` labelled types of `d`-polytopes with `N` vertices, for all large `N`.
- Conditions of the statement itself:
  - `r ∈ CountingPolytopes.TableBounds.table`
  - `0 < ε`

**Lean theorem** `CountingPolytopes.TableBounds.bounds` (file `CountingPolytopes/Remarks/TableBounds.lean`):

```lean
theorem CountingPolytopes.TableBounds.bounds (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  (UniquePolytopes.Remark13.PadrolPhilippeSantos_Theorem_1_1 →
      ∃ (N0 : ℕ), ∀ (N : ℕ), N0 ≤ N → ↑N ^ ((↑d - 3 - ε) * ↑N) ≤ ↑(UniquePolytopes.Remark13.typeNumber N d)) ∧
    (∃ (N0 : ℕ),
        ∀ (N : ℕ), N0 ≤ N → ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑(UniquePolytopes.Remark13.uniqueNumber N d)) ∧
      (UniquePolytopes.Remark13.Alon_Theorem_5_1 →
        ∃ (N0 : ℕ), ∀ (N : ℕ), N0 ≤ N → ↑(UniquePolytopes.Remark13.typeNumber N d) ≤ ↑N ^ ((↑d ^ 2 - 1 + ε) * ↑N))
```

```text
'CountingPolytopes.TableBounds.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed inside the statement and not proved here:** `UniquePolytopes.Remark13.PadrolPhilippeSantos_Theorem_1_1`. Source: A. Padrol, E. Philippe and F. Santos, Many regular triangulations and many polytopes, Math. Ann. 389 (2024), Theorem 1.1: for each fixed `d > 3` there are at least `(N!)^(d - 2 - o(1))` labelled types of `d`-polytopes with `N` vertices.
- **Published theorem, assumed inside the statement and not proved here:** `UniquePolytopes.Remark13.Alon_Theorem_5_1`. Source: N. Alon, The number of polytopes, configurations and real matroids, Mathematika 33 (1986), Theorem 5.1, in the form in which the paper cites it: for each fixed `d` and each `ε > 0` there are at most `N^((d² + ε)N)` labelled types of `d`-polytopes with `N` vertices, for all large `N`.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)

**Definitions of the project:** [`CountingPolytopes.TypeBounds.constant`](#def-countingpolytopes-typebounds-constant), [`CountingPolytopes.TableBounds.table`](#def-countingpolytopes-tablebounds-table), [`UniquePolytopes.Remark13.PadrolPhilippeSantos_Theorem_1_1`](#def-uniquepolytopes-remark13-padrolphilippesantos-theorem-1-1), [`UniquePolytopes.Remark13.typeNumber`](#def-uniquepolytopes-remark13-typenumber), [`UniquePolytopes.Remark13.uniqueNumber`](VERIFY.md#def-uniquepolytopes-remark13-uniquenumber), [`UniquePolytopes.Remark13.Alon_Theorem_5_1`](VERIFY.md#def-uniquepolytopes-remark13-alon-theorem-5-1).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

`table_1_1`: the 24 numbers of the three rows. `TypeBounds.constant d` is `d(⌊d/2⌋-1)`. For the second row the bound itself is Theorem 1.1, and `CountingPolytopes.Limits.alpha_lower` states it with the lower limit.

`table_1_1_bounds` is the table with its caption: for each printed column, each `ε > 0` and all large `N` the three bounds with the printed numbers. `typeNumber N d` counts the types without labels of all `d`-polytopes with `N` vertices, and `uniqueNumber N d` those that are projectively unique. `bounds` has the three formulas for each `d ≥ 4`.

The first sentence on the simplicial polytopes is Theorem 5.11; it is not a part of this Lean theorem. The verdicts under "Reader verdicts" compare the theorem with an earlier wording of the caption, which made the same claims on the three rows. The second reading below has the present caption.

HYPOTHESES of `table_1_1_bounds` and `bounds`: the first row has the theorem of Padrol, Philippe and Santos (2024, Theorem 1.1) and the last row the theorem of Alon (1986, Theorem 5.1). The paper takes the rows from the same theorems. The second row has no hypothesis.

Reader verdicts:

- `CountingPolytopes.SmallRemarks.table_1_1`: WEAKER, Table 1.1: All 24 numbers agree. Missing: the claim of the caption that they are constants in bounds for numbers of types. `CountingPolytopes.TableBounds.table_1_1_bounds` has the bounds. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.TableBounds.table_1_1_bounds`: SAME, Table 1.1 with its caption: All 24 numbers agree and stand as constants in the bounds; the first and the last row count all d-polytopes, the second row the projectively unique ones. The first and the last row assume the two theorems that the paper cites for them. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.TableBounds.bounds`: SAME, Table 1.1, the three formulas: The three bounds for each d >= 4, with the same two cited theorems for the first and the last row and none for the second. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Second reading, 28 December 2026, with the present printed text: another AI reader had only the printed text and the Lean statements with their definitions, and no proof ([`CLAIM.md`](CountingPolytopes/Readings/CLAIM.md) and [`READING.md`](CountingPolytopes/Readings/READING.md) in `CountingPolytopes/Readings/`). FAITHFUL-ON-SCOPE means that the theorem covers a part of the printed text, or covers it under a cited theorem.

- `CountingPolytopes.SmallRemarks.table_1_1` (item 14): FAITHFUL: the 24 numbers, for the label "the numbers".
- `CountingPolytopes.TableBounds.table_1_1_bounds` (item 15): FAITHFUL-ON-SCOPE: the first and the last row assume the two cited theorems. Not stated: that the second row holds for the simplicial types; `CountingPolytopes.Simplicial.count_simplicial_eps` (Theorem 5.11) states this.
- `CountingPolytopes.TableBounds.bounds` (item 16): FAITHFUL-ON-SCOPE: the same scope as `table_1_1_bounds`.

### Section 1, text of the section and of the abstract: the quotient of the two constants tends to 1/2

**Informal statement** (printed text):

> The quotient of the constants in the second and the third row tends to $\frac12$ as $d$ grows; here $N$ goes to infinity first, for fixed $d$.

**Status:** proved.

**Lean theorem** `CountingPolytopes.SmallRemarks.about_one_half` (file `CountingPolytopes/Remarks/SmallRemarks.lean`):

```lean
theorem CountingPolytopes.SmallRemarks.about_one_half :
  Filter.Tendsto (fun (d : ℕ) ↦ CountingPolytopes.TypeBounds.constant d / (↑d ^ 2 - 1)) Filter.atTop (nhds (1 / 2))
```

```text
'CountingPolytopes.SmallRemarks.about_one_half' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`CountingPolytopes.TypeBounds.constant`](#def-countingpolytopes-typebounds-constant).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

The rows are those of Table 1.1. `about_one_half`: the quotient of `d(⌊d/2⌋-1)` and `d²-1` tends to `1/2` for `d → ∞`.

Reader verdicts:

- `CountingPolytopes.SmallRemarks.about_one_half`: SAME, Section 1, "about one half" (the words of the version that the reader had): The quotient of the two constants tends to 1/2 as d grows. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Second reading, 28 December 2026, with the present printed text: another AI reader had only the printed text and the Lean statements with their definitions, and no proof ([`CLAIM.md`](CountingPolytopes/Readings/CLAIM.md) and [`READING.md`](CountingPolytopes/Readings/READING.md) in `CountingPolytopes/Readings/`). FAITHFUL-ON-SCOPE means that the theorem covers a part of the printed text, or covers it under a cited theorem.

- `CountingPolytopes.SmallRemarks.about_one_half` (item 13): FAITHFUL: the constants do not contain `N`, so the order of the two limits is not a part of the statement.

### Section 1, text of the section: simplicial polytopes are not projectively unique; the two numbers of parameters

**Informal statement** (printed text):

> A simplicial $d$-polytope with more than $d+2$ vertices is never projectively unique: each of its $N$ vertices can move freely in a small open set, so its realizations have $dN$ parameters, and the projective transformations have only $d(d+2)$.

**Status:** proved.

**Lean theorem** `CountingPolytopes.MovingVertices.move_freely` (file `CountingPolytopes/Remarks/MovingVertices.lean`):

```lean
theorem CountingPolytopes.MovingVertices.move_freely {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ}
  (hv : PU6.IsPolytope v) (hsimp : CountingPolytopes.MovingVertices.IsSimplicial v) :
  ∀ᶠ (w : ι → Fin d → ℝ) in nhds v, PU6.IsPolytope w ∧ PU6.IsCombIso v w (Equiv.refl ι)
```

```text
'CountingPolytopes.MovingVertices.move_freely' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `CountingPolytopes.MovingVertices.IsSimplicial v` (named `hsimp`)

**Lean theorem** `CountingPolytopes.MovingVertices.not_unique` (file `CountingPolytopes/Remarks/MovingVertices.lean`):

```lean
theorem CountingPolytopes.MovingVertices.not_unique {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ} (hd : 2 ≤ d)
  (hv : PU6.IsPolytope v) (hsimp : CountingPolytopes.MovingVertices.IsSimplicial v) (hN : d + 2 < Fintype.card ι) :
  ¬PU6.ProjectivelyUnique v
```

```text
'CountingPolytopes.MovingVertices.not_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `2 ≤ d` (named `hd`)
  - `PU6.IsPolytope v` (named `hv`)
  - `CountingPolytopes.MovingVertices.IsSimplicial v` (named `hsimp`)
  - `d + 2 < Fintype.card ι` (named `hN`)

**Lean theorem** `CountingPolytopes.ParameterCount.numbers_of_parameters` (file `CountingPolytopes/Remarks/ParameterCount.lean`):

```lean
theorem CountingPolytopes.ParameterCount.numbers_of_parameters {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ} (hd : 1 ≤ d)
  (hv : PU6.IsPolytope v) (hs : CountingPolytopes.MovingVertices.IsSimplicial v) (hN : d + 2 < Fintype.card ι) :
  (IsOpen (CountingPolytopes.ParameterCount.Realizations v) ∧
      v ∈ CountingPolytopes.ParameterCount.Realizations v ∧
        Module.finrank ℝ (ι → Fin d → ℝ) = d * Fintype.card ι ∧
          dimH (CountingPolytopes.ParameterCount.Realizations v) = ↑(d * Fintype.card ι)) ∧
    (CountingPolytopes.ParameterCount.Images v ⊆ CountingPolytopes.ParameterCount.Realizations v ∧
        dimH (CountingPolytopes.ParameterCount.Images v) ≤ ↑(d * (d + 2))) ∧
      d * (d + 2) < d * Fintype.card ι ∧
        (CountingPolytopes.ParameterCount.Realizations v \ CountingPolytopes.ParameterCount.Images v).Nonempty
```

```text
'CountingPolytopes.ParameterCount.numbers_of_parameters' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 ≤ d` (named `hd`)
  - `PU6.IsPolytope v` (named `hv`)
  - `CountingPolytopes.MovingVertices.IsSimplicial v` (named `hs`)
  - `d + 2 < Fintype.card ι` (named `hN`)

**Lean theorem** `CountingPolytopes.ParameterCount.transformation_parameters` (file `CountingPolytopes/Remarks/ParameterCount.lean`):

```lean
theorem CountingPolytopes.ParameterCount.transformation_parameters (d : ℕ) :
  (∀ (p : Fin (d + 1) × Fin (d + 1)),
      Module.finrank ℝ ({ q : Fin (d + 1) × Fin (d + 1) // q ≠ p } → ℝ) = d * (d + 2) ∧
        IsOpen
            {y : { q : Fin (d + 1) × Fin (d + 1) // q ≠ p } → ℝ |
              (CountingPolytopes.ParameterCount.chart p y).det ≠ 0} ∧
          {y : { q : Fin (d + 1) × Fin (d + 1) // q ≠ p } → ℝ |
                (CountingPolytopes.ParameterCount.chart p y).det ≠ 0}.Nonempty ∧
            ∀ (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ),
              g.det ≠ 0 →
                g p.1 p.2 ≠ 0 →
                  ∃! y : { q : Fin (d + 1) × Fin (d + 1) // q ≠ p } → ℝ,
                    (CountingPolytopes.ParameterCount.chart p y).det ≠ 0 ∧
                      ∃ (r : ℝ), r ≠ 0 ∧ g = r • CountingPolytopes.ParameterCount.chart p y) ∧
    ∀ (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ), g.det ≠ 0 → ∃ (p : Fin (d + 1) × Fin (d + 1)), g p.1 p.2 ≠ 0
```

```text
'CountingPolytopes.ParameterCount.transformation_parameters' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`CountingPolytopes.MovingVertices.IsSimplicial`](#def-countingpolytopes-movingvertices-issimplicial), [`PU6.IsCombIso`](VERIFY.md#def-pu6-iscombiso), [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique), [`CountingPolytopes.ParameterCount.Realizations`](#def-countingpolytopes-parametercount-realizations), [`CountingPolytopes.ParameterCount.Images`](#def-countingpolytopes-parametercount-images), [`CountingPolytopes.ParameterCount.chart`](#def-countingpolytopes-parametercount-chart).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

`move_freely`: all families `w` near the family `v` in `(ℝ^d)^N` are polytopes with the same faces, with the same names of the vertices. `not_unique`: the first statement, for `d ≥ 2`.

`numbers_of_parameters` (file `Remarks/ParameterCount.lean`): for `d ≥ 1` and `N > d + 2` the realizations of the labelled type are an open subset of `(ℝ^d)^N`, which has the dimension `dN`, and their Hausdorff dimension is `dN`; the projective images of `v` are realizations, and their Hausdorff dimension is at most `d(d+2)`; `d(d+2) < dN`; and some realization is not a projective image.

`transformation_parameters` (same file): the invertible matrices with `d + 1` rows, up to a factor, are covered by charts, and each chart is a nonempty open subset of a space of dimension `d(d+2)`.

The paper does not define "parameters". For the projective images the theorem has an upper bound; the sentence needs only this.

Reader verdicts:

- `CountingPolytopes.MovingVertices.move_freely`: SAME, Section 1, "each of its N vertices can move freely": Every small motion of all vertices together keeps the labelled type. The count of dN parameters is not stated; `ParameterCount.numbers_of_parameters` states it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.MovingVertices.not_unique`: SAME, Section 1, "never projectively unique": The labelled notion is the printed definition. The condition d >= 2 loses nothing, because for d <= 1 no polytope has more than d+2 vertices. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.ParameterCount.numbers_of_parameters`: SAME, Section 1, simplicial polytopes with more than d+2 vertices, the numbers dN and d(d+2): The realizations are an open set of dimension dN, the projective images have dimension at most d(d+2) < dN, and some realization is not an image. "Never projectively unique" follows in one step, but it is not written as a conclusion; `MovingVertices.not_unique` states it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.ParameterCount.transformation_parameters`: SAME, Section 1, "the projective transformations have only d(d+2)" parameters: The invertible (d+1)x(d+1) matrices up to a factor are covered by charts, and each chart is in bijection with a nonempty open set of a space of dimension d(d+2). "Parameters" is an informal word in the paper. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

### 2.1, lemma

**Informal statement** (printed text):

> A pyramid over a projectively unique $d$-polytope is a projectively unique $(d+1)$-polytope.

**Status:** proved.

**Lean theorem** `CountingPolytopes.lem_pyr` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_pyr {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} (hv : PU6.IsPolytope v)
  (hu : PU6.ProjectivelyUnique v) {w : Option V → Fin (d + 1) → ℝ} (h : PL.U1.IsPyramidOver v w) :
  PU6.IsPolytope w ∧ PU6.ProjectivelyUnique w
```

```text
'CountingPolytopes.lem_pyr' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `PU6.ProjectivelyUnique v` (named `hu`)
  - `PL.U1.IsPyramidOver v w` (named `h`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique), [`PL.U1.IsPyramidOver`](#def-pl-u1-ispyramidover).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `PL.U1.IsPyramidOver v w` says that `w` is a pyramid over `v`: the base of `w` lies in a hyperplane that does not contain the apex, and the base is an affine copy of `v`.
- Lean also proves that the pyramid is a polytope.

Reader verdicts:

- `CountingPolytopes.lem_pyr`: SAME, Lemma 2.1: For each pyramid over the polytope: it is a (d+1)-polytope, and it is projectively unique. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

### Section 3, text of the section: the vertices and the facets of a direct sum of polygons

**Informal statement** (printed text):

> A direct sum of $k$ polygons with $n$ vertices each has $kn$ vertices and $n^k$ facets.

**Status:** proved.

**Lean theorem** `CountingPolytopes.DirectSum.direct_sum` (file `CountingPolytopes/Remarks/DirectSum.lean`):

```lean
theorem CountingPolytopes.DirectSum.direct_sum {k n : ℕ} (hk : 1 ≤ k) (v : Fin k → Fin n → Fin 2 → ℝ)
  (hv : ∀ (l : Fin k), PU6.IsPolytope (v l)) (h0 : ∀ (l : Fin k), 0 ∈ interior ((convexHull ℝ) (Set.range (v l)))) :
  PU6.IsPolytope (CountingPolytopes.DirectSum.sumPoint v) ∧
    Nat.card (Fin k × Fin n) = k * n ∧
      CountingPolytopes.Duals.facetNumber (CountingPolytopes.DirectSum.sumPoint v) = n ^ k
```

```text
'CountingPolytopes.DirectSum.direct_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 ≤ k` (named `hk`)
  - `∀ (l : Fin k), PU6.IsPolytope (v l)` (named `hv`)
  - `∀ (l : Fin k), 0 ∈ interior ((convexHull ℝ) (Set.range (v l)))` (named `h0`)

**Lean theorem** `CountingPolytopes.DirectSum.polygon_edges` (file `CountingPolytopes/Remarks/DirectSum.lean`):

```lean
theorem CountingPolytopes.DirectSum.polygon_edges {ι : Type} [Fintype ι] {u : ι → Fin 2 → ℝ} (hu : PU6.IsPolytope u) :
  CountingPolytopes.Duals.facetNumber u = Nat.card ι
```

```text
'CountingPolytopes.DirectSum.polygon_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope u` (named `hu`)

**Lean theorem** `CountingPolytopes.FacetNumber.sum_facets` (file `CountingPolytopes/Remarks/FacetNumber.lean`):

```lean
theorem CountingPolytopes.FacetNumber.sum_facets {k n : ℕ} [NeZero n] (hk : 1 ≤ k) (hn : 7 ≤ n) :
  PU6.IsPolytope (CountingPolytopes.FacetNumber.point k n) ∧
    Nat.card (Fin k × ZMod n) = k * n ∧
      CountingPolytopes.ManyFacets.facets (CountingPolytopes.FacetNumber.point k n) = n ^ k
```

```text
'CountingPolytopes.FacetNumber.sum_facets' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `1 ≤ k` (named `hk`)
  - `7 ≤ n` (named `hn`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`CountingPolytopes.DirectSum.sumPoint`](#def-countingpolytopes-directsum-sumpoint), [`CountingPolytopes.Duals.facetNumber`](#def-countingpolytopes-duals-facetnumber), [`CountingPolytopes.FacetNumber.point`](#def-countingpolytopes-facetnumber-point), [`CountingPolytopes.ManyFacets.facets`](VERIFY.md#def-countingpolytopes-manyfacets-facets).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

`direct_sum`: `k ≥ 1` polygons with `n` vertices each, with `0` as an interior point of each one; this is a part of the definition of a direct sum, after a translation. `sumPoint v (l, j)` is the vertex `j` of the polygon `l` in the `l`-th plane of `ℝ^(2k)`. `Duals.facetNumber` counts the maximal proper faces. `polygon_edges`: a polygon has as many facets as vertices. `sum_facets` is a second proof for regular polygons with `n ≥ 7`; it gives the facets by the cells of Section 3.1.

Reader verdicts:

- `CountingPolytopes.DirectSum.direct_sum`: SAME, Section 3, the first paragraph: Any k polygons with n vertices each, with the origin in the interior of each one; k = 1 is also allowed. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.DirectSum.polygon_edges`: WEAKER, Section 3, the first paragraph: Only the case k = 1. `direct_sum` gives the rest. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.FacetNumber.sum_facets`: WEAKER, Section 3, the first paragraph: Missing: polygons that are not regular, and n < 7. `direct_sum` gives the whole sentence. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

### Section 3.1, text of the section: each cell gives a facet of the direct sum

**Informal statement** (printed text):

Printed text (Section 3.1): "Thus T_{t,sigma} is 0 exactly at the vertices v^l_{t_l-1}, v^l_{t_l} of the k polygons and at a_sigma. These d vectors are independent. Therefore each cell gives a facet of the direct sum of
the k polygons and, for delta=1, of the segment with the ends a_+-." Lean: `facet_even` and `facet_odd`. The statement is on the vectors: the form of the cell is at least 0 at all vertex vectors of the direct
sum, it is 0 exactly at the printed ones, and these are independent; their number is `d` and the space has dimension `d + 1` (`2k + 1` and `2k + 2`). The word "facet" is read as this. For odd `d` the
library uses the coordinates `((y; h - u), 2u)`; `ap false` and `ap true` are `a_+` and a positive multiple of `a_-`, and the sign `+` is `false`.

**Status:** proved.

**Lean theorem** `CountingPolytopes.SumPrinted.facet_even` (file `CountingPolytopes/Remarks/SumPrinted.lean`):

```lean
theorem CountingPolytopes.SumPrinted.facet_even {n : ℕ} [NeZero n] {k : ℕ} (hn : 7 ≤ n) (t : PT4.Dim.Ce k n) :
  Module.finrank ℝ (PT4.Dim.Sp k) = 2 * k + 1 ∧
    (∀ (l : Fin k) (j : ZMod n),
        0 ≤ (PT4.Dim.TT t) (PT4.Dim.pv l j) ∧ ((PT4.Dim.TT t) (PT4.Dim.pv l j) = 0 ↔ j = t l ∨ j = t l - 1)) ∧
      (LinearIndependent ℝ fun (a : Fin k × Bool) ↦ PT4.Dim.pv a.1 (CountingPolytopes.SumPrinted.edge t a)) ∧
        Fintype.card (Fin k × Bool) = 2 * k
```

```text
'CountingPolytopes.SumPrinted.facet_even' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `7 ≤ n` (named `hn`)

**Lean theorem** `CountingPolytopes.SumPrinted.facet_odd` (file `CountingPolytopes/Remarks/SumPrinted.lean`):

```lean
theorem CountingPolytopes.SumPrinted.facet_odd {n : ℕ} [NeZero n] {m : ℕ} (hn : 7 ≤ n) (t : PT4.Dim.Ce (m + 1) n) (b : Bool) :
  Module.finrank ℝ (PT4.Dim.Sp (m + 1) × ℝ) = 2 * (m + 1) + 1 + 1 ∧
    (∀ (l : Fin (m + 1)) (j : ZMod n),
        0 ≤ (PT4.Dim.TO (t, b)) (PT4.Dim.pv l j, 0) ∧
          ((PT4.Dim.TO (t, b)) (PT4.Dim.pv l j, 0) = 0 ↔ j = t l ∨ j = t l - 1)) ∧
      (∀ (b' : Bool),
          0 ≤ (PT4.Dim.TO (t, b)) (PT4.Dim.ap (m + 1) b') ∧
            ((PT4.Dim.TO (t, b)) (PT4.Dim.ap (m + 1) b') = 0 ↔ b' = b)) ∧
        (LinearIndependent ℝ fun (a : Option (Fin (m + 1) × Bool)) ↦
            a.elim (PT4.Dim.ap (m + 1) b) fun (a : Fin (m + 1) × Bool) ↦
              (PT4.Dim.pv a.1 (CountingPolytopes.SumPrinted.edge t a), 0)) ∧
          Fintype.card (Option (Fin (m + 1) × Bool)) = 2 * (m + 1) + 1
```

```text
'CountingPolytopes.SumPrinted.facet_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `7 ≤ n` (named `hn`)

**Definitions of the project:** [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce), [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`PT4.Dim.TT`](VERIFY.md#def-pt4-dim-tt), [`PT4.Dim.pv`](VERIFY.md#def-pt4-dim-pv), [`CountingPolytopes.SumPrinted.edge`](#def-countingpolytopes-sumprinted-edge), [`PT4.Dim.TO`](VERIFY.md#def-pt4-dim-to), [`PT4.Dim.ap`](VERIFY.md#def-pt4-dim-ap).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

Reader verdicts:

- `CountingPolytopes.SumPrinted.facet_even`: SAME, Section 3.1, cells are facets, even d: Form >= 0 at the polygon vertices, zero at exactly the printed 2k ones, these independent, dimension 2k+1; also for n>=7. The word "facet" itself is not in the Lean text. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SumPrinted.facet_odd`: SAME, Section 3.1, cells are facets, odd d: As `SumPrinted.facet_even` with the two apexes: the form is zero at a_sigma, positive at the other apex, and the d zero vectors are independent; coordinates (h-u, 2u). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

### 3.1, lemma

**Informal statement** (printed text):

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

**Status:** proved.

**Lean theorem** `CountingPolytopes.lem_holes` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_holes {n : ℕ} [NeZero n] (hn : 7 ≤ n) (k : PT4.Cap.Kind) (hk : k ≠ PT4.Cap.Kind.O)
  (c : PT4.Cap.Cl n) :
  (∀ (s : PT4.Cap.Cl n),
      (PT4.Cap.InHole k c s → (PT4.Cap.T s) (PT4.Cap.cap k c) < 0) ∧
        (PT4.Cap.InBd k c s → (PT4.Cap.T s) (PT4.Cap.cap k c) = 0) ∧
          (¬PT4.Cap.InHole k c s → ¬PT4.Cap.InBd k c s → 0 < (PT4.Cap.T s) (PT4.Cap.cap k c))) ∧
    ∀ (x : PT4.Cap.E5),
      (∀ (s : PT4.Cap.Cl n), PT4.Cap.InBd k c s → (PT4.Cap.T s) x = 0) ↔ ∃ (r : ℝ), x = r • PT4.Cap.cap k c
```

```text
'CountingPolytopes.lem_holes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `7 ≤ n` (named `hn`)
  - `k ≠ PT4.Cap.Kind.O` (named `hk`)

**Definitions of the project:** [`PT4.Cap.Kind`](VERIFY.md#def-pt4-cap-kind), [`PT4.Cap.Cl`](VERIFY.md#def-pt4-cap-cl), [`PT4.Cap.InHole`](VERIFY.md#def-pt4-cap-inhole), [`PT4.Cap.E5`](VERIFY.md#def-pt4-cap-e5), [`PT4.Cap.T`](#def-pt4-cap-t), [`PT4.Cap.cap`](VERIFY.md#def-pt4-cap-cap), [`PT4.Cap.InBd`](#def-pt4-cap-inbd).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `InHole k c s` and `InBd k c s` are the two columns of the printed table for the cap of the kind `k` with the centre `c`.
- The library has a fifth kind `O` of caps, which the lemma does not concern. The hypothesis `k ≠ .O` excludes it.
- Lean needs only `n ≥ 7`. The paper has `n ≥ 55` and `n` prime to 3.
- The proof is in `ShortProofs/PairCaps.lean`.

Reader verdicts:

- `CountingPolytopes.lem_holes`: STRONGER, Lemma 3.1: The signs at all cells for the four caps, with the printed holes and rims, and the common kernel of the rim. It holds for each n >= 7. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

### Section 3.2, text of the section: the classes H and B, (3.4), the holes are disjoint

**Informal statement** (printed text):

Printed text (Section 3.2): "the cells in the holes of these 8n caps have the classes H={0,1,5,6,10,11,15,18,20,23,25,28,32,34,35,36,38,42,44,45,46,48}, and those in the rims have the classes
B={-3,-2,-1,2,3,4,7,8,9,12,13,14,16,17,19,21,22,24,26,27,29,31,33,37,39,41,43,47,49,51}. [...] The number of such pairs is 3·2+3·2+5+5=22=|H|. [...] So the holes of different caps are
disjoint. The sets H and B are disjoint, and |B|=30. [...] each row and each column of (Z/n)^2 contains exactly 30 rim pairs. (3.4)" Lean: `holeClasses`, `rimClasses` are the printed lists; `class_sets` has their
lengths and that they are disjoint, also modulo `n`; `hole_iff` and `rim_iff` say that a pair is in a hole (a rim) of one of the caps exactly if its class is in the list; `holes_disjoint` says that the holes of
different caps are disjoint; `thirty` is (3.4), for `n ≥ 55` and `3` a unit modulo `n`.

**Status:** proved.

**Lean theorem** `CountingPolytopes.SumPrinted.class_sets` (file `CountingPolytopes/Remarks/SumPrinted.lean`):

```lean
theorem CountingPolytopes.SumPrinted.class_sets {n : ℕ} (hn : 55 ≤ n) :
  CountingPolytopes.SumPrinted.holeClasses.length = 22 ∧
    CountingPolytopes.SumPrinted.holeClasses.Nodup ∧
      CountingPolytopes.SumPrinted.rimClasses.length = 30 ∧
        CountingPolytopes.SumPrinted.rimClasses.Nodup ∧
          ∑ i : Fin 8, (PT4.Cap.fam i).1.hole.length = 22 ∧
            (∀ c ∈ CountingPolytopes.SumPrinted.holeClasses,
                ∀ c' ∈ CountingPolytopes.SumPrinted.rimClasses, ↑c ≠ ↑c') ∧
              (List.map (fun (c : ℤ) ↦ ↑c) CountingPolytopes.SumPrinted.holeClasses).Nodup ∧
                (List.map (fun (c : ℤ) ↦ ↑c) CountingPolytopes.SumPrinted.rimClasses).Nodup
```

```text
'CountingPolytopes.SumPrinted.class_sets' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `55 ≤ n` (named `hn`)

**Lean theorem** `CountingPolytopes.SumPrinted.hole_iff` (file `CountingPolytopes/Remarks/SumPrinted.lean`):

```lean
theorem CountingPolytopes.SumPrinted.hole_iff {n : ℕ} (s : PT4.Cap.Cl n) :
  (∃ (a : Fin 8 × ZMod n), PT4.Cap.InHole (PT4.Cap.fam a.1).1 (PT4.Cap.fce a) s) ↔
    ∃ c ∈ CountingPolytopes.SumPrinted.holeClasses, s.1 - 3 * s.2 = ↑c
```

```text
'CountingPolytopes.SumPrinted.hole_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.SumPrinted.rim_iff` (file `CountingPolytopes/Remarks/SumPrinted.lean`):

```lean
theorem CountingPolytopes.SumPrinted.rim_iff {n : ℕ} (s : PT4.Cap.Cl n) :
  PT4.Cap.FB s ↔ ∃ c ∈ CountingPolytopes.SumPrinted.rimClasses, s.1 - 3 * s.2 = ↑c
```

```text
'CountingPolytopes.SumPrinted.rim_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.SumPrinted.holes_disjoint` (file `CountingPolytopes/Remarks/SumPrinted.lean`):

```lean
theorem CountingPolytopes.SumPrinted.holes_disjoint {n : ℕ} (hn : 55 ≤ n) {a a' : Fin 8 × ZMod n} {s : PT4.Cap.Cl n}
  (h : PT4.Cap.InHole (PT4.Cap.fam a.1).1 (PT4.Cap.fce a) s)
  (h' : PT4.Cap.InHole (PT4.Cap.fam a'.1).1 (PT4.Cap.fce a') s) : a = a'
```

```text
'CountingPolytopes.SumPrinted.holes_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `55 ≤ n` (named `hn`)
  - `PT4.Cap.InHole (PT4.Cap.fam a.1).1 (PT4.Cap.fce a) s` (named `h`)
  - `PT4.Cap.InHole (PT4.Cap.fam a'.1).1 (PT4.Cap.fce a') s` (named `h'`)

**Lean theorem** `CountingPolytopes.SumPrinted.thirty` (file `CountingPolytopes/Remarks/SumPrinted.lean`):

```lean
theorem CountingPolytopes.SumPrinted.thirty {n : ℕ} (hn : 55 ≤ n) (h3 : IsUnit 3) :
  (∀ (t : ZMod n), {r : ZMod n | PT4.Cap.FB (t, r)}.ncard = 30) ∧
    ∀ (r : ZMod n), {t : ZMod n | PT4.Cap.FB (t, r)}.ncard = 30
```

```text
'CountingPolytopes.SumPrinted.thirty' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `55 ≤ n` (named `hn`)
  - `IsUnit 3` (named `h3`). Here `3` is an element of `ZMod n`, so the condition says that 3 does not divide `n`. Lean prints it without its type.

**Definitions of the project:** [`CountingPolytopes.SumPrinted.holeClasses`](#def-countingpolytopes-sumprinted-holeclasses), [`CountingPolytopes.SumPrinted.rimClasses`](#def-countingpolytopes-sumprinted-rimclasses), [`PT4.Cap.Kind.hole`](VERIFY.md#def-pt4-cap-kind-hole), [`PT4.Cap.Kind`](VERIFY.md#def-pt4-cap-kind), [`PT4.Cap.fam`](VERIFY.md#def-pt4-cap-fam), [`PT4.Cap.Cl`](VERIFY.md#def-pt4-cap-cl), [`PT4.Cap.InHole`](VERIFY.md#def-pt4-cap-inhole), [`PT4.Cap.fce`](VERIFY.md#def-pt4-cap-fce), [`PT4.Cap.FB`](#def-pt4-cap-fb).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

Reader verdicts:

- `CountingPolytopes.SumPrinted.class_sets`: SAME, Section 3.2, the class sets H and B: Sizes 22 and 30, disjoint and distinct mod n, hole cells add to 22; the two lists equal the printed ones. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SumPrinted.hole_iff`: SAME, Section 3.2, classes of the holes: Hole cells are exactly the cells with class in H; holes are the lists of Lemma 3.1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SumPrinted.rim_iff`: SAME, Section 3.2, classes of the rims: Rim cells are exactly the cells with class in B; rims are the lists of Lemma 3.1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SumPrinted.holes_disjoint`: SAME, Section 3.2, holes of different caps are disjoint: All 8n caps; holes are the lists of Lemma 3.1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SumPrinted.thirty`: SAME, (3.4): Exactly 30 rim pairs in each row and in each column, n>=55 prime to 3. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

### 3.2, definition

**Informal statement** (printed text):

> Vectors $w_1,\dots,w_M$ of $\mathcal E$ with $h>0$ are *admissible* if the following holds. The *hole* of $w_m$ is the set of the cells $s$ with $T_s(w_m)<0$. A cell is *valid* if it is in no hole of a pair cap or of one of the $w_m$.
>
> (i) The holes of $w_1,\dots,w_M$ are not empty, they are contained in $\Omega$, and they are disjoint.
> (ii) For each $m$ there are $d$ valid cells with independent forms that are $0$ at $w_m$.
> (iii) If $\delta=1$, then there are two of these vectors, $(y;u;h)$ and $(y';u';h')$, with $u,u'\ne0$ and with $y,y'$ independent in $\mathbb R^{2k}$, such that the following holds for each of them and for each sign $\sigma$. The forms $h-\sum_la_{t_l}\cdot y_l$ on $\mathbb R^{2k+1}$, for the valid cells $(t,\sigma)$ whose forms are $0$ at the vector, have rank $2k$.
>
> We call the vectors $w_1,\dots,w_M$ the *general caps*, and the two of them in (iii) the *linking caps*. Condition (iii) is used only in the proof of Theorem 4.1 for odd $d$, where it fixes the position of the segment.

**Status:** definition.

**Lean definition** `CountingPolytopes.GeneralCaps.Admissible` (file `CountingPolytopes/AdmissibleCaps.lean`):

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
```

```text
'CountingPolytopes.GeneralCaps.Admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Lean definition** `Short.Adm.AdmPE` (file `CountingPolytopes/ShortProofs/Admissible.lean`):

```lean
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
```

```text
'Short.Adm.AdmPE' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Lean definition** `Short.Adm.AdmPO` (file `CountingPolytopes/ShortProofs/Admissible.lean`):

```lean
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
```

```text
'Short.Adm.AdmPO' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Lean definition** `PT4.Dim.AdmE` (file `Library/CapsAllDims/Defs.lean`):

```lean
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
```

```text
'PT4.Dim.AdmE' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Lean definition** `PT4.Dim.AdmO` (file `Library/CapsAllDims/Defs.lean`):

```lean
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

```text
'PT4.Dim.AdmO' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Definitions of the project:** [`CountingPolytopes.GeneralCaps.Space`](#def-countingpolytopes-generalcaps-space), [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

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

### 3.3, lemma

**Informal statement** (printed text):

> All cells of a cross are valid.

**Status:** proved.

**Lean theorem** `CountingPolytopes.lem_cross_even` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_cross_even {n m : ℕ} [NeZero n] (hn : 55 ≤ n) (hm : 1 ≤ m) {κ : Type}
  {w : κ → PT4.Dim.Sp (m + 1)} (hw : PT4.Dim.AdmE n w) (l : Fin m) {t r c : ZMod n} (h : PT4.Cap.FB (t, r))
  (hc : t - 3 * c = 16) {e : Fin m → ZMod n} (he : ∀ (j : Fin m), e j = 0 ∨ e j = 1 ∨ e j = -1) :
  PT4.Dim.Vl w (PT4.Dim.crs l t r c e)
```

```text
'CountingPolytopes.lem_cross_even' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `55 ≤ n` (named `hn`)
  - `1 ≤ m` (named `hm`)
  - `PT4.Dim.AdmE n w` (named `hw`)
  - `PT4.Cap.FB (t, r)` (named `h`)
  - `t - 3 * c = 16` (named `hc`)
  - `∀ (j : Fin m), e j = 0 ∨ e j = 1 ∨ e j = -1` (named `he`)

**Lean theorem** `CountingPolytopes.lem_cross_odd` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_cross_odd {n m : ℕ} [NeZero n] (hn : 55 ≤ n) (hm : 1 ≤ m) {κ : Type}
  {w : κ → PT4.Dim.Sp (m + 1) × ℝ} (hw : PT4.Dim.AdmO n w) (l : Fin m) {t r c : ZMod n} (h : PT4.Cap.FB (t, r))
  (hc : t - 3 * c = 16) {e : Fin m → ZMod n} (he : ∀ (j : Fin m), e j = 0 ∨ e j = 1 ∨ e j = -1) (b : Bool) :
  PT4.Dim.Vlo w (PT4.Dim.crs l t r c e, b)
```

```text
'CountingPolytopes.lem_cross_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `55 ≤ n` (named `hn`)
  - `1 ≤ m` (named `hm`)
  - `PT4.Dim.AdmO n w` (named `hw`)
  - `PT4.Cap.FB (t, r)` (named `h`)
  - `t - 3 * c = 16` (named `hc`)
  - `∀ (j : Fin m), e j = 0 ∨ e j = 1 ∨ e j = -1` (named `he`)

**Definitions of the project:** [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`PT4.Dim.AdmE`](VERIFY.md#def-pt4-dim-adme), [`PT4.Cap.FB`](#def-pt4-cap-fb), [`PT4.Dim.Vl`](VERIFY.md#def-pt4-dim-vl), [`PT4.Dim.crs`](#def-pt4-dim-crs), [`PT4.Dim.AdmO`](VERIFY.md#def-pt4-dim-admo), [`PT4.Dim.Vlo`](VERIFY.md#def-pt4-dim-vlo), [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- The cells of a cross have at most one place with `c ± 1`. Lean permits a step at each place, so the statement is more general.
- The case `c` with `t₁ - 3c = 16` is the hypothesis `hc`.

Reader verdicts:

- `CountingPolytopes.lem_cross_even`: STRONGER, Lemma 3.3, even d: Every place may deviate by +-1, not only one. "Hole of a pair cap" is the list of Lemma 3.1, not the sign of the form. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.lem_cross_odd`: STRONGER, Lemma 3.3, odd d: Every place may deviate by +-1, not only one; both signs. "Hole of a pair cap" is the list of Lemma 3.1, not the sign of the form. Empty for n=55, 56, as in the paper (free region empty). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

### 3.4, lemma

**Informal statement** (printed text):

> Let $x$ be a listed vector. If $x^*\in\mathcal E$ satisfies $T_s(x^*)=0$ for all valid cells $s$ with $T_s(x)=0$, then $x^*$ is a multiple of $x$.

**Status:** proved.

**Lean theorem** `CountingPolytopes.lem_kernel_even` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_kernel_even {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit 3) (hm : 1 ≤ m)
  {w : κ → PT4.Dim.Sp (m + 1)} (hw : PT4.Dim.AdmE n w) (a : PT4.Dim.Vd m n κ) (y : PT4.Dim.Sp (m + 1))
  (h : ∀ (t : PT4.Dim.Ce (m + 1) n), PT4.Dim.Vl w t → (PT4.Dim.TT t) (PT4.Dim.gd n w a) = 0 → (PT4.Dim.TT t) y = 0) :
  ∃ (r : ℝ), y = r • PT4.Dim.gd n w a
```

```text
'CountingPolytopes.lem_kernel_even' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `55 ≤ n` (named `hn`)
  - `IsUnit 3` (named `h3`). Here `3` is an element of `ZMod n`, so the condition says that 3 does not divide `n`. Lean prints it without its type.
  - `1 ≤ m` (named `hm`)
  - `PT4.Dim.AdmE n w` (named `hw`)
  - `∀ (t : PT4.Dim.Ce (m + 1) n), PT4.Dim.Vl w t → (PT4.Dim.TT t) (PT4.Dim.gd n w a) = 0 → (PT4.Dim.TT t) y = 0` (named `h`)

**Lean theorem** `CountingPolytopes.lem_kernel_odd` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_kernel_odd {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit 3) (hm : 1 ≤ m)
  {w : κ → PT4.Dim.Sp (m + 1) × ℝ} (hw : PT4.Dim.AdmO n w) (a : PT4.Dim.Vo m n κ) (y : PT4.Dim.Sp (m + 1) × ℝ)
  (h :
    ∀ (s : PT4.Dim.Ce (m + 1) n × Bool),
      PT4.Dim.Vlo w s → (PT4.Dim.TO s) (PT4.Dim.go n w a) = 0 → (PT4.Dim.TO s) y = 0) :
  ∃ (r : ℝ), y = r • PT4.Dim.go n w a
```

```text
'CountingPolytopes.lem_kernel_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `55 ≤ n` (named `hn`)
  - `IsUnit 3` (named `h3`). Here `3` is an element of `ZMod n`, so the condition says that 3 does not divide `n`. Lean prints it without its type.
  - `1 ≤ m` (named `hm`)
  - `PT4.Dim.AdmO n w` (named `hw`)
  - `∀ (s : PT4.Dim.Ce (m + 1) n × Bool), PT4.Dim.Vlo w s → (PT4.Dim.TO s) (PT4.Dim.go n w a) = 0 → (PT4.Dim.TO s) y = 0` (named `h`)

**Definitions of the project:** [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`PT4.Dim.AdmE`](VERIFY.md#def-pt4-dim-adme), [`PT4.Dim.Vd`](VERIFY.md#def-pt4-dim-vd), [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce), [`PT4.Dim.Vl`](VERIFY.md#def-pt4-dim-vl), [`PT4.Dim.TT`](VERIFY.md#def-pt4-dim-tt), [`PT4.Dim.gd`](VERIFY.md#def-pt4-dim-gd), [`PT4.Dim.AdmO`](VERIFY.md#def-pt4-dim-admo), [`PT4.Dim.Vo`](VERIFY.md#def-pt4-dim-vo), [`PT4.Dim.Vlo`](VERIFY.md#def-pt4-dim-vlo), [`PT4.Dim.TO`](VERIFY.md#def-pt4-dim-to), [`PT4.Dim.go`](VERIFY.md#def-pt4-dim-go).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `gd n w` and `go n w` are the families of the listed vectors for even and for odd `d`.
- "`n` prime to 3" is the hypothesis that 3 is invertible in `ℤ/n`.

Reader verdicts:

- `CountingPolytopes.lem_kernel_even`: SAME, Lemma 3.4, even d: For each listed vector: polygon vertex, pair cap or general cap. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.lem_kernel_odd`: SAME, Lemma 3.4, odd d: For each listed vector, with the two apexes. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

### 3.5, proposition

**Informal statement** (printed text):

> $\mathcal P$ is a $d$-polytope. Its vertices are the $kn+2\delta+8(k-1)n+M$ listed points, and these are different.

**Status:** proved.

**Lean theorem** `CountingPolytopes.prop_vertices_even` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.prop_vertices_even {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit 3) (hm : 1 ≤ m)
  {w : κ → PT4.Dim.Sp (m + 1)} (hw : PT4.Dim.AdmE n w) : PU6.HPoly (PT4.Dim.gd n w)
```

```text
'CountingPolytopes.prop_vertices_even' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `55 ≤ n` (named `hn`)
  - `IsUnit 3` (named `h3`). Here `3` is an element of `ZMod n`, so the condition says that 3 does not divide `n`. Lean prints it without its type.
  - `1 ≤ m` (named `hm`)
  - `PT4.Dim.AdmE n w` (named `hw`)

**Lean theorem** `CountingPolytopes.prop_vertices_odd` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.prop_vertices_odd {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit 3) (hm : 1 ≤ m)
  {w : κ → PT4.Dim.Sp (m + 1) × ℝ} (hw : PT4.Dim.AdmO n w) : PU6.HPoly (PT4.Dim.go n w)
```

```text
'CountingPolytopes.prop_vertices_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `55 ≤ n` (named `hn`)
  - `IsUnit 3` (named `h3`). Here `3` is an element of `ZMod n`, so the condition says that 3 does not divide `n`. Lean prints it without its type.
  - `1 ≤ m` (named `hm`)
  - `PT4.Dim.AdmO n w` (named `hw`)

**Lean theorem** `CountingPolytopes.prop_vertices_number` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.prop_vertices_number {n m M : ℕ} [NeZero n] :
  Fintype.card (PT4.Dim.Vd m n (Fin M)) = (m + 1) * n + 8 * m * n + M ∧
    Fintype.card (PT4.Dim.Vo m n (Fin M)) = (m + 1) * n + 2 + 8 * m * n + M
```

```text
'CountingPolytopes.prop_vertices_number' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)

**Definitions of the project:** [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`PT4.Dim.AdmE`](VERIFY.md#def-pt4-dim-adme), [`PU6.HPoly`](VERIFY.md#def-pu6-hpoly), [`PT4.Dim.Vd`](VERIFY.md#def-pt4-dim-vd), [`PT4.Dim.gd`](VERIFY.md#def-pt4-dim-gd), [`PT4.Dim.AdmO`](VERIFY.md#def-pt4-dim-admo), [`PT4.Dim.Vo`](VERIFY.md#def-pt4-dim-vo), [`PT4.Dim.go`](VERIFY.md#def-pt4-dim-go), [`PT4.Dim.Bs`](VERIFY.md#def-pt4-dim-bs-2).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `PU6.HPoly` is the vector form of "these are the vertices of a polytope": the vectors span the space, one form is positive at all of them, and for each of them there is a form that is 0 at it and positive at all others. So the points are different.
- `prop_vertices_number` counts the names of the listed vectors.

Reader verdicts:

- `CountingPolytopes.prop_vertices_even`: SAME, Proposition 3.5, even d: The listed vectors span the space, a form is positive at all of them, and each has a form that is 0 at it and positive at all others. So they are the different vertices of a d-polytope. The number is in `prop_vertices_number`. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.prop_vertices_odd`: SAME, Proposition 3.5, odd d: The same for odd d, with the two apexes. The number is in `prop_vertices_number`. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.prop_vertices_number`: SAME, Proposition 3.5, the number: kn + 8(k-1)n + M for even d and two more for odd d, with k = m+1. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

### 4.2, lemma

**Informal statement** (printed text):

> $\dim Z(t_1,r)\le4$.

**Status:** proved.

**Lean theorem** `CountingPolytopes.lem_dim4_even` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_dim4_even {n m : ℕ} [NeZero n] {E : Type} [AddCommGroup E] [_root_.Module ℝ E]
  [FiniteDimensional ℝ E] (hn : 55 ≤ n) (hd : Module.finrank ℝ E = 2 * (m + 1) + 1) (x : PT4.Dim.Bs m n → E)
  (F : PT4.Dim.Ce (m + 1) n → Module.Dual ℝ E)
  (H :
    ∀ (t : PT4.Dim.Ce (m + 1) n),
      (∀ (l : Fin m), PT4.Cap.FB (t 0, t l.succ)) →
        ∀ (a : PT4.Dim.Bs m n), 0 ≤ (F t) (x a) ∧ ((F t) (x a) = 0 ↔ (PT4.Dim.TT t) (PT4.Dim.bs a) = 0))
  (l : Fin m) {t r c : ZMod n} (hs : PT4.Cap.FB (t, r)) (hc : t - 3 * c = 16) (Z : Submodule ℝ E)
  (hZ :
    ∀ z ∈ Z,
      (F (PT4.Dim.crs l t r c 0)) z = 0 ∧
        ∀ (j : Fin m), j ≠ l → ∀ (b : Bool), (F (PT4.Dim.crs l t r c (PT4.Dim.Cross.off n j b))) z = 0) :
  Module.finrank ℝ ↥Z ≤ 4
```

```text
'CountingPolytopes.lem_dim4_even' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `FiniteDimensional ℝ E` (instance)
  - `55 ≤ n` (named `hn`)
  - `Module.finrank ℝ E = 2 * (m + 1) + 1` (named `hd`)
  - `∀ (t : PT4.Dim.Ce (m + 1) n), (∀ (l : Fin m), PT4.Cap.FB (t 0, t l.succ)) → ∀ (a : PT4.Dim.Bs m n), 0 ≤ (F t) (x a) ∧ ((F t) (x a) = 0 ↔ (PT4.Dim.TT t) (PT4.Dim.bs a) = 0)` (named `H`)
  - `PT4.Cap.FB (t, r)` (named `hs`)
  - `t - 3 * c = 16` (named `hc`)
  - `∀ z ∈ Z, (F (PT4.Dim.crs l t r c 0)) z = 0 ∧ ∀ (j : Fin m), j ≠ l → ∀ (b : Bool), (F (PT4.Dim.crs l t r c (PT4.Dim.Cross.off n j b))) z = 0` (named `hZ`)

**Lean theorem** `CountingPolytopes.lem_dim4_odd` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_dim4_odd {n m : ℕ} [NeZero n] {E : Type} [AddCommGroup E] [_root_.Module ℝ E]
  [FiniteDimensional ℝ E] (hn : 55 ≤ n) (hd : Module.finrank ℝ E = 2 * (m + 1) + 2) (x : PT4.Dim.Bs m n → E)
  (F : PT4.Dim.Ce (m + 1) n × Bool → Module.Dual ℝ E) (A : E)
  (H :
    ∀ (t : PT4.Dim.Ce (m + 1) n),
      (∀ (l : Fin m), PT4.Cap.FB (t 0, t l.succ)) →
        ∀ (b : Bool) (a : PT4.Dim.Bs m n),
          0 ≤ (F (t, b)) (x a) ∧ ((F (t, b)) (x a) = 0 ↔ (PT4.Dim.TT t) (PT4.Dim.bs a) = 0))
  (hA :
    ∀ (t : PT4.Dim.Ce (m + 1) n),
      (∀ (l : Fin m), PT4.Cap.FB (t 0, t l.succ)) → (F (t, false)) A = 0 ∧ 0 < (F (t, true)) A)
  (l : Fin m) {t r c : ZMod n} (hs : PT4.Cap.FB (t, r)) (hc : t - 3 * c = 16) (Z : Submodule ℝ E)
  (hZ :
    ∀ z ∈ Z,
      (∀ (s : Bool), (F (PT4.Dim.crs l t r c 0, s)) z = 0) ∧
        ∀ (j : Fin m), j ≠ l → ∀ (b s : Bool), (F (PT4.Dim.crs l t r c (PT4.Dim.Cross.off n j b), s)) z = 0) :
  Module.finrank ℝ ↥Z ≤ 4
```

```text
'CountingPolytopes.lem_dim4_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `FiniteDimensional ℝ E` (instance)
  - `55 ≤ n` (named `hn`)
  - `Module.finrank ℝ E = 2 * (m + 1) + 2` (named `hd`)
  - `∀ (t : PT4.Dim.Ce (m + 1) n), (∀ (l : Fin m), PT4.Cap.FB (t 0, t l.succ)) → ∀ (b : Bool) (a : PT4.Dim.Bs m n), 0 ≤ (F (t, b)) (x a) ∧ ((F (t, b)) (x a) = 0 ↔ (PT4.Dim.TT t) (PT4.Dim.bs a) = 0)` (named `H`)
  - `∀ (t : PT4.Dim.Ce (m + 1) n), (∀ (l : Fin m), PT4.Cap.FB (t 0, t l.succ)) → (F (t, false)) A = 0 ∧ 0 < (F (t, true)) A` (named `hA`)
  - `PT4.Cap.FB (t, r)` (named `hs`)
  - `t - 3 * c = 16` (named `hc`)
  - `∀ z ∈ Z, (∀ (s : Bool), (F (PT4.Dim.crs l t r c 0, s)) z = 0) ∧ ∀ (j : Fin m), j ≠ l → ∀ (b s : Bool), (F (PT4.Dim.crs l t r c (PT4.Dim.Cross.off n j b), s)) z = 0` (named `hZ`)

**Definitions of the project:** [`PT4.Dim.Bs`](VERIFY.md#def-pt4-dim-bs-2), [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce), [`PT4.Cap.FB`](#def-pt4-cap-fb), [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`PT4.Dim.TT`](VERIFY.md#def-pt4-dim-tt), [`PT4.Dim.bs`](VERIFY.md#def-pt4-dim-bs), [`PT4.Dim.crs`](#def-pt4-dim-crs), [`PT4.Dim.Cross.off`](#def-pt4-dim-cross-off).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- The hypotheses on `x`, `F` and `A` are (4.1) at the cells of the crosses. This is all that the printed proof uses.
- Lean states the bound for each subspace `Z` on which all forms of the cross are 0. The common kernel is the largest one.

Reader verdicts:

- `CountingPolytopes.lem_dim4_even`: STRONGER, Lemma 4.2, even d: Same bound 4 for the same cross; needs the forms only at cells with all pairs in the rims, and no vectors w_m, no condition that n is prime to 3. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.lem_dim4_odd`: STRONGER, Lemma 4.2, odd d: Same bound 4 with both signs and one apex; needs the forms only at cells with all pairs in the rims, and no vectors w_m, no condition that n is prime to 3. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

### 4.3, lemma

**Informal statement** (printed text):

> The span of all $V_i,U_j,W_w$ has dimension $5$. There are subspaces $\mathcal V$ and $\mathcal U$ of dimension $3$ that contain all $V_i$ and all $U_j$, respectively, and $\mathcal V\cap\mathcal U=\langle o^*\rangle$ has dimension $1$. Each three consecutive $V_i$ are a basis of $\mathcal V$, and each three consecutive $U_j$ are a basis of $\mathcal U$. After a change of the sign of $o^*$ we have $F_{t,r}(o^*)>0$ for all rim pairs $(t,r)$.

**Status:** proved.

**Lean theorem** `CountingPolytopes.lem_five` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_five {n : ℕ} [NeZero n] {E : Type} [AddCommGroup E] [_root_.Module ℝ E] [FiniteDimensional ℝ E]
  (hn : 55 ≤ n) (h3 : IsUnit 3) (x : PT4.Dim.V4 n → E) (F : PT4.Cap.Cl n → Module.Dual ℝ E)
  (Z : PT4.Cap.Cl n → Submodule ℝ E)
  (H :
    ∀ (s : PT4.Cap.Cl n), PT4.Cap.FB s → ∀ (a : PT4.Dim.V4 n), 0 ≤ (F s) (x a) ∧ ((F s) (x a) = 0 ↔ PT4.Dim.I4 s a))
  (hZ : ∀ (s : PT4.Cap.Cl n), PT4.Cap.FB s → Module.finrank ℝ ↥(Z s) ≤ 4)
  (hx : ∀ (s : PT4.Cap.Cl n), PT4.Cap.FB s → ∀ (a : PT4.Dim.V4 n), PT4.Dim.I4 s a → x a ∈ Z s) :
  Module.finrank ℝ ↥(Submodule.span ℝ (Set.range x)) = 5 ∧
    ∃ (𝒱 : Submodule ℝ E) (𝒰 : Submodule ℝ E) (o : E),
      Module.finrank ℝ ↥𝒱 = 3 ∧
        Module.finrank ℝ ↥𝒰 = 3 ∧
          (∀ (i : ZMod n), x (Sum.inl (Sum.inl i)) ∈ 𝒱) ∧
            (∀ (j : ZMod n), x (Sum.inl (Sum.inr j)) ∈ 𝒰) ∧
              (∀ (i : ZMod n),
                  LinearIndependent ℝ
                      ![x (Sum.inl (Sum.inl (i - 1))), x (Sum.inl (Sum.inl i)), x (Sum.inl (Sum.inl (i + 1)))] ∧
                    Submodule.span ℝ
                        {x (Sum.inl (Sum.inl (i - 1))), x (Sum.inl (Sum.inl i)), x (Sum.inl (Sum.inl (i + 1)))} =
                      𝒱) ∧
                (∀ (j : ZMod n),
                    LinearIndependent ℝ
                        ![x (Sum.inl (Sum.inr (j - 1))), x (Sum.inl (Sum.inr j)), x (Sum.inl (Sum.inr (j + 1)))] ∧
                      Submodule.span ℝ
                          {x (Sum.inl (Sum.inr (j - 1))), x (Sum.inl (Sum.inr j)), x (Sum.inl (Sum.inr (j + 1)))} =
                        𝒰) ∧
                  o ≠ 0 ∧
                    𝒱 ⊓ 𝒰 = ℝ ∙ o ∧
                      𝒱 ⊔ 𝒰 = Submodule.span ℝ (Set.range x) ∧ ∀ (s : PT4.Cap.Cl n), PT4.Cap.FB s → 0 < (F s) o
```

```text
'CountingPolytopes.lem_five' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `FiniteDimensional ℝ E` (instance)
  - `55 ≤ n` (named `hn`)
  - `IsUnit 3` (named `h3`). Here `3` is an element of `ZMod n`, so the condition says that 3 does not divide `n`. Lean prints it without its type.
  - `∀ (s : PT4.Cap.Cl n), PT4.Cap.FB s → ∀ (a : PT4.Dim.V4 n), 0 ≤ (F s) (x a) ∧ ((F s) (x a) = 0 ↔ PT4.Dim.I4 s a)` (named `H`)
  - `∀ (s : PT4.Cap.Cl n), PT4.Cap.FB s → Module.finrank ℝ ↥(Z s) ≤ 4` (named `hZ`)
  - `∀ (s : PT4.Cap.Cl n), PT4.Cap.FB s → ∀ (a : PT4.Dim.V4 n), PT4.Dim.I4 s a → x a ∈ Z s` (named `hx`)

**Definitions of the project:** [`PT4.Dim.V4`](#def-pt4-dim-v4), [`PT4.Cap.Cl`](VERIFY.md#def-pt4-cap-cl), [`PT4.Cap.FB`](#def-pt4-cap-fb), [`PT4.Dim.I4`](#def-pt4-dim-i4).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- The spaces `Z s` are data with the two properties that Lemma 4.2 and the sentence after it give: dimension at most 4, and `Z s` contains the vectors at which the form of `s` is 0.
- The lemma holds in any real vector space of finite dimension.
- Lean also states `𝒱 + 𝒰` = the span of all vectors.
- The proof is in `ShortProofs/FiveSpace.lean`; it follows the printed proof.

Reader verdicts:

- `CountingPolytopes.lem_five`: STRONGER, Lemma 4.3: All printed claims, for any vectors and forms with the zeros and signs of the rim pairs and with spaces of dimension at most 4 as in Lemma 4.2. The vectors and forms of the paper have these properties. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

### 4.4, lemma

**Informal statement** (printed text):

> There are numbers $\varsigma_i>0$ with $\ell_t(V_i)=\varsigma_i\,A(t-i)$ for all $t,i\in\mathbb Z/n$, where $A$ is the function in (3.2). In the same way $m_r(U_j)=\varsigma'_jA(r-j)$ with $\varsigma'_j>0$.

**Status:** proved.

**Lean theorem** `CountingPolytopes.lem_level` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_level {n : ℕ} [NeZero n] {E : Type} [AddCommGroup E] [_root_.Module ℝ E] [FiniteDimensional ℝ E]
  {V U : ZMod n → E} {F : ZMod n → ZMod n → Module.Dual ℝ E} {ok : ZMod n → ZMod n → Prop} (hn : 10 ≤ n)
  (hd : Module.finrank ℝ E = 5) (h : PT4.Cap.Side V U F ok)
  (h' : PT4.Cap.Side U V (fun (r t : ZMod n) ↦ F t r) fun (r t : ZMod n) ↦ ok t r)
  (pU : ∀ (j k : ZMod n), ∃ (a : ℝ) (b : ℝ) (c : ℝ), U k = a • U (j - 1) + b • U j + c • U (j + 1))
  (pV : ∀ (i k : ZMod n), ∃ (a : ℝ) (b : ℝ) (c : ℝ), V k = a • V (i - 1) + b • V i + c • V (i + 1)) (o : E)
  (o1 : o ∈ Submodule.span ℝ (Set.range V)) (o2 : o ∈ Submodule.span ℝ (Set.range U))
  (o3 : ∀ (t r : ZMod n), ok t r → 0 < (F t r) o)
  (o4 : ∀ (x : E), ∃ y ∈ Submodule.span ℝ (Set.range V), ∃ w ∈ Submodule.span ℝ (Set.range U), x = y + w)
  (i : ZMod n) : ∃ (s : ℝ), 0 < s ∧ ∀ (t r : ZMod n), ok t r → (F t r) (V i) = (F t r) o * (s * PT4.Cap.A (t - i))
```

```text
'CountingPolytopes.lem_level' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `FiniteDimensional ℝ E` (instance)
  - `10 ≤ n` (named `hn`)
  - `Module.finrank ℝ E = 5` (named `hd`)
  - `PT4.Cap.Side V U F ok` (named `h`)
  - `PT4.Cap.Side U V (fun (r t : ZMod n) ↦ F t r) fun (r t : ZMod n) ↦ ok t r` (named `h'`)
  - `∀ (j k : ZMod n), ∃ (a : ℝ) (b : ℝ) (c : ℝ), U k = a • U (j - 1) + b • U j + c • U (j + 1)` (named `pU`)
  - `∀ (i k : ZMod n), ∃ (a : ℝ) (b : ℝ) (c : ℝ), V k = a • V (i - 1) + b • V i + c • V (i + 1)` (named `pV`)
  - `o ∈ Submodule.span ℝ (Set.range V)` (named `o1`)
  - `o ∈ Submodule.span ℝ (Set.range U)` (named `o2`)
  - `∀ (t r : ZMod n), ok t r → 0 < (F t r) o` (named `o3`)
  - `∀ (x : E), ∃ y ∈ Submodule.span ℝ (Set.range V), ∃ w ∈ Submodule.span ℝ (Set.range U), x = y + w` (named `o4`)

**Definitions of the project:** [`PT4.Cap.Side`](#def-pt4-cap-side), [`PT4.Cap.A`](#def-pt4-cap-a).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- The forms are not scaled, so the formula has the factor `F t r o`. The values are given for rim pairs `(t, r)`.
- `Side V U F ok` collects the zeros and signs of the forms and the caps `D` and `X` that the proof uses. The hypotheses `pU`, `pV`, `o1` to `o4` are Lemma 4.3.
- The second formula is the same theorem with the two polygons exchanged.

Reader verdicts:

- `CountingPolytopes.lem_level`: SAME, Lemma 4.4: The formula for the first polygon, with the form divided by its value at o*. The hypotheses are symmetric in the two polygons, so the theorem with the polygons exchanged is the second sentence. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

### Section 4.3, text of the proof of Lemma 4.4: the positive eigenvector of the path

**Informal statement** (printed text):

> In other words, $(h(1),\dots,h(n-1))$ is a positive eigenvector of the adjacency matrix of a path with $n-1$ vertices, and only the largest eigenvalue $2\cos(\pi/n)$ has such an eigenvector.

**Status:** proved.

**Lean theorem** `CountingPolytopes.SmallRemarks.path_eigenvector` (file `CountingPolytopes/Remarks/SmallRemarks.lean`):

```lean
theorem CountingPolytopes.SmallRemarks.path_eigenvector (m : ℕ) (hm : 1 ≤ m) :
  (∀ (i : Fin m), 0 < CountingPolytopes.SmallRemarks.heights m i) ∧
    (CountingPolytopes.SmallRemarks.pathMatrix m).mulVec (CountingPolytopes.SmallRemarks.heights m) =
        (2 * Real.cos (Real.pi / (↑m + 1))) • CountingPolytopes.SmallRemarks.heights m ∧
      (∀ (κ : ℝ) (x : Fin m → ℝ),
          x ≠ 0 →
            (CountingPolytopes.SmallRemarks.pathMatrix m).mulVec x = κ • x →
              |κ| ≤ 2 * Real.cos (Real.pi / (↑m + 1))) ∧
        ∀ (κ : ℝ) (x : Fin m → ℝ),
          (∀ (i : Fin m), 0 < x i) →
            (CountingPolytopes.SmallRemarks.pathMatrix m).mulVec x = κ • x → κ = 2 * Real.cos (Real.pi / (↑m + 1))
```

```text
'CountingPolytopes.SmallRemarks.path_eigenvector' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 ≤ m` (named `hm`)

**Lean theorem** `CountingPolytopes.PathVector.positive_eigenvector_iff` (file `CountingPolytopes/Remarks/PathVector.lean`):

```lean
theorem CountingPolytopes.PathVector.positive_eigenvector_iff (m : ℕ) (hm : 1 ≤ m) (κ : ℝ) (x : Fin m → ℝ) :
  (∀ (i : Fin m), 0 < x i) ∧ (CountingPolytopes.SmallRemarks.pathMatrix m).mulVec x = κ • x ↔
    κ = 2 * Real.cos (Real.pi / (↑m + 1)) ∧ ∃ (c : ℝ), 0 < c ∧ x = c • CountingPolytopes.SmallRemarks.heights m
```

```text
'CountingPolytopes.PathVector.positive_eigenvector_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 ≤ m` (named `hm`)

**Definitions of the project:** [`CountingPolytopes.SmallRemarks.heights`](#def-countingpolytopes-smallremarks-heights), [`CountingPolytopes.SmallRemarks.pathMatrix`](#def-countingpolytopes-smallremarks-pathmatrix).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

`path_eigenvector`, with `m = n - 1 ≥ 1`: the vector `h(j) = sin(jπ/n)/sin(π/n)` is positive and has the eigenvalue `2cos(π/n)`; each eigenvalue is at most `2cos(π/n)` in absolute value; an eigenvalue with a positive eigenvector is `2cos(π/n)`.

Reader verdicts:

- `CountingPolytopes.SmallRemarks.path_eigenvector`: SAME, Section 4.3, the proof of Lemma 4.4: h is positive, it has the eigenvalue 2cos(pi/n), this is the largest eigenvalue, and only it has a positive eigenvector. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.PathVector.positive_eigenvector_iff`: WEAKER, Section 4.3, the proof of Lemma 4.4: Missing: 2cos(pi/n) is the largest eigenvalue. `CountingPolytopes.SmallRemarks.path_eigenvector` has it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

### 4.5, lemma

**Informal statement** (printed text):

> There is a linear bijection $g_l$ from $\mathbb R^5=\mathbb R^2\times\mathbb R^2\times\mathbb R$ to $\mathcal V+\mathcal U$ with $g_l(o)=o^*$ and
> \[
> F_{t,r}(g_l(y,z,h))=h-a_t\cdot y-a_r\cdot z
> \]
> for all rim pairs. It maps the vectors $(a_{i+1/2},0,\cos\frac\theta2)$, $(0,a_{j+1/2},\cos\frac\theta2)$ and $w$ to positive multiples of $V_i$, $U_j$ and $W_w$, for all $i$, $j$ and all $8n$ caps $w$.

**Status:** proved.

**Lean theorem** `CountingPolytopes.lem_standard` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_standard {n : ℕ} [NeZero n] (hn : 55 ≤ n) (h3 : IsUnit 3) {E : Type} [AddCommGroup E]
  [_root_.Module ℝ E] [FiniteDimensional ℝ E] (x : PT4.Dim.V4 n → E) (F : PT4.Cap.Cl n → Module.Dual ℝ E)
  (Z : PT4.Cap.Cl n → Submodule ℝ E)
  (H :
    ∀ (s : PT4.Cap.Cl n), PT4.Cap.FB s → ∀ (a : PT4.Dim.V4 n), 0 ≤ (F s) (x a) ∧ ((F s) (x a) = 0 ↔ PT4.Dim.I4 s a))
  (hZ : ∀ (s : PT4.Cap.Cl n), PT4.Cap.FB s → Module.finrank ℝ ↥(Z s) ≤ 4)
  (hx : ∀ (s : PT4.Cap.Cl n), PT4.Cap.FB s → ∀ (a : PT4.Dim.V4 n), PT4.Dim.I4 s a → x a ∈ Z s) :
  ∃ (o : E) (g : PT4.Cap.E5 →ₗ[ℝ] E),
    Function.Injective ⇑g ∧
      g.range = Submodule.span ℝ (Set.range x) ∧
        g PT4.Cap.ctr = o ∧
          (∀ (s : PT4.Cap.Cl n),
              PT4.Cap.FB s → 0 < (F s) o ∧ ∀ (y : PT4.Cap.E5), (F s) (g y) = (F s) o * (PT4.Cap.T s) y) ∧
            ∀ (a : PT4.Dim.V4 n), ∃ (c : ℝ), 0 < c ∧ x a = c • g (PT4.Dim.g4 n a)
```

```text
'CountingPolytopes.lem_standard' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `55 ≤ n` (named `hn`)
  - `IsUnit 3` (named `h3`). Here `3` is an element of `ZMod n`, so the condition says that 3 does not divide `n`. Lean prints it without its type.
  - `FiniteDimensional ℝ E` (instance)
  - `∀ (s : PT4.Cap.Cl n), PT4.Cap.FB s → ∀ (a : PT4.Dim.V4 n), 0 ≤ (F s) (x a) ∧ ((F s) (x a) = 0 ↔ PT4.Dim.I4 s a)` (named `H`)
  - `∀ (s : PT4.Cap.Cl n), PT4.Cap.FB s → Module.finrank ℝ ↥(Z s) ≤ 4` (named `hZ`)
  - `∀ (s : PT4.Cap.Cl n), PT4.Cap.FB s → ∀ (a : PT4.Dim.V4 n), PT4.Dim.I4 s a → x a ∈ Z s` (named `hx`)

**Definitions of the project:** [`PT4.Dim.V4`](#def-pt4-dim-v4), [`PT4.Cap.Cl`](VERIFY.md#def-pt4-cap-cl), [`PT4.Cap.FB`](#def-pt4-cap-fb), [`PT4.Dim.I4`](#def-pt4-dim-i4), [`PT4.Cap.E5`](VERIFY.md#def-pt4-cap-e5), [`PT4.Cap.ctr`](VERIFY.md#def-pt4-cap-ctr), [`PT4.Cap.T`](#def-pt4-cap-t), [`PT4.Dim.g4`](#def-pt4-dim-g4).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- The forms are not scaled: `F s (g y) = F s o * T s y`. With `F s o = 1` this is the printed formula.
- `g` is an injective linear map with the image `𝒱 + 𝒰`, which is the span of the vectors by Lemma 4.3.
- The hypotheses are those of Lemma 4.3.
- The proof is in `ShortProofs/StandardForm.lean`; it follows the printed proof.

Reader verdicts:

- `CountingPolytopes.lem_standard`: STRONGER, Lemma 4.5: The linear bijection onto the span, the values of the forms and the positive multiples, for any vectors and forms with the properties that the text has at this place. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

### 4.6, lemma

**Informal statement** (printed text):

> (a) For each valid cell $(t,\sigma)$ there is a number $\mu>0$ with $F_{t,\sigma}\circ g=\mu\,T_t$.
> (b) If $x\in\mathcal E$ and $T_s(x)=0$ for all valid cells $s$, then $x=0$. In particular, $g$ is injective.

**Status:** proved.

**Lean theorem** `CountingPolytopes.lem_glue_even` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_glue_even {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit 3) (hm : 1 ≤ m)
  {w : κ → PT4.Dim.Sp (m + 1)} (hw : PT4.Dim.AdmE n w) {E : Type} [AddCommGroup E] [_root_.Module ℝ E]
  (X : PT4.Dim.Vd m n κ → E) (F : PT4.Dim.Ce (m + 1) n → Module.Dual ℝ E)
  (hF :
    ∀ (t : PT4.Dim.Ce (m + 1) n),
      PT4.Dim.Vl w t →
        ∀ (a : PT4.Dim.Vd m n κ), 0 ≤ (F t) (X a) ∧ ((F t) (X a) = 0 ↔ (PT4.Dim.TT t) (PT4.Dim.gd n w a) = 0))
  (g : Fin m → PT4.Cap.E5 →ₗ[ℝ] E)
  (hg :
    ∀ (l : Fin m) (a : PT4.Dim.V4 n), ∃ (c : ℝ), 0 < c ∧ (g l) (PT4.Dim.g4 n a) = c • X (Sum.inl (PT4.Dim.pr l a)))
  (hc : ∀ (l l' : Fin m) (y : PT4.Cap.E5), y 2 = 0 → y 3 = 0 → (g l) y = (g l') y) :
  (∀ (t : PT4.Dim.Ce (m + 1) n),
      PT4.Dim.Vl w t → ∃ (μ : ℝ), 0 < μ ∧ F t ∘ₗ Short.Glue.glueMap hm g = μ • PT4.Dim.TT t) ∧
    (∀ (x : PT4.Dim.Sp (m + 1)), (∀ (t : PT4.Dim.Ce (m + 1) n), PT4.Dim.Vl w t → (PT4.Dim.TT t) x = 0) → x = 0) ∧
      Function.Injective ⇑(Short.Glue.glueMap hm g)
```

```text
'CountingPolytopes.lem_glue_even' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `55 ≤ n` (named `hn`)
  - `IsUnit 3` (named `h3`). Here `3` is an element of `ZMod n`, so the condition says that 3 does not divide `n`. Lean prints it without its type.
  - `1 ≤ m` (named `hm`)
  - `PT4.Dim.AdmE n w` (named `hw`)
  - `∀ (t : PT4.Dim.Ce (m + 1) n), PT4.Dim.Vl w t → ∀ (a : PT4.Dim.Vd m n κ), 0 ≤ (F t) (X a) ∧ ((F t) (X a) = 0 ↔ (PT4.Dim.TT t) (PT4.Dim.gd n w a) = 0)` (named `hF`)
  - `∀ (l : Fin m) (a : PT4.Dim.V4 n), ∃ (c : ℝ), 0 < c ∧ (g l) (PT4.Dim.g4 n a) = c • X (Sum.inl (PT4.Dim.pr l a))` (named `hg`)
  - `∀ (l l' : Fin m) (y : PT4.Cap.E5), y 2 = 0 → y 3 = 0 → (g l) y = (g l') y` (named `hc`)

**Lean theorem** `CountingPolytopes.lem_glue_odd` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_glue_odd {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit 3) (hm : 1 ≤ m)
  {w : κ → PT4.Dim.Sp (m + 1) × ℝ} (hw : PT4.Dim.AdmO n w) {E : Type} [AddCommGroup E] [_root_.Module ℝ E]
  (X : PT4.Dim.Vo m n κ → E) (F : PT4.Dim.Ce (m + 1) n × Bool → Module.Dual ℝ E)
  (hF :
    ∀ (s : PT4.Dim.Ce (m + 1) n × Bool),
      PT4.Dim.Vlo w s →
        ∀ (a : PT4.Dim.Vo m n κ), 0 ≤ (F s) (X a) ∧ ((F s) (X a) = 0 ↔ (PT4.Dim.TO s) (PT4.Dim.go n w a) = 0))
  (g : Fin m → PT4.Cap.E5 →ₗ[ℝ] E)
  (hg :
    ∀ (l : Fin m) (a : PT4.Dim.V4 n),
      ∃ (c : ℝ), 0 < c ∧ (g l) (PT4.Dim.g4 n a) = c • X (Sum.inl (Sum.inr (PT4.Dim.pr l a))))
  (hc : ∀ (l l' : Fin m) (y : PT4.Cap.E5), y 2 = 0 → y 3 = 0 → (g l) y = (g l') y) :
  (∀ (t : PT4.Dim.Ce (m + 1) n) (σ : Bool),
      PT4.Dim.Vlo w (t, σ) → ∃ (μ : ℝ), 0 < μ ∧ F (t, σ) ∘ₗ Short.Glue.glueMap hm g = μ • PT4.Dim.TT t) ∧
    (∀ (x : PT4.Dim.Sp (m + 1) × ℝ),
        (∀ (s : PT4.Dim.Ce (m + 1) n × Bool), PT4.Dim.Vlo w s → (PT4.Dim.TO s) x = 0) → x = 0) ∧
      Function.Injective ⇑(Short.Glue.glueMap hm g)
```

```text
'CountingPolytopes.lem_glue_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `55 ≤ n` (named `hn`)
  - `IsUnit 3` (named `h3`). Here `3` is an element of `ZMod n`, so the condition says that 3 does not divide `n`. Lean prints it without its type.
  - `1 ≤ m` (named `hm`)
  - `PT4.Dim.AdmO n w` (named `hw`)
  - `∀ (s : PT4.Dim.Ce (m + 1) n × Bool), PT4.Dim.Vlo w s → ∀ (a : PT4.Dim.Vo m n κ), 0 ≤ (F s) (X a) ∧ ((F s) (X a) = 0 ↔ (PT4.Dim.TO s) (PT4.Dim.go n w a) = 0)` (named `hF`)
  - `∀ (l : Fin m) (a : PT4.Dim.V4 n), ∃ (c : ℝ), 0 < c ∧ (g l) (PT4.Dim.g4 n a) = c • X (Sum.inl (Sum.inr (PT4.Dim.pr l a)))` (named `hg`)
  - `∀ (l l' : Fin m) (y : PT4.Cap.E5), y 2 = 0 → y 3 = 0 → (g l) y = (g l') y` (named `hc`)

**Lean theorem** `CountingPolytopes.lem_glue_maps_even` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_glue_maps_even {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit 3) (hm : 1 ≤ m)
  {w : κ → PT4.Dim.Sp (m + 1)} (hw : PT4.Dim.AdmE n w) {E : Type} [AddCommGroup E] [_root_.Module ℝ E]
  [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 2 * (m + 1) + 1) (X : PT4.Dim.Vd m n κ → E)
  (F : PT4.Dim.Ce (m + 1) n → Module.Dual ℝ E)
  (hF :
    ∀ (t : PT4.Dim.Ce (m + 1) n),
      PT4.Dim.Vl w t →
        ∀ (a : PT4.Dim.Vd m n κ), 0 ≤ (F t) (X a) ∧ ((F t) (X a) = 0 ↔ (PT4.Dim.TT t) (PT4.Dim.gd n w a) = 0)) :
  ∃ (g : Fin m → PT4.Cap.E5 →ₗ[ℝ] E),
    (∀ (l : Fin m) (a : PT4.Dim.V4 n), ∃ (c : ℝ), 0 < c ∧ (g l) (PT4.Dim.g4 n a) = c • X (Sum.inl (PT4.Dim.pr l a))) ∧
      ∀ (l l' : Fin m) (y : PT4.Cap.E5), y 2 = 0 → y 3 = 0 → (g l) y = (g l') y
```

```text
'CountingPolytopes.lem_glue_maps_even' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `55 ≤ n` (named `hn`)
  - `IsUnit 3` (named `h3`). Here `3` is an element of `ZMod n`, so the condition says that 3 does not divide `n`. Lean prints it without its type.
  - `1 ≤ m` (named `hm`)
  - `PT4.Dim.AdmE n w` (named `hw`)
  - `FiniteDimensional ℝ E` (instance)
  - `Module.finrank ℝ E = 2 * (m + 1) + 1` (named `hd`)
  - `∀ (t : PT4.Dim.Ce (m + 1) n), PT4.Dim.Vl w t → ∀ (a : PT4.Dim.Vd m n κ), 0 ≤ (F t) (X a) ∧ ((F t) (X a) = 0 ↔ (PT4.Dim.TT t) (PT4.Dim.gd n w a) = 0)` (named `hF`)

**Lean theorem** `CountingPolytopes.lem_glue_maps_odd` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_glue_maps_odd {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit 3) (hm : 1 ≤ m)
  {w : κ → PT4.Dim.Sp (m + 1) × ℝ} (hw : PT4.Dim.AdmO n w) {E : Type} [AddCommGroup E] [_root_.Module ℝ E]
  [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 2 * (m + 1) + 2) (X : PT4.Dim.Vo m n κ → E)
  (F : PT4.Dim.Ce (m + 1) n × Bool → Module.Dual ℝ E)
  (hF :
    ∀ (s : PT4.Dim.Ce (m + 1) n × Bool),
      PT4.Dim.Vlo w s →
        ∀ (a : PT4.Dim.Vo m n κ), 0 ≤ (F s) (X a) ∧ ((F s) (X a) = 0 ↔ (PT4.Dim.TO s) (PT4.Dim.go n w a) = 0)) :
  ∃ (g : Fin m → PT4.Cap.E5 →ₗ[ℝ] E),
    (∀ (l : Fin m) (a : PT4.Dim.V4 n),
        ∃ (c : ℝ), 0 < c ∧ (g l) (PT4.Dim.g4 n a) = c • X (Sum.inl (Sum.inr (PT4.Dim.pr l a)))) ∧
      ∀ (l l' : Fin m) (y : PT4.Cap.E5), y 2 = 0 → y 3 = 0 → (g l) y = (g l') y
```

```text
'CountingPolytopes.lem_glue_maps_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `55 ≤ n` (named `hn`)
  - `IsUnit 3` (named `h3`). Here `3` is an element of `ZMod n`, so the condition says that 3 does not divide `n`. Lean prints it without its type.
  - `1 ≤ m` (named `hm`)
  - `PT4.Dim.AdmO n w` (named `hw`)
  - `FiniteDimensional ℝ E` (instance)
  - `Module.finrank ℝ E = 2 * (m + 1) + 2` (named `hd`)
  - `∀ (s : PT4.Dim.Ce (m + 1) n × Bool), PT4.Dim.Vlo w s → ∀ (a : PT4.Dim.Vo m n κ), 0 ≤ (F s) (X a) ∧ ((F s) (X a) = 0 ↔ (PT4.Dim.TO s) (PT4.Dim.go n w a) = 0)` (named `hF`)

**Definitions of the project:** [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`PT4.Dim.AdmE`](VERIFY.md#def-pt4-dim-adme), [`PT4.Dim.Vd`](VERIFY.md#def-pt4-dim-vd), [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce), [`PT4.Dim.Vl`](VERIFY.md#def-pt4-dim-vl), [`PT4.Dim.TT`](VERIFY.md#def-pt4-dim-tt), [`PT4.Dim.gd`](VERIFY.md#def-pt4-dim-gd), [`PT4.Cap.E5`](VERIFY.md#def-pt4-cap-e5), [`PT4.Dim.V4`](#def-pt4-dim-v4), [`PT4.Dim.g4`](#def-pt4-dim-g4), [`PT4.Dim.Bs`](VERIFY.md#def-pt4-dim-bs-2), [`PT4.Dim.pr`](#def-pt4-dim-pr), [`Short.Glue.glueMap`](#def-short-glue-gluemap), [`PT4.Dim.AdmO`](VERIFY.md#def-pt4-dim-admo), [`PT4.Dim.Vo`](VERIFY.md#def-pt4-dim-vo), [`PT4.Dim.Vlo`](VERIFY.md#def-pt4-dim-vlo), [`PT4.Dim.TO`](VERIFY.md#def-pt4-dim-to), [`PT4.Dim.go`](VERIFY.md#def-pt4-dim-go).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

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

### 5.1, lemma

**Informal statement** (printed text):

> There is exactly one ray of vectors $w=(y;h)\in\mathbb R^{2k+1}$ with $T_p(w)=0$ for the $2k$ points $p$ in (5.1) and $T_c(w)<0$. The $2k$ forms $T_p$ are independent. For the vector $w$ of this ray with $T_c(w)=-1$ we have:
>
> (a) $T_t(w)>0$ for each $t\notin Q(c)$;
> (b) $a_{t_m}\cdot y_m>0$ for each $t\in Q(c)$ and each $m$;
> (c) $T_t(w)<0$ for $t=c+a$ if all $|a_m|\le\eta R$;
> (d) $h>0$.

**Status:** proved.

**Lean theorem** `CountingPolytopes.lem_box4` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_box4 {k n R : ℕ} [NeZero n] (hk : 1 ≤ k) (hR : 1 ≤ R) (hr : ↑R * PT4.Cap.th n ≤ 1 / (10 * ↑k))
  (c : PT4.Dim.Ce k n) (e : PT4.Dim.Of k)
  (he : ∀ (l : Fin k) (b : Bool) (i : Fin k), |↑(e l b i)| ≤ 1 / (100 * ↑k) * ↑R) :
  (LinearIndependent ℝ fun (p : Fin k × Bool) ↦ PT4.Dim.TT (Short.Box.pt R c e p.1 p.2)) ∧
    ∃ (w : PT4.Dim.Sp k),
      (PT4.Dim.TT c) w = -1 ∧
        (∀ (l : Fin k) (b : Bool), (PT4.Dim.TT (Short.Box.pt R c e l b)) w = 0) ∧
          (∀ (x : PT4.Dim.Sp k),
              (∀ (l : Fin k) (b : Bool), (PT4.Dim.TT (Short.Box.pt R c e l b)) x = 0) → ∃ (r : ℝ), x = r • w) ∧
            (∀ (x : PT4.Dim.Sp k),
                (∀ (l : Fin k) (b : Bool), (PT4.Dim.TT (Short.Box.pt R c e l b)) x = 0) →
                  (PT4.Dim.TT c) x < 0 → ∃ (r : ℝ), 0 < r ∧ x = r • w) ∧
              (∀ (t : PT4.Dim.Ce k n), ¬Short.Box.InBox R c t → 0 < (PT4.Dim.TT t) w) ∧
                (∀ (t : PT4.Dim.Ce k n), Short.Box.InBox R c t → ∀ (i : Fin k), 0 < (PT4.Dim.dt (t i)) (w.1 i)) ∧
                  (∀ (a : Fin k → ℤ),
                      (∀ (i : Fin k), |↑(a i)| ≤ 1 / (100 * ↑k) * ↑R) →
                        (PT4.Dim.TT fun (i : Fin k) ↦ c i + ↑(a i)) w < 0) ∧
                    0 < w.2
```

```text
'CountingPolytopes.lem_box4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `1 ≤ k` (named `hk`)
  - `1 ≤ R` (named `hR`)
  - `↑R * PT4.Cap.th n ≤ 1 / (10 * ↑k)` (named `hr`)
  - `∀ (l : Fin k) (b : Bool) (i : Fin k), |↑(e l b i)| ≤ 1 / (100 * ↑k) * ↑R` (named `he`)

**Definitions of the project:** [`PT4.Cap.th`](VERIFY.md#def-pt4-cap-th), [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce), [`PT4.Dim.Of`](#def-pt4-dim-of), [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`PT4.Dim.TT`](VERIFY.md#def-pt4-dim-tt), [`Short.Box.pt`](#def-short-box-pt), [`Short.Box.InBox`](#def-short-box-inbox), [`PT4.Dim.dt`](VERIFY.md#def-pt4-dim-dt).

**Second proof** `Short.Box.box_even_short` (file `CountingPolytopes/ShortProofs/BoxCaps.lean`):

```lean
theorem Short.Box.box_even_short {k n : ℕ} [NeZero n] (hk : 1 ≤ k) (q : ℕ) (hq : 1 ≤ q) (hqn : 6300 * k ^ 2 * q ≤ n)
  (c : PT4.Dim.Ce k n) (e : PT4.Dim.Of k) (he : PT4.Dim.Small q e) :
  ∃ (w : PT4.Dim.Sp k),
    PT4.Dim.InBx q c w ∧
      (∀ (l : Fin k) (b : Bool), (PT4.Dim.TT (PT4.Dim.pc q c e l b)) w = 0) ∧
        (∀ (x : PT4.Dim.Sp k),
            (∀ (l : Fin k) (b : Bool), (PT4.Dim.TT (PT4.Dim.pc q c e l b)) x = 0) → ∃ (r : ℝ), x = r • w) ∧
          (∀ (t : PT4.Dim.Ce k n), PT4.Dim.Bx q c t → ∀ (i : Fin k), 0 < (PT4.Dim.dt (t i)) (w.1 i)) ∧
            ∀ (a : Fin k → ℤ), (∀ (i : Fin k), |a i| ≤ ↑q) → (PT4.Dim.TT fun (i : Fin k) ↦ c i + ↑(a i)) w < 0
```

```text
'Short.Box.box_even_short' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- A cell is written as `c` plus an integer vector modulo `n`.
- "Exactly one ray" is stated as: `T_c(w) = -1`, and each common zero with `T_c < 0` is a positive multiple of `w`.
- The proof is in `ShortProofs/BoxCaps.lean`; it follows the printed proof. Second proof: `Short.Box.box_even_short` in the same file. It is the form of the lemma that the count uses; the library has another proof of it.

Reader verdicts:

- `CountingPolytopes.lem_box4`: SAME, Lemma 5.1: Exactly one ray, the independence of the 2k forms, and parts (a) to (d) for the vector with the value -1 at the centre. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `Short.Box.box_even_short`: WEAKER, Lemma 5.1: The ray and parts (a) to (d) for R = 100kq with an integer q >= 1. Missing: the other values of R, and the sentence that the 2k forms are independent. `CountingPolytopes.lem_box4` has this. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

### 5.2, lemma

**Informal statement** (printed text):

> Let $\delta=1$. Let the points (5.1) be given, and let $p'=c+a'$ with $|a'_m|\le\eta R$ for all $m$. There is exactly one ray of vectors $w=(y;u;h)\in\mathcal E$ with $T_{p,1}(w)=0$ for the $2k$ points $p$, $T_{p',-1}(w)=0$ and $T_{c,1}(w)<0$. These $d$ forms are independent. Each cell $(t,\sigma)$ with $T_{t,\sigma}(w)\le0$ has $t\in Q(c)$. We have $h>0$, and $y$ is a positive multiple of the $y$ in Lemma 5.1.

**Status:** proved.

**Lean theorem** `CountingPolytopes.lem_box5` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_box5 {n k R : ℕ} [NeZero n] (hk : 1 ≤ k) (hR : 1 ≤ R) (hr : ↑R * PT4.Cap.th n ≤ 1 / (10 * ↑k))
  (c : PT4.Dim.Ce k n) (e : PT4.Dim.Of k)
  (he : ∀ (l : Fin k) (b : Bool) (i : Fin k), |↑(e l b i)| ≤ 1 / (100 * ↑k) * ↑R) (e' : Fin k → ℤ)
  (he' : ∀ (i : Fin k), |↑(e' i)| ≤ 1 / (100 * ↑k) * ↑R) :
  (LinearIndependent ℝ fun (o : Option (Fin k × Bool)) ↦ PT4.Dim.TO (Short.Box.ptO R c e e' o)) ∧
    ∃ (w : PT4.Dim.Sp k × ℝ),
      (PT4.Dim.TO (c, false)) w = -1 ∧
        (∀ (o : Option (Fin k × Bool)), (PT4.Dim.TO (Short.Box.ptO R c e e' o)) w = 0) ∧
          (∀ (x : PT4.Dim.Sp k × ℝ),
              (∀ (o : Option (Fin k × Bool)), (PT4.Dim.TO (Short.Box.ptO R c e e' o)) x = 0) → ∃ (r : ℝ), x = r • w) ∧
            (∀ (x : PT4.Dim.Sp k × ℝ),
                (∀ (o : Option (Fin k × Bool)), (PT4.Dim.TO (Short.Box.ptO R c e e' o)) x = 0) →
                  (PT4.Dim.TO (c, false)) x < 0 → ∃ (r : ℝ), 0 < r ∧ x = r • w) ∧
              (∀ (s : PT4.Dim.Ce k n × Bool), (PT4.Dim.TO s) w ≤ 0 → Short.Box.InBox R c s.1) ∧
                0 < w.2 ∧ 0 < 2 * w.1.2 + w.2 ∧ ∀ w0 ∈ Short.Box.capRay R c e, ∃ (r : ℝ), 0 < r ∧ w.1.1 = r • w0.1
```

```text
'CountingPolytopes.lem_box5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `1 ≤ k` (named `hk`)
  - `1 ≤ R` (named `hR`)
  - `↑R * PT4.Cap.th n ≤ 1 / (10 * ↑k)` (named `hr`)
  - `∀ (l : Fin k) (b : Bool) (i : Fin k), |↑(e l b i)| ≤ 1 / (100 * ↑k) * ↑R` (named `he`)
  - `∀ (i : Fin k), |↑(e' i)| ≤ 1 / (100 * ↑k) * ↑R` (named `he'`)

**Definitions of the project:** [`PT4.Cap.th`](VERIFY.md#def-pt4-cap-th), [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce), [`PT4.Dim.Of`](#def-pt4-dim-of), [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`PT4.Dim.TO`](VERIFY.md#def-pt4-dim-to), [`Short.Box.ptO`](#def-short-box-pto), [`Short.Box.InBox`](#def-short-box-inbox), [`Short.Box.capRay`](#def-short-box-capray).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `ptO R c e e'` gives the `d` signed cells: the `2k` points with the sign `+`, and `p'` with the sign `-`. `capRay R c e` is the ray of Lemma 5.1 for the same points.
- "Exactly one ray" is stated as: `T_(c,1)(w) = -1`, and each common zero with `T_(c,1) < 0` is a positive multiple of `w`.
- In the coordinates `((y; h - u), 2u)` the number `w.2` is `2u` and `2 * w.1.2 + w.2` is `2h`. Lean also states `u > 0`, which is in the printed proof.
- Lean allows `k = 1`. It does not need that `n` is prime to 3.
- The proof is in `ShortProofs/BoxCapsOdd.lean`; it follows the printed proof.

Reader verdicts:

- `CountingPolytopes.lem_box5`: SAME, Lemma 5.2: Exactly one ray, the independence of the d forms, the cells with a value at most 0 lie over the box, h > 0, and y is a positive multiple of the y in Lemma 5.1. It adds u > 0. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

### 5.3, lemma

**Informal statement** (printed text):

> We have $u>0$, $h>0$ and
> \[
> T_{t,1}(b_c)=\sum_mB_0(t_m-c_m)-B_0(2),\qquad T_{t,-1}(b_c)=\sum_mB_0(t_m-c_m)-B_0(1).
> \]
> The hole of $b_c$ contains $(c,\pm1)$, and each cell with $T_{t,\sigma}(b_c)\le0$ has $|t_m-c_m|\le2$ for all $m$. The forms $T_t$ with $t=c\pm2e_m$, $1\le m\le k$, have rank $2k$, and so have the forms $T_t$ with $t=c\pm e_m$. There are $d$ cells with independent forms that are $0$ at $b_c$. If $c\ne c'$, then the vectors $y$ of $b_c$ and $b_{c'}$ are independent.

**Status:** proved.

**Lean theorem** `CountingPolytopes.lem_link` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_link {k n : ℕ} [NeZero n] (hk : 1 ≤ k) (hn : 55 ≤ n) (ho : Odd n) :
  (∀ (c : PT4.Dim.Ce k n),
      0 < (Short.Link.cap c).2 ∧
        0 < 2 * (Short.Link.cap c).1.2 + (Short.Link.cap c).2 ∧
          (∀ (t : PT4.Dim.Ce k n),
              (PT4.Dim.TO (t, false)) (Short.Link.cap c) =
                  ∑ m : Fin k, PT4.Dim.DLk.V n (t m - c m).valMinAbs - PT4.Dim.DLk.V n 2 ∧
                (PT4.Dim.TO (t, true)) (Short.Link.cap c) =
                  ∑ m : Fin k, PT4.Dim.DLk.V n (t m - c m).valMinAbs - PT4.Dim.DLk.V n 1) ∧
            (∀ (s : Bool), (PT4.Dim.TO (c, s)) (Short.Link.cap c) < 0) ∧
              (∀ (t : PT4.Dim.Ce k n) (s : Bool),
                  (PT4.Dim.TO (t, s)) (Short.Link.cap c) ≤ 0 → ∀ (m : Fin k), |(t m - c m).valMinAbs| ≤ 2) ∧
                (LinearIndependent ℝ fun (p : Fin k × Bool) ↦
                    PT4.Dim.TT (PT4.Dim.DLk.cu c p.1 (if p.2 = true then 2 else -2))) ∧
                  (LinearIndependent ℝ fun (p : Fin k × Bool) ↦
                      PT4.Dim.TT (PT4.Dim.DLk.cu c p.1 (if p.2 = true then 1 else -1))) ∧
                    (∀ (m : Fin k) (b : Bool),
                        (PT4.Dim.TO (PT4.Dim.DLk.cu c m (if b = true then 2 else -2), false)) (Short.Link.cap c) = 0 ∧
                          (PT4.Dim.TO (PT4.Dim.DLk.cu c m (if b = true then 1 else -1), true)) (Short.Link.cap c) =
                            0) ∧
                      LinearIndependent ℝ fun (p : Option (Fin k × Bool)) ↦
                        p.elim (PT4.Dim.TO (PT4.Dim.DLk.cu c ⟨0, hk⟩ 1, true)) fun (p : Fin k × Bool) ↦
                          PT4.Dim.TO (PT4.Dim.DLk.cu c p.1 (if p.2 = true then 2 else -2), false)) ∧
    ∀ (c c' : PT4.Dim.Ce k n),
      c ≠ c' → ∀ (r s : ℝ), r • (Short.Link.cap c).1.1 = s • (Short.Link.cap c').1.1 → r = 0 ∧ s = 0
```

```text
'CountingPolytopes.lem_link' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `1 ≤ k` (named `hk`)
  - `55 ≤ n` (named `hn`)
  - `Odd n` (named `ho`)

**Definitions of the project:** [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce), [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`Short.Link.cap`](#def-short-link-cap), [`PT4.Dim.TO`](VERIFY.md#def-pt4-dim-to), [`PT4.Dim.DLk.V`](#def-pt4-dim-dlk-v), [`PT4.Dim.TT`](VERIFY.md#def-pt4-dim-tt), [`PT4.Dim.DLk.cu`](#def-pt4-dim-dlk-cu).

**Second proof** `Short.Link.link_caps_short` (file `CountingPolytopes/ShortProofs/LinkingCaps.lean`):

```lean
theorem Short.Link.link_caps_short {k n : ℕ} [NeZero n] (hk : 1 ≤ k) (hn : 64 ≤ n) (ho : Odd n) (q : ℕ) (hq : 1 ≤ q) :
  ∃ (b : PT4.Dim.Ce k n → PT4.Dim.Sp k × ℝ),
    (∀ (c : PT4.Dim.Ce k n),
        PT4.Dim.InBxO q c (b c) ∧
          (∀ (x : PT4.Dim.Sp k),
              (∀ (t : PT4.Dim.Ce k n), (PT4.Dim.TO (t, false)) (b c) = 0 → (PT4.Dim.TT t) x = 0) →
                ∃ (r : ℝ), x = r • (b c).1) ∧
            ∀ (x : PT4.Dim.Sp k),
              (∀ (t : PT4.Dim.Ce k n), (PT4.Dim.TO (t, true)) (b c) = 0 → (PT4.Dim.TT t) x = 0) →
                ∃ (r : ℝ), x = r • ((b c).1 + (b c).2 • PT4.Dim.ctrS k)) ∧
      ∀ (c c' : PT4.Dim.Ce k n), c ≠ c' → ∀ (r s : ℝ), r • (b c).1.1 = s • (b c').1.1 → r = 0 ∧ s = 0
```

```text
'Short.Link.link_caps_short' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- "Rank `2k`" is written as the independence of the `2k` forms.
- The proof is in `ShortProofs/LinkingCaps.lean`; it follows the printed proof. Second proof: `Short.Link.link_caps_short` in the same file. It is the form of the lemma that the count uses; the library has another proof of it.

Reader verdicts:

- `CountingPolytopes.lem_link`: STRONGER, Lemma 5.3: Every printed clause is there, in the coordinates z = h - u and v = 2u. Lean names the d independent forms that are 0 at b_c, where the paper says that they exist, and it allows k = 1 also. No printed clause is missing. A separate AI reader read the Lean statement and its definitions alone, without the printed text and the proof, and then compared them with the printed text.
- `Short.Link.link_caps_short`: WEAKER, Lemma 5.3: For n >= 64 there are vectors, one for each centre, whose cells with a value at most 0 lie in a box, with the kernels that Definition 3.2 needs and with independent y. Missing: that the vectors are the printed b_c, the display (5.4), the bound 2, and the printed cells that give the ranks. `CountingPolytopes.lem_link` has this. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

### 5.4, lemma

**Informal statement** (printed text):

> Let $n$ be a prime number with $n>(d+1)!$, let $R$ and $c$ be as above, and let $\bar q=\lfloor\eta R\rfloor$. The $(2\bar q+1)^{kd}$ choices of the $d$ vectors $a_{m,\pm}$ (and $a'$ if $\delta=1$) in Lemma 5.1 or Lemma 5.2 give at least $(2\bar q+1)^{kd}/C_d$ different rays. The number $C_d$ depends only on $d$.

**Status:** proved.

**Lean theorem** `CountingPolytopes.lem_rays_even` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_rays_even {n k R : ℕ} [Fact (Nat.Prime n)] (hk : 1 ≤ k) (hn : (2 * k + 1).factorial < n)
  (hR : 1 ≤ R) (hr : ↑R * PT4.Cap.th n ≤ 1 / (10 * ↑k)) (c : PT4.Dim.Ce k n) :
  (Short.Rays.Ch k R).ncard = (2 * Short.Rays.qb k R + 1) ^ (k * (2 * k)) ∧
    (∀ e ∈ Short.Rays.Ch k R,
        ∃ (w : PT4.Dim.Sp k), Short.Box.capRay R c e = {x : PT4.Dim.Sp k | ∃ (r : ℝ), 0 < r ∧ x = r • w}) ∧
      ↑(2 * Short.Rays.qb k R + 1) ^ (k * (2 * k)) / ↑(Short.Rays.Cd (2 * k)) ≤
        ↑((fun (e : PT4.Dim.Of k) ↦ Short.Box.capRay R c e) '' Short.Rays.Ch k R).ncard
```

```text
'CountingPolytopes.lem_rays_even' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Fact (Nat.Prime n)` (instance)
  - `1 ≤ k` (named `hk`)
  - `(2 * k + 1).factorial < n` (named `hn`)
  - `1 ≤ R` (named `hR`)
  - `↑R * PT4.Cap.th n ≤ 1 / (10 * ↑k)` (named `hr`)

**Lean theorem** `CountingPolytopes.lem_rays_odd` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_rays_odd {n k R : ℕ} [Fact (Nat.Prime n)] (hk : 1 ≤ k) (hn : (2 * k + 2).factorial < n)
  (hR : 1 ≤ R) (hr : ↑R * PT4.Cap.th n ≤ 1 / (10 * ↑k)) (c : PT4.Dim.Ce k n) :
  (Short.Rays.ChO k R).ncard = (2 * Short.Rays.qb k R + 1) ^ (k * (2 * k + 1)) ∧
    (∀ e ∈ Short.Rays.ChO k R,
        ∃ (w : PT4.Dim.Sp k × ℝ),
          Short.Box.capRayO R c e.1 e.2 = {x : PT4.Dim.Sp k × ℝ | ∃ (r : ℝ), 0 < r ∧ x = r • w}) ∧
      ↑(2 * Short.Rays.qb k R + 1) ^ (k * (2 * k + 1)) / ↑(Short.Rays.Cd (2 * k + 1)) ≤
        ↑((fun (e : PT4.Dim.Of k × (Fin k → ℤ)) ↦ Short.Box.capRayO R c e.1 e.2) '' Short.Rays.ChO k R).ncard
```

```text
'CountingPolytopes.lem_rays_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Fact (Nat.Prime n)` (instance)
  - `1 ≤ k` (named `hk`)
  - `(2 * k + 2).factorial < n` (named `hn`)
  - `1 ≤ R` (named `hR`)
  - `↑R * PT4.Cap.th n ≤ 1 / (10 * ↑k)` (named `hr`)

**Definitions of the project:** [`PT4.Cap.th`](VERIFY.md#def-pt4-cap-th), [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce), [`PT4.Dim.Of`](#def-pt4-dim-of), [`Short.Rays.Ch`](#def-short-rays-ch), [`Short.Rays.qb`](#def-short-rays-qb), [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`Short.Box.capRay`](#def-short-box-capray), [`Short.Rays.Cd`](#def-short-rays-cd), [`Short.Rays.ChO`](#def-short-rays-cho), [`Short.Box.capRayO`](#def-short-box-caprayo).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- The three parts of the conclusion: the number of the choices is `(2q̄+1)^(kd)`; each choice gives a ray; the number of the different rays of all choices is at least `(2q̄+1)^(kd) / C_d`, as an inequality
  of real numbers.
- `Ch k R` and `ChO k R` are the sets of the choices for even and for odd `d`, `qb k R` is `q̄ = ⌊ηR⌋`, and `capRay` and `capRayO` are the rays of Lemmas 5.1 and 5.2, as sets of vectors.
- `C_d` is the explicit number `Cd d`, a function of `d` only. It is smaller than the number in the printed proof, because Lean counts the cells without their signs.
- Lean allows `k = 1`.
- The proof is in `ShortProofs/RaysInBox.lean`. It takes the step "few cells on one ray" from the library.

Reader verdicts:

- `CountingPolytopes.lem_rays_even`: SAME, Lemma 5.4, even d: The number of choices, each choice gives one ray, and the lower bound for the number of different rays with a constant that depends only on d. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.lem_rays_odd`: SAME, Lemma 5.4, odd d: The same for odd d, with the additional vector a'. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

### 5.5, lemma

**Informal statement** (printed text):

> Let $R\theta\le1/(10k)$ and $M\le\lfloor L/(3R)\rfloor^k$. If $\delta=1$, let also $R\ge2$ and $M\ge2$. We take $M$ of these boxes. For $\delta=0$ we choose a vector as in Lemma 5.1 in each box. For $\delta=1$ we take the linking caps $b_c$ in the first two boxes $Q(c)$ and choose a vector as in Lemma 5.2 in each other box. These $M$ vectors are admissible.

**Status:** proved.

**Lean theorem** `CountingPolytopes.lem_families_even` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_families_even {n m : ℕ} [NeZero n] (hn : 200 ≤ n) {R : ℕ} (hR : 1 ≤ R)
  (hr : ↑R * PT4.Cap.th n ≤ 1 / (10 * ↑(m + 1))) :
  ∃ (c : Fin ((n / 16 / (3 * R)) ^ (m + 1)) → PT4.Dim.Ce (m + 1) n),
    (∀ (i : Fin ((n / 16 / (3 * R)) ^ (m + 1))) (t : PT4.Dim.Ce (m + 1) n),
        Short.Box.InBox R (c i) t → Short.Fam.Om0 t) ∧
      (∀ (i j : Fin ((n / 16 / (3 * R)) ^ (m + 1))) (t : PT4.Dim.Ce (m + 1) n),
          Short.Box.InBox R (c i) t → Short.Box.InBox R (c j) t → i = j) ∧
        ∀ (M : ℕ) (σ : Fin M → Fin ((n / 16 / (3 * R)) ^ (m + 1))),
          Function.Injective σ →
            ∀ (w : Fin M → PT4.Dim.Sp (m + 1)),
              (∀ (i : Fin M), ∃ e ∈ Short.Rays.Ch (m + 1) R, w i ∈ Short.Box.capRay R (c (σ i)) e) →
                Short.Adm.AdmPE n w ∧ PT4.Dim.AdmE n w
```

```text
'CountingPolytopes.lem_families_even' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `200 ≤ n` (named `hn`)
  - `1 ≤ R` (named `hR`)
  - `↑R * PT4.Cap.th n ≤ 1 / (10 * ↑(m + 1))` (named `hr`)

**Lean theorem** `CountingPolytopes.lem_families_odd` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_families_odd {n m : ℕ} [NeZero n] (hn : 200 ≤ n) (ho : Odd n) {R : ℕ} (hR : 2 ≤ R)
  (hr : ↑R * PT4.Cap.th n ≤ 1 / (10 * ↑(m + 1))) :
  ∃ (c : Fin ((n / 16 / (3 * R)) ^ (m + 1)) → PT4.Dim.Ce (m + 1) n),
    (∀ (i : Fin ((n / 16 / (3 * R)) ^ (m + 1))) (t : PT4.Dim.Ce (m + 1) n),
        Short.Box.InBox R (c i) t → Short.Fam.Om0 t) ∧
      (∀ (i j : Fin ((n / 16 / (3 * R)) ^ (m + 1))) (t : PT4.Dim.Ce (m + 1) n),
          Short.Box.InBox R (c i) t → Short.Box.InBox R (c j) t → i = j) ∧
        ∀ (M : ℕ) (hM : 2 ≤ M) (σ : Fin M → Fin ((n / 16 / (3 * R)) ^ (m + 1))),
          Function.Injective σ →
            ∀ (w : Fin M → PT4.Dim.Sp (m + 1) × ℝ),
              w ⟨0, Decidable.byContradiction fun (a : ¬0 < M) ↦ CountingPolytopes.lem_families_odd._proof_1 M hM a⟩ =
                  Short.Link.cap
                    (c
                      (σ
                        ⟨0,
                          Decidable.byContradiction fun (a : ¬0 < M) ↦
                            CountingPolytopes.lem_families_odd._proof_1 M hM a⟩)) →
                w
                      ⟨1,
                        Decidable.byContradiction fun (a : ¬1 < M) ↦
                          CountingPolytopes.lem_families_odd._proof_2 M hM a⟩ =
                    Short.Link.cap
                      (c
                        (σ
                          ⟨1,
                            Decidable.byContradiction fun (a : ¬1 < M) ↦
                              CountingPolytopes.lem_families_odd._proof_2 M hM a⟩)) →
                  (∀ (i : Fin M),
                      2 ≤ ↑i → ∃ e ∈ Short.Rays.ChO (m + 1) R, w i ∈ Short.Box.capRayO R (c (σ i)) e.1 e.2) →
                    Short.Adm.AdmPO n w ∧ PT4.Dim.AdmO n w
```

```text
'CountingPolytopes.lem_families_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `200 ≤ n` (named `hn`)
  - `Odd n` (named `ho`)
  - `2 ≤ R` (named `hR`)
  - `↑R * PT4.Cap.th n ≤ 1 / (10 * ↑(m + 1))` (named `hr`)

**Definitions of the project:** [`PT4.Cap.th`](VERIFY.md#def-pt4-cap-th), [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce), [`Short.Box.InBox`](#def-short-box-inbox), [`Short.Fam.Om0`](#def-short-fam-om0), [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`PT4.Dim.Of`](#def-pt4-dim-of), [`Short.Rays.Ch`](#def-short-rays-ch), [`Short.Box.capRay`](#def-short-box-capray), [`Short.Adm.AdmPE`](#def-short-adm-admpe), [`PT4.Dim.AdmE`](VERIFY.md#def-pt4-dim-adme), [`Short.Link.cap`](#def-short-link-cap), [`Short.Rays.ChO`](#def-short-rays-cho), [`Short.Box.capRayO`](#def-short-box-caprayo), [`Short.Adm.AdmPO`](#def-short-adm-admpo), [`PT4.Dim.AdmO`](VERIFY.md#def-pt4-dim-admo).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `n / 16` is `L`, and `Om0` is the printed set `Ω₀`. The paper fixes `⌊L/(3R)⌋^k` disjoint boxes in `Ω₀`. Lean says that such boxes exist, and it proves the lemma for each choice of `M` of them. The
  choice is the injective map `σ`; it exists exactly if `M ≤ ⌊L/(3R)⌋^k`.
- The vector is chosen separately in each box. For odd `d` the first two boxes have the numbers 0 and 1, and `Short.Link.cap c` is the linking cap `b_c`.
- The conclusion is Definition 3.2 in the printed form (`AdmPE`, `AdmPO`) and in the kernel form (`AdmE`, `AdmO`).
- The paper has `n` prime. Lean uses only `n ≥ 200`, and for odd `d` that `n` is odd. Lean allows `k = 1` for even and for odd `d`.
- The proof is in `ShortProofs/BoxFamilies.lean`; it follows the printed proof.

Reader verdicts:

- `CountingPolytopes.lem_families_even`: SAME, Lemma 5.5, even d: The disjoint boxes are fixed first; then each choice of M of them and of a ray in each gives admissible vectors. It does not need that n is a prime number. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.lem_families_odd`: SAME, Lemma 5.5, odd d: The same for odd d with R >= 2, M >= 2 and the linking caps in the first two boxes. It needs only that n is odd. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

### 5.6, proposition

**Informal statement** (printed text):

> (a) Each combinatorial type of $d$-polytopes with $N$ vertices has at least $N!/N^d$ labelled types.
>
> (b) Let $d\ge4$ and $\varepsilon>0$. For all sufficiently large $N$ there are at least
> \[
> N^{(d(\lfloor d/2\rfloor-1)+1-\varepsilon)N}
> \]
> labelled types of projectively unique $d$-polytopes with $N$ vertices.
>
> (c) Let $d\ge1$ and $\varepsilon>0$. For all sufficiently large $N$ there are at most $N^{(d^2-1+\varepsilon)N}$ combinatorial types of $d$-polytopes with $N$ vertices.

**Status:** proved relative to a cited hypothesis.

**Assumption of this entry** (from `CLAIMS.tsv`): (a) and (b): none; (c), types_upper: Alon 1986, The number of polytopes, configurations and real matroids, Theorem 5.1

**Lean theorem** `CountingPolytopes.Labelled.labelled_of_type` (file `CountingPolytopes/Remarks/LabelledTypes.lean`):

```lean
theorem CountingPolytopes.Labelled.labelled_of_type {N d : ℕ} {v : Fin N → Fin d → ℝ} (hv : PU6.IsPolytope v) :
  ↑N.factorial / ↑N ^ d ≤
    ↑(Nat.card (CountingPolytopes.Labelled.LabelledTypes d N fun (w : Fin N → Fin d → ℝ) ↦ PU6.CombEquiv v w))
```

```text
'CountingPolytopes.Labelled.labelled_of_type' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none** for this theorem. The assumption of this entry concerns another theorem of the entry.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)

**Lean theorem** `CountingPolytopes.Labelled.labelled_lower` (file `CountingPolytopes/Remarks/LabelledTypes.lean`):

```lean
theorem CountingPolytopes.Labelled.labelled_lower (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ↑N ^ ((↑d * (↑(d / 2) - 1) + 1 - ε) * ↑N) ≤
          ↑(Nat.card (CountingPolytopes.Labelled.LabelledTypes d N PU6.ProjectivelyUnique))
```

```text
'CountingPolytopes.Labelled.labelled_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none** for this theorem. The assumption of this entry concerns another theorem of the entry.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)

**Lean theorem** `CountingPolytopes.Labelled.types_upper` (file `CountingPolytopes/Remarks/LabelledTypes.lean`):

```lean
theorem CountingPolytopes.Labelled.types_upper (d : ℕ)
  (alon :
    ∀ (ε : ℝ),
      0 < ε →
        ∃ (N0 : ℕ),
          ∀ (N : ℕ),
            N0 ≤ N →
              ↑(Nat.card (CountingPolytopes.Labelled.LabelledTypes d N fun (x : Fin N → Fin d → ℝ) ↦ True)) ≤
                ↑N ^ ((↑d ^ 2 + ε) * ↑N))
  (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ↑(Nat.card (CountingPolytopes.Labelled.Types d N fun (x : Fin N → Fin d → ℝ) ↦ True)) ≤
          ↑N ^ ((↑d ^ 2 - 1 + ε) * ↑N)
```

```text
'CountingPolytopes.Labelled.types_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `alon : ∀ (ε : ℝ), 0 < ε → ∃ (N0 : ℕ), ∀ (N : ℕ), N0 ≤ N → ↑(Nat.card (CountingPolytopes.Labelled.LabelledTypes d N fun (x : Fin N → Fin d → ℝ) ↦ True)) ≤ ↑N ^ ((↑d ^ 2 + ε) * ↑N)`. Source: N. Alon, The number of polytopes, configurations and real matroids, Mathematika 33 (1986), Theorem 5.1, in the form in which the paper cites it: for each fixed `d` and each `ε > 0` there are at most `N^((d² + ε)N)` labelled types of `d`-polytopes with `N` vertices, for all large `N`.
- Conditions of the statement itself:
  - `0 < ε` (named `hε`)

**Lean theorem** `CountingPolytopes.Labelled.card_aut_le` (file `CountingPolytopes/Remarks/LabelledTypes.lean`):

```lean
theorem CountingPolytopes.Labelled.card_aut_le {N d : ℕ} {v : Fin N → Fin d → ℝ} (hv : PU6.IsPolytope v) :
  Nat.card { σ : Equiv.Perm (Fin N) // PU6.IsCombIso v v σ } ≤ N ^ d
```

```text
'CountingPolytopes.Labelled.card_aut_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none** for this theorem. The assumption of this entry concerns another theorem of the entry.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`CountingPolytopes.Labelled.LabelledTypes`](VERIFY.md#def-countingpolytopes-labelled-labelledtypes), [`PU6.CombEquiv`](VERIFY.md#def-pu6-combequiv), [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique), [`CountingPolytopes.Labelled.Types`](VERIFY.md#def-countingpolytopes-labelled-types), [`PU6.IsCombIso`](VERIFY.md#def-pu6-iscombiso).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

Printed display (1.2): "$u(d,N)$ is the number of types of projectively unique $d$-polytopes with $N$ vertices." "For each $d\ge4$, each $\varepsilon>0$ and all large $N$ we have $N^{(d(\lfloor d/2\rfloor-1)-\varepsilon)N} \le u(d,N) \le N^{(d^2-1+\varepsilon)N}$, where the second inequality uses [Al, Theorem 5.1]."
* LabelledTypes d N P : the sets of the vertex sets of the faces of the d-polytopes with the vertices v 0, ..., v (N-1) and the property P. So two polytopes have the same labelled type exactly if the identity of the labels is an isomorphism of the face lattices. Types d N P : the classes of these polytopes up to combinatorial equivalence. Both are finite, so `Nat.card` is the true number.
* card_aut_le : a d-polytope with N vertices has at most N^d combinatorial automorphisms.
* labelled_of_type : part (a). The labelled types of the type of v are those of the polytopes that are combinatorially equivalent to v.
* labelled_lower : part (b), with no hypothesis.
* types_upper : part (c). The hypothesis `alon` is N. Alon, The number of polytopes, configurations and real matroids (1986), Theorem 5.1, as the paper cites it: "the number of labelled types is at most $N^{(d^2+\varepsilon)N}$ for each $\varepsilon>0$ and all large $N$".
* unique_types_upper : the same bound for u(d, N), with the same hypothesis. With Theorem 1.1 it is display (1.2) with d² - 1 in the place of d².
Differences from the text: (1) The library counts a labelled type by its set of faces. (2) `alon` is assumed only for the given d. (3) In the proof the d vertices come from successive quotients by rays, not from a complete flag that is chosen first.

Reader verdicts:

- `CountingPolytopes.Labelled.labelled_of_type`: SAME, Proposition 5.6 (a): Every d-polytope with N vertices, no hypothesis; at least N!/N^d labelled face systems are realized by polytopes of its type. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.Labelled.labelled_lower`: SAME, Proposition 5.6 (b): The same exponent, labelled projectively unique types, the bound on N after epsilon; d >= 4 is the printed range. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.Labelled.types_upper`: SAME, Proposition 5.6 (c): The same exponent, all unlabelled types; conditional on the hypothesis `alon`, which is word for word the bound of Alon (Theorem 5.1) as the paper cites it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.Labelled.card_aut_le`: SAME, the step |Aut| <= N^d in the proof of Proposition 5.6 (a): For all N and d, at most N^d permutations of the labels keep the faces. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

### 5.7, theorem

**Informal statement** (printed text):

> Let $d\ge4$ and $\varepsilon>0$. There is a number $c>0$ with the following property. For all sufficiently large $N$ there is a prime number $n\ge cN$ such that at least $N^{(d(\lfloor d/2\rfloor-1)-\varepsilon)N}$ combinatorial types of projectively unique $d$-polytopes with exactly $N$ vertices satisfy:
>
> (a) the least field of the type is $\mathbb Q\bigl(\cos\frac{2\pi}n\bigr)$, and this field has degree $\frac{n-1}2$ over $\mathbb Q$;
>
> (b) no polytope of the type has all its vertices on a sphere.

**Status:** proved.

**Lean theorem** `CountingPolytopes.OneLeast.count_one_field` (file `CountingPolytopes/Remarks/OneLeastField.lean`):

```lean
theorem CountingPolytopes.OneLeast.count_one_field (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (c : ℝ),
    0 < c ∧
      ∃ (N0 : ℕ),
        ∀ (N : ℕ),
          N0 ≤ N →
            ∃ (n : ℕ),
              Nat.Prime n ∧
                c * ↑N ≤ ↑n ∧
                  2 * Module.finrank ℚ ↥ℚ⟮Real.cos (2 * Real.pi / ↑n)⟯ + 1 = n ∧
                    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
                      ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑K ∧
                        (∀ (t : Fin K), PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧
                          (∀ (t t' : Fin K), t ≠ t' → ¬PU6.CombEquiv (v t) (v t')) ∧
                            ∀ (t : Fin K),
                              CountingPolytopes.HubField.IsLeastField (v t) ℚ⟮Real.cos (2 * Real.pi / ↑n)⟯ ∧
                                ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ),
                                  PU6.IsPolytope w →
                                    PU6.CombEquiv (v t) w →
                                      ∀ (z : Fin d → ℝ) (R : ℝ), ¬∀ (i : κ), ∑ j : Fin d, (w i j - z j) ^ 2 = R
```

```text
'CountingPolytopes.OneLeast.count_one_field' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)

**Lean theorem** `CountingPolytopes.CountLaws.count_large_fields` (file `CountingPolytopes/Remarks/CountLaws.lean`):

```lean
theorem CountingPolytopes.CountLaws.count_large_fields (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (c : ℝ),
    0 < c ∧
      ∃ (N0 : ℕ),
        ∀ (N : ℕ),
          N0 ≤ N →
            ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
              ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑K ∧
                (∀ (t : Fin K), PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧
                  (∀ (t t' : Fin K), t ≠ t' → ¬PU6.CombEquiv (v t) (v t')) ∧
                    ∀ (t : Fin K) (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ),
                      PU6.IsPolytope w →
                        PU6.CombEquiv (v t) w →
                          (∀ (z : Fin d → ℝ) (R : ℝ), ¬∀ (i : κ), ∑ j : Fin d, (w i j - z j) ^ 2 = R) ∧
                            ∀ (L : IntermediateField ℚ ℝ) [FiniteDimensional ℚ ↥L],
                              (∀ (i : κ) (j : Fin d), w i j ∈ L) → c * ↑N ≤ ↑(Module.finrank ℚ ↥L)
```

```text
'CountingPolytopes.CountLaws.count_large_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique), [`PU6.CombEquiv`](VERIFY.md#def-pu6-combequiv), [`CountingPolytopes.HubField.IsLeastField`](VERIFY.md#def-countingpolytopes-hubfield-isleastfield).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

* count_one_field : the theorem. The types are given as a list of `K` polytopes, no two of them combinatorially equivalent, with `K` at least the printed number. The degree `f` is stated as `2 f + 1 = n`. `IsLeastField v K` is the definition of Section 2: for each subfield `L` of `ℝ`, some polytope of the type has all vertex coordinates in `L` if and only if `K ⊆ L`. No published result is assumed.
* For the vectors in boxes the Lean proof applies an `L`-linear projection of `ℝ` onto `L` to the coordinates. The print takes each vertex as the common kernel of the valid forms (Lemma 3.4), whose coefficients are in `L`. For odd `d` Lean divides by another positive form of the same kind.
* count_large_fields : an earlier form of (a): each number field `L ⊂ ℝ` that contains all vertex coordinates of a polytope of one of the types has degree at least `cN` over `ℚ`. It follows from the printed (a), with another `c`. The entry on the slack ideals uses this form.

Reader verdicts:

- `CountingPolytopes.OneLeast.count_one_field`: SAME, Theorem 5.7: c depends on d and epsilon, as printed; both (a) and (b) are there. The Lean statement was read without its proof and compared with the printed text.
- `CountingPolytopes.CountLaws.count_large_fields`: SAME, Theorem 5.7: c is chosen after d and epsilon and before N; the count, the degree >= cN and "not on a sphere" hold for every equivalent polytope. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

The verdict on `count_large_fields` is older: it compares with an earlier printed text, in which (a) was the lower bound for the degree. No reader repeated it.

### Section 5.7, text of the section: rational coordinates and slack ideals of the types of Theorem 5.7

**Informal statement** (printed text):

> More generally, each number field $L\subset\mathbb R$ that contains all vertex coordinates of a polytope of these types has degree at least $\frac{n-1}2$, so at least $\frac c3N$. The slack ideals of these types are not toric, by [GMTW, Corollary 5.1].

**Status:** proved.

**Lean theorem** `CountingPolytopes.ToricRational.not_toric_of_degree` (file `CountingPolytopes/Remarks/ToricRational.lean`):

```lean
theorem CountingPolytopes.ToricRational.not_toric_of_degree {d N : ℕ} {v : Fin N → Fin d → ℝ} (hv : PU6.IsPolytope v)
  (hu : PU6.ProjectivelyUnique v) {c : ℝ} (hc : 0 < c) (hN : 1 / c < ↑N)
  (h :
    ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ),
      PU6.IsPolytope w →
        PU6.CombEquiv v w →
          ∀ (L : IntermediateField ℚ ℝ) [FiniteDimensional ℚ ↥L],
            (∀ (i : κ) (j : Fin d), w i j ∈ L) → c * ↑N ≤ ↑(Module.finrank ℚ ↥L)) :
  ¬PL.F2.IsToric (PL.F2.slackIdeal v)
```

```text
'CountingPolytopes.ToricRational.not_toric_of_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `PU6.ProjectivelyUnique v` (named `hu`)
  - `0 < c` (named `hc`)
  - `1 / c < ↑N` (named `hN`)
  - `∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ), PU6.IsPolytope w → PU6.CombEquiv v w → ∀ (L : IntermediateField ℚ ℝ) [FiniteDimensional ℚ ↥L], (∀ (i : κ) (j : Fin d), w i j ∈ L) → c * ↑N ≤ ↑(Module.finrank ℚ ↥L)` (named `h`)

**Lean theorem** `CountingPolytopes.ToricRational.rational_of_toric` (file `CountingPolytopes/Remarks/ToricRational.lean`):

```lean
theorem CountingPolytopes.ToricRational.rational_of_toric {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ}
  (hv : PU6.IsPolytope v) (hu : PU6.ProjectivelyUnique v) (hT : PL.F2.IsToric (PL.F2.slackIdeal v)) :
  ∃ (w : ι → Fin d → ℚ),
    (PU6.IsPolytope fun (i : ι) (k : Fin d) ↦ ↑(w i k)) ∧
      (PU6.CombEquiv v fun (i : ι) (k : Fin d) ↦ ↑(w i k)) ∧
        PU6.IsProjIso v (fun (i : ι) (k : Fin d) ↦ ↑(w i k)) (Equiv.refl ι)
```

```text
'CountingPolytopes.ToricRational.rational_of_toric' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `PU6.ProjectivelyUnique v` (named `hu`)
  - `PL.F2.IsToric (PL.F2.slackIdeal v)` (named `hT`)

**Lean theorem** `CountingPolytopes.SlackLargeFields.large_types_not_toric` (file `CountingPolytopes/Remarks/SlackLargeFields.lean`):

```lean
theorem CountingPolytopes.SlackLargeFields.large_types_not_toric (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (c : ℝ),
    0 < c ∧
      ∃ (N0 : ℕ),
        ∀ (N : ℕ),
          N0 ≤ N →
            ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
              ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑K ∧
                (∀ (t : Fin K), PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧
                  (∀ (t t' : Fin K), t ≠ t' → ¬PU6.CombEquiv (v t) (v t')) ∧
                    (1 / c < ↑N →
                      ∀ (t : Fin K),
                        (∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℚ),
                            (PU6.IsPolytope fun (i : κ) (k : Fin d) ↦ ↑(w i k)) →
                              ¬PU6.CombEquiv (v t) fun (i : κ) (k : Fin d) ↦ ↑(w i k)) ∧
                          ¬PL.F2.IsToric (PL.F2.slackIdeal (v t)))
```

```text
'CountingPolytopes.SlackLargeFields.large_types_not_toric' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)

**Lean theorem** `CountingPolytopes.LargeFieldTypes.large_field_types` (file `CountingPolytopes/Remarks/LargeFieldTypes.lean`):

```lean
theorem CountingPolytopes.LargeFieldTypes.large_field_types (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (c : ℝ),
    0 < c ∧
      ∃ (N0 : ℕ),
        ∀ (N : ℕ),
          N0 ≤ N →
            ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
              ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑K ∧
                (∀ (t : Fin K), PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧
                  (∀ (t t' : Fin K), t ≠ t' → ¬PU6.CombEquiv (v t) (v t')) ∧
                    ∀ (t : Fin K) (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ),
                      PU6.IsPolytope w →
                        PU6.CombEquiv (v t) w →
                          (∀ (L : IntermediateField ℚ ℝ) [FiniteDimensional ℚ ↥L],
                              (∀ (i : κ) (j : Fin d), w i j ∈ L) → c * ↑N ≤ ↑(Module.finrank ℚ ↥L)) ∧
                            (∀ (z : Fin d → ℝ) (R : ℝ), ¬∀ (i : κ), ∑ j : Fin d, (w i j - z j) ^ 2 = R) ∧
                              (1 / c < ↑N →
                                (¬∀ (i : κ) (j : Fin d), ∃ (q : ℚ), w i j = ↑q) ∧ ¬PL.F2.IsToric (PL.F2.slackIdeal w))
```

```text
'CountingPolytopes.LargeFieldTypes.large_field_types' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique), [`PU6.CombEquiv`](VERIFY.md#def-pu6-combequiv), [`PL.F2.IsToric`](#def-pl-f2-istoric), [`PL.F2.NI`](#def-pl-f2-ni), [`PL.F2.slackIdeal`](#def-pl-f2-slackideal), [`PU6.IsProjIso`](VERIFY.md#def-pu6-isprojiso).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

`not_toric_of_degree`: if each combinatorially equivalent polytope with coordinates in a number field `L` has `c N ≤ [L:ℚ]`, which is the earlier form of part (a) of Theorem 5.7 (see the entry on this theorem), and `N > 1/c`, then the slack ideal is not toric. `rational_of_toric` is the step for which the paper cites [GMTW]; it is proved for projectively unique polytopes and is not a hypothesis. `large_types_not_toric` gives, for large `N`, a family of the size of Theorem 5.7 without rational coordinates and without toric slack ideals.

`large_field_types` (file `Remarks/LargeFieldTypes.lean`) has the earlier form of Theorem 5.7 and both sentences for one family of types and one number `c`. In this form (a) is only the lower bound `c N ≤ [L:ℚ]`; the prime number `n`, the least field and its degree are in `CountingPolytopes.OneLeast.count_one_field`. The theorem has, for each polytope that is combinatorially equivalent to one of the family, this lower bound, part (b), and, if `N > 1/c`, "not all coordinates are rational" and "the slack ideal is not toric". The condition `N > 1/c` holds for all sufficiently large `N`. The corollary that the paper cites is not a hypothesis. The first printed sentence is `count_large_fields` of the entry on Theorem 5.7, with some constant in the place of `c/3`.

Reader verdicts:

- `CountingPolytopes.ToricRational.not_toric_of_degree`: SAME, after Theorem 5.7, the slack ideals are not toric: Its hypotheses are projective uniqueness, part (a) with the same c, and N > 1/c. The printed sentence on rational coordinates is not a conclusion. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.ToricRational.rational_of_toric`: WEAKER, Sections 9 and 5, the cited step from a toric slack ideal to rational coordinates: Missing: polytopes that are not projectively unique. It is enough for both uses in the paper. `CountingPolytopes.SlackIdealsNotToric.slack_not_toric` and `CountingPolytopes.LargeFieldTypes.large_field_types` are the two uses. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SlackLargeFields.large_types_not_toric`: WEAKER, after Theorem 5.7: Missing: that its types are those of Theorem 5.7. It gives a family of the same size with both conclusions, but without part (a) and part (b), so its c is not tied to the printed one. `LargeFieldTypes.large_field_types` has all of this for one family. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.LargeFieldTypes.large_field_types`: SAME, Theorem 5.7 and the two sentences after its proof: c depends on d and epsilon only and comes before N; the count, exactly N vertices, uniqueness, inequivalence, (a), (b), and for N > 1/c no rational coordinates and a slack ideal that is not toric. "Toric" is the definition of the cited paper. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

The verdicts on `not_toric_of_degree`, `large_types_not_toric` and `large_field_types` are older: they compare with an earlier printed text, in which part (a) of Theorem 5.7 was the lower bound for the degree. No reader repeated them.

### 5.9, addition after the theorem: one least field

**Informal statement** (printed text):

> [...] there is a constant $c'>0$ that depends only on $d$ such that for all sufficiently large $N$ there is a prime number $n\ge N/(c'\log N)$ with the following property. The bound of Theorem 5.9 holds for the number of the types of projectively unique $d$-polytopes with exactly $N$ vertices that have two further properties. They have the least field $\mathbb Q(\cos\frac{2\pi}n)$, of degree $\frac{n-1}2$ over $\mathbb Q$, and they have no realization with all vertices on a sphere.

**Status:** proved.

**Lean theorem** `CountingPolytopes.OneLeast.second_one_field` (file `CountingPolytopes/Remarks/OneLeastField.lean`):

```lean
theorem CountingPolytopes.OneLeast.second_one_field (d : ℕ) (hd : 4 ≤ d) :
  ∃ (c : ℝ) (c' : ℝ),
    0 < c' ∧
      ∃ (N0 : ℕ),
        ∀ (N : ℕ),
          N0 ≤ N →
            ∃ (n : ℕ),
              Nat.Prime n ∧
                ↑N / (c' * Real.log ↑N) ≤ ↑n ∧
                  2 * Module.finrank ℚ ↥ℚ⟮Real.cos (2 * Real.pi / ↑n)⟯ + 1 = n ∧
                    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
                      Real.exp
                            (↑d * (↑(d / 2) - 1) * ↑N * Real.log ↑N - ↑d * ↑(d / 2) * ↑N * Real.log (Real.log ↑N) -
                              c * ↑N) ≤
                          ↑K ∧
                        (∀ (t : Fin K), PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧
                          (∀ (t t' : Fin K), t ≠ t' → ¬PU6.CombEquiv (v t) (v t')) ∧
                            ∀ (t : Fin K),
                              CountingPolytopes.HubField.IsLeastField (v t) ℚ⟮Real.cos (2 * Real.pi / ↑n)⟯ ∧
                                ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ),
                                  PU6.IsPolytope w →
                                    PU6.CombEquiv (v t) w →
                                      ∀ (z : Fin d → ℝ) (R : ℝ), ¬∀ (i : κ), ∑ j : Fin d, (w i j - z j) ^ 2 = R
```

```text
'CountingPolytopes.OneLeast.second_one_field' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique), [`PU6.CombEquiv`](VERIFY.md#def-pu6-combequiv), [`CountingPolytopes.HubField.IsLeastField`](VERIFY.md#def-countingpolytopes-hubfield-isleastfield).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

* The constant `c` of the bound is a new constant for this family; Lean does not say that it is the `c` of Theorem 5.9. Both constants depend only on `d`. No published result is assumed.

Reader verdicts:

- `CountingPolytopes.OneLeast.second_one_field`: SAME, the text after Theorem 5.9. The Lean statement was read without its proof and compared with the printed text.

### Section 5.10, text of the section: the largest order of the number of facets

**Informal statement** (printed text):

> By the Upper Bound Theorem a $d$-polytope with $N$ vertices has at most a constant times $N^{\lfloor d/2\rfloor}$ facets, where the constant depends only on $d$. The next proposition shows that very many projectively unique polytopes reach this order.

**Status:** proved.

**Lean theorem** `CountingPolytopes.FacetBound.facets_order` (file `CountingPolytopes/Remarks/FacetBound.lean`):

```lean
theorem CountingPolytopes.FacetBound.facets_order (d : ℕ) :
  ∃ (c : ℕ),
    ∀ (N : ℕ) (v : Fin N → Fin d → ℝ),
      PU6.IsPolytope v → Nat.card { Z : Set (Fin N) // PT4Fin.IsFacet v Z } ≤ c * N ^ (d / 2)
```

```text
'CountingPolytopes.FacetBound.facets_order' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.FacetBound.facets_le` (file `CountingPolytopes/Remarks/FacetBound.lean`):

```lean
theorem CountingPolytopes.FacetBound.facets_le {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ} (hv : PU6.IsPolytope v) :
  Nat.card { Z : Set ι // PT4Fin.IsFacet v Z } ≤ 2 * ∑ j ∈ Finset.range (d / 2 + 1), (Fintype.card ι).choose j
```

```text
'CountingPolytopes.FacetBound.facets_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`PT4Fin.IsFacet`](#def-pt4fin-isfacet).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

`facets_order`: the first sentence, with the constant `2^(⌊d/2⌋+1)`. `facets_le`: at most `2 ∑_(j ≤ ⌊d/2⌋) C(N, j)` facets. Both have a proof of their own; the Upper Bound Theorem, which gives the exact maximum, is not stated and not used. The second sentence is Proposition 5.10.

Reader verdicts:

- `CountingPolytopes.FacetBound.facets_order`: SAME, Section 5.10, the first sentence: The constant depends only on d. That the order is reached is not stated. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.FacetBound.facets_le`: STRONGER, Section 5.10, the first sentence: An explicit bound, 2 times the sum of C(N,j) for j <= floor(d/2). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

<a id="facet-version"></a>

### Section 5.10, text of the section: the dual, and Theorems 1.1 and 1.2 for facets

**Informal statement** (printed text):

> The dual of a projectively unique polytope is projectively unique [McMullen, Theorem 3.3]. So Theorem 1.1, and also Theorem 1.2, which is proved in Sections 7 to 9, are true with the number of facets in the place of the number of vertices.

**To be checked** for the revised bound in `theorem_1_2_facets`.

**Lean theorem** `CountingPolytopes.Duals.dual_unique` (file `CountingPolytopes/Remarks/Duals.lean`):

```lean
theorem CountingPolytopes.Duals.dual_unique {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ} {v : ι → Fin d → ℝ}
  {w : κ → Fin d → ℝ} (hv : PU6.IsPolytope v) (hu : PU6.ProjectivelyUnique v) (hw : PU6.IsPolytope w)
  (h : CountingPolytopes.Duals.IsDual v w) : PU6.ProjectivelyUnique w
```

```text
'CountingPolytopes.Duals.dual_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `PU6.ProjectivelyUnique v` (named `hu`)
  - `PU6.IsPolytope w` (named `hw`)
  - `CountingPolytopes.Duals.IsDual v w` (named `h`)

**Lean theorem** `CountingPolytopes.Duals.exists_dual` (file `CountingPolytopes/Remarks/Duals.lean`):

```lean
theorem CountingPolytopes.Duals.exists_dual {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : PU6.IsPolytope v) :
  ∃ (w : Fin (CountingPolytopes.Duals.facetNumber v) → Fin d → ℝ),
    PU6.IsPolytope w ∧ CountingPolytopes.Duals.IsDual v w ∧ CountingPolytopes.Duals.facetNumber w = Nat.card ι
```

```text
'CountingPolytopes.Duals.exists_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)

**Lean theorem** `CountingPolytopes.Duals.theorem_1_1_facets` (file `CountingPolytopes/Remarks/Duals.lean`):

```lean
theorem CountingPolytopes.Duals.theorem_1_1_facets (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ∃ (K : ℕ) (n : Fin K → ℕ) (w : (t : Fin K) → Fin (n t) → Fin d → ℝ),
          ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑K ∧
            (∀ (t : Fin K),
                PU6.IsPolytope (w t) ∧ PU6.ProjectivelyUnique (w t) ∧ CountingPolytopes.Duals.facetNumber (w t) = N) ∧
              ∀ (s t : Fin K), s ≠ t → ¬PU6.CombEquiv (w s) (w t)
```

```text
'CountingPolytopes.Duals.theorem_1_1_facets' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)

**Lean theorem** `CountingPolytopes.Duals.theorem_1_2_facets` (file `CountingPolytopes/Remarks/Duals.lean`):

```lean
theorem CountingPolytopes.Duals.theorem_1_2_facets (d : ℕ) (hd : 4 ≤ d) (N : ℕ) (hN : d + 15 ≤ N) :
  ∃ (n : ℕ) (w : Fin n → Fin d → ℝ),
    PU6.IsPolytope w ∧ PU6.ProjectivelyUnique w ∧ CountingPolytopes.Duals.facetNumber w = N
```

`CountingPolytopes.Duals.theorem_1_2_facets` uses only `propext`, `Classical.choice` and `Quot.sound` (`CountingPolytopes/AXIOMS.txt`).

- No cited theorem is assumed.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `d + 15 ≤ N` (named `hN`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique), [`CountingPolytopes.Duals.IsDual`](#def-countingpolytopes-duals-isdual), [`CountingPolytopes.Duals.facetNumber`](#def-countingpolytopes-duals-facetnumber), [`PU6.CombEquiv`](VERIFY.md#def-pu6-combequiv).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

`Faces v` is the face lattice, and `IsDual v w` says that there is an order-reversing bijection of the face lattices. `facetNumber v` counts the maximal proper faces. The theorem that the paper cites is proved here and is not a hypothesis.

For each `d ≥ 4` and `N ≥ d + 15`, apply `exists_dual` to the polytope from Theorem 1.2. Its dual is projectively unique by `dual_unique` and has exactly `N` facets, one per original vertex.

Reader verdicts:

- `CountingPolytopes.Duals.dual_unique`: SAME, Section 5.10, the first sentence of the last paragraph: Every combinatorial dual of a projectively unique d-polytope is projectively unique. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.Duals.exists_dual`: WEAKER, Section 5.10, the first sentence of the last paragraph: Missing: the projective uniqueness of the dual, which `dual_unique` gives. Given: each d-polytope has a dual, with the numbers of vertices and facets exchanged. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.Duals.theorem_1_2_facets` — WEAKER (second AI reader, 29 December 2026): the statement is the facet form of Theorem 1.2 alone. It does not state the facet form of the counting theorem or the duality of projective uniqueness in general.
- `CountingPolytopes.Duals.theorem_1_1_facets`: SAME, Section 5.10, Theorem 1.1 for facets: The same d, exponent and large N, exactly N facets, pairwise not equivalent. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

### 6.2, theorem

**Informal statement** (printed text):

> Let $d\ge4$, and let
> \[
> e=d(\lfloor d/2\rfloor-1).
> \]
> Let $F\subset\mathbb R$ be a number field, and let $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(e-\varepsilon)N}$ combinatorial types of projectively unique $d$-polytopes with exactly $N$ vertices and with the least field $F$. For $F=\mathbb Q$ each of these types has a realization with rational coordinates.

**Status:** proved.

**Lean theorem** `UniquePolytopes.Seg.every_dimension` (file `CountingPolytopes/Remarks/GivenField/OddFieldCount.lean`):

```lean
theorem UniquePolytopes.Seg.every_dimension (d : ℕ) (hd : 4 ≤ d) (F : Subfield ℝ) (hF : FiniteDimensional ℚ ↥F) (ε : ℝ)
  (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ∃ (k : ℕ) (v : Fin k → Fin N → Fin d → ℝ),
          ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑k ∧
            (∀ (t : Fin k),
                UniquePolytopes.Challenge.IsPolytope (v t) ∧
                  UniquePolytopes.Challenge.ProjectivelyUnique (v t) ∧
                    ∀ (L : Subfield ℝ), UniquePolytopes.Challenge.HasRealizationOver (v t) L ↔ F ≤ L) ∧
              ∀ (t t' : Fin k), t ≠ t' → ¬UniquePolytopes.Challenge.CombEquiv (v t) (v t')
```

```text
'UniquePolytopes.Seg.every_dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `FiniteDimensional ℚ ↥F` (named `hF`)
  - `0 < ε` (named `hε`)

**Lean theorem** `UniquePolytopes.Product.even_dimensions` (file `CountingPolytopes/Remarks/GivenField/GivenFieldCount.lean`):

```lean
theorem UniquePolytopes.Product.even_dimensions (d : ℕ) (hd : 4 ≤ d) (h2 : Even d) (F : Subfield ℝ)
  (hF : FiniteDimensional ℚ ↥F) (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ∃ (k : ℕ) (v : Fin k → Fin N → Fin d → ℝ),
          ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑k ∧
            (∀ (t : Fin k),
                UniquePolytopes.Challenge.IsPolytope (v t) ∧
                  UniquePolytopes.Challenge.ProjectivelyUnique (v t) ∧
                    ∀ (L : Subfield ℝ), UniquePolytopes.Challenge.HasRealizationOver (v t) L ↔ F ≤ L) ∧
              ∀ (t t' : Fin k), t ≠ t' → ¬UniquePolytopes.Challenge.CombEquiv (v t) (v t')
```

```text
'UniquePolytopes.Product.even_dimensions' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `Even d` (named `h2`)
  - `FiniteDimensional ℚ ↥F` (named `hF`)
  - `0 < ε` (named `hε`)

**Lean theorem** `UniquePolytopes.Seg.odd_dimensions` (file `CountingPolytopes/Remarks/GivenField/OddFieldCount.lean`):

```lean
theorem UniquePolytopes.Seg.odd_dimensions (d : ℕ) (hd : 5 ≤ d) (h2 : Odd d) (F : Subfield ℝ) (hF : FiniteDimensional ℚ ↥F)
  (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ∃ (k : ℕ) (v : Fin k → Fin N → Fin d → ℝ),
          ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑k ∧
            (∀ (t : Fin k),
                UniquePolytopes.Challenge.IsPolytope (v t) ∧
                  UniquePolytopes.Challenge.ProjectivelyUnique (v t) ∧
                    ∀ (L : Subfield ℝ), UniquePolytopes.Challenge.HasRealizationOver (v t) L ↔ F ≤ L) ∧
              ∀ (t t' : Fin k), t ≠ t' → ¬UniquePolytopes.Challenge.CombEquiv (v t) (v t')
```

```text
'UniquePolytopes.Seg.odd_dimensions' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `5 ≤ d` (named `hd`)
  - `Odd d` (named `h2`)
  - `FiniteDimensional ℚ ↥F` (named `hF`)
  - `0 < ε` (named `hε`)

**Definitions of the project:** [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique), [`UniquePolytopes.Challenge.HasRealizationOver`](VERIFY.md#def-uniquepolytopes-challenge-hasrealizationover), [`UniquePolytopes.Challenge.CombEquiv`](VERIFY.md#def-uniquepolytopes-challenge-combequiv).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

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

### 7.1, definition

**Informal statement** (printed text):

> An *incidence table* $\mathcal T$ consists of a finite set of *vertices* and a finite list of *rows*, and each row is a set of vertices. We say that a vertex is *on* a row or *off* it. A *realization* of $\mathcal T$ in $\mathbb R^{d+1}$ consists of a vector $x_v$ for each vertex $v$ and a form $h_f$ for each row $f$ such that the vectors $x_v$ span $\mathbb R^{d+1}$ and
> \[
> h_f(x_v)=0\ \text{ if $v$ is on $f$},\qquad h_f(x_v)>0\ \text{ if $v$ is off $f$.}
> \]
> The table is *separating* if for each ordered pair of different vertices $v,w$ there is a row that $v$ is on and $w$ is off. It is *rigid* if for each two realizations $(x,h)$ and $(x',h')$ in $\mathbb R^{d+1}$ there are a linear bijection $g$ and numbers $c_v>0$ with $x'_v=c_v\,g(x_v)$ for all $v$.

**Status:** definition.

**Lean definition** `Short.Table.IncidenceTable` (file `CountingPolytopes/ShortProofs/TableCriterion.lean`):

```lean
@[reducible] def Short.Table.IncidenceTable : Type → Type → Type :=
fun (V F : Type) ↦ F → Set V
```

```text
'Short.Table.IncidenceTable' does not depend on any axioms
```

**Lean definition** `Short.Table.Realization` (file `CountingPolytopes/ShortProofs/TableCriterion.lean`):

```lean
structure Short.Table.Realization {V F : Type} (T : Short.Table.IncidenceTable V F) (d : ℕ) (x : V → Fin (d + 1) → ℝ)
  (h : F → Module.Dual ℝ (Fin (d + 1) → ℝ)) : Prop
number of parameters: 6
fields:
  Short.Table.Realization.span : Submodule.span ℝ (Set.range x) = ⊤
  Short.Table.Realization.zero : ∀ (f : F), ∀ v ∈ T f, (h f) (x v) = 0
  Short.Table.Realization.pos : ∀ (f : F), ∀ v ∉ T f, 0 < (h f) (x v)
constructor:
  Short.Table.Realization.mk {V F : Type} {T : Short.Table.IncidenceTable V F} {d : ℕ} {x : V → Fin (d + 1) → ℝ}
    {h : F → Module.Dual ℝ (Fin (d + 1) → ℝ)} (span : Submodule.span ℝ (Set.range x) = ⊤)
    (zero : ∀ (f : F), ∀ v ∈ T f, (h f) (x v) = 0) (pos : ∀ (f : F), ∀ v ∉ T f, 0 < (h f) (x v)) :
    Short.Table.Realization T d x h
```

```text
'Short.Table.Realization' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Lean definition** `Short.Table.Separating` (file `CountingPolytopes/ShortProofs/TableCriterion.lean`):

```lean
def Short.Table.Separating : {V F : Type} → Short.Table.IncidenceTable V F → Prop :=
fun {V F : Type} (T : Short.Table.IncidenceTable V F) ↦ ∀ (v w : V), v ≠ w → ∃ (f : F), v ∈ T f ∧ w ∉ T f
```

```text
'Short.Table.Separating' does not depend on any axioms
```

**Lean definition** `Short.Table.Rigid` (file `CountingPolytopes/ShortProofs/TableCriterion.lean`):

```lean
def Short.Table.Rigid : {V F : Type} → Short.Table.IncidenceTable V F → ℕ → Prop :=
fun {V F : Type} (T : Short.Table.IncidenceTable V F) (d : ℕ) ↦
  ∀ (x : V → Fin (d + 1) → ℝ) (h : F → Module.Dual ℝ (Fin (d + 1) → ℝ)) (x' : V → Fin (d + 1) → ℝ)
    (h' : F → Module.Dual ℝ (Fin (d + 1) → ℝ)),
    Short.Table.Realization T d x h →
      Short.Table.Realization T d x' h' →
        ∃ (g : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] Fin (d + 1) → ℝ) (c : V → ℝ), ∀ (v : V), 0 < c v ∧ x' v = c v • g (x v)
```

```text
'Short.Table.Rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Lean theorem** `CountingPolytopes.PrintedTables.hub_table` (file `CountingPolytopes/PrintedTables.lean`):

```lean
theorem CountingPolytopes.PrintedTables.hub_table {n : ℕ} (hn : 6 ≤ n) :
  Nat.card { v : PT4.HubN.V // PT4.HubN.Ok n v } = n + 17 ∧
    Short.Table.Separating (CountingPolytopes.PrintedTables.hubTable n) ∧
      Short.Table.Rigid (CountingPolytopes.PrintedTables.hubTable n) 4 ∧
        ∃ (x : { v : PT4.HubN.V // PT4.HubN.Ok n v } → Fin (4 + 1) → ℝ) (h :
          { f : PT4.HubN.F // PT4.HubN.OkF n f } → Module.Dual ℝ (Fin (4 + 1) → ℝ)),
          Short.Table.Realization (CountingPolytopes.PrintedTables.hubTable n) 4 x h
```

```text
'CountingPolytopes.PrintedTables.hub_table' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `6 ≤ n` (named `hn`)

**Lean theorem** `CountingPolytopes.PrintedTables.table21_properties` (file `CountingPolytopes/PrintedTables.lean`):

```lean
theorem CountingPolytopes.PrintedTables.table21_properties :
  Short.Table.Separating CountingPolytopes.PrintedTables.table21 ∧
    Short.Table.Rigid CountingPolytopes.PrintedTables.table21 4 ∧
      ∃ (x : { v : ℕ // v < 21 } → Fin (4 + 1) → ℝ) (h :
        { f : ℕ // f ∈ PT4.T21.F21 } → Module.Dual ℝ (Fin (4 + 1) → ℝ)),
        Short.Table.Realization CountingPolytopes.PrintedTables.table21 4 x h
```

```text
'CountingPolytopes.PrintedTables.table21_properties' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.PrintedTables.table22_properties` (file `CountingPolytopes/PrintedTables.lean`):

```lean
theorem CountingPolytopes.PrintedTables.table22_properties :
  Short.Table.Separating CountingPolytopes.PrintedTables.table22 ∧
    Short.Table.Rigid CountingPolytopes.PrintedTables.table22 4 ∧
      ∃ (x : { v : ℕ // v < 22 } → Fin (4 + 1) → ℝ) (h :
        { f : ℕ // f ∈ PT4.T21.F22 } → Module.Dual ℝ (Fin (4 + 1) → ℝ)),
        Short.Table.Realization CountingPolytopes.PrintedTables.table22 4 x h
```

```text
'CountingPolytopes.PrintedTables.table22_properties' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`Short.Table.IncidenceTable`](VERIFY.md#def-short-table-incidencetable), [`PT4.HubN.V`](VERIFY.md#def-pt4-hubn-v), [`PT4.HubN.Ok`](VERIFY.md#def-pt4-hubn-ok), [`Short.Table.Separating`](#def-short-table-separating), [`PT4.HubN.F`](VERIFY.md#def-pt4-hubn-f), [`PT4.HubN.OkF`](VERIFY.md#def-pt4-hubn-okf), [`CountingPolytopes.PrintedTables.hubTable`](VERIFY.md#def-countingpolytopes-printedtables-hubtable), [`Short.Table.Rigid`](#def-short-table-rigid), [`Short.Table.Realization`](VERIFY.md#def-short-table-realization), [`PT4.T21.F21`](VERIFY.md#def-pt4-t21-f21), [`CountingPolytopes.PrintedTables.table21`](VERIFY.md#def-countingpolytopes-printedtables-table21), [`PT4.T21.F22`](VERIFY.md#def-pt4-t21-f22), [`CountingPolytopes.PrintedTables.table22`](VERIFY.md#def-countingpolytopes-printedtables-table22).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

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

### Section 7, text of the section: triangular patterns and the rules for spans and factors

**Informal statement** (printed text):

Printed text (Section 7, "Triangular patterns"): "Let v_1,...,v_m be vertices and f_1,...,f_m rows such that v_i is off f_i and v_j is on f_i for all j>i. Then x_{v_1},...,x_{v_m} are
independent, and h_{f_1},...,h_{f_m} are independent. [...] If only the independence of f_1,...,f_m is needed, then the last vertex v_m can be any vertex off f_m. If a vertex v is on d rows with
independent forms, then these forms determine x_v up to a factor. If d independent vertices are on a row, then they determine the form of the row up to a factor. Sometimes we know only two rows that contain v. Suppose that two rows with
independent forms contain v and d-1 vertices with independent vectors. The common kernel of the two forms contains the span of these d-1 vectors, and both have dimension d-1. So the two spaces are equal, and x_v is in the span. [...] The same statement holds with vertices and rows exchanged. In each
case a value that is known to be positive gives the sign of the factor."
Lean: `E` is a real vector space of dimension `d + 1`, `x` the vectors, `h` the forms, for each `d`. "On" is the value 0 and "off" is a value that is not 0 (in a realization it is positive, so
the Lean hypothesis is weaker). `pattern` is the first statement, `pattern_forms` the same for the pattern `f_i / v_i` (the printed "in the other direction"). `vertex_of_rows`, `row_of_vertices`,
`span_of_vertices`, `span_of_rows` are the three rules and the exchanged rule, and `factor_pos` is the sign. In `span_of_vertices` the number `d - 1` is `m` with `d = m + 1`.

**Status:** proved.

**Lean theorem** `CountingPolytopes.PatternRules.pattern` (file `CountingPolytopes/Remarks/PatternRules.lean`):

```lean
theorem CountingPolytopes.PatternRules.pattern.{u_1} {E : Type u_1} [AddCommGroup E] [_root_.Module ℝ E] {m : ℕ}
  (x : Fin m → E) (h : Fin m → Module.Dual ℝ E) (off : ∀ (i : Fin m), (h i) (x i) ≠ 0)
  (on : ∀ (i j : Fin m), i < j → (h i) (x j) = 0) : LinearIndependent ℝ x ∧ LinearIndependent ℝ h
```

```text
'CountingPolytopes.PatternRules.pattern' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `∀ (i : Fin m), (h i) (x i) ≠ 0` (named `off`)
  - `∀ (i j : Fin m), i < j → (h i) (x j) = 0` (named `on`)

**Lean theorem** `CountingPolytopes.PatternRules.pattern_forms` (file `CountingPolytopes/Remarks/PatternRules.lean`):

```lean
theorem CountingPolytopes.PatternRules.pattern_forms.{u_1} {E : Type u_1} [AddCommGroup E] [_root_.Module ℝ E] {m : ℕ}
  (x : Fin m → E) (h : Fin m → Module.Dual ℝ E) (off : ∀ (i : Fin m), (h i) (x i) ≠ 0)
  (on : ∀ (i j : Fin m), i < j → (h j) (x i) = 0) : LinearIndependent ℝ h ∧ LinearIndependent ℝ x
```

```text
'CountingPolytopes.PatternRules.pattern_forms' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `∀ (i : Fin m), (h i) (x i) ≠ 0` (named `off`)
  - `∀ (i j : Fin m), i < j → (h j) (x i) = 0` (named `on`)

**Lean theorem** `CountingPolytopes.PatternRules.vertex_of_rows` (file `CountingPolytopes/Remarks/PatternRules.lean`):

```lean
theorem CountingPolytopes.PatternRules.vertex_of_rows.{u_1} {E : Type u_1} [AddCommGroup E] [_root_.Module ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} (hd : Module.finrank ℝ E = d + 1) (h : Fin d → Module.Dual ℝ E)
  (hi : LinearIndependent ℝ h) {x y : E} (hx : x ≠ 0) (x0 : ∀ (i : Fin d), (h i) x = 0)
  (y0 : ∀ (i : Fin d), (h i) y = 0) : ∃ (c : ℝ), y = c • x
```

```text
'CountingPolytopes.PatternRules.vertex_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `FiniteDimensional ℝ E` (instance)
  - `Module.finrank ℝ E = d + 1` (named `hd`)
  - `LinearIndependent ℝ h` (named `hi`)
  - `x ≠ 0` (named `hx`)
  - `∀ (i : Fin d), (h i) x = 0` (named `x0`)
  - `∀ (i : Fin d), (h i) y = 0` (named `y0`)

**Lean theorem** `CountingPolytopes.PatternRules.row_of_vertices` (file `CountingPolytopes/Remarks/PatternRules.lean`):

```lean
theorem CountingPolytopes.PatternRules.row_of_vertices.{u_1} {E : Type u_1} [AddCommGroup E] [_root_.Module ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} (hd : Module.finrank ℝ E = d + 1) (x : Fin d → E) (xi : LinearIndependent ℝ x)
  {f g : Module.Dual ℝ E} (hf : f ≠ 0) (f0 : ∀ (i : Fin d), f (x i) = 0) (g0 : ∀ (i : Fin d), g (x i) = 0) :
  ∃ (c : ℝ), g = c • f
```

```text
'CountingPolytopes.PatternRules.row_of_vertices' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `FiniteDimensional ℝ E` (instance)
  - `Module.finrank ℝ E = d + 1` (named `hd`)
  - `LinearIndependent ℝ x` (named `xi`)
  - `f ≠ 0` (named `hf`)
  - `∀ (i : Fin d), f (x i) = 0` (named `f0`)
  - `∀ (i : Fin d), g (x i) = 0` (named `g0`)

**Lean theorem** `CountingPolytopes.PatternRules.span_of_vertices` (file `CountingPolytopes/Remarks/PatternRules.lean`):

```lean
theorem CountingPolytopes.PatternRules.span_of_vertices.{u_1} {E : Type u_1} [AddCommGroup E] [_root_.Module ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ} (hd : Module.finrank ℝ E = m + 1 + 1) {f g : Module.Dual ℝ E}
  (hi : LinearIndependent ℝ ![f, g]) (x : Fin m → E) (xi : LinearIndependent ℝ x) (f0 : ∀ (i : Fin m), f (x i) = 0)
  (g0 : ∀ (i : Fin m), g (x i) = 0) {y : E} (fy : f y = 0) (gy : g y = 0) : y ∈ Submodule.span ℝ (Set.range x)
```

```text
'CountingPolytopes.PatternRules.span_of_vertices' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `FiniteDimensional ℝ E` (instance)
  - `Module.finrank ℝ E = m + 1 + 1` (named `hd`)
  - `LinearIndependent ℝ ![f, g]` (named `hi`)
  - `LinearIndependent ℝ x` (named `xi`)
  - `∀ (i : Fin m), f (x i) = 0` (named `f0`)
  - `∀ (i : Fin m), g (x i) = 0` (named `g0`)
  - `f y = 0` (named `fy`)
  - `g y = 0` (named `gy`)

**Lean theorem** `CountingPolytopes.PatternRules.span_of_rows` (file `CountingPolytopes/Remarks/PatternRules.lean`):

```lean
theorem CountingPolytopes.PatternRules.span_of_rows.{u_1} {E : Type u_1} [AddCommGroup E] [_root_.Module ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ} (hd : Module.finrank ℝ E = m + 1 + 1) {x y : E} (hi : LinearIndependent ℝ ![x, y])
  (h : Fin m → Module.Dual ℝ E) (hh : LinearIndependent ℝ h) (x0 : ∀ (i : Fin m), (h i) x = 0)
  (y0 : ∀ (i : Fin m), (h i) y = 0) {φ : Module.Dual ℝ E} (φx : φ x = 0) (φy : φ y = 0) :
  φ ∈ Submodule.span ℝ (Set.range h)
```

```text
'CountingPolytopes.PatternRules.span_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `FiniteDimensional ℝ E` (instance)
  - `Module.finrank ℝ E = m + 1 + 1` (named `hd`)
  - `LinearIndependent ℝ ![x, y]` (named `hi`)
  - `LinearIndependent ℝ h` (named `hh`)
  - `∀ (i : Fin m), (h i) x = 0` (named `x0`)
  - `∀ (i : Fin m), (h i) y = 0` (named `y0`)
  - `φ x = 0` (named `φx`)
  - `φ y = 0` (named `φy`)

**Lean theorem** `CountingPolytopes.PatternRules.factor_pos` (file `CountingPolytopes/Remarks/PatternRules.lean`):

```lean
theorem CountingPolytopes.PatternRules.factor_pos.{u_1} {E : Type u_1} [AddCommGroup E] [_root_.Module ℝ E]
  {f : Module.Dual ℝ E} {x y : E} {c : ℝ} (e : y = c • x) (hx : 0 < f x) (hy : 0 < f y) : 0 < c
```

```text
'CountingPolytopes.PatternRules.factor_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `y = c • x` (named `e`)
  - `0 < f x` (named `hx`)
  - `0 < f y` (named `hy`)

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

Reader verdicts:

- `CountingPolytopes.PatternRules.pattern`: STRONGER, Section 7, triangular pattern v/f: Any real vector space and any vectors and forms with this zero pattern; both independence claims. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.PatternRules.pattern_forms`: STRONGER, Section 7, triangular pattern f/v: Any real vector space; both independence claims. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.PatternRules.vertex_of_rows`: SAME, Section 7, rule 1: d independent forms fix the vertex vector up to a factor. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.PatternRules.row_of_vertices`: SAME, Section 7, rule 2: d independent vertices on a row fix its form up to a factor. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.PatternRules.span_of_vertices`: SAME, Section 7, rule 3: Two independent forms, d-1 independent vertices, dimension d+1: the printed rule. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.PatternRules.span_of_rows`: SAME, Section 7, rule 3 with vertices and rows exchanged: Two independent vertices on d-1 independent rows and on one more row put that row in their span. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.PatternRules.factor_pos`: SAME, Section 7, sign of the factor: A positive value at both vectors gives a positive factor. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

### 7.2, lemma

**Informal statement** (printed text):

> Let $\mathcal T$ be separating and rigid, and let it have a realization in $\mathbb R^{d+1}$, where $d\ge1$. Then there is a projectively unique $d$-polytope with exactly as many vertices as $\mathcal T$.

**Status:** proved.

**Lean theorem** `Short.Table.lem_criterion` (file `CountingPolytopes/ShortProofs/TableCriterion.lean`):

```lean
theorem Short.Table.lem_criterion {V F : Type} [Finite V] [Finite F] (T : Short.Table.IncidenceTable V F) {d : ℕ} (hd : 1 ≤ d)
  (hs : Short.Table.Separating T) (hr : Short.Table.Rigid T d)
  (hx : ∃ (x : V → Fin (d + 1) → ℝ) (h : F → Module.Dual ℝ (Fin (d + 1) → ℝ)), Short.Table.Realization T d x h) :
  ∃ (v : Fin (Nat.card V) → Fin d → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

```text
'Short.Table.lem_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `Finite F` (instance)
  - `1 ≤ d` (named `hd`)
  - `Short.Table.Separating T` (named `hs`)
  - `Short.Table.Rigid T d` (named `hr`)
  - `∃ (x : V → Fin (d + 1) → ℝ) (h : F → Module.Dual ℝ (Fin (d + 1) → ℝ)), Short.Table.Realization T d x h` (named `hx`)

**Definitions of the project:** [`Short.Table.IncidenceTable`](VERIFY.md#def-short-table-incidencetable), [`Short.Table.Separating`](#def-short-table-separating), [`Short.Table.Rigid`](#def-short-table-rigid), [`Short.Table.Realization`](VERIFY.md#def-short-table-realization), [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- The conclusion is the printed one: a list of points of `ℝ^d`, as many as the table has vertices, which are the vertices of a projectively unique `d`-polytope.
- `Short.Table.criterion_named` in the same file says more: the vertices have the names of the vertices of the table, and the polytope is an affine chart of the given realization.
- For the tables of the paper the library makes the same argument without this lemma: `PT4.HubS.hpoly` and `PT4.HubS.hpu` for `ℋ_n`, and `PT4.T21.hpoly` and `PT4.T21.hpu` for the two finite
  tables. For the table `𝒯₂₁` the last example of `ShortProofs/SixNumbers.lean` gets Proposition 9.1 from Lemma 7.2.

Reader verdicts:

- `Short.Table.lem_criterion`: SAME, Lemma 7.2: A finite table that is separating and rigid and has a realization, d >= 1: a projectively unique d-polytope with as many vertices as the table. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

### Section 7, text of the section: the excess

**Informal statement** (printed text):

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

**Status:** proved.

**Lean theorem** `CountingPolytopes.SimplexExcess.product_hpoly_hpu` (file `CountingPolytopes/Remarks/SimplexExcess.lean`):

```lean
theorem CountingPolytopes.SimplexExcess.product_hpoly_hpu (a b : ℕ) :
  PU6.HPoly (CountingPolytopes.SimplexExcess.product a b) ∧ PU6.HPU (CountingPolytopes.SimplexExcess.product a b)
```

```text
'CountingPolytopes.SimplexExcess.product_hpoly_hpu' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.SimplexExcess.product_excess` (file `CountingPolytopes/Remarks/SimplexExcess.lean`):

```lean
theorem CountingPolytopes.SimplexExcess.product_excess (a b : ℕ) : CountingPolytopes.SimplexExcess.HasExcess (a + b) (a * b)
```

```text
'CountingPolytopes.SimplexExcess.product_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.SimplexExcess.second_hpoly_hpu` (file `CountingPolytopes/Remarks/SimplexExcess.lean`):

```lean
theorem CountingPolytopes.SimplexExcess.second_hpoly_hpu {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
  PU6.HPoly (CountingPolytopes.SimplexExcess.second a b) ∧ PU6.HPU (CountingPolytopes.SimplexExcess.second a b)
```

```text
'CountingPolytopes.SimplexExcess.second_hpoly_hpu' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `0 < a` (named `ha`)
  - `0 < b` (named `hb`)

**Lean theorem** `CountingPolytopes.SimplexExcess.second_excess` (file `CountingPolytopes/Remarks/SimplexExcess.lean`):

```lean
theorem CountingPolytopes.SimplexExcess.second_excess {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
  Fintype.card ((Fin a ⊕ Fin b) ⊕ Fin a × Fin b) = a + b + a * b ∧
    CountingPolytopes.SimplexExcess.HasExcess (a + b) (a * b - 1)
```

```text
'CountingPolytopes.SimplexExcess.second_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `0 < a` (named `ha`)
  - `0 < b` (named `hb`)

**Lean theorem** `CountingPolytopes.SimplexExcess.pyramid_excess` (file `CountingPolytopes/Remarks/SimplexExcess.lean`):

```lean
theorem CountingPolytopes.SimplexExcess.pyramid_excess {d e : ℕ} (h : CountingPolytopes.SimplexExcess.HasExcess d e) :
  CountingPolytopes.SimplexExcess.HasExcess (d + 1) e
```

```text
'CountingPolytopes.SimplexExcess.pyramid_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CountingPolytopes.SimplexExcess.HasExcess d e` (named `h`)

**Lean theorem** `CountingPolytopes.SimplexExcess.excess_1_to_12` (file `CountingPolytopes/Remarks/SimplexExcess.lean`):

```lean
theorem CountingPolytopes.SimplexExcess.excess_1_to_12 (e : ℕ) (h1 : 1 ≤ e) (h2 : e ≤ 12) :
  ∃ d ≤ 7, CountingPolytopes.SimplexExcess.HasExcess d e
```

```text
'CountingPolytopes.SimplexExcess.excess_1_to_12' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 ≤ e` (named `h1`)
  - `e ≤ 12` (named `h2`)

**Lean theorem** `CountingPolytopes.SimplexExcess.excess_0_to_83` (file `CountingPolytopes/Remarks/SimplexExcess.lean`):

```lean
theorem CountingPolytopes.SimplexExcess.excess_0_to_83 (d : ℕ) (hd : 49 ≤ d) (e : ℕ) (_he : e ≤ 83) :
  CountingPolytopes.SimplexExcess.HasExcess d e
```

```text
'CountingPolytopes.SimplexExcess.excess_0_to_83' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `49 ≤ d` (named `hd`)
  - `e ≤ 83` (named `_he`)

**Lean theorem** `CountingPolytopes.SecondConstruction.second_construction` (file `CountingPolytopes/Remarks/SecondConstruction.lean`):

```lean
theorem CountingPolytopes.SecondConstruction.second_construction {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
  (∀ (m : ℕ) (p : (Fin m → ℝ) × ℝ),
      (∀ (f : Fin m ⊕ Bool), 0 ≤ (CountingPolytopes.SecondConstruction.prismForm m f) p) ↔
        p ∈ CountingPolytopes.SecondConstruction.Cone (CountingPolytopes.SecondConstruction.prism m)) ∧
    (Function.Injective ⇑(CountingPolytopes.SecondConstruction.in1 a b) ∧
        Function.Injective ⇑(CountingPolytopes.SecondConstruction.in2 a b) ∧
          (CountingPolytopes.SecondConstruction.in1 a b)
                (CountingPolytopes.SecondConstruction.prismForm a (Sum.inr false)) =
              (CountingPolytopes.SecondConstruction.in2 a b)
                (CountingPolytopes.SecondConstruction.prismForm b (Sum.inr false)) ∧
            (CountingPolytopes.SecondConstruction.in1 a b)
                  (CountingPolytopes.SecondConstruction.prismForm a (Sum.inr false)) ≠
                0 ∧
              (CountingPolytopes.SecondConstruction.in1 a b).range ⊓
                    (CountingPolytopes.SecondConstruction.in2 a b).range =
                  ℝ ∙
                    (CountingPolytopes.SecondConstruction.in1 a b)
                      (CountingPolytopes.SecondConstruction.prismForm a (Sum.inr false)) ∧
                ∃ (p : CountingPolytopes.SimplexExcess.Sp a b),
                  ∀ (f : (Fin a ⊕ Bool) ⊕ Fin b ⊕ Bool), 0 < (CountingPolytopes.SecondConstruction.vsum a b f) p) ∧
      (∀ (p : CountingPolytopes.SimplexExcess.Sp a b),
          (∀ (f : (Fin a ⊕ Bool) ⊕ Fin b ⊕ Bool), 0 ≤ (CountingPolytopes.SecondConstruction.vsum a b f) p) ↔
            p ∈ CountingPolytopes.SecondConstruction.Cone (CountingPolytopes.SimplexExcess.second a b)) ∧
        PU6.HPoly (CountingPolytopes.SimplexExcess.second a b) ∧
          PU6.HPU (CountingPolytopes.SimplexExcess.second a b) ∧
            Module.finrank ℝ (CountingPolytopes.SimplexExcess.Sp a b) = a + b + 1 ∧
              Fintype.card ((Fin a ⊕ Fin b) ⊕ Fin a × Fin b) = a + b + a * b ∧
                CountingPolytopes.SimplexExcess.HasExcess (a + b) (a * b - 1)
```

```text
'CountingPolytopes.SecondConstruction.second_construction' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `2 ≤ a` (named `ha`)
  - `2 ≤ b` (named `hb`)

**Lean theorem** `CountingPolytopes.SecondConstruction.pyramid_excess_printed` (file `CountingPolytopes/Remarks/SecondConstruction.lean`):

```lean
theorem CountingPolytopes.SecondConstruction.pyramid_excess_printed {I : Type} [Fintype I] {d e : ℕ} {v : I → Fin d → ℝ}
  (hc : Fintype.card I = d + 1 + e) (h1 : PU6.IsPolytope v) (h2 : PU6.ProjectivelyUnique v) :
  (∀ (w : Option I → Fin (d + 1) → ℝ),
      PL.U1.IsPyramidOver v w →
        PU6.IsPolytope w ∧ PU6.ProjectivelyUnique w ∧ Fintype.card (Option I) = d + 1 + 1 + e) ∧
    ∃ (w : Option I → Fin (d + 1) → ℝ), PL.U1.IsPyramidOver v w
```

```text
'CountingPolytopes.SecondConstruction.pyramid_excess_printed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Fintype.card I = d + 1 + e` (named `hc`)
  - `PU6.IsPolytope v` (named `h1`)
  - `PU6.ProjectivelyUnique v` (named `h2`)

**Lean theorem** `CountingPolytopes.ProductDual.product_is_dual` (file `CountingPolytopes/Remarks/ProductDual.lean`):

```lean
theorem CountingPolytopes.ProductDual.product_is_dual {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
  (LinearIndependent ℝ (CountingPolytopes.SimplexExcess.D a b) ∧
      LinearIndependent ℝ (CountingPolytopes.SimplexExcess.F a b)) ∧
    (Submodule.span ℝ (Set.range (CountingPolytopes.SimplexExcess.D a b)) ⊓
            Submodule.span ℝ (Set.range (CountingPolytopes.SimplexExcess.F a b)) =
          ℝ ∙ CountingPolytopes.SimplexExcess.T a b ∧
        CountingPolytopes.SimplexExcess.T a b ≠ 0 ∧
          CountingPolytopes.SimplexExcess.T a b = ∑ o : Option (Fin a), CountingPolytopes.SimplexExcess.D a b o ∧
            CountingPolytopes.SimplexExcess.T a b = ∑ p : Option (Fin b), CountingPolytopes.SimplexExcess.F a b p) ∧
      (PU6.HPoly (CountingPolytopes.ProductDual.dsum a b) ∧
          Module.finrank ℝ (Module.Dual ℝ (CountingPolytopes.SimplexExcess.Sp a b)) = a + b + 1) ∧
        ((∀ (p : CountingPolytopes.SimplexExcess.Sp a b),
              p ∈ CountingPolytopes.SecondConstruction.Cone (CountingPolytopes.SimplexExcess.product a b) ↔
                ∀ (f : Option (Fin a) ⊕ Option (Fin b)), 0 ≤ (CountingPolytopes.ProductDual.dsum a b f) p) ∧
            ∀ (f : Module.Dual ℝ (CountingPolytopes.SimplexExcess.Sp a b)),
              f ∈ CountingPolytopes.SecondConstruction.Cone (CountingPolytopes.ProductDual.dsum a b) ↔
                ∀ (q : Option (Fin a) × Option (Fin b)), 0 ≤ f (CountingPolytopes.SimplexExcess.product a b q)) ∧
          PU6.HPoly (CountingPolytopes.SimplexExcess.product a b) ∧
            PU6.HPU (CountingPolytopes.SimplexExcess.product a b) ∧
              Module.finrank ℝ (CountingPolytopes.SimplexExcess.Sp a b) = a + b + 1 ∧
                Fintype.card (Option (Fin a) × Option (Fin b)) = a + b + 1 + a * b
```

```text
'CountingPolytopes.ProductDual.product_is_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 ≤ a` (named `ha`)
  - `1 ≤ b` (named `hb`)

**Lean theorem** `CountingPolytopes.VertexSum.vertex_sum` (file `CountingPolytopes/Remarks/VertexSum.lean`):

```lean
theorem CountingPolytopes.VertexSum.vertex_sum {I J : Type} {d e : ℕ} [Fintype I] [Fintype J] [DecidableEq J]
  {v : I → Fin d → ℝ} {w : J → Fin e → ℝ} (hv : PU6.IsPolytope v) (hw : PU6.IsPolytope w)
  (pv : PU6.ProjectivelyUnique v) (pw : PU6.ProjectivelyUnique w) (i0 : I) (j0 : J) :
  (∀ (A : (Fin d → ℝ) →ᵃ[ℝ] Fin (d + e) → ℝ) (B : (Fin e → ℝ) →ᵃ[ℝ] Fin (d + e) → ℝ)
      (u : I ⊕ { j : J // j ≠ j0 } → Fin (d + e) → ℝ),
      CountingPolytopes.VertexSum.IsVertexSum v w i0 j0 A B u → PU6.IsPolytope u ∧ PU6.ProjectivelyUnique u) ∧
    (∃ (A : (Fin d → ℝ) →ᵃ[ℝ] Fin (d + e) → ℝ) (B : (Fin e → ℝ) →ᵃ[ℝ] Fin (d + e) → ℝ) (u :
        I ⊕ { j : J // j ≠ j0 } → Fin (d + e) → ℝ), CountingPolytopes.VertexSum.IsVertexSum v w i0 j0 A B u) ∧
      (∀ (n : ℕ) (A : (Fin d → ℝ) →ᵃ[ℝ] Fin n → ℝ) (B : (Fin e → ℝ) →ᵃ[ℝ] Fin n → ℝ)
          (u : I ⊕ { j : J // j ≠ j0 } → Fin n → ℝ),
          CountingPolytopes.VertexSum.IsVertexSum v w i0 j0 A B u →
            Module.finrank ℝ ↥(vectorSpan ℝ (Set.range u)) = d + e) ∧
        ∀ (e1 e2 : ℕ),
          Fintype.card I = d + 1 + e1 →
            Fintype.card J = e + 1 + e2 → Fintype.card (I ⊕ { j : J // j ≠ j0 }) = d + e + 1 + (e1 + e2)
```

```text
'CountingPolytopes.VertexSum.vertex_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `PU6.IsPolytope w` (named `hw`)
  - `PU6.ProjectivelyUnique v` (named `pv`)
  - `PU6.ProjectivelyUnique w` (named `pw`)

**Lean theorem** `CountingPolytopes.VertexSum.IsVertexSum.hull` (file `CountingPolytopes/Remarks/VertexSum.lean`):

```lean
theorem CountingPolytopes.VertexSum.IsVertexSum.hull {I J : Type} {d e n : ℕ} {v : I → Fin d → ℝ} {w : J → Fin e → ℝ} {i0 : I}
  {j0 : J} {A : (Fin d → ℝ) →ᵃ[ℝ] Fin n → ℝ} {B : (Fin e → ℝ) →ᵃ[ℝ] Fin n → ℝ}
  {u : I ⊕ { j : J // j ≠ j0 } → Fin n → ℝ} (h : CountingPolytopes.VertexSum.IsVertexSum v w i0 j0 A B u) :
  (convexHull ℝ) (Set.range u) =
    (convexHull ℝ) (⇑A '' (convexHull ℝ) (Set.range v) ∪ ⇑B '' (convexHull ℝ) (Set.range w))
```

```text
'CountingPolytopes.VertexSum.IsVertexSum.hull' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CountingPolytopes.VertexSum.IsVertexSum v w i0 j0 A B u` (named `h`)

**Lean theorem** `CountingPolytopes.VertexSum.excess_add` (file `CountingPolytopes/Remarks/VertexSum.lean`):

```lean
theorem CountingPolytopes.VertexSum.excess_add {d e e1 e2 : ℕ} (h1 : CountingPolytopes.SimplexExcess.HasExcess d e1)
  (h2 : CountingPolytopes.SimplexExcess.HasExcess e e2) : CountingPolytopes.SimplexExcess.HasExcess (d + e) (e1 + e2)
```

```text
'CountingPolytopes.VertexSum.excess_add' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CountingPolytopes.SimplexExcess.HasExcess d e1` (named `h1`)
  - `CountingPolytopes.SimplexExcess.HasExcess e e2` (named `h2`)

**Lean theorem** `CountingPolytopes.SimplexSum.direct_sum` (file `CountingPolytopes/Remarks/SimplexSum.lean`):

```lean
theorem CountingPolytopes.SimplexSum.direct_sum {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
  (∀ (p : Fin (a + 1) → Fin (a + b) → ℝ) (q : Fin (b + 1) → Fin (a + b) → ℝ) (c : Fin (a + b) → ℝ),
      CountingPolytopes.SimplexSum.IsDirectSum p q c →
        PU6.IsPolytope (Sum.elim p q) ∧ PU6.ProjectivelyUnique (Sum.elim p q)) ∧
    (∃ (p : Fin (a + 1) → Fin (a + b) → ℝ) (q : Fin (b + 1) → Fin (a + b) → ℝ) (c : Fin (a + b) → ℝ),
        CountingPolytopes.SimplexSum.IsDirectSum p q c) ∧
      Fintype.card (Fin (a + 1) ⊕ Fin (b + 1)) = a + b + 1 + 1
```

```text
'CountingPolytopes.SimplexSum.direct_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 ≤ a` (named `ha`)
  - `1 ≤ b` (named `hb`)

**Lean theorem** `CountingPolytopes.SimplexSum.IsDirectSum.of_intrinsic` (file `CountingPolytopes/Remarks/SimplexSum.lean`):

```lean
theorem CountingPolytopes.SimplexSum.IsDirectSum.of_intrinsic {a b n : ℕ} {p : Fin (a + 1) → Fin n → ℝ}
  {q : Fin (b + 1) → Fin n → ℝ} {c : Fin n → ℝ} (ip : AffineIndependent ℝ p) (iq : AffineIndependent ℝ q)
  (meet : ↑(affineSpan ℝ (Set.range p)) ∩ ↑(affineSpan ℝ (Set.range q)) = {c})
  (pc : c ∈ intrinsicInterior ℝ ((convexHull ℝ) (Set.range p)))
  (qc : c ∈ intrinsicInterior ℝ ((convexHull ℝ) (Set.range q))) : CountingPolytopes.SimplexSum.IsDirectSum p q c
```

```text
'CountingPolytopes.SimplexSum.IsDirectSum.of_intrinsic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `AffineIndependent ℝ p` (named `ip`)
  - `AffineIndependent ℝ q` (named `iq`)
  - `↑(affineSpan ℝ (Set.range p)) ∩ ↑(affineSpan ℝ (Set.range q)) = {c}` (named `meet`)
  - `c ∈ intrinsicInterior ℝ ((convexHull ℝ) (Set.range p))` (named `pc`)
  - `c ∈ intrinsicInterior ℝ ((convexHull ℝ) (Set.range q))` (named `qc`)

**Lean theorem** `CountingPolytopes.SimplexSum.IsDirectSum.hull` (file `CountingPolytopes/Remarks/SimplexSum.lean`):

```lean
theorem CountingPolytopes.SimplexSum.IsDirectSum.hull {a b n : ℕ} {p : Fin (a + 1) → Fin n → ℝ} {q : Fin (b + 1) → Fin n → ℝ}
  {c : Fin n → ℝ} :
  CountingPolytopes.SimplexSum.IsDirectSum p q c →
    (convexHull ℝ) (Set.range (Sum.elim p q)) =
      (convexHull ℝ) ((convexHull ℝ) (Set.range p) ∪ (convexHull ℝ) (Set.range q))
```

```text
'CountingPolytopes.SimplexSum.IsDirectSum.hull' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CountingPolytopes.SimplexSum.IsDirectSum p q c`

**Lean theorem** `CountingPolytopes.ExcessSentences.excess_0_to_83_by_vertex_sums` (file `CountingPolytopes/Remarks/ExcessSentences.lean`):

```lean
theorem CountingPolytopes.ExcessSentences.excess_0_to_83_by_vertex_sums (e : ℕ) (he : e ≤ 83) (d : ℕ) (hd : 49 ≤ d) :
  ∃ m ≤ 7,
    ∃ d0 ≤ 49,
      ∃ (I : Type) (x : Fintype I) (v : I → Fin d0 → ℝ),
        CountingPolytopes.ExcessSentences.Sums m d0 I v ∧
          ∃ (J : Type) (x : Fintype J) (w : J → Fin d → ℝ),
            CountingPolytopes.ExcessSentences.Pyramids v d J w ∧
              PU6.IsPolytope w ∧ PU6.ProjectivelyUnique w ∧ Fintype.card J = d + 1 + e
```

```text
'CountingPolytopes.ExcessSentences.excess_0_to_83_by_vertex_sums' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `e ≤ 83` (named `he`)
  - `49 ≤ d` (named `hd`)

**Lean theorem** `CountingPolytopes.ExcessSentences.family_exists` (file `CountingPolytopes/Remarks/ExcessSentences.lean`):

```lean
theorem CountingPolytopes.ExcessSentences.family_exists :
  ∃ (Z : (j : ℕ) → Fin (69 + 1 + (83 + 12 * j)) → Fin 69 → ℝ),
    ∀ (j : ℕ), PU6.IsPolytope (Z j) ∧ PU6.ProjectivelyUnique (Z j)
```

```text
'CountingPolytopes.ExcessSentences.family_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.ExcessSentences.excess_from_83` (file `CountingPolytopes/Remarks/ExcessSentences.lean`):

```lean
theorem CountingPolytopes.ExcessSentences.excess_from_83 (Z : (j : ℕ) → Fin (69 + 1 + (83 + 12 * j)) → Fin 69 → ℝ)
  (hZ : ∀ (j : ℕ), PU6.IsPolytope (Z j) ∧ PU6.ProjectivelyUnique (Z j)) (e : ℕ) (he : 83 ≤ e) :
  ∃ (j : ℕ) (f : ℕ) (q : ℕ),
    f ≤ 11 ∧
      q ≤ 7 ∧
        69 + q ≤ 76 ∧
          e = 83 + 12 * j + f ∧
            ∃ (w : Fin (q + 1 + f) → Fin q → ℝ),
              PU6.IsPolytope w ∧
                PU6.ProjectivelyUnique w ∧
                  (f ≠ 0 → CountingPolytopes.ExcessSentences.Listed w) ∧
                    ∀ (i0 : Fin (69 + 1 + (83 + 12 * j))) (j0 : Fin (q + 1 + f)),
                      (∃ (A : (Fin 69 → ℝ) →ᵃ[ℝ] Fin (69 + q) → ℝ) (B : (Fin q → ℝ) →ᵃ[ℝ] Fin (69 + q) → ℝ) (u :
                          Fin (69 + 1 + (83 + 12 * j)) ⊕ { j : Fin (q + 1 + f) // j ≠ j0 } → Fin (69 + q) → ℝ),
                          CountingPolytopes.VertexSum.IsVertexSum (Z j) w i0 j0 A B u) ∧
                        ∀ (A : (Fin 69 → ℝ) →ᵃ[ℝ] Fin (69 + q) → ℝ) (B : (Fin q → ℝ) →ᵃ[ℝ] Fin (69 + q) → ℝ)
                          (u : Fin (69 + 1 + (83 + 12 * j)) ⊕ { j : Fin (q + 1 + f) // j ≠ j0 } → Fin (69 + q) → ℝ),
                          CountingPolytopes.VertexSum.IsVertexSum (Z j) w i0 j0 A B u →
                            PU6.IsPolytope u ∧
                              PU6.ProjectivelyUnique u ∧
                                Fintype.card (Fin (69 + 1 + (83 + 12 * j)) ⊕ { k : Fin (q + 1 + f) // k ≠ j0 }) =
                                  69 + q + 1 + e
```

```text
'CountingPolytopes.ExcessSentences.excess_from_83' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `∀ (j : ℕ), PU6.IsPolytope (Z j) ∧ PU6.ProjectivelyUnique (Z j)` (named `hZ`)
  - `83 ≤ e` (named `he`)

**Definitions of the project:** [`PU6.HPoly`](VERIFY.md#def-pu6-hpoly), [`CountingPolytopes.SimplexExcess.Sp`](#def-countingpolytopes-simplexexcess-sp), [`CountingPolytopes.SimplexExcess.product`](#def-countingpolytopes-simplexexcess-product), [`PU6.HPU`](VERIFY.md#def-pu6-hpu), [`CountingPolytopes.SimplexExcess.HasExcess`](#def-countingpolytopes-simplexexcess-hasexcess), [`CountingPolytopes.SimplexExcess.second`](#def-countingpolytopes-simplexexcess-second), [`CountingPolytopes.SecondConstruction.prismForm`](#def-countingpolytopes-secondconstruction-prismform), [`CountingPolytopes.SecondConstruction.Cone`](#def-countingpolytopes-secondconstruction-cone), [`CountingPolytopes.SecondConstruction.prism`](#def-countingpolytopes-secondconstruction-prism), [`CountingPolytopes.SecondConstruction.in1`](#def-countingpolytopes-secondconstruction-in1), [`CountingPolytopes.SecondConstruction.in2`](#def-countingpolytopes-secondconstruction-in2), [`CountingPolytopes.SecondConstruction.vsum`](#def-countingpolytopes-secondconstruction-vsum), [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique), [`PL.U1.IsPyramidOver`](#def-pl-u1-ispyramidover), [`CountingPolytopes.SimplexExcess.D`](#def-countingpolytopes-simplexexcess-d), [`CountingPolytopes.SimplexExcess.F`](#def-countingpolytopes-simplexexcess-f), [`CountingPolytopes.SimplexExcess.T`](#def-countingpolytopes-simplexexcess-t), [`CountingPolytopes.ProductDual.dsum`](#def-countingpolytopes-productdual-dsum), [`CountingPolytopes.VertexSum.IsVertexSum`](#def-countingpolytopes-vertexsum-isvertexsum), [`CountingPolytopes.SimplexSum.IsDirectSum`](#def-countingpolytopes-simplexsum-isdirectsum), [`CountingPolytopes.ExcessSentences.Sums`](#def-countingpolytopes-excesssentences-sums), [`CountingPolytopes.ExcessSentences.Pyramids`](#def-countingpolytopes-excesssentences-pyramids), [`CountingPolytopes.ExcessSentences.Listed`](#def-countingpolytopes-excesssentences-listed).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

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

### Section 7, text of the section: the products do not give every small excess, and the second construction supplies the missing ones

**Informal statement** (printed text):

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

**Status:** proved.

**Lean theorem** `CountingPolytopes.ProductsMissExcess.second_construction_supplies_missing` (file `CountingPolytopes/Remarks/ProductsMissExcess.lean`):

```lean
theorem CountingPolytopes.ProductsMissExcess.second_construction_supplies_missing :
  (∃ (e : ℕ),
      1 ≤ e ∧ e ≤ 12 ∧ ∀ (a b : ℕ), a + b ≤ 7 → Fintype.card (Option (Fin a) × Option (Fin b)) ≠ a + b + 1 + e) ∧
    ∀ (e : ℕ),
      1 ≤ e →
        e ≤ 12 →
          (∀ (a b : ℕ), a + b ≤ 7 → Fintype.card (Option (Fin a) × Option (Fin b)) ≠ a + b + 1 + e) →
            ∃ (a : ℕ) (b : ℕ),
              2 ≤ a ∧
                2 ≤ b ∧
                  a + b ≤ 7 ∧
                    (∀ (p : CountingPolytopes.SimplexExcess.Sp a b),
                        (∀ (f : (Fin a ⊕ Bool) ⊕ Fin b ⊕ Bool),
                            0 ≤ (CountingPolytopes.SecondConstruction.vsum a b f) p) ↔
                          p ∈
                            CountingPolytopes.SecondConstruction.Cone (CountingPolytopes.SimplexExcess.second a b)) ∧
                      PU6.HPoly (CountingPolytopes.SimplexExcess.second a b) ∧
                        PU6.HPU (CountingPolytopes.SimplexExcess.second a b) ∧
                          Module.finrank ℝ (CountingPolytopes.SimplexExcess.Sp a b) = a + b + 1 ∧
                            Fintype.card ((Fin a ⊕ Fin b) ⊕ Fin a × Fin b) = a + b + 1 + e
```

```text
'CountingPolytopes.ProductsMissExcess.second_construction_supplies_missing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.ProductsMissExcess.product_excesses_to_twelve` (file `CountingPolytopes/Remarks/ProductsMissExcess.lean`):

```lean
theorem CountingPolytopes.ProductsMissExcess.product_excesses_to_twelve (e : ℕ) (h1 : 1 ≤ e) (h2 : e ≤ 12) :
  (∃ (a : ℕ) (b : ℕ), a + b ≤ 7 ∧ a * b = e) ↔ e ≠ 7 ∧ e ≠ 11
```

```text
'CountingPolytopes.ProductsMissExcess.product_excesses_to_twelve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 ≤ e` (named `h1`)
  - `e ≤ 12` (named `h2`)

**Lean theorem** `CountingPolytopes.ProductsMissExcess.products_miss_seven_eleven` (file `CountingPolytopes/Remarks/ProductsMissExcess.lean`):

```lean
theorem CountingPolytopes.ProductsMissExcess.products_miss_seven_eleven (a b k : ℕ) (hd : a + b + k ≤ 7) (e : ℕ)
  (he : e = 7 ∨ e = 11) : Fintype.card (Option (Fin a) × Option (Fin b)) + k ≠ a + b + k + 1 + e
```

```text
'CountingPolytopes.ProductsMissExcess.products_miss_seven_eleven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `a + b + k ≤ 7` (named `hd`)
  - `e = 7 ∨ e = 11` (named `he`)

**Lean theorem** `CountingPolytopes.ProductsMissExcess.products_miss_an_excess` (file `CountingPolytopes/Remarks/ProductsMissExcess.lean`):

```lean
theorem CountingPolytopes.ProductsMissExcess.products_miss_an_excess (D : ℕ) (hD : 1 ≤ D) :
  ∃ (e : ℕ), D < e ∧ e ≤ 2 * D ∧ ∀ (a b : ℕ), a + b ≤ D → a * b ≠ e
```

```text
'CountingPolytopes.ProductsMissExcess.products_miss_an_excess' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 ≤ D` (named `hD`)

**Lean theorem** `CountingPolytopes.ProductsMissExcess.second_supplies_missing` (file `CountingPolytopes/Remarks/ProductsMissExcess.lean`):

```lean
theorem CountingPolytopes.ProductsMissExcess.second_supplies_missing :
  CountingPolytopes.SimplexExcess.HasExcess 6 7 ∧ CountingPolytopes.SimplexExcess.HasExcess 7 11
```

```text
'CountingPolytopes.ProductsMissExcess.second_supplies_missing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.SecondConstruction.second_construction` (file `CountingPolytopes/Remarks/SecondConstruction.lean`):

```lean
theorem CountingPolytopes.SecondConstruction.second_construction {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
  (∀ (m : ℕ) (p : (Fin m → ℝ) × ℝ),
      (∀ (f : Fin m ⊕ Bool), 0 ≤ (CountingPolytopes.SecondConstruction.prismForm m f) p) ↔
        p ∈ CountingPolytopes.SecondConstruction.Cone (CountingPolytopes.SecondConstruction.prism m)) ∧
    (Function.Injective ⇑(CountingPolytopes.SecondConstruction.in1 a b) ∧
        Function.Injective ⇑(CountingPolytopes.SecondConstruction.in2 a b) ∧
          (CountingPolytopes.SecondConstruction.in1 a b)
                (CountingPolytopes.SecondConstruction.prismForm a (Sum.inr false)) =
              (CountingPolytopes.SecondConstruction.in2 a b)
                (CountingPolytopes.SecondConstruction.prismForm b (Sum.inr false)) ∧
            (CountingPolytopes.SecondConstruction.in1 a b)
                  (CountingPolytopes.SecondConstruction.prismForm a (Sum.inr false)) ≠
                0 ∧
              (CountingPolytopes.SecondConstruction.in1 a b).range ⊓
                    (CountingPolytopes.SecondConstruction.in2 a b).range =
                  ℝ ∙
                    (CountingPolytopes.SecondConstruction.in1 a b)
                      (CountingPolytopes.SecondConstruction.prismForm a (Sum.inr false)) ∧
                ∃ (p : CountingPolytopes.SimplexExcess.Sp a b),
                  ∀ (f : (Fin a ⊕ Bool) ⊕ Fin b ⊕ Bool), 0 < (CountingPolytopes.SecondConstruction.vsum a b f) p) ∧
      (∀ (p : CountingPolytopes.SimplexExcess.Sp a b),
          (∀ (f : (Fin a ⊕ Bool) ⊕ Fin b ⊕ Bool), 0 ≤ (CountingPolytopes.SecondConstruction.vsum a b f) p) ↔
            p ∈ CountingPolytopes.SecondConstruction.Cone (CountingPolytopes.SimplexExcess.second a b)) ∧
        PU6.HPoly (CountingPolytopes.SimplexExcess.second a b) ∧
          PU6.HPU (CountingPolytopes.SimplexExcess.second a b) ∧
            Module.finrank ℝ (CountingPolytopes.SimplexExcess.Sp a b) = a + b + 1 ∧
              Fintype.card ((Fin a ⊕ Fin b) ⊕ Fin a × Fin b) = a + b + a * b ∧
                CountingPolytopes.SimplexExcess.HasExcess (a + b) (a * b - 1)
```

```text
'CountingPolytopes.SecondConstruction.second_construction' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `2 ≤ a` (named `ha`)
  - `2 ≤ b` (named `hb`)

**Definitions of the project:** [`CountingPolytopes.SimplexExcess.Sp`](#def-countingpolytopes-simplexexcess-sp), [`CountingPolytopes.SecondConstruction.vsum`](#def-countingpolytopes-secondconstruction-vsum), [`CountingPolytopes.SecondConstruction.Cone`](#def-countingpolytopes-secondconstruction-cone), [`CountingPolytopes.SimplexExcess.second`](#def-countingpolytopes-simplexexcess-second), [`PU6.HPoly`](VERIFY.md#def-pu6-hpoly), [`PU6.HPU`](VERIFY.md#def-pu6-hpu), [`CountingPolytopes.SimplexExcess.HasExcess`](#def-countingpolytopes-simplexexcess-hasexcess), [`CountingPolytopes.SecondConstruction.prismForm`](#def-countingpolytopes-secondconstruction-prismform), [`CountingPolytopes.SecondConstruction.prism`](#def-countingpolytopes-secondconstruction-prism), [`CountingPolytopes.SecondConstruction.in1`](#def-countingpolytopes-secondconstruction-in1), [`CountingPolytopes.SecondConstruction.in2`](#def-countingpolytopes-secondconstruction-in2).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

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

### 7.3, proposition

**Informal statement** (printed text):

> Let $d\ge8$. For each $N\ge d+1$ there is a projectively unique $d$-polytope with exactly $N$ vertices.

**Status:** proved.

**Lean theorem** `CountingPolytopes.FromEight.all_from_eight` (file `CountingPolytopes/Remarks/FromEight.lean`):

```lean
theorem CountingPolytopes.FromEight.all_from_eight (d : ℕ) (hd : 8 ≤ d) (N : ℕ) (hN : d + 1 ≤ N) :
  ∃ (v : Fin N → Fin d → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

```text
'CountingPolytopes.FromEight.all_from_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `8 ≤ d` (named `hd`)
  - `d + 1 ≤ N` (named `hN`)

**Lean theorem** `CountingPolytopes.FromEight.four_numbers` (file `CountingPolytopes/Remarks/FromEight.lean`):

```lean
theorem CountingPolytopes.FromEight.four_numbers (a b c e d : ℕ) (hb : 1 ≤ b) (he : 1 ≤ e) (hd : a + b + c + e ≤ d) :
  ∃ (v : Fin (d + 1 + (a * b + a * c + c * e)) → Fin d → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

```text
'CountingPolytopes.FromEight.four_numbers' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 ≤ b` (named `hb`)
  - `1 ≤ e` (named `he`)
  - `a + b + c + e ≤ d` (named `hd`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

The parameter `e` in `four_numbers` is the paper’s `f`. The proof uses pyramids over prisms for `N ≤ 2d` below the bound of Theorem 1.2. The remaining excesses from 8 through 13 use Table 7.1. The 21 pairs in dimensions 4 through 7 are treated separately in `DimsFourToSeven.lean`.
* four_numbers : for natural numbers a, c ≥ 0, b, e ≥ 1 and d ≥ a + b + c + e there is a projectively unique d-polytope with exactly d + 1 + (ab + ac + ce) vertices.
* all_from_eight : for each d ≥ 8 and each N ≥ d + 1 there is a projectively unique d-polytope with exactly N vertices. No hypothesis.
`PU6.IsPolytope v`: the points v i span ℝ^d affinely and are in convex position, so they are the vertices of a d-polytope. `Fin N` has N elements, and the points are different.

Reader verdicts:

- `CountingPolytopes.FromEight.all_from_eight`: SAME, Proposition 7.3: d >= 8, every N >= d+1, a projectively unique d-polytope with exactly N vertices. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.FromEight.four_numbers`: SAME, Proposition 7.3, the first claim of the proof: a,c >= 0, b,e >= 1, d >= a+b+c+e, excess ab+ac+ce, so N = d+1+ab+ac+ce. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

<a id="open-pairs"></a>

### Section 7, text of the section: dimensions four to seven, display (7.2)

**Informal statement** (printed text):

> Together with Theorem 1.2 this gives all $N\ge d+1$ except for the $21$ pairs $(d,N)$ given by
> $d=4$: $10\le N\le18$, $d=5$: $13\le N\le19$, $d=6$: $17\le N\le20$, $d=7$: $N=21$. (7.2)

**To be checked.** The formal statements use the revised list of 21 pairs.

**Lean theorem** `CountingPolytopes.DimsFourToSeven.four_to_seven` (file `CountingPolytopes/Remarks/DimsFourToSeven.lean`):

```lean
theorem CountingPolytopes.DimsFourToSeven.four_to_seven (d N : ℕ) (h4 : 4 ≤ d) (h7 : d ≤ 7) (hN : d + 1 ≤ N)
  (h : (d, N) ∉ CountingPolytopes.DimsFourToSeven.openPairs) :
  ∃ (v : Fin N → Fin d → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

`CountingPolytopes.DimsFourToSeven.four_to_seven` uses only `propext`, `Classical.choice` and `Quot.sound` (`CountingPolytopes/AXIOMS.txt`).

- No cited theorem is assumed.
- Conditions of the statement itself:
  - `4 ≤ d` (named `h4`)
  - `d ≤ 7` (named `h7`)
  - `d + 1 ≤ N` (named `hN`)
  - `(d, N) ∉ CountingPolytopes.DimsFourToSeven.openPairs` (named `h`)

**Membership in the printed list** (`CountingPolytopes/Remarks/DimsFourToSeven.lean`)

```lean
theorem CountingPolytopes.DimsFourToSeven.mem_openPairs (d N : ℕ) : (d, N) ∈ CountingPolytopes.DimsFourToSeven.openPairs ↔
    (d = 4 ∧ 10 ≤ N ∧ N ≤ 18) ∨ (d = 5 ∧ 13 ≤ N ∧ N ≤ 19) ∨
    (d = 6 ∧ 17 ≤ N ∧ N ≤ 20) ∨ (d = 7 ∧ N = 21)
```

**Lean theorem** `CountingPolytopes.DimsFourToSeven.card_openPairs` (file `CountingPolytopes/Remarks/DimsFourToSeven.lean`):

```lean
theorem CountingPolytopes.DimsFourToSeven.card_openPairs : CountingPolytopes.DimsFourToSeven.openPairs.card = 21
```

`mem_openPairs` and `card_openPairs` have no hypotheses. Their axiom lists are to be generated after the build.

**Definitions of the project:** [`CountingPolytopes.DimsFourToSeven.openPairs`](#def-countingpolytopes-dimsfourtoseven-openpairs), [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

The four disjoint rows contain 9, 7, 4 and 1 pairs. For `4 ≤ d ≤ 7` and `N ≥ d + 1`, `four_to_seven` gives a projectively unique `d`-polytope with exactly `N` vertices whenever `(d, N) ∉ openPairs`. Existence for the listed pairs is left undecided.

STRONGER (second AI reader, 29 December 2026): the 21 pairs agree with display (7.2), and `four_to_seven` also gives a polytope for every other pair with d from 4 to 7.

### 8.1, proposition

**Informal statement** (printed text):

> For each $n\ge6$ there is a projectively unique $4$-polytope with $n+17$ vertices.

**Status:** proved.

**Lean theorem** `CountingPolytopes.prop_hub` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.prop_hub (n : ℕ) (hn : 6 ≤ n) :
  ∃ (v : Fin (n + 17) → Fin 4 → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

```text
'CountingPolytopes.prop_hub' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `6 ≤ n` (named `hn`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- None.

Reader verdicts:

- `CountingPolytopes.prop_hub`: SAME, Proposition 8.1: For each n >= 6 a projectively unique 4-polytope with n+17 vertices. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

### 8.2, lemma

**Informal statement** (printed text):

> The table $\mathcal H_n$ is separating.

**Status:** proved.

**Lean theorem** `CountingPolytopes.lem_hubsep` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_hubsep {n : ℕ} (hn : 6 ≤ n) (v w : PT4.HubN.V) (hv : PT4.HubN.Ok n v) (hw : PT4.HubN.Ok n w)
  (ne : v ≠ w) : ∃ (f : PT4.HubN.F), PT4.HubN.OkF n f ∧ PT4.HubS.Inc n f v = true ∧ PT4.HubS.Inc n f w = false
```

```text
'CountingPolytopes.lem_hubsep' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `6 ≤ n` (named `hn`)
  - `PT4.HubN.Ok n v` (named `hv`)
  - `PT4.HubN.Ok n w` (named `hw`)
  - `v ≠ w` (named `ne`)

**Definitions of the project:** [`PT4.HubN.V`](VERIFY.md#def-pt4-hubn-v), [`PT4.HubN.Ok`](VERIFY.md#def-pt4-hubn-ok), [`PT4.HubN.F`](VERIFY.md#def-pt4-hubn-f), [`PT4.HubN.OkF`](VERIFY.md#def-pt4-hubn-okf), [`PT4.HubS.Inc`](VERIFY.md#def-pt4-hubs-inc).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `Inc n f v` is the table: the vertices `h₁, h₂, k₁, k₂, y₂, …, y₁₂` have the numbers 0 to 14, and the 21 fixed rows have the numbers 0 to 20 in the order of the printed table (left column first). The rows `L`, `M`, `Om` (the printed `J`), `W` and `U` are the others.

Reader verdicts:

- `CountingPolytopes.lem_hubsep`: SAME, Lemma 8.2: For each ordered pair of different vertices of H_n there is a row that contains the first and not the second. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

### Section 8.3, text of the section: Steps 1 to 14 with the same numbers, and the sentence after Step 14

**Informal statement** (printed text):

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

**Status:** proved.

**Lean theorem** `CountingPolytopes.HubSteps.normal_form` (file `CountingPolytopes/Remarks/HubSteps.lean`):

```lean
theorem CountingPolytopes.HubSteps.normal_form {n : ℕ} {x : PT4.HubN.V → PT4.E5} {h : PT4.HubN.F → PT4.E5}
  (R : PT4.HubS.Real n x h) (hn : 6 ≤ n) :
  ∃ (g : PT4.E5 ≃ₗ[ℝ] PT4.E5) (H : ℝ) (D : ℝ) (s : ℝ),
    (0 < D ∧
        0 < s ∧
          1 < H ∧
            0 < H - 1 - s * (D ^ 2 + 1) ∧
              0 < (H + D) ^ 2 - D ∧ 0 < H * (H + D) - D ∧ 0 < H * (H + D) ^ 2 - 2 * H * D - D ^ 2) ∧
      (PT4.HubN.E1 H D s = 0 ∧ PT4.HubN.E2 H D s = 0 ∧ PT4.HubN.E3 H D s = 0) ∧
        (∀ (v : PT4.HubN.V), PT4.HubN.Ok n v → ∃ (c : ℝ), 0 < c ∧ x v = c • g (PT4.HubN.Pt H D s v)) ∧
          ∀ i < 21,
            (i = 17 → 8 ≤ n) →
              ∃ (c : ℝ), 0 < c ∧ ∀ (y : PT4.E5), h (PT4.HubN.F.f i) ⬝ᵥ g y = c * PT4.HubN.fo H D s i ⬝ᵥ y
```

```text
'CountingPolytopes.HubSteps.normal_form' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.HubS.Real n x h` (named `R`)
  - `6 ≤ n` (named `hn`)

**Lean theorem** `CountingPolytopes.HubSteps.steps_4_to_6` (file `CountingPolytopes/Remarks/HubSteps.lean`):

```lean
theorem CountingPolytopes.HubSteps.steps_4_to_6 (H D K t T G V : ℝ) (hT : T = H + D)
  (hG : G = T ^ 2 * (t - T) + T ^ 2 - D * (t - T) - D + D ^ 3)
  (hV : V = G + H * D ^ 2 + (H - 1) * (T ^ 2 - D) - D ^ 2 * (H - K)) :
  (∀ (i : Fin 5),
      (H * T ^ 2 - 2 * H * D - D ^ 2) * PT4.HubN.z2 H D i - (H ^ 2 + H * D - D) * PT4.HubN.z3 H D i +
          (T ^ 2 - D) * ![0, -t, 1, -t, 1] i =
        ![(H - 1) * (T ^ 2 - D), -G, 0, -(G + H * D ^ 2), D ^ 2] i) ∧
    (H - K) * D ^ 2 * (D ^ 2 + G + H * D ^ 2) * 0 - V * D ^ 2 + (V + D ^ 2 * (H - K)) * D ^ 2 = D ^ 4 * (H - K)
```

```text
'CountingPolytopes.HubSteps.steps_4_to_6' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `T = H + D` (named `hT`)
  - `G = T ^ 2 * (t - T) + T ^ 2 - D * (t - T) - D + D ^ 3` (named `hG`)
  - `V = G + H * D ^ 2 + (H - 1) * (T ^ 2 - D) - D ^ 2 * (H - K)` (named `hV`)

**Lean theorem** `CountingPolytopes.HubSteps.step_7` (file `CountingPolytopes/Remarks/HubSteps.lean`):

```lean
theorem CountingPolytopes.HubSteps.step_7 (H D K E t T G V c : ℝ) (hT : T = H + D)
  (hG : G = T ^ 2 * (t - T) + T ^ 2 - D * (t - T) - D + D ^ 3)
  (hV : V = G + H * D ^ 2 + (H - 1) * (T ^ 2 - D) - D ^ 2 * (H - K)) (h3a : (T - E) * (K - t) + D * (t - E) = 0)
  (hc : ![c, T - E, K * (T - E), -D, -(D * E)] ⬝ᵥ PT4.HubN.z3 H D = 0) :
  (![c, T - E, K * (T - E), -D, -(D * E)] ⬝ᵥ fun (i : Fin (Nat.succ 4)) ↦
          (H - K) * D ^ 2 * (D ^ 2 + G + H * D ^ 2) * ![1, 1, 1, 1, 0] i -
              V * ![(H - 1) * (T ^ 2 - D), -G, 0, -(G + H * D ^ 2), D ^ 2] i +
            (V + D ^ 2 * (H - K)) *
              ![(H - 1) * (T ^ 2 - D) - D ^ 2 * (H - K), -(G + H * D ^ 2), D ^ 2, -(G + H * D ^ 2), D ^ 2] i) *
        (t - K - D) =
      D ^ 2 * (D * (D ^ 2 + T - t) * (H - K) * (H * K + D * K - t * K - D + t - K) * (T ^ 2 - D)) ∧
    (K * (T - E) - D) * (t - K - D) = -(D * (H * K + D * K - t * K - D + t - K))
```

```text
'CountingPolytopes.HubSteps.step_7' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `T = H + D` (named `hT`)
  - `G = T ^ 2 * (t - T) + T ^ 2 - D * (t - T) - D + D ^ 3` (named `hG`)
  - `V = G + H * D ^ 2 + (H - 1) * (T ^ 2 - D) - D ^ 2 * (H - K)` (named `hV`)
  - `(T - E) * (K - t) + D * (t - E) = 0` (named `h3a`)
  - `![c, T - E, K * (T - E), -D, -(D * E)] ⬝ᵥ PT4.HubN.z3 H D = 0` (named `hc`)

**Lean theorem** `CountingPolytopes.HubSteps.step_7_end` (file `CountingPolytopes/Remarks/HubSteps.lean`):

```lean
theorem CountingPolytopes.HubSteps.step_7_end (H D K s : ℝ) (hD : 0 < D) (hs : 0 < s) :
  ((H + D - (H + s * D / (1 + s))) * (K - (D ^ 2 + (H + D))) + D * (D ^ 2 + (H + D) - (H + s * D / (1 + s))) = 0 ↔
      K = H - D ^ 2 * s) ∧
    (H - D ^ 2 * s) * (H + D - (H + s * D / (1 + s))) - D = D * (H - 1 - s * (D ^ 2 + 1)) / (1 + s)
```

```text
'CountingPolytopes.HubSteps.step_7_end' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `0 < D` (named `hD`)
  - `0 < s` (named `hs`)

**Lean theorem** `CountingPolytopes.HubSteps.steps_8_to_10` (file `CountingPolytopes/Remarks/HubSteps.lean`):

```lean
theorem CountingPolytopes.HubSteps.steps_8_to_10 (H D s T L : ℝ) (hT : T = H + D) (hL : L = H - 1 - s * (D ^ 2 + 1)) :
  PT4.HubN.fm13 H D s ⬝ᵥ PT4.HubN.pt2 H D s = s * L * (T ^ 2 - D) * D ^ 4 ∧
    PT4.HubN.fm15 H D s ⬝ᵥ ![1, 1, 1, 1, 0] = L * D ^ 3 ∧
      PT4.HubN.fm16 H D s ⬝ᵥ ![1, 1, 1, 1, 0] = L * (T ^ 2 + H) * D ^ 3 ∧
        PT4.HubN.fm13 H D s ⬝ᵥ PT4.HubN.pt10 H D s = s * L * (T ^ 2 - D) ^ 2 * D ^ 5 ∧
          PT4.HubN.fm1 H D s ⬝ᵥ PT4.HubN.pt2 H D s = (H + 2 * D) * s ^ 2 * D ^ 4 ∧
            PT4.HubN.fm19 H D s ⬝ᵥ PT4.HubN.pt2 H D s = (T + 1) * (T ^ 2 - D) * s ^ 2 * D ^ 4 ∧
              (∀ (i : Fin 5),
                  PT4.HubN.pt11 H D s i =
                    PT4.HubN.fm13 H D s ⬝ᵥ PT4.HubN.pt10 H D s * PT4.HubN.fm1 H D s ⬝ᵥ PT4.HubN.z3 H D *
                          PT4.HubN.z2 H D i -
                        PT4.HubN.fm13 H D s ⬝ᵥ PT4.HubN.pt10 H D s * PT4.HubN.fm1 H D s ⬝ᵥ PT4.HubN.z2 H D *
                          PT4.HubN.z3 H D i +
                      PT4.HubN.fm1 H D s ⬝ᵥ PT4.HubN.z2 H D * PT4.HubN.fm13 H D s ⬝ᵥ PT4.HubN.z3 H D *
                        PT4.HubN.pt10 H D s i) ∧
                PT4.HubN.fm1 H D s ⬝ᵥ PT4.HubN.z2 H D * PT4.HubN.fm19 H D s ⬝ᵥ PT4.HubN.z3 H D -
                    PT4.HubN.fm1 H D s ⬝ᵥ PT4.HubN.z3 H D * PT4.HubN.fm19 H D s ⬝ᵥ PT4.HubN.z2 H D =
                  -(s * (T ^ 2 - D) * D ^ 3 * PT4.HubN.E1 H D s)
```

```text
'CountingPolytopes.HubSteps.steps_8_to_10' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `T = H + D` (named `hT`)
  - `L = H - 1 - s * (D ^ 2 + 1)` (named `hL`)

**Lean theorem** `CountingPolytopes.HubSteps.steps_11_12` (file `CountingPolytopes/Remarks/HubSteps.lean`):

```lean
theorem CountingPolytopes.HubSteps.steps_11_12 (H D s T L : ℝ) (hT : T = H + D) (hL : L = H - 1 - s * (D ^ 2 + 1)) :
  PT4.HubN.fm11 H D s ⬝ᵥ PT4.HubN.pt11 H D s - PT4.HubN.pt11 H D s 0 =
      -(s * L * (T ^ 2 - D) ^ 3 * D ^ 5 * (L * PT4.HubN.E1 H D s + PT4.HubN.E2 H D s)) ∧
    (∀ (i : Fin 5),
        PT4.HubN.vv H D i = -D * PT4.HubN.PA T D 0 i + (T + D) * PT4.HubN.PA T D 1 i ∧
          PT4.HubN.vv H D i = (T + 1) * PT4.HubN.PA T D 2 i - PT4.HubN.PA T D 3 i) ∧
      (∀ (i : Fin 5),
          PT4.HubN.pt13 H D s i = -PT4.HubN.pt10 H D s 1 * PT4.HubN.vv H D i + D * PT4.HubN.pt10 H D s i) ∧
        (∀ (i : Fin 5), PT4.HubN.p2 H D i = PT4.HubN.PZ T D 2 i - PT4.HubN.PA T D 2 i) ∧
          (∀ (i : Fin 5),
              PT4.HubN.pt14 H D s i =
                PT4.HubN.fm13 H D s ⬝ᵥ PT4.HubN.pt13 H D s * PT4.HubN.p2 H D i -
                  PT4.HubN.fm13 H D s ⬝ᵥ PT4.HubN.p2 H D * PT4.HubN.pt13 H D s i) ∧
            PT4.HubN.fm6 ⬝ᵥ PT4.HubN.pt13 H D s = 0 ∧
              PT4.HubN.fm6 ⬝ᵥ PT4.HubN.p2 H D = D ∧
                PT4.HubN.fm11 H D s ⬝ᵥ PT4.HubN.pt14 H D s = -(L * (T ^ 2 - D) * D ^ 3 * PT4.HubN.E3 H D s)
```

```text
'CountingPolytopes.HubSteps.steps_11_12' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `T = H + D` (named `hT`)
  - `L = H - 1 - s * (D ^ 2 + 1)` (named `hL`)

**Lean theorem** `CountingPolytopes.HubSteps.printed_equations` (file `CountingPolytopes/Remarks/HubSteps.lean`):

```lean
theorem CountingPolytopes.HubSteps.printed_equations (H D s : ℝ) :
  PT4.HubN.E1 H D s =
      -H ^ 5 - 4 * H ^ 4 * D - 5 * H ^ 3 * D ^ 2 - 2 * H ^ 2 * D ^ 3 + 3 * H ^ 3 * D + 7 * H ^ 2 * D ^ 2 +
              3 * H * D ^ 3 -
            2 * H * D ^ 2 -
          D ^ 3 +
        (H ^ 2 * D ^ 4 + 2 * H * D ^ 5 + D ^ 6 + H * D ^ 4 + D ^ 4) * s ∧
    PT4.HubN.E2 H D s =
        -H ^ 4 * D ^ 2 - 2 * H ^ 3 * D ^ 3 - H ^ 2 * D ^ 4 + H ^ 3 * D ^ 2 + 4 * H ^ 2 * D ^ 3 + 2 * H * D ^ 4 -
                            2 * H * D ^ 3 -
                          D ^ 4 +
                        H ^ 3 +
                      2 * H ^ 2 * D +
                    H * D ^ 2 -
                  H ^ 2 -
                3 * H * D -
              D ^ 2 +
            D +
          (H ^ 3 * D ^ 4 + 2 * H ^ 2 * D ^ 5 + H * D ^ 6 - 2 * H * D ^ 5 - D ^ 6 + H ^ 3 * D ^ 2 + 2 * H ^ 2 * D ^ 3 +
                  H * D ^ 4 -
                2 * H * D ^ 3 -
              2 * D ^ 4) *
            s ∧
      PT4.HubN.E3 H D s =
        D ^ 3 *
                ((D ^ 3 + D ^ 2 + 2 * D + 1) * H ^ 5 + (6 * D ^ 4 + 6 * D ^ 3 + 13 * D ^ 2 + 7 * D + 1) * H ^ 4 +
                        (14 * D ^ 5 + 14 * D ^ 4 + 32 * D ^ 3 + 16 * D ^ 2 + 2 * D) * H ^ 3 +
                      (16 * D ^ 6 + 15 * D ^ 5 + 39 * D ^ 4 + 12 * D ^ 3 - 2 * D ^ 2 - 2 * D) * H ^ 2 +
                    (9 * D ^ 7 + 7 * D ^ 6 + 24 * D ^ 5 - D ^ 4 - 6 * D ^ 3 - 3 * D ^ 2) * H +
                  (2 * D ^ 8 + D ^ 7 + 6 * D ^ 6 - 3 * D ^ 5 - 2 * D ^ 4 - D ^ 3 + D ^ 2)) *
              s ^ 2 -
            (H ^ 8 + (6 * D + 1) * H ^ 7 + (D ^ 4 + 18 * D ^ 2 + 2 * D) * H ^ 6 +
                          (5 * D ^ 5 + 2 * D ^ 4 + 36 * D ^ 3 - D ^ 2 - 3 * D) * H ^ 5 +
                        (10 * D ^ 6 + 6 * D ^ 5 + 50 * D ^ 4 - 12 * D ^ 3 - 7 * D ^ 2) * H ^ 4 +
                      (10 * D ^ 7 + 5 * D ^ 6 + 41 * D ^ 5 - 29 * D ^ 4 - 8 * D ^ 3 + 3 * D ^ 2) * H ^ 3 +
                    (5 * D ^ 8 - D ^ 7 + 14 * D ^ 6 - 34 * D ^ 5 - 2 * D ^ 4 + 4 * D ^ 3) * H ^ 2 +
                  (D ^ 9 - 3 * D ^ 8 - D ^ 7 - 17 * D ^ 6 + 5 * D ^ 5 + 3 * D ^ 4 - D ^ 3) * H +
                (-D ^ 9 - D ^ 8 - 3 * D ^ 7 + 3 * D ^ 6)) *
              s -
          H * (H * (H + D) - D) * ((H + D) ^ 2 - D) * (H * (H + D) ^ 2 - 2 * H * D - D ^ 2)
```

```text
'CountingPolytopes.HubSteps.printed_equations' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `PT4.HubS.Real.step1` (file `Library/HubSix/Start1.lean`):

```lean
theorem PT4.HubS.Real.step1 {n : ℕ} {x : PT4.HubN.V → PT4.E5} {h : PT4.HubN.F → PT4.E5} (R : PT4.HubS.Real n x h) (hn : 6 ≤ n)
  (B : PT4.HubN.Fr x) {T D H : ℝ} (c2 : PT4.HubN.Pm (x (PT4.HubN.V.Z 2)) (PT4.HubN.PZ T D 2))
  (k0 : PT4.HubN.Pm (x (PT4.HubN.V.s 0)) ![0, 0, 0, -H, 1]) :
  PT4.HubN.Pm (x (PT4.HubN.V.s 4)) ![0, -D, 0, -T, 1] ∧ T = H + D ∧ 0 < D
```

```text
'PT4.HubS.Real.step1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.HubS.Real n x h` (named `R`)
  - `6 ≤ n` (named `hn`)
  - `PT4.HubN.Fr x` (named `B`)
  - `PT4.HubN.Pm (x (PT4.HubN.V.Z 2)) (PT4.HubN.PZ T D 2)` (named `c2`)
  - `PT4.HubN.Pm (x (PT4.HubN.V.s 0)) ![0, 0, 0, -H, 1]` (named `k0`)

**Lean theorem** `PT4.HubS.Real.step2` (file `Library/HubSix/Start1.lean`):

```lean
theorem PT4.HubS.Real.step2 {n : ℕ} {x : PT4.HubN.V → PT4.E5} {h : PT4.HubN.F → PT4.E5} (R : PT4.HubS.Real n x h) (hn : 6 ≤ n)
  (B : PT4.HubN.Fr x) : ∃ (t : ℝ), PT4.HubN.Pm (x (PT4.HubN.V.s 5)) ![0, -t, 1, -t, 1]
```

```text
'PT4.HubS.Real.step2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.HubS.Real n x h` (named `R`)
  - `6 ≤ n` (named `hn`)
  - `PT4.HubN.Fr x` (named `B`)

**Lean theorem** `PT4.HubS.Real.step3` (file `Library/HubSix/Start1.lean`):

```lean
theorem PT4.HubS.Real.step3 {n : ℕ} {x : PT4.HubN.V → PT4.E5} {h : PT4.HubN.F → PT4.E5} (R : PT4.HubS.Real n x h) (hn : 6 ≤ n)
  (B : PT4.HubN.Fr x) {T D H E K t : ℝ} (hT : T = H + D) (hD : 0 < D)
  (c2 : PT4.HubN.Pm (x (PT4.HubN.V.Z 2)) (PT4.HubN.PZ T D 2))
  (k0 : PT4.HubN.Pm (x (PT4.HubN.V.s 0)) ![0, 0, 0, -H, 1]) (k1 : PT4.HubN.Pm (x (PT4.HubN.V.s 1)) ![0, 0, 0, -E, 1])
  (k2 : PT4.HubN.Pm (x (PT4.HubN.V.s 2)) ![0, -K, 1, 0, 0]) (k4 : PT4.HubN.Pm (x (PT4.HubN.V.s 4)) ![0, -D, 0, -T, 1])
  (k5 : PT4.HubN.Pm (x (PT4.HubN.V.s 5)) ![0, -t, 1, -t, 1]) :
  0 < E - H ∧ 0 < H - K ∧ 0 < T - E ∧ 0 < K * (T - E) - D ∧ (T - E) * (K - t) + D * (t - E) = 0
```

```text
'PT4.HubS.Real.step3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.HubS.Real n x h` (named `R`)
  - `6 ≤ n` (named `hn`)
  - `PT4.HubN.Fr x` (named `B`)
  - `T = H + D` (named `hT`)
  - `0 < D` (named `hD`)
  - `PT4.HubN.Pm (x (PT4.HubN.V.Z 2)) (PT4.HubN.PZ T D 2)` (named `c2`)
  - `PT4.HubN.Pm (x (PT4.HubN.V.s 0)) ![0, 0, 0, -H, 1]` (named `k0`)
  - `PT4.HubN.Pm (x (PT4.HubN.V.s 1)) ![0, 0, 0, -E, 1]` (named `k1`)
  - `PT4.HubN.Pm (x (PT4.HubN.V.s 2)) ![0, -K, 1, 0, 0]` (named `k2`)
  - `PT4.HubN.Pm (x (PT4.HubN.V.s 4)) ![0, -D, 0, -T, 1]` (named `k4`)
  - `PT4.HubN.Pm (x (PT4.HubN.V.s 5)) ![0, -t, 1, -t, 1]` (named `k5`)

**Lean theorem** `PT4.HubS.Real.step13` (file `Library/HubSix/Closure.lean`):

```lean
theorem PT4.HubS.Real.step13 {n : ℕ} {x : PT4.HubN.V → PT4.E5} {h : PT4.HubN.F → PT4.E5} {H D s : ℝ} (R : PT4.HubS.Real n x h)
  (hn : 6 ≤ n) (S : PT4.HubN.St1 n x H D s) : PT4.HubN.Pm (x (PT4.HubN.V.s 3)) (PT4.HubN.pt3 H D s)
```

```text
'PT4.HubS.Real.step13' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.HubS.Real n x h` (named `R`)
  - `6 ≤ n` (named `hn`)
  - `PT4.HubN.St1 n x H D s` (named `S`)

**Lean theorem** `PT4.HubS.Real.step14` (file `Library/HubSix/Closure.lean`):

```lean
theorem PT4.HubS.Real.step14 {n : ℕ} {x : PT4.HubN.V → PT4.E5} {h : PT4.HubN.F → PT4.E5} {H D s : ℝ} (R : PT4.HubS.Real n x h)
  (hn : 6 ≤ n) (S : PT4.HubN.St1 n x H D s) : PT4.HubN.Pm (x (PT4.HubN.V.s 12)) (PT4.HubN.pt12 H D s)
```

```text
'PT4.HubS.Real.step14' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.HubS.Real n x h` (named `R`)
  - `6 ≤ n` (named `hn`)
  - `PT4.HubN.St1 n x H D s` (named `S`)

**Lean theorem** `CountingPolytopes.HubStepsThreeToSix.steps_3_to_6` (file `CountingPolytopes/Remarks/HubStepsThreeToSix.lean`):

```lean
theorem CountingPolytopes.HubStepsThreeToSix.steps_3_to_6 {n : ℕ} {x : PT4.HubN.V → PT4.E5} {h : PT4.HubN.F → PT4.E5}
  (R : PT4.HubS.Real n x h) (hn : 6 ≤ n) (B : PT4.HubN.Fr x) :
  ∃ (H : ℝ) (D : ℝ) (E : ℝ) (K : ℝ) (K' : ℝ) (t : ℝ) (T : ℝ) (G : ℝ) (V : ℝ),
    T = H + D ∧
      G = T ^ 2 * (t - T) + T ^ 2 - D * (t - T) - D + D ^ 3 ∧
        V = G + H * D ^ 2 + (H - 1) * (T ^ 2 - D) - D ^ 2 * (H - K) ∧
          0 < D ∧
            H < E ∧
              K < H ∧
                0 < T - E ∧
                  0 < K * (T - E) - D ∧
                    PT4.HubN.Pm (x (PT4.HubN.V.s 0)) ![0, 0, 0, -H, 1] ∧
                      PT4.HubN.Pm (x (PT4.HubN.V.s 1)) ![0, 0, 0, -E, 1] ∧
                        PT4.HubN.Pm (x (PT4.HubN.V.s 2)) ![0, -K, 1, 0, 0] ∧
                          PT4.HubN.Pm (x (PT4.HubN.V.s 3)) ![0, -K', 1, 0, 0] ∧
                            PT4.HubN.Pm (x (PT4.HubN.V.s 4)) ![0, -D, 0, -T, 1] ∧
                              PT4.HubN.Pm (x (PT4.HubN.V.s 5)) ![0, -t, 1, -t, 1] ∧
                                (∀ (c : ℝ),
                                    ![c, T - E, K * (T - E), -D, -(D * E)] ⬝ᵥ x (PT4.HubN.V.s 5) = 0 ∧
                                      ![c, T - E, K * (T - E), -D, -(D * E)] ⬝ᵥ x (PT4.HubN.V.s 9) = 0 ∧
                                        ![c, T - E, K * (T - E), -D, -(D * E)] ⬝ᵥ x (PT4.HubN.V.s 10) = 0) ∧
                                  (T - E) * (K - t) + D * (t - E) = 0 ∧
                                    PT4.HubN.Pm (x (PT4.HubN.V.s 6))
                                        ![(H - 1) * (T ^ 2 - D), -G, 0, -(G + H * D ^ 2), D ^ 2] ∧
                                      PT4.HubN.Pm (h (PT4.HubN.F.f 12)) ![0, 0, 0, D ^ 2, G + H * D ^ 2] ∧
                                        PT4.HubN.Pm (x (PT4.HubN.V.s 7))
                                            ![(H - 1) * (T ^ 2 - D) - D ^ 2 * (H - K), -(G + H * D ^ 2), D ^ 2,
                                              -(G + H * D ^ 2), D ^ 2] ∧
                                          ∃ (r : PT4.E5),
                                            r =
                                                ((H - K) * D ^ 2 * (D ^ 2 + G + H * D ^ 2)) • ![1, 1, 1, 1, 0] -
                                                    V • ![(H - 1) * (T ^ 2 - D), -G, 0, -(G + H * D ^ 2), D ^ 2] +
                                                  (V + D ^ 2 * (H - K)) •
                                                    ![(H - 1) * (T ^ 2 - D) - D ^ 2 * (H - K), -(G + H * D ^ 2),
                                                      D ^ 2, -(G + H * D ^ 2), D ^ 2] ∧
                                              PT4.HubN.Pm (x (PT4.HubN.V.s 8)) r ∧ r 4 = D ^ 4 * (H - K) ∧ 0 < r 4
```

```text
'CountingPolytopes.HubStepsThreeToSix.steps_3_to_6' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.HubS.Real n x h` (named `R`)
  - `6 ≤ n` (named `hn`)
  - `PT4.HubN.Fr x` (named `B`)

**Lean theorem** `CountingPolytopes.HubStepsThreeFour.form_Z_and_y4` (file `CountingPolytopes/Remarks/HubStepsThreeFour.lean`):

```lean
theorem CountingPolytopes.HubStepsThreeFour.form_Z_and_y4 {n : ℕ} {x : PT4.HubN.V → PT4.E5} {h : PT4.HubN.F → PT4.E5}
  (R : PT4.HubS.Real n x h) (hn : 6 ≤ n) (B : PT4.HubN.Fr x) :
  ∃ (H : ℝ) (D : ℝ) (E : ℝ) (K : ℝ) (t : ℝ) (T : ℝ) (G : ℝ),
    T = H + D ∧
      G = T ^ 2 * (t - T) + T ^ 2 - D * (t - T) - D + D ^ 3 ∧
        0 < D ∧
          PT4.HubN.Pm (x (PT4.HubN.V.s 0)) ![0, 0, 0, -H, 1] ∧
            PT4.HubN.Pm (x (PT4.HubN.V.s 1)) ![0, 0, 0, -E, 1] ∧
              PT4.HubN.Pm (x (PT4.HubN.V.s 2)) ![0, -K, 1, 0, 0] ∧
                (∀ (k : ℕ), 2 * k ≤ n → h (PT4.HubN.F.f 2) ⬝ᵥ x (PT4.HubN.V.Z k) = 0) ∧
                  h (PT4.HubN.F.f 2) ⬝ᵥ x (PT4.HubN.V.s 1) = 0 ∧
                    0 < h (PT4.HubN.F.f 2) ⬝ᵥ x (PT4.HubN.V.s 0) ∧
                      PT4.HubN.Pm (h (PT4.HubN.F.f 2)) ![T - E, E - T, -D, D, D * E] ∧
                        0 < T - E ∧
                          0 < K * (T - E) - D ∧
                            ∃ (Z2 : PT4.E5) (Z3 : PT4.E5) (y3 : PT4.E5) (y4 : PT4.E5),
                              Z2 = ![1, 1 - D, 1 + T, 1, 1] ∧
                                Z3 = ![1, 1 - D * (1 + T), 1 - D + T * (1 + T), 1 - D, 1 + T] ∧
                                  y3 = ![0, -t, 1, -t, 1] ∧
                                    PT4.HubN.Pm (x (PT4.HubN.V.Z 2)) Z2 ∧
                                      PT4.HubN.Pm (x (PT4.HubN.V.Z 3)) Z3 ∧
                                        PT4.HubN.Pm (x (PT4.HubN.V.s 5)) y3 ∧
                                          PT4.HubN.Pm (x (PT4.HubN.V.s 6)) y4 ∧
                                            y4 =
                                                (H * T ^ 2 - 2 * H * D - D ^ 2) • Z2 - (H ^ 2 + H * D - D) • Z3 +
                                                  (T ^ 2 - D) • y3 ∧
                                              y4 = ![(H - 1) * (T ^ 2 - D), -G, 0, -(G + H * D ^ 2), D ^ 2]
```

```text
'CountingPolytopes.HubStepsThreeFour.form_Z_and_y4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.HubS.Real n x h` (named `R`)
  - `6 ≤ n` (named `hn`)
  - `PT4.HubN.Fr x` (named `B`)

**Lean theorem** `CountingPolytopes.HubStepsTogether.steps_1_to_14` (file `CountingPolytopes/Remarks/HubStepsTogether.lean`):

```lean
theorem CountingPolytopes.HubStepsTogether.steps_1_to_14 {n : ℕ} {x : PT4.HubN.V → PT4.E5} {h : PT4.HubN.F → PT4.E5}
  (R : PT4.HubS.Real n x h) (hn : 6 ≤ n) (B : PT4.HubN.Fr x) :
  ∃ (H : ℝ) (D : ℝ) (s : ℝ) (E : ℝ) (K : ℝ) (K' : ℝ) (t : ℝ) (T : ℝ) (G : ℝ) (W : ℝ) (c : ℝ) (L : ℝ) (Th : ℝ),
    CountingPolytopes.HubStepsTogether.Steps x h H D s E K K' t T G W c L Th
```

```text
'CountingPolytopes.HubStepsTogether.steps_1_to_14' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.HubS.Real n x h` (named `R`)
  - `6 ≤ n` (named `hn`)
  - `PT4.HubN.Fr x` (named `B`)

**Definitions of the project:** [`PT4.HubN.V`](VERIFY.md#def-pt4-hubn-v), [`PT4.E5`](#def-pt4-e5), [`PT4.HubN.F`](VERIFY.md#def-pt4-hubn-f), [`PT4.HubS.Real`](#def-pt4-hubs-real), [`PT4.HubN.E1`](VERIFY.md#def-pt4-hubn-e1), [`PT4.HubN.E2`](VERIFY.md#def-pt4-hubn-e2), [`PT4.HubN.E3`](VERIFY.md#def-pt4-hubn-e3), [`PT4.HubN.Ok`](VERIFY.md#def-pt4-hubn-ok), [`PT4.HubN.Pt`](#def-pt4-hubn-pt), [`PT4.HubN.fo`](#def-pt4-hubn-fo), [`PT4.HubN.z2`](#def-pt4-hubn-z2), [`PT4.HubN.z3`](#def-pt4-hubn-z3), [`PT4.HubN.fm13`](#def-pt4-hubn-fm13), [`PT4.HubN.pt2`](#def-pt4-hubn-pt2), [`PT4.HubN.fm15`](#def-pt4-hubn-fm15), [`PT4.HubN.fm16`](#def-pt4-hubn-fm16), [`PT4.HubN.pt10`](#def-pt4-hubn-pt10), [`PT4.HubN.fm1`](#def-pt4-hubn-fm1), [`PT4.HubN.fm19`](#def-pt4-hubn-fm19), [`PT4.HubN.pt11`](#def-pt4-hubn-pt11), [`PT4.HubN.fm11`](#def-pt4-hubn-fm11), [`PT4.HubN.vv`](#def-pt4-hubn-vv), [`PT4.HubN.PA`](#def-pt4-hubn-pa), [`PT4.HubN.pt13`](#def-pt4-hubn-pt13), [`PT4.HubN.p2`](#def-pt4-hubn-p2), [`PT4.HubN.PZ`](#def-pt4-hubn-pz), [`PT4.HubN.pt14`](#def-pt4-hubn-pt14), [`PT4.HubN.fm6`](#def-pt4-hubn-fm6), [`PT4.HubN.Fr`](#def-pt4-hubn-fr), [`PT4.HubN.Pm`](#def-pt4-hubn-pm), [`PT4.HubN.St1`](#def-pt4-hubn-st1), [`PT4.HubN.pt3`](#def-pt4-hubn-pt3), [`PT4.HubN.pt12`](#def-pt4-hubn-pt12), [`CountingPolytopes.HubStepsTogether.Steps`](#def-countingpolytopes-hubstepstogether-steps).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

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

### 8.3, lemma

**Informal statement** (printed text):

> There is at most one triple $(H,D,s)$ with $H>1$, $D>0$, $\Theta>0$ and $e_1=e_2=e_3=0$.

**Status:** proved.

**Lean theorem** `CountingPolytopes.lem_state` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_state {H D s H' D' s' : ℝ} (h1 : 1 < H) (h2 : 0 < D)
  (h3 : 0 < H * (H + D) ^ 2 - 2 * H * D - D ^ 2) (h1' : 1 < H') (h2' : 0 < D')
  (h3' : 0 < H' * (H' + D') ^ 2 - 2 * H' * D' - D' ^ 2) (e1 : PT4.HubN.E1 H D s = 0) (e2 : PT4.HubN.E2 H D s = 0)
  (e3 : PT4.HubN.E3 H D s = 0) (e1' : PT4.HubN.E1 H' D' s' = 0) (e2' : PT4.HubN.E2 H' D' s' = 0)
  (e3' : PT4.HubN.E3 H' D' s' = 0) : H = H' ∧ D = D' ∧ s = s'
```

```text
'CountingPolytopes.lem_state' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 < H` (named `h1`)
  - `0 < D` (named `h2`)
  - `0 < H * (H + D) ^ 2 - 2 * H * D - D ^ 2` (named `h3`)
  - `1 < H'` (named `h1'`)
  - `0 < D'` (named `h2'`)
  - `0 < H' * (H' + D') ^ 2 - 2 * H' * D' - D' ^ 2` (named `h3'`)
  - `PT4.HubN.E1 H D s = 0` (named `e1`)
  - `PT4.HubN.E2 H D s = 0` (named `e2`)
  - `PT4.HubN.E3 H D s = 0` (named `e3`)
  - `PT4.HubN.E1 H' D' s' = 0` (named `e1'`)
  - `PT4.HubN.E2 H' D' s' = 0` (named `e2'`)
  - `PT4.HubN.E3 H' D' s' = 0` (named `e3'`)

**Definitions of the project:** [`PT4.HubN.E1`](VERIFY.md#def-pt4-hubn-e1), [`PT4.HubN.E2`](VERIFY.md#def-pt4-hubn-e2), [`PT4.HubN.E3`](VERIFY.md#def-pt4-hubn-e3).

**Second proof** `Short.Hub.state_short` (file `CountingPolytopes/ShortProofs/UniqueState.lean`):

```lean
theorem Short.Hub.state_short {H D s H' D' s' : ℝ} (h1 : 1 < H) (h2 : 0 < D) (h3 : 0 < H * (H + D) ^ 2 - 2 * H * D - D ^ 2)
  (h1' : 1 < H') (h2' : 0 < D') (h3' : 0 < H' * (H' + D') ^ 2 - 2 * H' * D' - D' ^ 2) (e1 : PT4.HubN.E1 H D s = 0)
  (e2 : PT4.HubN.E2 H D s = 0) (e3 : PT4.HubN.E3 H D s = 0) (e1' : PT4.HubN.E1 H' D' s' = 0)
  (e2' : PT4.HubN.E2 H' D' s' = 0) (e3' : PT4.HubN.E3 H' D' s' = 0) : H = H' ∧ D = D' ∧ s = s'
```

```text
'Short.Hub.state_short' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `E1`, `E2`, `E3` are the printed polynomials `e₁`, `e₂`, `e₃`, and `Θ` is written out.
- Second proof: `Short.Hub.state_short` in `ShortProofs/UniqueState.lean`, with the same statement. It follows the printed proof, and the first comment of the file names the steps that differ.

Reader verdicts:

- `CountingPolytopes.lem_state`: SAME, Lemma 8.3: Two triples with H > 1, D > 0, Theta > 0 and e_1 = e_2 = e_3 = 0 are equal; the three polynomials agree with the printed ones term by term. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `Short.Hub.state_short`: SAME, Lemma 8.3: The same statement as `lem_state`. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

### 8.4, lemma

**Informal statement** (printed text):

> There is a common zero $(H,D,s)$ of $e_1,e_2,e_3$ in the box
> \[\begin{aligned}
> |H-1.942419299156577680341142159189528980|&\le10^{-24},\\
> |D-4.204526622318936838237428782330401619|&\le10^{-18},\\
> |s-0.049204835667406831726009447094337453|&\le10^{-17}.
> \end{aligned}\]

**Status:** proved.

**Lean theorem** `CountingPolytopes.lem_box` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_box :
  ∃ (H : ℝ) (D : ℝ) (s : ℝ),
    |H - 1.942419299156577680341142159189528980| ≤ 1 / 10 ^ 24 ∧
      |D - 4.204526622318936838237428782330401619| ≤ 1 / 10 ^ 18 ∧
        |s - 49204835667406831726009447094337453e-36| ≤ 1 / 10 ^ 17 ∧
          PT4.HubN.E1 H D s = 0 ∧ PT4.HubN.E2 H D s = 0 ∧ PT4.HubN.E3 H D s = 0
```

```text
'CountingPolytopes.lem_box' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PT4.HubN.E1`](VERIFY.md#def-pt4-hubn-e1), [`PT4.HubN.E2`](VERIFY.md#def-pt4-hubn-e2), [`PT4.HubN.E3`](VERIFY.md#def-pt4-hubn-e3).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- None. The numbers of the box are the printed ones.

Reader verdicts:

- `CountingPolytopes.lem_box`: SAME, Lemma 8.4: A common zero with the three printed centres and the three printed bounds. Proposition 9.11 uses this triple. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

### 8.5, lemma

**Informal statement** (printed text):

> (a) Let $f_{j+2}=Tf_{j+1}-Df_j+y$ for all $j\ge i$. If $f_{i+1}>0$, $f_i\le f_{i+1}$ and $\omega f_{i+1}+y\ge0$, then $f_j>0$ for all $j>i$.
> (b) Let $f_{j+2}=Tf_{j+1}-Df_j+yD^{j+1}$ for all $j\ge i$. If $f_{i+1}>0$, $Df_i\le f_{i+1}$ and $\omega f_{i+1}+yD^{i+1}\ge0$, then $f_j>0$ for all $j>i$.
> (c) The second coordinate of $\Delta_k$ is positive for $k\ge1$. If $0<a\le b$, then $a(\Delta_k)_1+b(\Delta_k)_2>0$ for all $k\ge0$.

**Status:** proved.

**Lean theorem** `CountingPolytopes.lem_growth_a` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_growth_a {T D y : ℝ} {f : ℕ → ℝ} (hD : 0 < D) (hw : 0 ≤ T - D - 1) (i : ℕ)
  (r : ∀ (j : ℕ), i ≤ j → f (j + 2) = T * f (j + 1) - D * f j + y) (p : 0 < f (i + 1)) (q : f i ≤ f (i + 1))
  (s : 0 ≤ (T - D - 1) * f (i + 1) + y) (j : ℕ) : i < j → 0 < f j
```

```text
'CountingPolytopes.lem_growth_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `0 < D` (named `hD`)
  - `0 ≤ T - D - 1` (named `hw`)
  - `∀ (j : ℕ), i ≤ j → f (j + 2) = T * f (j + 1) - D * f j + y` (named `r`)
  - `0 < f (i + 1)` (named `p`)
  - `f i ≤ f (i + 1)` (named `q`)
  - `0 ≤ (T - D - 1) * f (i + 1) + y` (named `s`)
  - `i < j`

**Lean theorem** `CountingPolytopes.lem_growth_b` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_growth_b {T D y : ℝ} {f : ℕ → ℝ} (hD : 0 < D) (hw : 0 ≤ T - D - 1) (i : ℕ)
  (r : ∀ (j : ℕ), i ≤ j → f (j + 2) = T * f (j + 1) - D * f j + y * D ^ (j + 1)) (p : 0 < f (i + 1))
  (q : D * f i ≤ f (i + 1)) (s : 0 ≤ (T - D - 1) * f (i + 1) + y * D ^ (i + 1)) (j : ℕ) : i < j → 0 < f j
```

```text
'CountingPolytopes.lem_growth_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `0 < D` (named `hD`)
  - `0 ≤ T - D - 1` (named `hw`)
  - `∀ (j : ℕ), i ≤ j → f (j + 2) = T * f (j + 1) - D * f j + y * D ^ (j + 1)` (named `r`)
  - `0 < f (i + 1)` (named `p`)
  - `D * f i ≤ f (i + 1)` (named `q`)
  - `0 ≤ (T - D - 1) * f (i + 1) + y * D ^ (i + 1)` (named `s`)
  - `i < j`

**Lean theorem** `CountingPolytopes.lem_growth_c` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_growth_c {T D : ℝ} (hD : 0 < D) (hw : 0 ≤ T - D - 1) :
  (∀ (k : ℕ), 1 ≤ k → 0 < (PT4.HubN.ck T D k).2) ∧
    ∀ (a b : ℝ), 0 < a → a ≤ b → ∀ (k : ℕ), 0 < a * (PT4.HubN.ck T D k).1 + b * (PT4.HubN.ck T D k).2
```

```text
'CountingPolytopes.lem_growth_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `0 < D` (named `hD`)
  - `0 ≤ T - D - 1` (named `hw`)

**Definitions of the project:** [`PT4.HubN.ck`](#def-pt4-hubn-ck).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `ω` is written as `T - D - 1`. The hypotheses are `D > 0` and `ω ≥ 0`; in the paper `D > 0` and `ω > 0`.
- `ck T D k` is the vector `Δ_k`.

Reader verdicts:

- `CountingPolytopes.lem_growth_a`: STRONGER, Lemma 8.5 (a): The hypotheses and the conclusion agree, with every real T and D with D > 0 and omega >= 0; the paper has omega > 0. No printed clause is missing. A separate AI reader first read the Lean statement alone and then compared it with the printed text.
- `CountingPolytopes.lem_growth_b`: STRONGER, Lemma 8.5 (b): The hypotheses and the conclusion agree, with every real T and D with D > 0 and omega >= 0; the paper has omega > 0. No printed clause is missing. A separate AI reader first read the Lean statement alone and then compared it with the printed text.
- `CountingPolytopes.lem_growth_c`: STRONGER, Lemma 8.5 (c): Both clauses agree, with every real T and D with D > 0 and omega >= 0; the paper has omega > 0. The sequence is defined by its recurrence. No printed clause is missing. A separate AI reader read the Lean statement and its definitions alone, without the printed text and the proof, and then compared them with the printed text.

### Section 8.4, text of the section: a_1 > 0, (8.14), the equivalent system, the table of the sign changes and the separators; Table 8.2

**Informal statement** (printed text):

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

**Status:** proved.

**Lean theorem** `CountingPolytopes.HubPrinted.identities` (file `CountingPolytopes/Remarks/HubPrinted.lean`):

```lean
theorem CountingPolytopes.HubPrinted.identities (H D : ℝ) :
  CountingPolytopes.HubPrinted.a2 H D * CountingPolytopes.HubPrinted.b1 H D -
        CountingPolytopes.HubPrinted.a1 H D * CountingPolytopes.HubPrinted.b2 H D =
      D ^ 2 * PT4.HubN.F5 (H - 1) D ∧
    PT4.HubN.c2 H D * CountingPolytopes.HubPrinted.b1 H D ^ 2 -
          PT4.HubN.c1 H D * CountingPolytopes.HubPrinted.a1 H D * CountingPolytopes.HubPrinted.b1 H D -
        PT4.HubN.c0 H D * CountingPolytopes.HubPrinted.a1 H D ^ 2 =
      D ^ 3 * CountingPolytopes.HubPrinted.Th H D * PT4.HubN.F6 (H - 1) D
```

```text
'CountingPolytopes.HubPrinted.identities' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.HubPrinted.system_iff` (file `CountingPolytopes/Remarks/HubPrinted.lean`):

```lean
theorem CountingPolytopes.HubPrinted.system_iff {H D : ℝ} (hH : 1 < H) (hD : 0 < D)
  (hT : 0 < CountingPolytopes.HubPrinted.Th H D) (s : ℝ) :
  0 < CountingPolytopes.HubPrinted.a1 H D ∧
    (PT4.HubN.E1 H D s = 0 ∧ PT4.HubN.E2 H D s = 0 ∧ PT4.HubN.E3 H D s = 0 ↔
      s = CountingPolytopes.HubPrinted.b1 H D / CountingPolytopes.HubPrinted.a1 H D ∧
        PT4.HubN.F5 (H - 1) D = 0 ∧ PT4.HubN.F6 (H - 1) D = 0)
```

```text
'CountingPolytopes.HubPrinted.system_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 < H` (named `hH`)
  - `0 < D` (named `hD`)
  - `0 < CountingPolytopes.HubPrinted.Th H D` (named `hT`)

**Lean theorem** `CountingPolytopes.HubPrinted.separators` (file `CountingPolytopes/Remarks/HubPrinted.lean`):

```lean
theorem CountingPolytopes.HubPrinted.separators :
  CountingPolytopes.HubPrinted.block PT4.HubN.N6 5 [1 / 8, 1 / 4, 1 / 3, 1 / 2, 1, 2] ∧
    CountingPolytopes.HubPrinted.block PT4.HubN.M5 2 [3, 2, 7 / 4, 3 / 2, 7 / 5, 4 / 3, 5 / 4, 11 / 9] ∧
      CountingPolytopes.HubPrinted.block PT4.HubN.M6 0
        [5 / 7, 3 / 4, 4 / 5, 6 / 7, 1, 10 / 9, 6 / 5, 4 / 3, 7 / 5, 3 / 2, 5 / 3, 7 / 4, 9 / 5, 15 / 8, 2]
```

```text
'CountingPolytopes.HubPrinted.separators' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.HubPrinted.table_differences` (file `CountingPolytopes/Remarks/HubPrinted.lean`):

```lean
theorem CountingPolytopes.HubPrinted.table_differences (H D s : ℝ) (j : ℕ) :
  PT4.HubN.chi H D s ⬝ᵥ PT4.HubN.PZ (H + D) D (j + 1) - PT4.HubN.chi H D s ⬝ᵥ PT4.HubN.PZ (H + D) D j =
      CountingPolytopes.HubPrinted.entry H D j (CountingPolytopes.HubPrinted.kap H D s - (1 + s))
        (CountingPolytopes.HubPrinted.kap H D s * (H + D) - D - CountingPolytopes.HubPrinted.gT H D s) ∧
    PT4.HubN.chi H D s ⬝ᵥ PT4.HubN.PZ (H + D) D j - PT4.HubN.chi H D s ⬝ᵥ PT4.HubN.PA (H + D) D j =
        CountingPolytopes.HubPrinted.entry H D j 1 (CountingPolytopes.HubPrinted.kap H D s) ∧
      PT4.HubN.chi H D s ⬝ᵥ PT4.HubN.PZ (H + D) D j - PT4.HubN.chi H D s ⬝ᵥ PT4.HubN.PA (H + D) D (j + 1) =
          CountingPolytopes.HubPrinted.entry H D j (1 + s) (CountingPolytopes.HubPrinted.gT H D s) ∧
        PT4.HubN.cw H ⬝ᵥ PT4.HubN.PA (H + D) D (j + 1) - PT4.HubN.cw H ⬝ᵥ PT4.HubN.PA (H + D) D j =
            CountingPolytopes.HubPrinted.entry H D j 1 H ∧
          PT4.HubN.cu H D s ⬝ᵥ PT4.HubN.PZ (H + D) D (j + 1) - PT4.HubN.cu H D s ⬝ᵥ PT4.HubN.PZ (H + D) D j =
            CountingPolytopes.HubPrinted.entry H D (j + 1) 1 (CountingPolytopes.HubPrinted.kap H D s)
```

```text
'CountingPolytopes.HubPrinted.table_differences' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.HubPrinted.table_coefficients` (file `CountingPolytopes/Remarks/HubPrinted.lean`):

```lean
theorem CountingPolytopes.HubPrinted.table_coefficients {H D s : ℝ} (hH : 1 < H) (hD : 0 < D) (hs : 0 < s)
  (hL : 0 < H - 1 - s * (D ^ 2 + 1)) :
  (0 < CountingPolytopes.HubPrinted.kap H D s - (1 + s) ∧
      CountingPolytopes.HubPrinted.kap H D s - (1 + s) ≤
        CountingPolytopes.HubPrinted.kap H D s * (H + D) - D - CountingPolytopes.HubPrinted.gT H D s) ∧
    (0 < 1 ∧ 1 ≤ CountingPolytopes.HubPrinted.kap H D s) ∧
      (0 < 1 + s ∧ 1 + s ≤ CountingPolytopes.HubPrinted.gT H D s) ∧ 0 < 1 ∧ 1 ≤ H
```

```text
'CountingPolytopes.HubPrinted.table_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 < H` (named `hH`)
  - `0 < D` (named `hD`)
  - `0 < s` (named `hs`)
  - `0 < H - 1 - s * (D ^ 2 + 1)` (named `hL`)

**Lean theorem** `CountingPolytopes.OneSolutionText.equivalent_system` (file `CountingPolytopes/Remarks/OneSolutionText.lean`):

```lean
theorem CountingPolytopes.OneSolutionText.equivalent_system (H D T Θ a1 b1 a2 b2 : ℝ) (hH : 1 < H) (hD : 0 < D)
  (hT : T = H + D) (hΘ : Θ = H * T ^ 2 - 2 * H * D - D ^ 2) (h0 : 0 < Θ)
  (h1 : ∀ (s : ℝ), PT4.HubN.E1 H D s = a1 * s - b1) (h2 : ∀ (s : ℝ), PT4.HubN.E2 H D s = a2 * s - b2) :
  a1 = D ^ 4 * (T ^ 2 + H + 1) ∧
    0 < a1 ∧
      a1 * PT4.HubN.E2 H D (b1 / a1) = D ^ 2 * PT4.HubN.F5 (H - 1) D ∧
        a1 ^ 2 * PT4.HubN.E3 H D (b1 / a1) = D ^ 3 * Θ * PT4.HubN.F6 (H - 1) D ∧
          ∀ (s : ℝ),
            PT4.HubN.E1 H D s = 0 ∧ PT4.HubN.E2 H D s = 0 ∧ PT4.HubN.E3 H D s = 0 ↔
              s = b1 / a1 ∧ PT4.HubN.F5 (H - 1) D = 0 ∧ PT4.HubN.F6 (H - 1) D = 0
```

```text
'CountingPolytopes.OneSolutionText.equivalent_system' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 < H` (named `hH`)
  - `0 < D` (named `hD`)
  - `T = H + D` (named `hT`)
  - `Θ = H * T ^ 2 - 2 * H * D - D ^ 2` (named `hΘ`)
  - `0 < Θ` (named `h0`)
  - `∀ (s : ℝ), PT4.HubN.E1 H D s = a1 * s - b1` (named `h1`)
  - `∀ (s : ℝ), PT4.HubN.E2 H D s = a2 * s - b2` (named `h2`)

**Lean theorem** `CountingPolytopes.OneSolutionText.table` (file `CountingPolytopes/Remarks/OneSolutionText.lean`):

```lean
theorem CountingPolytopes.OneSolutionText.table :
  (PT4.HubN.N5.length = 9 ∧
      (∀ i < 6, CountingPolytopes.OneSolutionText.Plus (PT4.HubN.N5.getD i [])) ∧
        CountingPolytopes.OneSolutionText.MinusPlus (PT4.HubN.N5.getD 6 []) ∧
          ∀ i < 9, 7 ≤ i → CountingPolytopes.OneSolutionText.Minus (PT4.HubN.N5.getD i [])) ∧
    (PT4.HubN.N6.length = 14 ∧
        (∀ i < 5, CountingPolytopes.OneSolutionText.Plus (PT4.HubN.N6.getD i [])) ∧
          (∀ i < 12, 5 ≤ i → CountingPolytopes.OneSolutionText.MinusPlus (PT4.HubN.N6.getD i [])) ∧
            (∀ i < 14, 12 ≤ i → CountingPolytopes.OneSolutionText.Minus (PT4.HubN.N6.getD i [])) ∧
              CountingPolytopes.OneSolutionText.Sep PT4.HubN.N6 5 [1 / 8, 1 / 4, 1 / 3, 1 / 2, 1, 2]) ∧
      (PT4.HubN.M5.length = 11 ∧
          (∀ i < 2, CountingPolytopes.OneSolutionText.Plus (PT4.HubN.M5.getD i [])) ∧
            (∀ i < 11, 2 ≤ i → CountingPolytopes.OneSolutionText.PlusMinus (PT4.HubN.M5.getD i [])) ∧
              CountingPolytopes.OneSolutionText.Sep PT4.HubN.M5 2 [3, 2, 7 / 4, 3 / 2, 7 / 5, 4 / 3, 5 / 4, 11 / 9]) ∧
        PT4.HubN.M6.length = 16 ∧
          (∀ i < 16, CountingPolytopes.OneSolutionText.MinusPlus (PT4.HubN.M6.getD i [])) ∧
            CountingPolytopes.OneSolutionText.Sep PT4.HubN.M6 0
              [5 / 7, 3 / 4, 4 / 5, 6 / 7, 1, 10 / 9, 6 / 5, 4 / 3, 7 / 5, 3 / 2, 5 / 3, 7 / 4, 9 / 5, 15 / 8, 2]
```

```text
'CountingPolytopes.OneSolutionText.table' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`CountingPolytopes.HubPrinted.a2`](#def-countingpolytopes-hubprinted-a2), [`CountingPolytopes.HubPrinted.b1`](#def-countingpolytopes-hubprinted-b1), [`CountingPolytopes.HubPrinted.a1`](#def-countingpolytopes-hubprinted-a1), [`CountingPolytopes.HubPrinted.b2`](#def-countingpolytopes-hubprinted-b2), [`PT4.HubN.F5`](#def-pt4-hubn-f5), [`PT4.HubN.c2`](VERIFY.md#def-pt4-hubn-c2), [`PT4.HubN.c1`](VERIFY.md#def-pt4-hubn-c1), [`PT4.HubN.c0`](VERIFY.md#def-pt4-hubn-c0), [`CountingPolytopes.HubPrinted.Th`](#def-countingpolytopes-hubprinted-th), [`PT4.HubN.F6`](#def-pt4-hubn-f6), [`PT4.HubN.E1`](VERIFY.md#def-pt4-hubn-e1), [`PT4.HubN.E2`](VERIFY.md#def-pt4-hubn-e2), [`PT4.HubN.E3`](VERIFY.md#def-pt4-hubn-e3), [`CountingPolytopes.HubPrinted.block`](#def-countingpolytopes-hubprinted-block), [`PT4.HubN.N6`](#def-pt4-hubn-n6), [`PT4.HubN.M5`](#def-pt4-hubn-m5), [`PT4.HubN.M6`](#def-pt4-hubn-m6), [`PT4.HubN.chi`](#def-pt4-hubn-chi), [`PT4.HubN.PZ`](#def-pt4-hubn-pz), [`CountingPolytopes.HubPrinted.entry`](#def-countingpolytopes-hubprinted-entry), [`CountingPolytopes.HubPrinted.kap`](#def-countingpolytopes-hubprinted-kap), [`CountingPolytopes.HubPrinted.gT`](#def-countingpolytopes-hubprinted-gt), [`PT4.HubN.PA`](#def-pt4-hubn-pa), [`PT4.HubN.cw`](#def-pt4-hubn-cw), [`PT4.HubN.cu`](#def-pt4-hubn-cu), [`PT4.HubN.N5`](#def-pt4-hubn-n5), [`CountingPolytopes.OneSolutionText.Plus`](#def-countingpolytopes-onesolutiontext-plus), [`CountingPolytopes.OneSolutionText.MinusPlus`](#def-countingpolytopes-onesolutiontext-minusplus), [`CountingPolytopes.OneSolutionText.Minus`](#def-countingpolytopes-onesolutiontext-minus), [`CountingPolytopes.OneSolutionText.Sep`](#def-countingpolytopes-onesolutiontext-sep), [`CountingPolytopes.OneSolutionText.PlusMinus`](#def-countingpolytopes-onesolutiontext-plusminus).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

Reader verdicts:

- `CountingPolytopes.HubPrinted.identities`: SAME, (8.14): Both identities; e_1, e_2, c_0, c_1, c_2, a_1 and lists (A1), (A2) equal the printed ones (exact check). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubPrinted.system_iff`: SAME, Section 8.4, equivalent system: a_1>0 and the printed equivalence; the hypothesis Theta>0 is redundant but is also printed. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubPrinted.separators`: SAME, Section 8.4, the separators: All 29 printed separators, with the printed rows and signs. The "Change" column is not part of it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubPrinted.table_differences`: SAME, Table 8.2, the differences (8.15): All five rows, with the printed i, a, b, for every j; Delta_k enters through the printed recursion Delta_{k+1}=M Delta_k. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.HubPrinted.table_coefficients`: SAME, Table 8.2 and the text after (8.15), 0<a<=b: All pairs a, b of the five rows, under H>1, D>0, s>0, Lambda>0 from (8.9). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.OneSolutionText.equivalent_system`: SAME, Section 8.4, proof of Lemma 8.3, a_1 > 0 and the equivalent system: a_1 = D^4(T^2+H+1) > 0, both identities in the form a_1 e_2 and a_1^2 e_3 at s = b_1/a_1, and the equivalence, for H > 1, D > 0, Theta > 0 as in the lemma. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.OneSolutionText.table`: SAME, Section 8.4, the table in the proof of Lemma 8.3: All four lines (rows, change, separators) and the signs of the rows before and after each block; the four lists of integers are the printed ones. The rule of Descartes, property (S) and the link of the lists (A3), (A4) to Phi and Psi are not part of it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

### Section 8.4, text of the proof of Lemma 8.3: the two expansions, property (S) for the lists (A1) to (A4), the zeros of the rows, and the comparison along the rays

**Informal statement** (printed text):

> Say $p(t)$ has property (S) if its coefficients in ascending order are first positive ($m\ge1$ terms) and then nonpositive.
>
> By Descartes' rule each such row has one positive zero. The zeros of two adjacent rows lie on different sides of their separator. Hence from row to row the zeros increase strictly in the $-\to+$ blocks and decrease strictly in the $+\to-$ block. [...] Hence a nonpositive row forces every subsequent row to be negative. This gives (S) in all four lists [...]
>
> At a common zero $(\omega_1,D_1)$ take $c=D_1/(2\omega_1+1)$. [...] Along this ray (S) gives $\Phi<0<\Psi$ for every $\omega>\omega_1$. But at any fixed $\omega$ admitting a common positive zero in $D$, property (S) in $D$ gives $\Phi,\Psi$ identical signs everywhere on $D>0$. [...] Thus $\omega$ is unique.

**Status:** proved.

**Lean theorem** `PT4.HubN.desN6` (file `Library/Hub/State.lean`):

```lean
theorem PT4.HubN.desN6 {w : ℝ} (h0 : 0 < w) : PT4.HubN.Des (List.map (fun (r : List ℤ) ↦ PT4.HubN.evZ r w) PT4.HubN.N6)
```

```text
'PT4.HubN.desN6' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `0 < w` (named `h0`)

**Lean theorem** `PT4.HubN.desM5` (file `Library/Hub/State.lean`):

```lean
theorem PT4.HubN.desM5 {c : ℝ} (h0 : 0 < c) : PT4.HubN.Des (List.map (fun (r : List ℤ) ↦ PT4.HubN.evZ r c) PT4.HubN.M5)
```

```text
'PT4.HubN.desM5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `0 < c` (named `h0`)

**Lean theorem** `PT4.HubN.desM6` (file `Library/Hub/State.lean`):

```lean
theorem PT4.HubN.desM6 {c : ℝ} (h0 : 0 < c) : PT4.HubN.Des (List.map (fun (r : List ℤ) ↦ PT4.HubN.evZ r c) PT4.HubN.M6)
```

```text
'PT4.HubN.desM6' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `0 < c` (named `h0`)

**Lean theorem** `CountingPolytopes.HubAppendix.property_S` (file `CountingPolytopes/Remarks/HubAppendix.lean`):

```lean
theorem CountingPolytopes.HubAppendix.property_S {w c : ℝ} (hw : 0 < w) (hc : 0 < c) :
  (List.Pairwise (fun (x y : ℝ) ↦ x ≤ 0 → y < 0) (List.map (fun (r : List ℤ) ↦ PT4.HubN.evZ r w) PT4.HubN.N5) ∧
      List.Pairwise (fun (x y : ℝ) ↦ x ≤ 0 → y < 0) (List.map (fun (r : List ℤ) ↦ PT4.HubN.evZ r w) PT4.HubN.N6) ∧
        List.Pairwise (fun (x y : ℝ) ↦ x ≤ 0 → y < 0) (List.map (fun (r : List ℤ) ↦ PT4.HubN.evZ r c) PT4.HubN.M5) ∧
          List.Pairwise (fun (x y : ℝ) ↦ x ≤ 0 → y < 0)
            (List.map (fun (r : List ℤ) ↦ PT4.HubN.evZ r c) PT4.HubN.M6)) ∧
    CountingPolytopes.HubAppendix.PropS (List.map (fun (r : List ℤ) ↦ PT4.HubN.evZ r w) PT4.HubN.N5) ∧
      CountingPolytopes.HubAppendix.PropS (List.map (fun (r : List ℤ) ↦ PT4.HubN.evZ r w) PT4.HubN.N6) ∧
        CountingPolytopes.HubAppendix.PropS (List.map (fun (r : List ℤ) ↦ PT4.HubN.evZ r c) PT4.HubN.M5) ∧
          (0 < PT4.HubN.evZ (PT4.HubN.M6.headD []) c →
              CountingPolytopes.HubAppendix.PropS (List.map (fun (r : List ℤ) ↦ PT4.HubN.evZ r c) PT4.HubN.M6)) ∧
            (PT4.HubN.evZ (PT4.HubN.M6.headD []) c ≤ 0 → ∀ (v : ℝ), 0 < v → -PT4.HubN.F6 v (c * (2 * v + 1)) < 0)
```

```text
'CountingPolytopes.HubAppendix.property_S' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `0 < w` (named `hw`)
  - `0 < c` (named `hc`)

**Lean theorem** `CountingPolytopes.HubAppendix.expansion` (file `CountingPolytopes/Remarks/HubAppendix.lean`):

```lean
theorem CountingPolytopes.HubAppendix.expansion (H D T a1 b1 a2 b2 : ℝ) (hT : T = H + D)
  (h1 : ∀ (s : ℝ), PT4.HubN.E1 H D s = a1 * s - b1) (h2 : ∀ (s : ℝ), PT4.HubN.E2 H D s = a2 * s - b2) :
  a1 = D ^ 4 * (T ^ 2 + H + 1) ∧
    a2 * b1 - a1 * b2 = D ^ 2 * PT4.HubN.F5 (H - 1) D ∧
      (∀ (s : ℝ), PT4.HubN.E3 H D s = PT4.HubN.c2 H D * s ^ 2 - PT4.HubN.c1 H D * s - PT4.HubN.c0 H D) ∧
        PT4.HubN.c2 H D * b1 ^ 2 - PT4.HubN.c1 H D * a1 * b1 - PT4.HubN.c0 H D * a1 ^ 2 =
          D ^ 3 * (H * T ^ 2 - 2 * H * D - D ^ 2) * PT4.HubN.F6 (H - 1) D
```

```text
'CountingPolytopes.HubAppendix.expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `T = H + D` (named `hT`)
  - `∀ (s : ℝ), PT4.HubN.E1 H D s = a1 * s - b1` (named `h1`)
  - `∀ (s : ℝ), PT4.HubN.E2 H D s = a2 * s - b2` (named `h2`)

**Lean theorem** `Short.Hub.propS` (file `CountingPolytopes/ShortProofs/UniqueState.lean`):

```lean
theorem Short.Hub.propS {a : ℝ} {l : List ℝ} (h : Short.Hub.Falls (a :: l)) (ha : 0 < a) :
  ∃ (m : ℕ), ∀ {s t : ℝ}, 0 < s → s < t → PT4.HubN.evL (a :: l) t * s ^ m < PT4.HubN.evL (a :: l) s * t ^ m
```

```text
'Short.Hub.propS' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Short.Hub.Falls (a :: l)` (named `h`)
  - `0 < a` (named `ha`)

**Lean theorem** `CountingPolytopes.PropertySign.strictAnti` (file `CountingPolytopes/Remarks/PropertySign.lean`):

```lean
theorem CountingPolytopes.PropertySign.strictAnti {p : Polynomial ℝ} {m : ℕ} (h : CountingPolytopes.PropertySign.HasS p m) :
  StrictAntiOn (fun (t : ℝ) ↦ Polynomial.eval t p / t ^ m) (Set.Ioi 0)
```

```text
'CountingPolytopes.PropertySign.strictAnti' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CountingPolytopes.PropertySign.HasS p m` (named `h`)

**Lean theorem** `CountingPolytopes.PropertySign.term_antitoneOn` (file `CountingPolytopes/Remarks/PropertySignTerms.lean`):

```lean
theorem CountingPolytopes.PropertySign.term_antitoneOn {p : Polynomial ℝ} {m : ℕ}
  (h : CountingPolytopes.PropertySign.HasS p m) (i : ℕ) :
  AntitoneOn (fun (t : ℝ) ↦ p.coeff i * t ^ (↑i - ↑m)) (Set.Ioi 0)
```

```text
'CountingPolytopes.PropertySign.term_antitoneOn' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CountingPolytopes.PropertySign.HasS p m` (named `h`)

**Lean theorem** `CountingPolytopes.PropertySign.constant_term_strictAntiOn` (file `CountingPolytopes/Remarks/PropertySignTerms.lean`):

```lean
theorem CountingPolytopes.PropertySign.constant_term_strictAntiOn {p : Polynomial ℝ} {m : ℕ}
  (h : CountingPolytopes.PropertySign.HasS p m) :
  0 < p.coeff 0 ∧ StrictAntiOn (fun (t : ℝ) ↦ p.coeff 0 * t ^ (-↑m)) (Set.Ioi 0)
```

```text
'CountingPolytopes.PropertySign.constant_term_strictAntiOn' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CountingPolytopes.PropertySign.HasS p m` (named `h`)

**Lean theorem** `CountingPolytopes.PropertySign.strictAnti_by_terms` (file `CountingPolytopes/Remarks/PropertySignTerms.lean`):

```lean
theorem CountingPolytopes.PropertySign.strictAnti_by_terms {p : Polynomial ℝ} {m : ℕ}
  (h : CountingPolytopes.PropertySign.HasS p m) : StrictAntiOn (fun (t : ℝ) ↦ Polynomial.eval t p / t ^ m) (Set.Ioi 0)
```

```text
'CountingPolytopes.PropertySign.strictAnti_by_terms' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CountingPolytopes.PropertySign.HasS p m` (named `h`)

**Lean theorem** `CountingPolytopes.PropertySign.separates` (file `CountingPolytopes/Remarks/PropertySign.lean`):

```lean
theorem CountingPolytopes.PropertySign.separates {p : Polynomial ℝ} {m : ℕ} (h : CountingPolytopes.PropertySign.HasS p m)
  {z : ℝ} (hz : 0 < z) (h0 : Polynomial.eval z p = 0) :
  (∀ (t : ℝ), 0 < t → t < z → 0 < Polynomial.eval t p) ∧ ∀ (t : ℝ), z < t → Polynomial.eval t p < 0
```

```text
'CountingPolytopes.PropertySign.separates' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CountingPolytopes.PropertySign.HasS p m` (named `h`)
  - `0 < z` (named `hz`)
  - `Polynomial.eval z p = 0` (named `h0`)

**Lean theorem** `Short.Hub.Block.zeros` (file `CountingPolytopes/ShortProofs/UniqueState.lean`):

```lean
theorem Short.Hub.Block.zeros {m : List ℤ → ℕ} {rs : List (List ℤ)} {bs : List ℝ} {a : ℝ} :
  Short.Hub.Block m a rs bs →
    ∃ (zs : List ℝ),
      List.Forall₂ Short.Hub.Zero rs zs ∧ (∀ z ∈ zs, a < z) ∧ List.Pairwise (fun (x1 x2 : ℝ) ↦ x1 < x2) zs
```

```text
'Short.Hub.Block.zeros' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Short.Hub.Block m a rs bs`

**Lean theorem** `Short.Hub.ray` (file `CountingPolytopes/ShortProofs/UniqueState.lean`):

```lean
theorem Short.Hub.ray {w1 D1 : ℝ} (hw1 : 0 < w1) (hD1 : 0 < D1) (a1 : PT4.HubN.F5 w1 D1 = 0) (b1 : PT4.HubN.F6 w1 D1 = 0)
  {w : ℝ} (hw : w1 < w) :
  PT4.HubN.F5 w (D1 / (2 * w1 + 1) * (2 * w + 1)) < 0 ∧ 0 < PT4.HubN.F6 w (D1 / (2 * w1 + 1) * (2 * w + 1))
```

```text
'Short.Hub.ray' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `0 < w1` (named `hw1`)
  - `0 < D1` (named `hD1`)
  - `PT4.HubN.F5 w1 D1 = 0` (named `a1`)
  - `PT4.HubN.F6 w1 D1 = 0` (named `b1`)
  - `w1 < w` (named `hw`)

**Lean theorem** `Short.Hub.agree` (file `CountingPolytopes/ShortProofs/UniqueState.lean`):

```lean
theorem Short.Hub.agree {w D2 : ℝ} (hw : 0 < w) (hD2 : 0 < D2) (a2 : PT4.HubN.F5 w D2 = 0) (b2 : PT4.HubN.F6 w D2 = 0) {D : ℝ}
  (hD : 0 < D) : ¬(PT4.HubN.F5 w D < 0 ∧ 0 < PT4.HubN.F6 w D)
```

```text
'Short.Hub.agree' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `0 < w` (named `hw`)
  - `0 < D2` (named `hD2`)
  - `PT4.HubN.F5 w D2 = 0` (named `a2`)
  - `PT4.HubN.F6 w D2 = 0` (named `b2`)
  - `0 < D` (named `hD`)

**Lean theorem** `CountingPolytopes.HubZeros.printed_zeros` (file `CountingPolytopes/Remarks/HubZeros.lean`):

```lean
theorem CountingPolytopes.HubZeros.printed_zeros :
  (∃! t : ℝ, 0 < t ∧ PT4.HubN.evZ (PT4.HubN.N5.getD 6 []) t = 0) ∧
    (∃ (z : ℕ → ℝ),
        CountingPolytopes.HubZeros.RowZeros PT4.HubN.N6 5 11 z ∧
          (∀ j < 6,
              z (5 + j) < ↑([1 / 8, 1 / 4, 1 / 3, 1 / 2, 1, 2].getD j 0) ∧
                ↑([1 / 8, 1 / 4, 1 / 3, 1 / 2, 1, 2].getD j 0) < z (5 + j + 1)) ∧
            StrictMonoOn z (Set.Icc 5 11)) ∧
      (∃ (z : ℕ → ℝ),
          CountingPolytopes.HubZeros.RowZeros PT4.HubN.M5 2 10 z ∧
            (∀ j < 8,
                z (2 + j + 1) < ↑([3, 2, 7 / 4, 3 / 2, 7 / 5, 4 / 3, 5 / 4, 11 / 9].getD j 0) ∧
                  ↑([3, 2, 7 / 4, 3 / 2, 7 / 5, 4 / 3, 5 / 4, 11 / 9].getD j 0) < z (2 + j)) ∧
              StrictAntiOn z (Set.Icc 2 10)) ∧
        ∃ (z : ℕ → ℝ),
          CountingPolytopes.HubZeros.RowZeros PT4.HubN.M6 0 15 z ∧
            (∀ j < 15,
                z (0 + j) <
                    ↑([5 / 7, 3 / 4, 4 / 5, 6 / 7, 1, 10 / 9, 6 / 5, 4 / 3, 7 / 5, 3 / 2, 5 / 3, 7 / 4, 9 / 5, 15 / 8,
                            2].getD
                        j 0) ∧
                  ↑([5 / 7, 3 / 4, 4 / 5, 6 / 7, 1, 10 / 9, 6 / 5, 4 / 3, 7 / 5, 3 / 2, 5 / 3, 7 / 4, 9 / 5, 15 / 8,
                            2].getD
                        j 0) <
                    z (0 + j + 1)) ∧
              StrictMonoOn z (Set.Icc 0 15)
```

```text
'CountingPolytopes.HubZeros.printed_zeros' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.HubZeros.descartes_up` (file `CountingPolytopes/Remarks/HubZeros.lean`):

```lean
theorem CountingPolytopes.HubZeros.descartes_up {r : List ℤ} (h : CountingPolytopes.OneSolutionText.MinusPlus r) :
  ∃ (z : ℝ), 0 < z ∧ Short.Hub.Zero r z
```

```text
'CountingPolytopes.HubZeros.descartes_up' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CountingPolytopes.OneSolutionText.MinusPlus r` (named `h`)

**Lean theorem** `CountingPolytopes.HubZeros.descartes_down` (file `CountingPolytopes/Remarks/HubZeros.lean`):

```lean
theorem CountingPolytopes.HubZeros.descartes_down {r : List ℤ} (h : CountingPolytopes.OneSolutionText.PlusMinus r) :
  ∃ (z : ℝ),
    0 < z ∧
      PT4.HubN.evZ r z = 0 ∧
        (∀ (t : ℝ), 0 < t → t < z → 0 < PT4.HubN.evZ r t) ∧ ∀ (t : ℝ), z < t → PT4.HubN.evZ r t < 0
```

```text
'CountingPolytopes.HubZeros.descartes_down' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CountingPolytopes.OneSolutionText.PlusMinus r` (named `h`)

**Lean theorem** `CountingPolytopes.HubZeros.identical_signs` (file `CountingPolytopes/Remarks/HubZeros.lean`):

```lean
theorem CountingPolytopes.HubZeros.identical_signs {w D2 : ℝ} (hw : 0 < w) (hD2 : 0 < D2) (a2 : PT4.HubN.F5 w D2 = 0)
  (b2 : PT4.HubN.F6 w D2 = 0) :
  (∀ (D : ℝ), 0 < D → SignType.sign (PT4.HubN.F5 w D) = SignType.sign (PT4.HubN.F6 w D)) ∧
    (∀ (D : ℝ), 0 < D → D < D2 → 0 < PT4.HubN.F5 w D ∧ 0 < PT4.HubN.F6 w D) ∧
      ∀ (D : ℝ), D2 < D → PT4.HubN.F5 w D < 0 ∧ PT4.HubN.F6 w D < 0
```

```text
'CountingPolytopes.HubZeros.identical_signs' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `0 < w` (named `hw`)
  - `0 < D2` (named `hD2`)
  - `PT4.HubN.F5 w D2 = 0` (named `a2`)
  - `PT4.HubN.F6 w D2 = 0` (named `b2`)

**Definitions of the project:** [`PT4.HubN.Des`](#def-pt4-hubn-des), [`PT4.HubN.evZ`](VERIFY.md#def-pt4-hubn-evz), [`PT4.HubN.N6`](#def-pt4-hubn-n6), [`PT4.HubN.M5`](#def-pt4-hubn-m5), [`PT4.HubN.M6`](#def-pt4-hubn-m6), [`PT4.HubN.N5`](#def-pt4-hubn-n5), [`CountingPolytopes.HubAppendix.PropS`](#def-countingpolytopes-hubappendix-props), [`PT4.HubN.F6`](#def-pt4-hubn-f6), [`PT4.HubN.E1`](VERIFY.md#def-pt4-hubn-e1), [`PT4.HubN.E2`](VERIFY.md#def-pt4-hubn-e2), [`PT4.HubN.F5`](#def-pt4-hubn-f5), [`PT4.HubN.E3`](VERIFY.md#def-pt4-hubn-e3), [`PT4.HubN.c2`](VERIFY.md#def-pt4-hubn-c2), [`PT4.HubN.c1`](VERIFY.md#def-pt4-hubn-c1), [`PT4.HubN.c0`](VERIFY.md#def-pt4-hubn-c0), [`Short.Hub.Falls`](#def-short-hub-falls), [`PT4.HubN.evL`](#def-pt4-hubn-evl), [`CountingPolytopes.PropertySign.HasS`](#def-countingpolytopes-propertysign-hass), [`Short.Hub.Block`](#def-short-hub-block), [`Short.Hub.Zero`](#def-short-hub-zero), [`CountingPolytopes.HubZeros.RowZeros`](#def-countingpolytopes-hubzeros-rowzeros), [`CountingPolytopes.OneSolutionText.MinusPlus`](#def-countingpolytopes-onesolutiontext-minusplus), [`CountingPolytopes.OneSolutionText.PlusMinus`](#def-countingpolytopes-onesolutiontext-plusminus).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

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

### 9.1, proposition

**Informal statement** (printed text):

> There is a projectively unique $4$-polytope with $21$ vertices.

**Status:** proved.

**Lean theorem** `CountingPolytopes.prop_21` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.prop_21 : ∃ (v : Fin 21 → Fin 4 → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

```text
'CountingPolytopes.prop_21' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- None.

Reader verdicts:

- `CountingPolytopes.prop_21`: SAME, Proposition 9.1: A projectively unique 4-polytope with 21 vertices. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

### 9.2, lemma

**Informal statement** (printed text):

> After a linear change of coordinates and positive or negative factors for the vectors,
> \[
> v_1=e_1,\quad v_7=e_2,\quad v_{14}=e_3,\quad v_3=e_4,\quad v_0=e_5,\quad v_{15}=(1,1,1,1,1),
> \]
> where $e_1,\dots,e_5$ is the standard basis. There are unique numbers $x,q,a,u,k,C$ such that, up to factors,
> \begin{gather*}
> F_7=(1,-x,0,0,x-1),\qquad F_{10}=(0,0,0,-q,1),\qquad v_{16}=(a,a,1,k,a),\\
> F_5=(-x,\;x^2-xu+x+C,\;x(u-x),\;0,\;0).
> \end{gather*}

**Status:** proved.

**Lean theorem** `Short.Six.lem_frame21` (file `CountingPolytopes/ShortProofs/SixNumbers.lean`):

```lean
theorem Short.Six.lem_frame21 {x : Fin 21 → PT4.E5} {h : Fin 25 → Module.Dual ℝ PT4.E5}
  (R : Short.Table.Realization Short.Six.T21 4 x h) :
  (∃ (g : PT4.E5 ≃ₗ[ℝ] PT4.E5), Short.Six.Frame g x) ∧
    ∃ (p : Short.Six.Numbers),
      ∀ (g : PT4.E5 ≃ₗ[ℝ] PT4.E5), Short.Six.Frame g x → ∀ (p' : Short.Six.Numbers), Short.Six.Shape g x h p' ↔ p' = p
```

```text
'Short.Six.lem_frame21' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Short.Table.Realization Short.Six.T21 4 x h` (named `R`)

**Lean theorem** `CountingPolytopes.lem_frame21` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_frame21 {X : ℕ → Fin 5 → ℝ} (G : PT4.T21.Geo X) :
  ∃ (g : (Fin 5 → ℝ) ≃ₗ[ℝ] Fin 5 → ℝ) (x : ℝ) (q : ℝ) (a : ℝ) (u : ℝ) (k : ℝ) (C : ℝ),
    PT4.T21.Raw (PT4.T21.pl g X) x q a u k C
```

```text
'CountingPolytopes.lem_frame21' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.T21.Geo X` (named `G`)

**Definitions of the project:** [`PT4.E5`](#def-pt4-e5), [`Short.Table.Realization`](VERIFY.md#def-short-table-realization), [`Short.Six.T21`](#def-short-six-t21), [`Short.Six.Frame`](#def-short-six-frame), [`Short.Six.Numbers`](#def-short-six-numbers), [`Short.Six.Shape`](#def-short-six-shape), [`PT4.T21.Geo`](#def-pt4-t21-geo), [`PT4.T21.Raw`](#def-pt4-t21-raw), [`PT4.T21.pl`](#def-pt4-t21-pl).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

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

### 9.3, lemma

**Informal statement** (printed text):

> The numbers $x,q,a,u,k,C$ determine all vectors $v_i$ and all forms $F_j$ up to factors.

**Status:** proved.

**Lean theorem** `Short.Six.lem_steps21` (file `CountingPolytopes/ShortProofs/SixNumbers.lean`):

```lean
theorem Short.Six.lem_steps21 {x x' : Fin 21 → PT4.E5} {h h' : Fin 25 → Module.Dual ℝ PT4.E5} {g g' : PT4.E5 ≃ₗ[ℝ] PT4.E5}
  {p : Short.Six.Numbers} (R : Short.Table.Realization Short.Six.T21 4 x h)
  (R' : Short.Table.Realization Short.Six.T21 4 x' h') (hg : Short.Six.Frame g x) (hg' : Short.Six.Frame g' x')
  (hs : Short.Six.Shape g x h p) (hs' : Short.Six.Shape g' x' h' p) :
  (∀ (v : Fin 21), ∃ (s : ℝ), s ≠ 0 ∧ g'.symm (x' v) = s • g.symm (x v)) ∧
    ∀ (f : Fin 25), ∃ (s : ℝ), s ≠ 0 ∧ ∀ (y : PT4.E5), (h' f) (g' y) = s * (h f) (g y)
```

```text
'Short.Six.lem_steps21' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Short.Table.Realization Short.Six.T21 4 x h` (named `R`)
  - `Short.Table.Realization Short.Six.T21 4 x' h'` (named `R'`)
  - `Short.Six.Frame g x` (named `hg`)
  - `Short.Six.Frame g' x'` (named `hg'`)
  - `Short.Six.Shape g x h p` (named `hs`)
  - `Short.Six.Shape g' x' h' p` (named `hs'`)

**Lean theorem** `CountingPolytopes.lem_steps21` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_steps21 {X : ℕ → Fin 5 → ℝ} (G : PT4.T21.Geo X) :
  ∃ (g : (Fin 5 → ℝ) ≃ₗ[ℝ] Fin 5 → ℝ) (x : ℝ) (P : ℝ) (Y : ℝ) (u : ℝ),
    PT4.T21.Cell x P Y u ∧
      ∀ i < 44,
        ∃ (s : ℝ),
          s ≠ 0 ∧
            PT4.T21.pl g X (PT4.T21.ob PT4.T21.Cc.KN i) =
              s • PT4.T21.evV (PT4.T21.rr x P Y u 0 0) (PT4.T21.vc PT4.T21.Cc.KN i)
```

```text
'CountingPolytopes.lem_steps21' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.T21.Geo X` (named `G`)

**Definitions of the project:** [`PT4.E5`](#def-pt4-e5), [`Short.Six.Numbers`](#def-short-six-numbers), [`Short.Table.Realization`](VERIFY.md#def-short-table-realization), [`Short.Six.T21`](#def-short-six-t21), [`Short.Six.Frame`](#def-short-six-frame), [`Short.Six.Shape`](#def-short-six-shape), [`PT4.T21.Geo`](#def-pt4-t21-geo), [`PT4.T21.Cell`](#def-pt4-t21-cell), [`PT4.T21.pl`](#def-pt4-t21-pl), [`PT4.T21.ob`](#def-pt4-t21-ob), [`PT4.T21.Cc.KN`](#def-pt4-t21-cc-kn), [`PT4.T21.evV`](#def-pt4-t21-evv), [`PT4.T21.rr`](#def-pt4-t21-rr), [`PT4.T21.vc`](#def-pt4-t21-vc).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- "Determine" is written for two realizations with the same six numbers: in the coordinates of Lemma 9.2 each vector and each form of the second one is a multiple, not 0, of that of the first one.
  This is for all 21 vectors and all 25 forms.
- The theorem in `Statements.lean` gives formulas for 44 of the 46 objects: all 21 vertices and 23 of the 25 forms. The forms `F₂₁` and `F₂₂` are not in this list. The formulas are those after the
  two eliminations, in the numbers `x`, `P`, `Y`, `u`. `ob` gives the number of an object in the list, `vc` its coordinates as polynomials, and `evV (rr x P Y u 0 0)` their values.
- The proof makes the two eliminations of Lemma 9.4 first and then finds all objects. So its steps are not in the order of the printed table.

Reader verdicts:

- `Short.Six.lem_steps21`: SAME, Lemma 9.3: Two realizations with the same six numbers have the same 21 vectors and the same 25 forms in these coordinates, up to factors that are not 0. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.lem_steps21`: WEAKER, Lemma 9.3: It gives 44 of the 46 vectors and forms as polynomial vectors in the four numbers x, P, Y, u, for one choice of coordinates. Missing: that the six numbers x, q, a, u, k, C determine all 46 objects, in each choice of the coordinates. `Short.Six.lem_steps21` has this. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

### 9.4, lemma

**Informal statement** (printed text):

> We have $C=u$, and $k$ is a rational function of $x,q,a,u$.

**Status:** proved.

**Lean theorem** `Short.Six.lem_two21` (file `CountingPolytopes/ShortProofs/SixNumbers.lean`):

```lean
theorem Short.Six.lem_two21 {x : Fin 21 → PT4.E5} {h : Fin 25 → Module.Dual ℝ PT4.E5} {g : PT4.E5 ≃ₗ[ℝ] PT4.E5}
  {p : Short.Six.Numbers} (R : Short.Table.Realization Short.Six.T21 4 x h) (hg : Short.Six.Frame g x)
  (hs : Short.Six.Shape g x h p) :
  p.C = p.u ∧
    p.x * p.u * p.q * (p.u - 1) ≠ 0 ∧
      p.k =
        (p.x * p.u * p.q * (p.u - 1) - (1 - p.a) * (p.x ^ 2 * p.u * p.q - p.x * p.u * p.q - p.x ^ 2 + p.u ^ 2)) /
          (p.x * p.u * p.q * (p.u - 1))
```

```text
'Short.Six.lem_two21' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Short.Table.Realization Short.Six.T21 4 x h` (named `R`)
  - `Short.Six.Frame g x` (named `hg`)
  - `Short.Six.Shape g x h p` (named `hs`)

**Lean theorem** `CountingPolytopes.lem_two21` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_two21 {Y : ℕ → Fin 5 → ℝ} {x q a u k C : ℝ} (R : PT4.T21.Raw Y x q a u k C) : C = u
```

```text
'CountingPolytopes.lem_two21' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.T21.Raw Y x q a u k C` (named `R`)

**Definitions of the project:** [`PT4.E5`](#def-pt4-e5), [`Short.Six.Numbers`](#def-short-six-numbers), [`Short.Table.Realization`](VERIFY.md#def-short-table-realization), [`Short.Six.T21`](#def-short-six-t21), [`Short.Six.Frame`](#def-short-six-frame), [`Short.Six.Shape`](#def-short-six-shape), [`PT4.T21.Raw`](#def-pt4-t21-raw).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Lean states the rational function, and that its denominator is not 0. The paper does not print the formula.
- The theorem in `Statements.lean` is the equation `C = u` only.

Reader verdicts:

- `Short.Six.lem_two21`: SAME, Lemma 9.4: C = u, and k is written out as a quotient in x, q, a, u with a denominator that is not 0. The Lean statement and its definitions were read without the proof, and then compared with the printed text.
- `CountingPolytopes.lem_two21`: WEAKER, Lemma 9.4: It has C = u. Missing: k is a rational function of x, q, a, u. `Short.Six.lem_two21` has this. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

### Section 9.2, text of the section: the 46 objects, the 160 incidences, and display (9.1)

**Informal statement** (printed text):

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

**Status:** proved.

**Lean theorem** `CountingPolytopes.SixPrinted.objects46` (file `CountingPolytopes/Remarks/ObjectsTwentyOne.lean`):

```lean
theorem CountingPolytopes.SixPrinted.objects46 {x : Fin 21 → PT4.E5} {h : Fin 25 → Module.Dual ℝ PT4.E5}
  {g : PT4.E5 ≃ₗ[ℝ] PT4.E5} {p : Short.Six.Numbers} (R : Short.Table.Realization Short.Six.T21 4 x h)
  (hg : Short.Six.Frame g x) (hs : Short.Six.Shape g x h p) :
  (∀ (v : Fin 21),
      ∃ (s : ℝ),
        s ≠ 0 ∧
          x v =
            s • g (CountingPolytopes.SixPrinted.pv (↑v) p.x p.u (p.x * p.u * (p.q - 1)) ((p.u - 1) / (1 - p.a)))) ∧
    ∀ (f : Fin 25),
      ∃ (s : ℝ),
        s ≠ 0 ∧
          ∀ (y : PT4.E5),
            (h f) (g y) =
              s * CountingPolytopes.SixPrinted.pf (↑f) p.x p.u (p.x * p.u * (p.q - 1)) ((p.u - 1) / (1 - p.a)) ⬝ᵥ y
```

```text
'CountingPolytopes.SixPrinted.objects46' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Short.Table.Realization Short.Six.T21 4 x h` (named `R`)
  - `Short.Six.Frame g x` (named `hg`)
  - `Short.Six.Shape g x h p` (named `hs`)

**Lean theorem** `CountingPolytopes.SixPrinted.examples` (file `CountingPolytopes/Remarks/Incidences.lean`):

```lean
theorem CountingPolytopes.SixPrinted.examples (x u P Y : ℝ) :
  CountingPolytopes.SixPrinted.pf 5 x u P Y = ![-x, x ^ 2 - x * u + x + u, x * (u - x), 0, 0] ∧
    CountingPolytopes.SixPrinted.pf 14 x u P Y = ![x * u, 0, x * u - x - u + P, -(x * u) - P, x + u - x * u] ∧
      CountingPolytopes.SixPrinted.pv 8 x u P Y = -![x * u + P, x * u + P, 0, x * u, 0] ∧
        CountingPolytopes.SixPrinted.pv 10 x u P Y =
          ![2 * x * u - x - u, x * u - x, x * u - x - u, x * u - x - u, x * u - x - u]
```

```text
'CountingPolytopes.SixPrinted.examples' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.SixPrinted.incidences` (file `CountingPolytopes/Remarks/Incidences.lean`):

```lean
theorem CountingPolytopes.SixPrinted.incidences :
  (List.map List.length Short.Six.rows).sum = 160 ∧
    CountingPolytopes.SixPrinted.others.length = 5 ∧
      CountingPolytopes.SixPrinted.others.Nodup ∧
        (∀ e ∈ CountingPolytopes.SixPrinted.others, e.1 < 25 ∧ e.2 ∈ Short.Six.rows.getD e.1 []) ∧
          ∀ f < 25,
            ∀ v ∈ Short.Six.rows.getD f [],
              (f, v) ∉ CountingPolytopes.SixPrinted.others →
                ∀ (x u P Y : ℝ), CountingPolytopes.SixPrinted.val f v x u P Y = 0
```

```text
'CountingPolytopes.SixPrinted.incidences' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.SixPrinted.others_not_zero` (file `CountingPolytopes/Remarks/Incidences.lean`):

```lean
theorem CountingPolytopes.SixPrinted.others_not_zero (e : ℕ × ℕ) :
  e ∈ CountingPolytopes.SixPrinted.others →
    (PT4.T21.dotH (CountingPolytopes.SixPrinted.frm e.1) (CountingPolytopes.SixPrinted.vtx e.2)).isZ = false
```

```text
'CountingPolytopes.SixPrinted.others_not_zero' depends on axioms: [propext]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `e ∈ CountingPolytopes.SixPrinted.others`

**Lean theorem** `CountingPolytopes.SixPrinted.five` (file `CountingPolytopes/Remarks/FiveValues.lean`):

```lean
theorem CountingPolytopes.SixPrinted.five (x u P Y : ℝ) :
  CountingPolytopes.SixPrinted.val 19 2 x u P Y =
      -(u * (Y - u + 1) * x * (x - 1) * (x - u) * (x * u + P) * (CountingPolytopes.SixPrinted.mm x u + P) *
              (x + u - P) ^ 2 *
            CountingPolytopes.SixPrinted.mm x u ^ 3) *
        CountingPolytopes.SixPrinted.R0 x u P Y ∧
    CountingPolytopes.SixPrinted.val 23 2 x u P Y =
        -(u * x * (x - 1) * (x - u) * (x + u - P) * (x * u + P) * CountingPolytopes.SixPrinted.mm x u *
              (CountingPolytopes.SixPrinted.mm x u + P)) *
          CountingPolytopes.SixPrinted.R0 x u P Y ∧
      CountingPolytopes.SixPrinted.val 19 5 x u P Y =
          u * x * (x - u) * (x + u - P) * (CountingPolytopes.SixPrinted.mm x u + P) *
              CountingPolytopes.SixPrinted.mm x u ^ 2 *
            CountingPolytopes.SixPrinted.R1 x u P Y ∧
        CountingPolytopes.SixPrinted.val 19 4 x u P Y =
            u * x * (x + u - P) * (x * u + P) * (CountingPolytopes.SixPrinted.mm x u + P) *
                CountingPolytopes.SixPrinted.mm x u ^ 3 *
              CountingPolytopes.SixPrinted.R2 x u P Y ∧
          CountingPolytopes.SixPrinted.val 17 20 x u P Y =
            -((x - P) * (x * u + P) * CountingPolytopes.SixPrinted.LL x u P Y * x ^ 2 *
                  CountingPolytopes.SixPrinted.mm x u ^ 2) *
              CountingPolytopes.SixPrinted.R3 x u P Y
```

```text
'CountingPolytopes.SixPrinted.five' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.SixPrinted.five_zero` (file `CountingPolytopes/Remarks/ObjectsTwentyOne.lean`):

```lean
theorem CountingPolytopes.SixPrinted.five_zero {x : Fin 21 → PT4.E5} {h : Fin 25 → Module.Dual ℝ PT4.E5}
  {g : PT4.E5 ≃ₗ[ℝ] PT4.E5} {p : Short.Six.Numbers} (R : Short.Table.Realization Short.Six.T21 4 x h)
  (hg : Short.Six.Frame g x) (hs : Short.Six.Shape g x h p) :
  CountingPolytopes.SixPrinted.R0 p.x p.u (p.x * p.u * (p.q - 1)) ((p.u - 1) / (1 - p.a)) = 0 ∧
    CountingPolytopes.SixPrinted.R1 p.x p.u (p.x * p.u * (p.q - 1)) ((p.u - 1) / (1 - p.a)) = 0 ∧
      CountingPolytopes.SixPrinted.R2 p.x p.u (p.x * p.u * (p.q - 1)) ((p.u - 1) / (1 - p.a)) = 0 ∧
        CountingPolytopes.SixPrinted.R3 p.x p.u (p.x * p.u * (p.q - 1)) ((p.u - 1) / (1 - p.a)) = 0
```

```text
'CountingPolytopes.SixPrinted.five_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Short.Table.Realization Short.Six.T21 4 x h` (named `R`)
  - `Short.Six.Frame g x` (named `hg`)
  - `Short.Six.Shape g x h p` (named `hs`)

**Lean theorem** `CountingPolytopes.SixPrinted.factors_divide` (file `CountingPolytopes/Remarks/FiveFactors.lean`):

```lean
theorem CountingPolytopes.SixPrinted.factors_divide :
  (CountingPolytopes.SixPrinted.DividesOff fun (x u x_1 x_2 : ℝ) ↦ u) ∧
    (CountingPolytopes.SixPrinted.DividesOff fun (x x_1 x_2 x_3 : ℝ) ↦ x) ∧
      (CountingPolytopes.SixPrinted.DividesOff fun (x x_1 x_2 x_3 : ℝ) ↦ x - 1) ∧
        (CountingPolytopes.SixPrinted.DividesOff fun (x u x_1 x_2 : ℝ) ↦ x - u) ∧
          (CountingPolytopes.SixPrinted.DividesOff fun (x u P x_1 : ℝ) ↦ x * u + P) ∧
            (CountingPolytopes.SixPrinted.DividesOff fun (x u x_1 x_2 : ℝ) ↦ CountingPolytopes.SixPrinted.mm x u) ∧
              (CountingPolytopes.SixPrinted.DividesOff fun (x u P x_1 : ℝ) ↦
                  CountingPolytopes.SixPrinted.mm x u + P) ∧
                (CountingPolytopes.SixPrinted.DividesOff fun (x u P x_1 : ℝ) ↦ x + u - P) ∧
                  (CountingPolytopes.SixPrinted.DividesOff fun (x u x_1 Y : ℝ) ↦ Y - u + 1) ∧
                    (CountingPolytopes.SixPrinted.DividesOff fun (x x_1 P x_2 : ℝ) ↦ x - P) ∧
                      CountingPolytopes.SixPrinted.DividesOff CountingPolytopes.SixPrinted.LL
```

```text
'CountingPolytopes.SixPrinted.factors_divide' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.NoCommonFactor.no_common_factor` (file `CountingPolytopes/Remarks/NoCommonFactor.lean`):

```lean
theorem CountingPolytopes.NoCommonFactor.no_common_factor :
  CountingPolytopes.SixPrinted.W.length = 46 ∧
    ∀ w ∈ CountingPolytopes.SixPrinted.W,
      ∀ (g : MvPolynomial ℕ ℤ),
        g ∣ CountingPolytopes.NoCommonFactor.pol w.1 →
          g ∣ CountingPolytopes.NoCommonFactor.pol w.2.1 →
            g ∣ CountingPolytopes.NoCommonFactor.pol w.2.2.1 →
              g ∣ CountingPolytopes.NoCommonFactor.pol w.2.2.2.1 →
                g ∣ CountingPolytopes.NoCommonFactor.pol w.2.2.2.2 → IsUnit g
```

```text
'CountingPolytopes.NoCommonFactor.no_common_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PT4.E5`](#def-pt4-e5), [`Short.Six.Numbers`](#def-short-six-numbers), [`Short.Table.Realization`](VERIFY.md#def-short-table-realization), [`Short.Six.T21`](#def-short-six-t21), [`Short.Six.Frame`](#def-short-six-frame), [`Short.Six.Shape`](#def-short-six-shape), [`CountingPolytopes.SixPrinted.pv`](#def-countingpolytopes-sixprinted-pv), [`CountingPolytopes.SixPrinted.pf`](#def-countingpolytopes-sixprinted-pf), [`Short.Six.rows`](#def-short-six-rows), [`CountingPolytopes.SixPrinted.others`](#def-countingpolytopes-sixprinted-others), [`CountingPolytopes.SixPrinted.val`](#def-countingpolytopes-sixprinted-val), [`PT4.T21.H.isZ`](#def-pt4-t21-h-isz), [`PT4.T21.dotH`](#def-pt4-t21-doth), [`CountingPolytopes.SixPrinted.frm`](#def-countingpolytopes-sixprinted-frm), [`CountingPolytopes.SixPrinted.vtx`](#def-countingpolytopes-sixprinted-vtx), [`CountingPolytopes.SixPrinted.mm`](#def-countingpolytopes-sixprinted-mm), [`CountingPolytopes.SixPrinted.R0`](#def-countingpolytopes-sixprinted-r0), [`CountingPolytopes.SixPrinted.R1`](#def-countingpolytopes-sixprinted-r1), [`CountingPolytopes.SixPrinted.R2`](#def-countingpolytopes-sixprinted-r2), [`CountingPolytopes.SixPrinted.LL`](#def-countingpolytopes-sixprinted-ll), [`CountingPolytopes.SixPrinted.R3`](#def-countingpolytopes-sixprinted-r3), [`CountingPolytopes.SixPrinted.DividesOff`](#def-countingpolytopes-sixprinted-dividesoff), [`PT4.T21.HV`](#def-pt4-t21-hv), [`CountingPolytopes.SixPrinted.W`](#def-countingpolytopes-sixprinted-w), [`CountingPolytopes.NoCommonFactor.pol`](#def-countingpolytopes-nocommonfactor-pol), [`PT4.T21.H`](#def-pt4-t21-h).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

Reader verdicts:

- `CountingPolytopes.SixPrinted.objects46`: WEAKER, Section 9.2, the 46 objects: Missing: "We take the coordinates without common factor". The part "all 46 vectors and forms are polynomial vectors in the four numbers x,u,P,Y", up to factors, is complete, and the 46 vectors are those of the file with the data of the paper. `CountingPolytopes.NoCommonFactor.no_common_factor` has this for the same 46 vectors. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.examples`: SAME, Section 9.2, the four printed examples: F_5, F_14, v_8, v_10 as printed. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.incidences`: SAME, Section 9.2, 160 incidences, 155 identities: 160 incidences, the value 0 for all but the five named ones, so 155; the rows equal Table 9.1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.others_not_zero`: WEAKER, Section 9.2, the five other values are not the polynomial 0: Missing: the link from the encoded product to the value F(v); the statement is only on the encoded coefficients. The printed sentence itself is given by `incidences`, `five` and `factors_divide`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.five`: SAME, Section 9.2, display (9.1), the five values as products: The five values as explicit products times R_0, R_0, R_1, R_2, R_3, in the printed assignment; `factors_divide` is on the factors. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.five_zero`: SAME, Section 9.2, display (9.1): R_0 = R_1 = R_2 = R_3 = 0 at (x,u,P,Y) in each realization, in the coordinates and with the numbers of Lemma 9.2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.factors_divide`: SAME, Section 9.2, the factors divide values off the table: All 11 factors that occur in `five` divide a value off the table, as polynomials with integer coefficients. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.NoCommonFactor.no_common_factor`: SAME, Section 9.2, "without common factor": All 46 vectors have only the common factors 1 and -1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

### 9.5, lemma

**Informal statement** (printed text):

> We have $x>1$, $u>x$, $P>0$, $x>P$, $Y>0$ and $Y>u-1$.

**Status:** proved.

**Lean theorem** `CountingPolytopes.lem_chain21` (file `CountingPolytopes/Statements.lean`):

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
```

```text
'CountingPolytopes.lem_chain21' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.T21.Geo X` (named `G`)

**Lean theorem** `CountingPolytopes.SixNumbersPrinted.lem_end21` (file `CountingPolytopes/Remarks/SixNumbersPrinted.lean`):

```lean
theorem CountingPolytopes.SixNumbersPrinted.lem_end21 :
  ∃ (x₀ : ℝ) (u₀ : ℝ) (P₀ : ℝ) (Y₀ : ℝ),
    (1 < u₀ ∧ u₀ < 5 / 4) ∧
      CountingPolytopes.SixNumbersPrinted.Eqs x₀ u₀ P₀ Y₀ ∧
        ((1.206892 ≤ u₀ ∧ u₀ < 1.206893) ∧
            (1.073790 ≤ x₀ ∧ x₀ < 1.073791) ∧ (0.790858 ≤ P₀ ∧ P₀ < 0.790859) ∧ 0.333618 ≤ Y₀ ∧ Y₀ < 0.333619) ∧
          ∀ (x : Fin 21 → PT4.E5) (h : Fin 25 → Module.Dual ℝ PT4.E5) (g : PT4.E5 ≃ₗ[ℝ] PT4.E5)
            (p : Short.Six.Numbers),
            Short.Table.Realization Short.Six.T21 4 x h →
              Short.Six.Frame g x →
                Short.Six.Shape g x h p →
                  p.x = x₀ ∧ p.u = u₀ ∧ p.C = u₀ ∧ p.x * p.u * (p.q - 1) = P₀ ∧ (p.u - 1) / (1 - p.a) = Y₀
```

```text
'CountingPolytopes.SixNumbersPrinted.lem_end21' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PT4.T21.Geo`](#def-pt4-t21-geo), [`PT4.E5`](#def-pt4-e5), [`PT4.T21.pl`](#def-pt4-t21-pl), [`PT4.T21.ob`](#def-pt4-t21-ob), [`PT4.T21.Cc.KN`](#def-pt4-t21-cc-kn), [`PT4.T21.evV`](#def-pt4-t21-evv), [`PT4.T21.rr`](#def-pt4-t21-rr), [`PT4.T21.vc`](#def-pt4-t21-vc), [`CountingPolytopes.SixNumbersPrinted.Eqs`](#def-countingpolytopes-sixnumbersprinted-eqs), [`Short.Six.Numbers`](#def-short-six-numbers), [`Short.Table.Realization`](VERIFY.md#def-short-table-realization), [`Short.Six.T21`](#def-short-six-t21), [`Short.Six.Frame`](#def-short-six-frame), [`Short.Six.Shape`](#def-short-six-shape).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- One theorem states Lemmas 9.5 and 9.6 and the bounds of Lemma 9.7, for the four numbers of one realization. The first line of the conclusion is Lemma 9.5.
- `SixNumbersPrinted.lem_end21` has the four numbers for each realization and each choice of the coordinates of Lemma 9.2; so the inequalities hold for each choice.

Reader verdicts:

- `CountingPolytopes.lem_chain21`: WEAKER, Lemma 9.5: All six inequalities, but only for one choice of coordinates. Missing: every choice; `SixNumbersPrinted.lem_end21` supplies it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixNumbersPrinted.lem_end21`: STRONGER, Lemma 9.7 with the decimals after it: One set of values for every realization and every choice of coordinates, 1<u<5/4, the decimals, and also C=u of Lemma 9.4; that coordinates exist comes from `CountingPolytopes.lem_chain21`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

### Section 9.3, text of the section: the rule of four, and Table 9.2

**Informal statement** (printed text):

Printed text (Section 9.3): "For vertices v,w and rows F,F' with v and w off both rows, the product F(v)F(w)F'(w)F'(v) has a sign that does not depend on these factors, because each factor occurs in it twice. Hence it is positive by (7.1)." and
Table 9.2 with its twelve lines. Lean, in ObjectsTwentyOne and RuleOfFour: `rule_of_four`, `table92` (the 48 printed values), `table92_conclusions` (all conclusions, from the twelve products alone), `signs21` (in each realization).

`signs21` is for a realization in the coordinates and with the numbers of Lemma 9.2.

**Status:** proved.

**Lean theorem** `CountingPolytopes.SixPrinted.rule_of_four` (file `CountingPolytopes/Remarks/ObjectsTwentyOne.lean`):

```lean
theorem CountingPolytopes.SixPrinted.rule_of_four {x : Fin 21 → PT4.E5} {h : Fin 25 → Module.Dual ℝ PT4.E5}
  {V : Fin 21 → PT4.E5} {G : Fin 25 → Module.Dual ℝ PT4.E5} (R : Short.Table.Realization Short.Six.T21 4 x h)
  (hV : ∀ (v : Fin 21), ∃ (s : ℝ), s ≠ 0 ∧ x v = s • V v) (hG : ∀ (f : Fin 25), ∃ (t : ℝ), t ≠ 0 ∧ h f = t • G f)
  {v w : Fin 21} {f f' : Fin 25} (a : v ∉ Short.Six.T21 f) (b : w ∉ Short.Six.T21 f) (a' : v ∉ Short.Six.T21 f')
  (b' : w ∉ Short.Six.T21 f') : 0 < (G f) (V v) * (G f) (V w) * (G f') (V w) * (G f') (V v)
```

```text
'CountingPolytopes.SixPrinted.rule_of_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Short.Table.Realization Short.Six.T21 4 x h` (named `R`)
  - `∀ (v : Fin 21), ∃ (s : ℝ), s ≠ 0 ∧ x v = s • V v` (named `hV`)
  - `∀ (f : Fin 25), ∃ (t : ℝ), t ≠ 0 ∧ h f = t • G f` (named `hG`)
  - `v ∉ Short.Six.T21 f` (named `a`)
  - `w ∉ Short.Six.T21 f` (named `b`)
  - `v ∉ Short.Six.T21 f'` (named `a'`)
  - `w ∉ Short.Six.T21 f'` (named `b'`)

**Lean theorem** `CountingPolytopes.SixPrinted.table92` (file `CountingPolytopes/Remarks/RuleOfFour.lean`):

```lean
theorem CountingPolytopes.SixPrinted.table92 (x u P Y : ℝ) :
  CountingPolytopes.SixPrinted.val 4 1 x u P Y = 1 ∧
    CountingPolytopes.SixPrinted.val 4 7 x u P Y = -1 ∧
      CountingPolytopes.SixPrinted.val 7 7 x u P Y = -x ∧
        CountingPolytopes.SixPrinted.val 7 1 x u P Y = 1 ∧
          CountingPolytopes.SixPrinted.val 2 1 x u P Y = -x ^ 2 ∧
            CountingPolytopes.SixPrinted.val 2 7 x u P Y = -(x * CountingPolytopes.SixPrinted.mm x u) ∧
              CountingPolytopes.SixPrinted.val 7 7 x u P Y = -x ∧
                CountingPolytopes.SixPrinted.val 7 1 x u P Y = 1 ∧
                  CountingPolytopes.SixPrinted.val 3 0 x u P Y = 1 ∧
                    CountingPolytopes.SixPrinted.val 3 14 x u P Y = -1 ∧
                      CountingPolytopes.SixPrinted.val 14 14 x u P Y = CountingPolytopes.SixPrinted.mm x u + P ∧
                        CountingPolytopes.SixPrinted.val 14 0 x u P Y = -CountingPolytopes.SixPrinted.mm x u ∧
                          CountingPolytopes.SixPrinted.val 11 0 x u P Y = -(x + u) ∧
                            CountingPolytopes.SixPrinted.val 11 3 x u P Y = x * u + P ∧
                              CountingPolytopes.SixPrinted.val 14 3 x u P Y = -(x * u + P) ∧
                                CountingPolytopes.SixPrinted.val 14 0 x u P Y = -CountingPolytopes.SixPrinted.mm x u ∧
                                  CountingPolytopes.SixPrinted.val 4 1 x u P Y = 1 ∧
                                    CountingPolytopes.SixPrinted.val 4 10 x u P Y = u * (x - 1) ∧
                                      CountingPolytopes.SixPrinted.val 14 10 x u P Y = x ^ 2 * u ^ 2 ∧
                                        CountingPolytopes.SixPrinted.val 14 1 x u P Y = x * u ∧
                                          CountingPolytopes.SixPrinted.val 7 0 x u P Y = x - 1 ∧
                                            CountingPolytopes.SixPrinted.val 7 1 x u P Y = 1 ∧
                                              CountingPolytopes.SixPrinted.val 13 1 x u P Y =
                                                  -(CountingPolytopes.SixPrinted.mm x u + P) ∧
                                                CountingPolytopes.SixPrinted.val 13 0 x u P Y = (u - 1) * (x + u) ∧
                                                  CountingPolytopes.SixPrinted.val 5 1 x u P Y = -x ∧
                                                    CountingPolytopes.SixPrinted.val 5 14 x u P Y = x * (u - x) ∧
                                                      CountingPolytopes.SixPrinted.val 14 14 x u P Y =
                                                          CountingPolytopes.SixPrinted.mm x u + P ∧
                                                        CountingPolytopes.SixPrinted.val 14 1 x u P Y = x * u ∧
                                                          CountingPolytopes.SixPrinted.val 10 3 x u P Y =
                                                              -(x * u + P) ∧
                                                            CountingPolytopes.SixPrinted.val 10 10 x u P Y =
                                                                -(P * CountingPolytopes.SixPrinted.mm x u) ∧
                                                              CountingPolytopes.SixPrinted.val 14 10 x u P Y =
                                                                  x ^ 2 * u ^ 2 ∧
                                                                CountingPolytopes.SixPrinted.val 14 3 x u P Y =
                                                                    -(x * u + P) ∧
                                                                  CountingPolytopes.SixPrinted.val 10 3 x u P Y =
                                                                      -(x * u + P) ∧
                                                                    CountingPolytopes.SixPrinted.val 10 8 x u P Y =
                                                                        x * u * (x * u + P) ∧
                                                                      CountingPolytopes.SixPrinted.val 17 8 x u P Y =
                                                                          x ^ 2 * u * (x * u + P) *
                                                                            CountingPolytopes.SixPrinted.SS x u P Y ∧
                                                                        CountingPolytopes.SixPrinted.val 17 3 x u P
                                                                              Y =
                                                                            -((x - P) * (x * u + P) *
                                                                                CountingPolytopes.SixPrinted.SS x u P
                                                                                  Y) ∧
                                                                          CountingPolytopes.SixPrinted.val 0 14 x u P
                                                                                Y =
                                                                              1 ∧
                                                                            CountingPolytopes.SixPrinted.val 0 16 x u
                                                                                  P Y =
                                                                                -(Y * (x * u + P)) ∧
                                                                              CountingPolytopes.SixPrinted.val 3 16 x
                                                                                    u P Y =
                                                                                  (u - 1) * (x * u + P) ∧
                                                                                CountingPolytopes.SixPrinted.val 3 14
                                                                                      x u P Y =
                                                                                    -1 ∧
                                                                                  CountingPolytopes.SixPrinted.val 3 0
                                                                                        x u P Y =
                                                                                      1 ∧
                                                                                    CountingPolytopes.SixPrinted.val 3
                                                                                          16 x u P Y =
                                                                                        (u - 1) * (x * u + P) ∧
                                                                                      CountingPolytopes.SixPrinted.val
                                                                                            10 16 x u P Y =
                                                                                          (x * u + P) *
                                                                                            CountingPolytopes.SixPrinted.LL
                                                                                              x u P Y ∧
                                                                                        CountingPolytopes.SixPrinted.val
                                                                                              10 0 x u P Y =
                                                                                            x * u ∧
                                                                                          CountingPolytopes.SixPrinted.val
                                                                                                10 0 x u P Y =
                                                                                              x * u ∧
                                                                                            CountingPolytopes.SixPrinted.val
                                                                                                  10 3 x u P Y =
                                                                                                -(x * u + P) ∧
                                                                                              CountingPolytopes.SixPrinted.val
                                                                                                    20 3 x u P Y =
                                                                                                  (x - 1) *
                                                                                                      (x * u + P) *
                                                                                                    (Y - u + 1) ∧
                                                                                                CountingPolytopes.SixPrinted.val
                                                                                                    20 0 x u P Y =
                                                                                                  -((x - 1) *
                                                                                                      CountingPolytopes.SixPrinted.LL
                                                                                                        x u P Y)
```

```text
'CountingPolytopes.SixPrinted.table92' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.SixPrinted.table92_conclusions` (file `CountingPolytopes/Remarks/RuleOfFour.lean`):

```lean
theorem CountingPolytopes.SixPrinted.table92_conclusions {x u P Y : ℝ}
  (h :
    ∀ l ∈ CountingPolytopes.SixPrinted.lines,
      0 < CountingPolytopes.SixPrinted.prod4 l.1 l.2.1 l.2.2.1 l.2.2.2 x u P Y) :
  0 < x ∧
    CountingPolytopes.SixPrinted.mm x u < 0 ∧
      CountingPolytopes.SixPrinted.mm x u + P < 0 ∧
        0 < x + u ∧
          1 < x ∧ 1 < u ∧ x < u ∧ 0 < P ∧ P < x ∧ 0 < Y ∧ 0 < CountingPolytopes.SixPrinted.LL x u P Y ∧ u - 1 < Y
```

```text
'CountingPolytopes.SixPrinted.table92_conclusions' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `∀ l ∈ CountingPolytopes.SixPrinted.lines, 0 < CountingPolytopes.SixPrinted.prod4 l.1 l.2.1 l.2.2.1 l.2.2.2 x u P Y` (named `h`)

**Lean theorem** `CountingPolytopes.SixPrinted.signs21` (file `CountingPolytopes/Remarks/ObjectsTwentyOne.lean`):

```lean
theorem CountingPolytopes.SixPrinted.signs21 {x : Fin 21 → PT4.E5} {h : Fin 25 → Module.Dual ℝ PT4.E5}
  {g : PT4.E5 ≃ₗ[ℝ] PT4.E5} {p : Short.Six.Numbers} (R : Short.Table.Realization Short.Six.T21 4 x h)
  (hg : Short.Six.Frame g x) (hs : Short.Six.Shape g x h p) {P Y : ℝ} (hP : P = p.x * p.u * (p.q - 1))
  (hY : Y = (p.u - 1) / (1 - p.a)) :
  0 < p.x ∧
    CountingPolytopes.SixPrinted.mm p.x p.u < 0 ∧
      CountingPolytopes.SixPrinted.mm p.x p.u + P < 0 ∧
        0 < p.x + p.u ∧
          1 < p.x ∧
            1 < p.u ∧
              p.x < p.u ∧ 0 < P ∧ P < p.x ∧ 0 < Y ∧ 0 < CountingPolytopes.SixPrinted.LL p.x p.u P Y ∧ p.u - 1 < Y
```

```text
'CountingPolytopes.SixPrinted.signs21' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Short.Table.Realization Short.Six.T21 4 x h` (named `R`)
  - `Short.Six.Frame g x` (named `hg`)
  - `Short.Six.Shape g x h p` (named `hs`)
  - `P = p.x * p.u * (p.q - 1)` (named `hP`)
  - `Y = (p.u - 1) / (1 - p.a)` (named `hY`)

**Definitions of the project:** [`PT4.E5`](#def-pt4-e5), [`Short.Table.Realization`](VERIFY.md#def-short-table-realization), [`Short.Six.T21`](#def-short-six-t21), [`CountingPolytopes.SixPrinted.val`](#def-countingpolytopes-sixprinted-val), [`CountingPolytopes.SixPrinted.mm`](#def-countingpolytopes-sixprinted-mm), [`CountingPolytopes.SixPrinted.SS`](#def-countingpolytopes-sixprinted-ss), [`CountingPolytopes.SixPrinted.LL`](#def-countingpolytopes-sixprinted-ll), [`CountingPolytopes.SixPrinted.lines`](#def-countingpolytopes-sixprinted-lines), [`CountingPolytopes.SixPrinted.prod4`](#def-countingpolytopes-sixprinted-prod4), [`Short.Six.Numbers`](#def-short-six-numbers), [`Short.Six.Frame`](#def-short-six-frame), [`Short.Six.Shape`](#def-short-six-shape).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

Reader verdicts:

- `CountingPolytopes.SixPrinted.rule_of_four`: SAME, Section 9.3, the rule of four: For any representatives with nonzero factors of either sign. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.table92`: SAME, Section 9.3, Table 9.2, the 48 values: All 48 printed values, line by line. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.table92_conclusions`: SAME, Section 9.3, Table 9.2, the conclusions: The 12 printed quadruples and all 12 conclusions; the lines are used together, not one by one. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.signs21`: SAME, Section 9.3, Table 9.2 and Lemma 9.5, the signs in each realization: All inequalities of Lemma 9.5 and of the last column of Table 9.2 in each realization, in the coordinates and with the numbers of Lemma 9.2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

### 9.6, lemma

**Informal statement** (printed text):

> In each realization of $\mathcal T_{21}$,
> \[\begin{aligned}
> P&=xu^2-u^3-xu+x+u,\\
> xuY&=xuP-x^2+xP-uP+u^2-P,\\
> q_1(u)\,x&=-u^6+2u^5+u^4-2u^3-2u^2+u,\qquad q_1(u)=2u^5-4u^3-2u^2+4u-1,\\
> 0&=3u^{10}-9u^8-12u^7+16u^6+23u^5-5u^4-21u^3-u^2+6u-1.
> \end{aligned}\]

**Status:** proved.

**Lean theorem** `CountingPolytopes.lem_chain21` (file `CountingPolytopes/Statements.lean`):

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
```

```text
'CountingPolytopes.lem_chain21' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.T21.Geo X` (named `G`)

**Lean theorem** `CountingPolytopes.SixNumbersPrinted.lem_chain21` (file `CountingPolytopes/Remarks/SixNumbersPrinted.lean`):

```lean
theorem CountingPolytopes.SixNumbersPrinted.lem_chain21 {x : Fin 21 → PT4.E5} {h : Fin 25 → Module.Dual ℝ PT4.E5}
  {g : PT4.E5 ≃ₗ[ℝ] PT4.E5} {p : Short.Six.Numbers} (R : Short.Table.Realization Short.Six.T21 4 x h)
  (hg : Short.Six.Frame g x) (hs : Short.Six.Shape g x h p) :
  CountingPolytopes.SixNumbersPrinted.Eqs p.x p.u (p.x * p.u * (p.q - 1)) ((p.u - 1) / (1 - p.a))
```

```text
'CountingPolytopes.SixNumbersPrinted.lem_chain21' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Short.Table.Realization Short.Six.T21 4 x h` (named `R`)
  - `Short.Six.Frame g x` (named `hg`)
  - `Short.Six.Shape g x h p` (named `hs`)

**Definitions of the project:** [`PT4.T21.Geo`](#def-pt4-t21-geo), [`PT4.E5`](#def-pt4-e5), [`PT4.T21.pl`](#def-pt4-t21-pl), [`PT4.T21.ob`](#def-pt4-t21-ob), [`PT4.T21.Cc.KN`](#def-pt4-t21-cc-kn), [`PT4.T21.evV`](#def-pt4-t21-evv), [`PT4.T21.rr`](#def-pt4-t21-rr), [`PT4.T21.vc`](#def-pt4-t21-vc), [`Short.Six.Numbers`](#def-short-six-numbers), [`Short.Table.Realization`](VERIFY.md#def-short-table-realization), [`Short.Six.T21`](#def-short-six-t21), [`Short.Six.Frame`](#def-short-six-frame), [`Short.Six.Shape`](#def-short-six-shape), [`CountingPolytopes.SixNumbersPrinted.Eqs`](#def-countingpolytopes-sixnumbersprinted-eqs).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- See Lemma 9.5. The four equations are the second part of the conclusion, with `q₁(u)` written out.
- `SixNumbersPrinted.lem_chain21` has the four equations in the coordinates of Lemma 9.2 that are given, so for each choice of them. `CountingPolytopes.lem_chain21` shows that such coordinates exist.

Reader verdicts:

- `CountingPolytopes.lem_chain21`: WEAKER, Lemma 9.6: All four equations, but only for one choice of coordinates. Missing: every choice; `SixNumbersPrinted.lem_chain21` supplies it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixNumbersPrinted.lem_chain21`: SAME, Lemma 9.6, in the coordinates of Lemma 9.2: All four equations (9.2)-(9.5) with the printed P and Y; that such coordinates exist is a hypothesis here and comes from `CountingPolytopes.lem_chain21`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

### 9.7, lemma

**Informal statement** (printed text):

> The numbers $x,u,P,Y$ are the same in all realizations of $\mathcal T_{21}$, and $1<u<\frac54$.

**Status:** proved.

**Lean theorem** `CountingPolytopes.lem_end21` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_end21 {X X' : ℕ → Fin 5 → ℝ} (G : PT4.T21.Geo X) (G' : PT4.T21.Geo X') :
  ∃ (g : (Fin 5 → ℝ) ≃ₗ[ℝ] Fin 5 → ℝ) (g' : (Fin 5 → ℝ) ≃ₗ[ℝ] Fin 5 → ℝ) (x : ℝ) (P : ℝ) (Y : ℝ) (u : ℝ),
    ∀ i < 44,
      (∃ (s : ℝ),
          s ≠ 0 ∧
            PT4.T21.pl g X (PT4.T21.ob PT4.T21.Cc.KN i) =
              s • PT4.T21.evV (PT4.T21.rr x P Y u 0 0) (PT4.T21.vc PT4.T21.Cc.KN i)) ∧
        ∃ (s : ℝ),
          s ≠ 0 ∧
            PT4.T21.pl g' X' (PT4.T21.ob PT4.T21.Cc.KN i) =
              s • PT4.T21.evV (PT4.T21.rr x P Y u 0 0) (PT4.T21.vc PT4.T21.Cc.KN i)
```

```text
'CountingPolytopes.lem_end21' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.T21.Geo X` (named `G`)
  - `PT4.T21.Geo X'` (named `G'`)

**Lean theorem** `CountingPolytopes.lem_chain21` (file `CountingPolytopes/Statements.lean`):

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
```

```text
'CountingPolytopes.lem_chain21' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.T21.Geo X` (named `G`)

**Lean theorem** `CountingPolytopes.SixNumbersPrinted.lem_end21` (file `CountingPolytopes/Remarks/SixNumbersPrinted.lean`):

```lean
theorem CountingPolytopes.SixNumbersPrinted.lem_end21 :
  ∃ (x₀ : ℝ) (u₀ : ℝ) (P₀ : ℝ) (Y₀ : ℝ),
    (1 < u₀ ∧ u₀ < 5 / 4) ∧
      CountingPolytopes.SixNumbersPrinted.Eqs x₀ u₀ P₀ Y₀ ∧
        ((1.206892 ≤ u₀ ∧ u₀ < 1.206893) ∧
            (1.073790 ≤ x₀ ∧ x₀ < 1.073791) ∧ (0.790858 ≤ P₀ ∧ P₀ < 0.790859) ∧ 0.333618 ≤ Y₀ ∧ Y₀ < 0.333619) ∧
          ∀ (x : Fin 21 → PT4.E5) (h : Fin 25 → Module.Dual ℝ PT4.E5) (g : PT4.E5 ≃ₗ[ℝ] PT4.E5)
            (p : Short.Six.Numbers),
            Short.Table.Realization Short.Six.T21 4 x h →
              Short.Six.Frame g x →
                Short.Six.Shape g x h p →
                  p.x = x₀ ∧ p.u = u₀ ∧ p.C = u₀ ∧ p.x * p.u * (p.q - 1) = P₀ ∧ (p.u - 1) / (1 - p.a) = Y₀
```

```text
'CountingPolytopes.SixNumbersPrinted.lem_end21' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.SixNumbersPrinted.u_lt` (file `CountingPolytopes/Remarks/SixNumbersPrinted.lean`):

```lean
theorem CountingPolytopes.SixNumbersPrinted.u_lt {x u : ℝ} (h1 : 1 < x) (h2 : x < u)
  (e : (2 * u ^ 5 - 4 * u ^ 3 - 2 * u ^ 2 + 4 * u - 1) * x = -u ^ 6 + 2 * u ^ 5 + u ^ 4 - 2 * u ^ 3 - 2 * u ^ 2 + u) :
  u < 5 / 4
```

```text
'CountingPolytopes.SixNumbersPrinted.u_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 < x` (named `h1`)
  - `x < u` (named `h2`)
  - `(2 * u ^ 5 - 4 * u ^ 3 - 2 * u ^ 2 + 4 * u - 1) * x = -u ^ 6 + 2 * u ^ 5 + u ^ 4 - 2 * u ^ 3 - 2 * u ^ 2 + u` (named `e`)

**Lean theorem** `CountingPolytopes.SixNumbersPrinted.decimals` (file `CountingPolytopes/Remarks/SixNumbersPrinted.lean`):

```lean
theorem CountingPolytopes.SixNumbersPrinted.decimals {x u P Y : ℝ} (h1 : 1 < x) (h2 : x < u)
  (q : CountingPolytopes.SixNumbersPrinted.Eqs x u P Y) :
  (1.206892 ≤ u ∧ u < 1.206893) ∧
    (1.073790 ≤ x ∧ x < 1.073791) ∧ (0.790858 ≤ P ∧ P < 0.790859) ∧ 0.333618 ≤ Y ∧ Y < 0.333619
```

```text
'CountingPolytopes.SixNumbersPrinted.decimals' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 < x` (named `h1`)
  - `x < u` (named `h2`)
  - `CountingPolytopes.SixNumbersPrinted.Eqs x u P Y` (named `q`)

**Definitions of the project:** [`PT4.T21.Geo`](#def-pt4-t21-geo), [`PT4.E5`](#def-pt4-e5), [`PT4.T21.pl`](#def-pt4-t21-pl), [`PT4.T21.ob`](#def-pt4-t21-ob), [`PT4.T21.Cc.KN`](#def-pt4-t21-cc-kn), [`PT4.T21.evV`](#def-pt4-t21-evv), [`PT4.T21.rr`](#def-pt4-t21-rr), [`PT4.T21.vc`](#def-pt4-t21-vc), [`CountingPolytopes.SixNumbersPrinted.Eqs`](#def-countingpolytopes-sixnumbersprinted-eqs), [`Short.Six.Numbers`](#def-short-six-numbers), [`Short.Table.Realization`](VERIFY.md#def-short-table-realization), [`Short.Six.T21`](#def-short-six-t21), [`Short.Six.Frame`](#def-short-six-frame), [`Short.Six.Shape`](#def-short-six-shape).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `lem_end21` takes two realizations and gives one quadruple `x, P, Y, u` for both. `lem_chain21` gives `1 < u < 5/4`.
- `SixNumbersPrinted.lem_end21`: there are four numbers with these decimals (and `1 < u < 5/4`, and the four equations of Lemma 9.6) such that in each realization, in all coordinates of Lemma 9.2, the numbers are these. `u_lt` is the printed argument for the bound: it uses only `1 < x < u` and the third equation of Lemma 9.6.
- `decimals` has the sentence after the lemma: The values are $u=1.206892\ldots$, $x=1.073790\ldots$, $P=0.790858\ldots$ and $Y=0.333618\ldots$.

Reader verdicts:

- `CountingPolytopes.lem_end21`: WEAKER, Lemma 9.7: Two realizations have coordinates with common x, u, P, Y. Missing: 1<u<5/4, and every choice of coordinates; `SixNumbersPrinted.lem_end21` supplies both. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.lem_chain21`: WEAKER, Lemma 9.7: Gives 1<u<5/4 for one choice of coordinates. Missing: x, u, P, Y are the same in all realizations; `SixNumbersPrinted.lem_end21` supplies it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixNumbersPrinted.lem_end21`: STRONGER, Lemma 9.7 with the decimals after it: One set of values for every realization and every choice of coordinates, 1<u<5/4, the decimals, and also C=u of Lemma 9.4; that coordinates exist comes from `CountingPolytopes.lem_chain21`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixNumbersPrinted.u_lt`: SAME, Lemma 9.7, the bound u<5/4: This bound only, from 1<x<u and (9.4), as in the printed proof; the bound u>1 is immediate from the hypotheses. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixNumbersPrinted.decimals`: SAME, Section 9.4, decimals of u, x, P, Y: All four printed values, from 1<x<u and (9.2)-(9.5). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

### 9.8, proposition

**Informal statement** (printed text):

> There is a projectively unique $4$-polytope with $22$ vertices.

**Status:** proved.

**Lean theorem** `CountingPolytopes.prop_22` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.prop_22 : ∃ (v : Fin 22 → Fin 4 → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

```text
'CountingPolytopes.prop_22' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- None.

Reader verdicts:

- `CountingPolytopes.prop_22`: SAME, Proposition 9.8: A projectively unique 4-polytope with 22 vertices. The Lean statement and its definitions were read without the proof, and then compared with the printed text.

### Section 9.5, text of the section: the new vertex

**Informal statement** (printed text):

Printed text (Section 9.5): "In the polytope, the new vertex is beyond the tetrahedral facet F_21 and on the hyperplanes of its four neighbouring facets." and "z=(1, 0.548171..., -1.278531..., 3.239091..., 5.296396...).
Interval arithmetic shows that, for the correct sign of z, the form of F_21 is negative at z and the forms of the other 20 rows are positive at z." Lean: `new_vertex`, for one realization of `𝒯₂₁` in the
coordinates of Lemma 9.2 (the realization is unique up to the coordinates by the rigidity).

**Status:** proved.

**Lean theorem** `CountingPolytopes.SixNewVertex.new_vertex` (file `CountingPolytopes/Remarks/SixNewVertex.lean`):

```lean
theorem CountingPolytopes.SixNewVertex.new_vertex :
  ∃ (x : Fin 21 → PT4.E5) (h : Fin 25 → Module.Dual ℝ PT4.E5) (z : PT4.E5),
    Short.Table.Realization Short.Six.T21 4 x h ∧
      Short.Six.Frame (LinearEquiv.refl ℝ PT4.E5) x ∧
        (z 0 = 1 ∧
            (0.548171 < z 1 ∧ z 1 < 0.548172) ∧
              (-1.278532 < z 2 ∧ z 2 < -1.278531) ∧
                (3.239091 < z 3 ∧ z 3 < 3.239092) ∧ 5.296396 < z 4 ∧ z 4 < 5.296397) ∧
          ((h 14) z = 0 ∧ (h 18) z = 0 ∧ (h 22) z = 0 ∧ (h 24) z = 0) ∧
            (h 21) z < 0 ∧ ∀ (f : Fin 25), f ≠ 14 → f ≠ 18 → f ≠ 22 → f ≠ 24 → f ≠ 21 → 0 < (h f) z
```

```text
'CountingPolytopes.SixNewVertex.new_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PT4.E5`](#def-pt4-e5), [`Short.Table.Realization`](VERIFY.md#def-short-table-realization), [`Short.Six.T21`](#def-short-six-t21), [`Short.Six.Frame`](#def-short-six-frame).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

Reader verdicts:

- `CountingPolytopes.SixNewVertex.new_vertex`: SAME, Section 9.5, the new vertex: One realization in the printed frame, z with the four printed decimals, zero on the four rows, negative on F21, positive on the other 20. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

<a id="vertex-numbers"></a>

### Section 9. Twenty vertices (`prop:20`)

> There is a projectively unique $4$-polytope with $20$ vertices.

`CountingPolytopes.VertexNumbers.twenty` in `VertexNumbers.lean` uses the definitions of `Challenge.lean`.

```lean
theorem CountingPolytopes.VertexNumbers.twenty : ∃ v : Fin 20 → Fin 4 → ℝ, IsPolytope v ∧ ProjectivelyUnique v
```

### Section 9. Nineteen vertices (`prop:19`)

> There is a projectively unique $4$-polytope with $19$ vertices. Its facets have the vertex sets of [the table `tab:19`](#def-pt4-r19-tab19).

In `CountingPolytopes/VertexNumbers.lean`, `nineteen` states existence. `nineteen_facets` adds the complete facet list to the existence statement.

```lean
theorem CountingPolytopes.VertexNumbers.nineteen : ∃ v : Fin 19 → Fin 4 → ℝ, IsPolytope v ∧ ProjectivelyUnique v

theorem CountingPolytopes.VertexNumbers.nineteen_facets :
    ∃ v : Fin 19 → Fin 4 → ℝ, IsPolytope v ∧ ProjectivelyUnique v ∧
      ∀ Z : Set (Fin 19), (IsFace v Z ∧ Module.finrank ℝ (vectorSpan ℝ (v '' Z)) = 3) ↔
        ∃ f < 26, ∀ i : Fin 19, i ∈ Z ↔ (i : ℕ) ∈ PT4.R19.Tab19.getD f []
```

The labels are 0 through 18. A facet is a face whose affine span has dimension three. The equivalence tests both directions against rows 0 through 25 of [`PT4.R19.Tab19`](Library/Nineteen/Table.lean).

The three statements have no hypotheses. The build and independent readings of `CountingPolytopes.VertexNumbers.twenty`, `CountingPolytopes.VertexNumbers.nineteen` and `CountingPolytopes.VertexNumbers.nineteen_facets` remain to be done.

**Definitions.** See [`IsPolytope`](VERIFY.md#def-countingpolytopes-challenge-ispolytope), [`ProjectivelyUnique`](VERIFY.md#def-countingpolytopes-challenge-projectivelyunique), [`IsFace`](VERIFY.md#def-countingpolytopes-challenge-isface) and [`Tab19`](#def-pt4-r19-tab19). The axiom lists are to be generated after the build.

### 9.9, proposition

**Informal statement** (printed text):

> Let $u$ be the zero of the polynomial in (9.5) in the interval $(1,\frac54)$. The field $\mathbb{Q}(u)$ has degree ten over $\mathbb{Q}$. Let $P$ be a $4$-polytope that Lemma 7.2 gives for a realization of $\mathcal T_{21}$ or of $\mathcal T_{22}$. Then $\mathbb{Q}(u)$ is the least field of $P$.

**Status:** proved.

**Lean theorem** `CountingPolytopes.LeastField.least_field_21` (file `CountingPolytopes/Remarks/LeastField.lean`):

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
```

```text
'CountingPolytopes.LeastField.least_field_21' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CountingPolytopes.LeastField.IsU u` (named `hu`)

**Lean theorem** `CountingPolytopes.LeastField.least_field_22` (file `CountingPolytopes/Remarks/LeastField.lean`):

```lean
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
```

```text
'CountingPolytopes.LeastField.least_field_22' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CountingPolytopes.LeastField.IsU u` (named `hu`)

**Lean theorem** `CountingPolytopes.LeastField.existsUnique_u` (file `CountingPolytopes/Remarks/LeastField.lean`):

```lean
theorem CountingPolytopes.LeastField.existsUnique_u : ∃! u : ℝ, CountingPolytopes.LeastField.IsU u
```

```text
'CountingPolytopes.LeastField.existsUnique_u' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.LeastField.degree` (file `CountingPolytopes/Remarks/LeastField.lean`):

```lean
theorem CountingPolytopes.LeastField.degree {u : ℝ} (h : CountingPolytopes.LeastField.IsU u) : Module.finrank ℚ ↥ℚ⟮u⟯ = 10
```

```text
'CountingPolytopes.LeastField.degree' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CountingPolytopes.LeastField.IsU u` (named `h`)

**Definitions of the project:** [`CountingPolytopes.LeastField.IsU`](VERIFY.md#def-countingpolytopes-leastfield-isu), [`CountingPolytopes.LeastField.IsPolytopeOf`](VERIFY.md#def-countingpolytopes-leastfield-ispolytopeof), [`PT4.T21.F21`](VERIFY.md#def-pt4-t21-f21), [`CountingPolytopes.PrintedTables.table21`](VERIFY.md#def-countingpolytopes-printedtables-table21), [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique), [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`PU6.CombEquiv`](VERIFY.md#def-pu6-combequiv), [`PT4.T21.F22`](VERIFY.md#def-pt4-t21-f22), [`CountingPolytopes.PrintedTables.table22`](VERIFY.md#def-countingpolytopes-printedtables-table22).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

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

### Section 9, text of the section: the slack ideals of the two types are not toric

**Informal statement** (printed text):

> In particular, neither of the two types has a realization with rational coordinates. Thus the slack ideals of these two types are not toric, by [GMTW, Corollary 5.1].

**Status:** proved.

**Lean theorem** `CountingPolytopes.SlackIdealsNotToric.slack_not_toric` (file `CountingPolytopes/Remarks/SlackIdealsNotToric.lean`):

```lean
theorem CountingPolytopes.SlackIdealsNotToric.slack_not_toric :
  (∀ (v : { v : ℕ // v < 21 } → Fin 4 → ℝ),
      CountingPolytopes.LeastField.IsPolytopeOf CountingPolytopes.PrintedTables.table21 v →
        ¬PL.F2.IsToric (PL.F2.slackIdeal v)) ∧
    ∀ (v : { v : ℕ // v < 22 } → Fin 4 → ℝ),
      CountingPolytopes.LeastField.IsPolytopeOf CountingPolytopes.PrintedTables.table22 v →
        ¬PL.F2.IsToric (PL.F2.slackIdeal v)
```

```text
'CountingPolytopes.SlackIdealsNotToric.slack_not_toric' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`CountingPolytopes.LeastField.IsPolytopeOf`](VERIFY.md#def-countingpolytopes-leastfield-ispolytopeof), [`PT4.T21.F21`](VERIFY.md#def-pt4-t21-f21), [`CountingPolytopes.PrintedTables.table21`](VERIFY.md#def-countingpolytopes-printedtables-table21), [`PL.F2.IsToric`](#def-pl-f2-istoric), [`PL.F2.NI`](#def-pl-f2-ni), [`PL.F2.slackIdeal`](#def-pl-f2-slackideal), [`PT4.T21.F22`](VERIFY.md#def-pt4-t21-f22), [`CountingPolytopes.PrintedTables.table22`](VERIFY.md#def-countingpolytopes-printedtables-table22).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

`slack_not_toric`: for each polytope of the table `T₂₁` and for each polytope of the table `T₂₂`. `slackIdeal v` is the saturation of the ideal of the `(d+2)`-minors of the symbolic slack matrix, over `ℂ`. `IsToric I`: `I` is the kernel of a map that sends each variable to a Laurent monomial. The cited corollary is not a hypothesis. The first sentence is Proposition 9.9 for `L = ℚ`. The theorem does not say that the two types exist; Propositions 9.1 and 9.8 say it.

Reader verdicts:

- `CountingPolytopes.SlackIdealsNotToric.slack_not_toric`: SAME, Section 9, after Proposition 9.9: For every polytope that realizes one of the two tables. That such polytopes exist is not in the theorem. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

### 9.11, proposition

**Informal statement** (printed text):

> Let $(H,D,s)$ be the triple in Lemma 8.4, and let $\omega=H-1$.
>
> (a) The field $\mathbb Q(\omega)$ has degree $55$ over $\mathbb Q$, and it contains $D$ and $s$.
>
> (b) Let $n\ge6$, and let $P$ be a $4$-polytope that Lemma 7.2 gives for a realization of $\mathcal H_n$. Then $\mathbb Q(\omega)$ is the least field of $P$.
>
> (c) For each $d\ge4$ and each $N\ge d+19$ there is a projectively unique $d$-polytope with exactly $N$ vertices whose least field is $\mathbb Q(\omega)$.

**Status:** proved.

**Lean theorem** `CountingPolytopes.HubField.hub_field` (file `CountingPolytopes/Remarks/HubLeastField.lean`):

```lean
theorem CountingPolytopes.HubField.hub_field {H D s : ℝ} (h1 : 1 < H) (h2 : 0 < D)
  (h3 : 0 < H * (H + D) ^ 2 - 2 * H * D - D ^ 2) (e1 : PT4.HubN.E1 H D s = 0) (e2 : PT4.HubN.E2 H D s = 0)
  (e3 : PT4.HubN.E3 H D s = 0) :
  CountingPolytopes.HubField.IsOmega (H - 1) ∧ Module.finrank ℚ ↥ℚ⟮H - 1⟯ = 55 ∧ D ∈ ℚ⟮H - 1⟯ ∧ s ∈ ℚ⟮H - 1⟯
```

```text
'CountingPolytopes.HubField.hub_field' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 < H` (named `h1`)
  - `0 < D` (named `h2`)
  - `0 < H * (H + D) ^ 2 - 2 * H * D - D ^ 2` (named `h3`)
  - `PT4.HubN.E1 H D s = 0` (named `e1`)
  - `PT4.HubN.E2 H D s = 0` (named `e2`)
  - `PT4.HubN.E3 H D s = 0` (named `e3`)

**Lean theorem** `CountingPolytopes.HubField.least_field_hub` (file `CountingPolytopes/Remarks/HubLeastField.lean`):

```lean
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
```

```text
'CountingPolytopes.HubField.least_field_hub' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CountingPolytopes.HubField.IsOmega w` (named `hw`)
  - `6 ≤ n` (named `hn`)

**Lean theorem** `CountingPolytopes.HubField.least_fields` (file `CountingPolytopes/Remarks/HubFieldAllDimensions.lean`):

```lean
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
```

```text
'CountingPolytopes.HubField.least_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CountingPolytopes.LeastField.IsU u` (named `hu`)
  - `CountingPolytopes.HubField.IsOmega w` (named `hw`)

**Lean theorem** `CountingPolytopes.HubField.degree` (file `CountingPolytopes/Remarks/HubFieldDegree.lean`):

```lean
theorem CountingPolytopes.HubField.degree {w : ℝ} (h : PT4.HubN.evZ CountingPolytopes.HubField.R55 w = 0) :
  Module.finrank ℚ ↥ℚ⟮w⟯ = 55
```

```text
'CountingPolytopes.HubField.degree' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.HubN.evZ CountingPolytopes.HubField.R55 w = 0` (named `h`)

**Lean theorem** `CountingPolytopes.HubField.existsUnique_omega` (file `CountingPolytopes/Remarks/HubFieldElimination.lean`):

```lean
theorem CountingPolytopes.HubField.existsUnique_omega : ∃! w : ℝ, CountingPolytopes.HubField.IsOmega w
```

```text
'CountingPolytopes.HubField.existsUnique_omega' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.LeastField.existsUnique_u` (file `CountingPolytopes/Remarks/LeastField.lean`):

```lean
theorem CountingPolytopes.LeastField.existsUnique_u : ∃! u : ℝ, CountingPolytopes.LeastField.IsU u
```

```text
'CountingPolytopes.LeastField.existsUnique_u' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.lem_box` (file `CountingPolytopes/Statements.lean`):

```lean
theorem CountingPolytopes.lem_box :
  ∃ (H : ℝ) (D : ℝ) (s : ℝ),
    |H - 1.942419299156577680341142159189528980| ≤ 1 / 10 ^ 24 ∧
      |D - 4.204526622318936838237428782330401619| ≤ 1 / 10 ^ 18 ∧
        |s - 49204835667406831726009447094337453e-36| ≤ 1 / 10 ^ 17 ∧
          PT4.HubN.E1 H D s = 0 ∧ PT4.HubN.E2 H D s = 0 ∧ PT4.HubN.E3 H D s = 0
```

```text
'CountingPolytopes.lem_box' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PT4.HubN.E1`](VERIFY.md#def-pt4-hubn-e1), [`PT4.HubN.E2`](VERIFY.md#def-pt4-hubn-e2), [`PT4.HubN.E3`](VERIFY.md#def-pt4-hubn-e3), [`CountingPolytopes.HubField.IsOmega`](VERIFY.md#def-countingpolytopes-hubfield-isomega), [`PT4.HubN.V`](VERIFY.md#def-pt4-hubn-v), [`PT4.HubN.Ok`](VERIFY.md#def-pt4-hubn-ok), [`CountingPolytopes.LeastField.IsPolytopeOf`](VERIFY.md#def-countingpolytopes-leastfield-ispolytopeof), [`PT4.HubN.F`](VERIFY.md#def-pt4-hubn-f), [`PT4.HubN.OkF`](VERIFY.md#def-pt4-hubn-okf), [`CountingPolytopes.PrintedTables.hubTable`](VERIFY.md#def-countingpolytopes-printedtables-hubtable), [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique), [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`PU6.CombEquiv`](VERIFY.md#def-pu6-combequiv), [`CountingPolytopes.LeastField.IsU`](VERIFY.md#def-countingpolytopes-leastfield-isu), [`CountingPolytopes.HubField.IsLeastField`](VERIFY.md#def-countingpolytopes-hubfield-isleastfield), [`PT4.HubN.evZ`](VERIFY.md#def-pt4-hubn-evz), [`CountingPolytopes.HubField.R55`](VERIFY.md#def-countingpolytopes-hubfield-r55).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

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

### 9.12, lemma

**Informal statement** (printed text):

> Let $p$ and $q$ be two different vertices of a polytope $P\subset\mathbb R^d$. Suppose that for each face of $P$ that contains $p$ but not $q$, the point $p$ is not in the affine hull of the other vertices of the face. Then there is a number $r\in(0,1)$ such that $P$ stays in its combinatorial type if $p$ moves to $(1-r)p+rq$ and the other vertices stay. If also $d+2$ of the vertices other than $p$ are in general position, that is, each $d+1$ of them are affinely independent, then $P$ is not projectively unique.

**Status:** proved.

**Lean theorem** `CountingPolytopes.Slide.same_faces` (file `CountingPolytopes/Remarks/NonrationalExamples.lean`):

```lean
theorem CountingPolytopes.Slide.same_faces {E ι : Type} [AddCommGroup E] [_root_.Module ℝ E] [DecidableEq ι] {x : ι → E}
  {w z : ι} [FiniteDimensional ℝ E] [Fintype ι] (wz : w ≠ z) (F : CountingPolytopes.Slide.Free x Finset.univ w z) :
  ∃ (r : ℝ),
    0 < r ∧
      r < 1 ∧
        ∀ (Y : Finset ι),
          CountingPolytopes.Slide.FaceOn x Finset.univ Y ↔
            CountingPolytopes.Slide.FaceOn (CountingPolytopes.Slide.slide x w z r) Finset.univ Y
```

```text
'CountingPolytopes.Slide.same_faces' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `FiniteDimensional ℝ E` (instance)
  - `w ≠ z` (named `wz`)
  - `CountingPolytopes.Slide.Free x Finset.univ w z` (named `F`)

**Lean theorem** `CountingPolytopes.Slide.not_unique` (file `CountingPolytopes/Remarks/NonrationalExamples.lean`):

```lean
theorem CountingPolytopes.Slide.not_unique {ι : Type} [Fintype ι] {d : ℕ} [DecidableEq ι] {v : ι → Fin d → ℝ}
  (hv : PU6.IsPolytope v) {w z : ι} (wz : w ≠ z)
  (F : CountingPolytopes.Slide.Free (fun (i : ι) ↦ (1, v i)) Finset.univ w z)
  (frame :
    ∀ (g : ℝ × (Fin d → ℝ) →ₗ[ℝ] ℝ × (Fin d → ℝ)),
      (∀ (i : ι), i ≠ w → ∃ (k : ℝ), g (1, v i) = k • (1, v i)) → ∃ (r : ℝ), ∀ (y : ℝ × (Fin d → ℝ)), g y = r • y) :
  ¬PU6.ProjectivelyUnique v
```

```text
'CountingPolytopes.Slide.not_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `w ≠ z` (named `wz`)
  - `CountingPolytopes.Slide.Free (fun (i : ι) ↦ (1, v i)) Finset.univ w z` (named `F`)
  - `∀ (g : ℝ × (Fin d → ℝ) →ₗ[ℝ] ℝ × (Fin d → ℝ)), (∀ (i : ι), i ≠ w → ∃ (k : ℝ), g (1, v i) = k • (1, v i)) → ∃ (r : ℝ), ∀ (y : ℝ × (Fin d → ℝ)), g y = r • y` (named `frame`)

**Lean theorem** `CountingPolytopes.Slide.frame_of_general_position` (file `CountingPolytopes/Remarks/NonrationalExamples.lean`):

```lean
theorem CountingPolytopes.Slide.frame_of_general_position {d : ℕ} {κ : Type} {v : κ → Fin d → ℝ} {T : Finset κ}
  (card : T.card = d + 2) (general : ∀ S ⊆ T, S.card = d + 1 → AffineIndependent ℝ fun (i : ↥S) ↦ v ↑i)
  (g : ℝ × (Fin d → ℝ) →ₗ[ℝ] ℝ × (Fin d → ℝ)) (hg : ∀ i ∈ T, ∃ (k : ℝ), g (1, v i) = k • (1, v i)) :
  ∃ (r : ℝ), ∀ (y : ℝ × (Fin d → ℝ)), g y = r • y
```

```text
'CountingPolytopes.Slide.frame_of_general_position' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `T.card = d + 2` (named `card`)
  - `∀ S ⊆ T, S.card = d + 1 → AffineIndependent ℝ fun (i : ↥S) ↦ v ↑i` (named `general`)
  - `∀ i ∈ T, ∃ (k : ℝ), g (1, v i) = k • (1, v i)` (named `hg`)

**Lean theorem** `CountingPolytopes.Slide.not_unique_printed` (file `CountingPolytopes/Remarks/NonrationalExamples.lean`):

```lean
theorem CountingPolytopes.Slide.not_unique_printed {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ} (hv : PU6.IsPolytope v)
  {w z : ι} (wz : w ≠ z) (hull : ∀ (Z : Set ι), PU6.IsFace v Z → w ∈ Z → z ∉ Z → v w ∉ affineSpan ℝ (v '' (Z \ {w})))
  {T : Finset ι} (hT : w ∉ T) (card : T.card = d + 2)
  (general : ∀ S ⊆ T, S.card = d + 1 → AffineIndependent ℝ fun (i : ↥S) ↦ v ↑i) : ¬PU6.ProjectivelyUnique v
```

```text
'CountingPolytopes.Slide.not_unique_printed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)
  - `w ≠ z` (named `wz`)
  - `∀ (Z : Set ι), PU6.IsFace v Z → w ∈ Z → z ∉ Z → v w ∉ affineSpan ℝ (v '' (Z \ {w}))` (named `hull`)
  - `w ∉ T` (named `hT`)
  - `T.card = d + 2` (named `card`)
  - `∀ S ⊆ T, S.card = d + 1 → AffineIndependent ℝ fun (i : ↥S) ↦ v ↑i` (named `general`)

**Definitions of the project:** [`CountingPolytopes.Slide.Free`](#def-countingpolytopes-slide-free), [`CountingPolytopes.Slide.FaceOn`](#def-countingpolytopes-slide-faceon), [`CountingPolytopes.Slide.slide`](#def-countingpolytopes-slide-slide), [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique), [`PU6.IsFace`](VERIFY.md#def-pu6-isface).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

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

### 9.13, proposition

**Informal statement** (printed text):

> The $4$-polytopes of Folkerts with $15$ vertices [Fo, Proposition 2] and the $4$-polytope of Xu with $13$ vertices, given by the exact model in [Xu, Table 3], are not projectively unique.

**Status:** proved.

**Lean theorem** `CountingPolytopes.Slide.xu_not_unique` (file `CountingPolytopes/Remarks/NonrationalExamples.lean`):

```lean
theorem CountingPolytopes.Slide.xu_not_unique :
  PU6.IsPolytope CountingPolytopes.Slide.xuPoint ∧
    ∀ (κ : Type) (x : Fintype κ) (y : κ → Fin 4 → ℝ),
      PU6.IsPolytope y → PU6.CombEquiv CountingPolytopes.Slide.xuPoint y → ¬PU6.ProjectivelyUnique y
```

```text
'CountingPolytopes.Slide.xu_not_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.Slide.folkerts_not_unique` (file `CountingPolytopes/Remarks/NonrationalExamples.lean`):

```lean
theorem CountingPolytopes.Slide.folkerts_not_unique {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
  (P : CountingPolytopes.Slide.FoPar CountingPolytopes.Slide.gold a₁ a₂ b₁ b₂ c₁ c₂) :
  PU6.IsPolytope (CountingPolytopes.Slide.foPoint a₁ a₂ b₁ b₂ c₁ c₂) ∧
    ∀ (κ : Type) (x : Fintype κ) (y : κ → Fin 4 → ℝ),
      PU6.IsPolytope y →
        PU6.CombEquiv (CountingPolytopes.Slide.foPoint a₁ a₂ b₁ b₂ c₁ c₂) y → ¬PU6.ProjectivelyUnique y
```

```text
'CountingPolytopes.Slide.folkerts_not_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CountingPolytopes.Slide.FoPar CountingPolytopes.Slide.gold a₁ a₂ b₁ b₂ c₁ c₂` (named `P`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`CountingPolytopes.Slide.xuPoint`](#def-countingpolytopes-slide-xupoint), [`PU6.CombEquiv`](VERIFY.md#def-pu6-combequiv), [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique), [`CountingPolytopes.Slide.FoPar`](#def-countingpolytopes-slide-fopar), [`CountingPolytopes.Slide.gold`](#def-countingpolytopes-slide-gold), [`CountingPolytopes.Slide.foPoint`](#def-countingpolytopes-slide-fopoint).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

* The points are written out in the file: those of Table 3 (exact model) of the preprint of Xu, and those of Proposition 2 of the preprint of Folkerts for all values of the six parameters that it permits. Lean proves that they are the vertices of a 4-polytope, and says the claim for each polytope of the combinatorial type.
* On 28 December 2026 another AI reader compared the coordinates with the public PDF files of the two preprints. The 13 vectors of `xuVec` are the left block of Table 3 of the preprint of Xu (doi:10.5281/zenodo.25666451, version 1). The 15 vectors of `foVec` and the intervals of the parameters agree with (2.2), (3.3), (3.5) and (3.7) to (3.9) of the preprint of Folkerts (doi:10.5281/zenodo.25635089, version 3).
* That the polytopes have no realization with rational coordinates is a theorem of the two preprints. It is not used and not stated here.

Reader verdicts:

- `CountingPolytopes.Slide.xu_not_unique`: SAME, the polytope of Xu. The Lean statement was read without its proof and compared with the printed text. This reader did not have the preprint; for the coordinates see the note above.
- `CountingPolytopes.Slide.folkerts_not_unique`: SAME, the polytopes of Folkerts. The Lean statement was read without its proof and compared with the printed text. This reader did not have the preprint; for the coordinates see the note above.

### Section 10, text of the section: the display on the lower and the upper limit

**Informal statement** (printed text):

> Let $\alpha_d=\liminf_{N\to\infty}\frac{\log u(d,N)}{N\log N},\qquad\beta_d=\limsup_{N\to\infty}\frac{\log u(d,N)}{N\log N}.$ By (1.2), $d(\lfloor d/2\rfloor-1)\le\alpha_d\le\beta_d\le d^2-1\qquad(d\ge4)$.

**Status:** proved relative to a cited hypothesis.

**Assumption of this entry** (from `CLAIMS.tsv`): alpha_lower: none; limits: Alon 1986, The number of polytopes, configurations and real matroids, Theorem 5.1

**Lean theorem** `CountingPolytopes.Limits.alpha_lower` (file `CountingPolytopes/Remarks/Limits.lean`):

```lean
theorem CountingPolytopes.Limits.alpha_lower (d : ℕ) (hd : 4 ≤ d) : ↑(↑d * (↑(d / 2) - 1)) ≤ CountingPolytopes.Limits.alpha d
```

```text
'CountingPolytopes.Limits.alpha_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none** for this theorem. The assumption of this entry concerns another theorem of the entry.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)

**Lean theorem** `CountingPolytopes.Limits.limits` (file `CountingPolytopes/Remarks/Limits.lean`):

```lean
theorem CountingPolytopes.Limits.limits (d : ℕ) (hd : 4 ≤ d) (alon : CountingPolytopes.Limits.Alon_Theorem_5_1 d) :
  ↑(↑d * (↑(d / 2) - 1)) ≤ CountingPolytopes.Limits.alpha d ∧
    CountingPolytopes.Limits.alpha d ≤ CountingPolytopes.Limits.beta d ∧
      CountingPolytopes.Limits.beta d ≤ ↑(↑d ^ 2 - 1)
```

```text
'CountingPolytopes.Limits.limits' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `alon : CountingPolytopes.Limits.Alon_Theorem_5_1 d`. Source: N. Alon, The number of polytopes, configurations and real matroids, Mathematika 33 (1986), Theorem 5.1, in the form in which the paper cites it: for each fixed `d` and each `ε > 0` there are at most `N^((d² + ε)N)` labelled types of `d`-polytopes with `N` vertices, for all large `N`.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)

**Definitions of the project:** [`CountingPolytopes.Limits.alpha`](#def-countingpolytopes-limits-alpha), [`CountingPolytopes.Limits.Alon_Theorem_5_1`](#def-countingpolytopes-limits-alon-theorem-5-1), [`CountingPolytopes.Limits.beta`](#def-countingpolytopes-limits-beta).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

`typeCount d N` is `u(d,N)`, and both limits are taken on the extended real line. HYPOTHESIS of `limits`: `Alon_Theorem_5_1 d` (Alon 1986, The number of polytopes, configurations and real matroids, Theorem 5.1), the theorem from which the paper has the upper bound in (1.2). `alpha_lower` has no hypothesis.

Reader verdicts:

- `CountingPolytopes.Limits.alpha_lower`: SAME, Section 10, the first inequality: d >= 4, no hypothesis. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.Limits.limits`: SAME, Section 10, the whole display: All three inequalities for d >= 4, relative to the theorem of Alon as the paper quotes it; only the last inequality needs it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

### Section 10, text of the section: positivity selects the eigenvector of the path

**Informal statement** (printed text):

> In the proof of Lemma 4.4 the numbers $h(1),\dots,h(n-1)$ are a positive eigenvector of the adjacency matrix of a path with $n-1$ vertices. The incidences give the recursion, and positivity selects this eigenvector.

**Status:** proved.

**Lean theorem** `CountingPolytopes.SmallRemarks.path_eigenvector` (file `CountingPolytopes/Remarks/SmallRemarks.lean`):

```lean
theorem CountingPolytopes.SmallRemarks.path_eigenvector (m : ℕ) (hm : 1 ≤ m) :
  (∀ (i : Fin m), 0 < CountingPolytopes.SmallRemarks.heights m i) ∧
    (CountingPolytopes.SmallRemarks.pathMatrix m).mulVec (CountingPolytopes.SmallRemarks.heights m) =
        (2 * Real.cos (Real.pi / (↑m + 1))) • CountingPolytopes.SmallRemarks.heights m ∧
      (∀ (κ : ℝ) (x : Fin m → ℝ),
          x ≠ 0 →
            (CountingPolytopes.SmallRemarks.pathMatrix m).mulVec x = κ • x →
              |κ| ≤ 2 * Real.cos (Real.pi / (↑m + 1))) ∧
        ∀ (κ : ℝ) (x : Fin m → ℝ),
          (∀ (i : Fin m), 0 < x i) →
            (CountingPolytopes.SmallRemarks.pathMatrix m).mulVec x = κ • x → κ = 2 * Real.cos (Real.pi / (↑m + 1))
```

```text
'CountingPolytopes.SmallRemarks.path_eigenvector' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 ≤ m` (named `hm`)

**Lean theorem** `CountingPolytopes.PathVector.positive_eigenvector_iff` (file `CountingPolytopes/Remarks/PathVector.lean`):

```lean
theorem CountingPolytopes.PathVector.positive_eigenvector_iff (m : ℕ) (hm : 1 ≤ m) (κ : ℝ) (x : Fin m → ℝ) :
  (∀ (i : Fin m), 0 < x i) ∧ (CountingPolytopes.SmallRemarks.pathMatrix m).mulVec x = κ • x ↔
    κ = 2 * Real.cos (Real.pi / (↑m + 1)) ∧ ∃ (c : ℝ), 0 < c ∧ x = c • CountingPolytopes.SmallRemarks.heights m
```

```text
'CountingPolytopes.PathVector.positive_eigenvector_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 ≤ m` (named `hm`)

**Definitions of the project:** [`CountingPolytopes.SmallRemarks.heights`](#def-countingpolytopes-smallremarks-heights), [`CountingPolytopes.SmallRemarks.pathMatrix`](#def-countingpolytopes-smallremarks-pathmatrix).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

`path_eigenvector` is the theorem of the entry on Section 4.3.

`positive_eigenvector_iff`: `x` is a positive eigenvector with the eigenvalue `κ` if and only if `κ = 2cos(π/n)` and `x` is a positive multiple of `(h(1), …, h(n-1))`. The words on the incidences refer to the proof of Lemma 4.4 and are not stated here.

Reader verdicts:

- `CountingPolytopes.SmallRemarks.path_eigenvector`: WEAKER, Section 10, "positivity selects this eigenvector": Missing: a positive eigenvector is a multiple of h. The theorem fixes only the eigenvalue. `CountingPolytopes.PathVector.positive_eigenvector_iff` has this. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.PathVector.positive_eigenvector_iff`: SAME, Section 10, "positivity selects this eigenvector": The positive eigenvectors are exactly the positive multiples of h, with the eigenvalue 2cos(pi/n). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

### Appendix A, text of the section: the triangular patterns, the printed vectors and forms, the lists (A1) to (A4)

**Informal statement** (printed text):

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

**Status:** proved.

**Lean theorem** `CountingPolytopes.HubSteps.patterns_hold` (file `CountingPolytopes/Remarks/HubSteps.lean`):

```lean
theorem CountingPolytopes.HubSteps.patterns_hold (n : ℕ) :
  CountingPolytopes.HubSteps.patterns.all (CountingPolytopes.HubSteps.tri n) = true
```

```text
'CountingPolytopes.HubSteps.patterns_hold' depends on axioms: [propext]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.HubSteps.patterns_chain` (file `CountingPolytopes/Remarks/HubSteps.lean`):

```lean
theorem CountingPolytopes.HubSteps.patterns_chain (n : ℕ) (z : PT4.HubN.V)
  (hz : (∃ (k : ℕ), z = PT4.HubN.V.A k) ∨ ∃ (k : ℕ), z = PT4.HubN.V.Z k) :
  CountingPolytopes.HubSteps.tri n
        [(CountingPolytopes.HubSteps.Ob.v z, CountingPolytopes.HubSteps.Ob.r (PT4.HubN.F.f 4)),
          (CountingPolytopes.HubSteps.Ob.v (PT4.HubN.V.s 0), CountingPolytopes.HubSteps.Ob.r (PT4.HubN.F.f 2)),
          (CountingPolytopes.HubSteps.Ob.v (PT4.HubN.V.s 1), CountingPolytopes.HubSteps.Ob.r (PT4.HubN.F.f 0))] =
      true ∧
    CountingPolytopes.HubSteps.tri n
        [(CountingPolytopes.HubSteps.Ob.v z, CountingPolytopes.HubSteps.Ob.r (PT4.HubN.F.f 4)),
          (CountingPolytopes.HubSteps.Ob.v (PT4.HubN.V.s 2), CountingPolytopes.HubSteps.Ob.r (PT4.HubN.F.f 18)),
          (CountingPolytopes.HubSteps.Ob.v (PT4.HubN.V.s 3), CountingPolytopes.HubSteps.Ob.r (PT4.HubN.F.f 0))] =
      true
```

```text
'CountingPolytopes.HubSteps.patterns_chain' depends on axioms: [propext]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `(∃ (k : ℕ), z = PT4.HubN.V.A k) ∨ ∃ (k : ℕ), z = PT4.HubN.V.Z k` (named `hz`)

**Lean theorem** `CountingPolytopes.HubSteps.printed_points` (file `CountingPolytopes/Remarks/HubSteps.lean`):

```lean
theorem CountingPolytopes.HubSteps.printed_points (H D s : ℝ) :
  PT4.HubN.pt3 H D s =
      ![0,
        -H ^ 5 - 3 * H ^ 4 * D - 4 * H ^ 3 * D ^ 2 - 3 * H ^ 2 * D ^ 3 - H * D ^ 4 - H ^ 4 - H ^ 3 * D -
              H ^ 2 * D ^ 2 +
            H ^ 2 * D +
          (H ^ 2 * D ^ 4 + 2 * H * D ^ 5 + D ^ 6 + H * D ^ 4) * s,
        H ^ 4 + 3 * H ^ 3 * D + 4 * H ^ 2 * D ^ 2 + 3 * H * D ^ 3 + D ^ 4 + H ^ 3 + H ^ 2 * D + H * D ^ 2 - H * D +
          (H ^ 3 * D ^ 2 + 3 * H ^ 2 * D ^ 3 + 3 * H * D ^ 4 + D ^ 5 + H ^ 2 * D ^ 2 + H * D ^ 3 - D ^ 3) * s,
        0, 0] ∧
    PT4.HubN.pt6 H D s =
        ![H ^ 3 + 2 * H ^ 2 * D + H * D ^ 2 - H ^ 2 - 3 * H * D - D ^ 2 + D,
          -H ^ 2 * D ^ 2 - 2 * H * D ^ 3 - D ^ 4 - H ^ 2 - 2 * H * D - D ^ 2 + D, 0,
          -H ^ 2 * D ^ 2 - 2 * H * D ^ 3 - D ^ 4 - H * D ^ 2 - H ^ 2 - 2 * H * D - D ^ 2 + D, D ^ 2] ∧
      PT4.HubN.pt7 H D s =
          ![H ^ 3 + 2 * H ^ 2 * D + H * D ^ 2 - H ^ 2 - 3 * H * D - D ^ 2 + D - D ^ 4 * s,
            -H ^ 2 * D ^ 2 - 2 * H * D ^ 3 - D ^ 4 - H * D ^ 2 - H ^ 2 - 2 * H * D - D ^ 2 + D, D ^ 2,
            -H ^ 2 * D ^ 2 - 2 * H * D ^ 3 - D ^ 4 - H * D ^ 2 - H ^ 2 - 2 * H * D - D ^ 2 + D, D ^ 2] ∧
        PT4.HubN.pt8 H D s =
            ![D ^ 4 * s,
              -H ^ 3 * D ^ 2 - 2 * H ^ 2 * D ^ 3 - H * D ^ 4 - H ^ 4 - 2 * H ^ 3 * D - 2 * H ^ 2 * D ^ 2 + H ^ 2 * D +
                (H * D ^ 4 + D ^ 4) * s,
              H ^ 2 * D ^ 2 + 2 * H * D ^ 3 + D ^ 4 + H ^ 3 + 2 * H ^ 2 * D + 2 * H * D ^ 2 - H * D +
                (H ^ 2 * D ^ 4 + 2 * H * D ^ 5 + D ^ 6 + H * D ^ 4 + H ^ 2 * D ^ 2 + 2 * H * D ^ 3 + 2 * D ^ 4 -
                    D ^ 3) *
                  s,
              D ^ 4 * s, D ^ 4 * s] ∧
          PT4.HubN.pt9 H D s =
              ![0, -H ^ 4 - 2 * H ^ 3 * D - H ^ 2 * D ^ 2 + H ^ 2 * D + (-H ^ 2 * D ^ 4 - 2 * H * D ^ 5 - D ^ 6) * s,
                H ^ 3 + 2 * H ^ 2 * D + H * D ^ 2 - H * D + (H ^ 2 * D ^ 2 + 2 * H * D ^ 3 + D ^ 4 - D ^ 3) * s,
                (-H ^ 2 * D ^ 4 - 2 * H * D ^ 5 - D ^ 6 - H * D ^ 4) * s, D ^ 4 * s] ∧
            PT4.HubN.pt10 H D s =
                ![0,
                  -H ^ 6 - 4 * H ^ 5 * D - 6 * H ^ 4 * D ^ 2 - 4 * H ^ 3 * D ^ 3 - H ^ 2 * D ^ 4 + 3 * H ^ 4 * D +
                              7 * H ^ 3 * D ^ 2 +
                            5 * H ^ 2 * D ^ 3 +
                          H * D ^ 4 -
                        2 * H ^ 2 * D ^ 2 -
                      H * D ^ 3 +
                    (-H ^ 4 * D ^ 4 - 4 * H ^ 3 * D ^ 5 - 6 * H ^ 2 * D ^ 6 - 4 * H * D ^ 7 - D ^ 8 - H ^ 3 * D ^ 4 -
                                              2 * H ^ 2 * D ^ 5 -
                                            H * D ^ 6 -
                                          H ^ 4 * D ^ 2 -
                                        5 * H ^ 3 * D ^ 3 -
                                      10 * H ^ 2 * D ^ 4 -
                                    9 * H * D ^ 5 -
                                  3 * D ^ 6 -
                                H ^ 3 * D ^ 2 -
                              2 * H ^ 2 * D ^ 3 +
                            D ^ 5 +
                          H * D ^ 3 +
                        D ^ 4) *
                      s,
                  H ^ 5 + 4 * H ^ 4 * D + 6 * H ^ 3 * D ^ 2 + 4 * H ^ 2 * D ^ 3 + H * D ^ 4 - 3 * H ^ 3 * D -
                              7 * H ^ 2 * D ^ 2 -
                            5 * H * D ^ 3 -
                          D ^ 4 +
                        2 * H * D ^ 2 +
                      D ^ 3 +
                    (H ^ 4 * D ^ 2 + 4 * H ^ 3 * D ^ 3 + 6 * H ^ 2 * D ^ 4 + 4 * H * D ^ 5 + D ^ 6 + H ^ 3 * D ^ 2 +
                                    H ^ 2 * D ^ 3 -
                                  H * D ^ 4 -
                                D ^ 5 +
                              H ^ 2 * D ^ 2 +
                            H * D ^ 3 +
                          D ^ 4 -
                        D ^ 3) *
                      s,
                  (-H ^ 4 * D ^ 4 - 4 * H ^ 3 * D ^ 5 - 6 * H ^ 2 * D ^ 6 - 4 * H * D ^ 7 - D ^ 8 -
                                              2 * H ^ 3 * D ^ 4 -
                                            4 * H ^ 2 * D ^ 5 -
                                          2 * H * D ^ 6 -
                                        H ^ 4 * D ^ 2 -
                                      4 * H ^ 3 * D ^ 3 -
                                    8 * H ^ 2 * D ^ 4 -
                                  6 * H * D ^ 5 -
                                2 * D ^ 6 -
                              H ^ 3 * D ^ 2 -
                            2 * H ^ 2 * D ^ 3 -
                          2 * H * D ^ 4 +
                        H * D ^ 3 +
                      D ^ 4) *
                    s,
                  (H ^ 2 * D ^ 4 + 2 * H * D ^ 5 + D ^ 6 + H ^ 3 * D ^ 2 + 3 * H ^ 2 * D ^ 3 + 4 * H * D ^ 4 + D ^ 5 +
                            H ^ 2 * D ^ 2 +
                          H * D ^ 3 +
                        D ^ 4 -
                      D ^ 3) *
                    s] ∧
              PT4.HubN.pt12 H D s =
                ![0,
                  -H ^ 6 - 3 * H ^ 5 * D - 4 * H ^ 4 * D ^ 2 - 3 * H ^ 3 * D ^ 3 - H ^ 2 * D ^ 4 + 2 * H ^ 4 * D +
                                    3 * H ^ 3 * D ^ 2 +
                                  3 * H ^ 2 * D ^ 3 +
                                H * D ^ 4 +
                              H ^ 4 +
                            2 * H ^ 3 * D +
                          H ^ 2 * D ^ 2 -
                        H ^ 2 * D +
                      (2 * H ^ 3 * D ^ 4 + 4 * H ^ 2 * D ^ 5 + 2 * H * D ^ 6 + H ^ 2 * D ^ 4 - 2 * H * D ^ 5 - D ^ 6 -
                          H * D ^ 4) *
                        s +
                    (-H ^ 3 * D ^ 6 - 3 * H ^ 2 * D ^ 7 - 3 * H * D ^ 8 - D ^ 9 - 2 * H ^ 2 * D ^ 6 - 4 * H * D ^ 7 -
                                      2 * D ^ 8 -
                                    H ^ 3 * D ^ 4 -
                                  3 * H ^ 2 * D ^ 5 -
                                4 * H * D ^ 6 -
                              D ^ 7 -
                            H ^ 2 * D ^ 4 -
                          H * D ^ 5 +
                        D ^ 5) *
                      s ^ 2,
                  H ^ 5 + 3 * H ^ 4 * D + 4 * H ^ 3 * D ^ 2 + 3 * H ^ 2 * D ^ 3 + H * D ^ 4 - 2 * H ^ 3 * D -
                                  3 * H ^ 2 * D ^ 2 -
                                3 * H * D ^ 3 -
                              D ^ 4 -
                            H ^ 3 -
                          2 * H ^ 2 * D -
                        H * D ^ 2 +
                      H * D +
                    (H ^ 4 * D ^ 2 + 3 * H ^ 3 * D ^ 3 + 2 * H ^ 2 * D ^ 4 - H * D ^ 5 - D ^ 6 - 2 * H ^ 2 * D ^ 3 -
                                4 * H * D ^ 4 -
                              D ^ 5 -
                            H ^ 2 * D ^ 2 -
                          2 * H * D ^ 3 +
                        D ^ 3) *
                      s,
                  (-H ^ 3 * D ^ 6 - 3 * H ^ 2 * D ^ 7 - 3 * H * D ^ 8 - D ^ 9 - 2 * H ^ 2 * D ^ 6 - 3 * H * D ^ 7 -
                                    D ^ 8 -
                                  H ^ 3 * D ^ 4 -
                                3 * H ^ 2 * D ^ 5 -
                              4 * H * D ^ 6 -
                            D ^ 7 -
                          H ^ 2 * D ^ 4 -
                        H * D ^ 5 +
                      D ^ 5) *
                    s ^ 2,
                  (H * D ^ 6 + D ^ 7 + D ^ 6) * s ^ 2]
```

```text
'CountingPolytopes.HubSteps.printed_points' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.HubSteps.printed_forms` (file `CountingPolytopes/Remarks/HubSteps.lean`):

```lean
theorem CountingPolytopes.HubSteps.printed_forms (H D s : ℝ) :
  PT4.HubN.fm1 H D s =
      ![0, H ^ 2 + 2 * H * D + D ^ 2 - D + (H * D ^ 2 + 2 * D ^ 3) * s,
        H ^ 3 + 2 * H ^ 2 * D + H * D ^ 2 - H * D + (-D ^ 4 + D ^ 3) * s,
        -H ^ 2 - 2 * H * D - D ^ 2 + D + (-H * D ^ 2 - 2 * D ^ 3) * s,
        -H ^ 3 - 2 * H ^ 2 * D - H * D ^ 2 + H * D + (D ^ 4 - D ^ 3) * s] ∧
    PT4.HubN.fm11 H D s =
        ![1, -1, -H + D ^ 2 * s, H - D ^ 2 * s,
          H ^ 3 + 2 * H ^ 2 * D + H * D ^ 2 - 2 * H * D - D ^ 2 +
            (-H ^ 2 * D ^ 2 - 2 * H * D ^ 3 - D ^ 4 - H * D ^ 2 - H ^ 2 - 2 * H * D - D ^ 2 + D) * s] ∧
      PT4.HubN.fm12 H D s =
          ![0, 0, 0, D ^ 2, H ^ 2 * D ^ 2 + 2 * H * D ^ 3 + D ^ 4 + H * D ^ 2 + H ^ 2 + 2 * H * D + D ^ 2 - D] ∧
        PT4.HubN.fm13 H D s =
            ![H ^ 3 * D ^ 2 + 2 * H ^ 2 * D ^ 3 + H * D ^ 4 - H * D ^ 3 + H ^ 3 + 2 * H ^ 2 * D + 2 * H * D ^ 2 +
                  D ^ 3 -
                H * D,
              -H ^ 2 * D ^ 2 - 2 * H * D ^ 3 - D ^ 4 - H ^ 3 - 2 * H ^ 2 * D - 2 * H * D ^ 2 + H * D +
                (-H ^ 2 * D ^ 4 - 2 * H * D ^ 5 - D ^ 6 + D ^ 5 - H ^ 2 * D ^ 2 - 2 * H * D ^ 3 - D ^ 4 + D ^ 3) * s,
              -H ^ 3 * D ^ 2 - 2 * H ^ 2 * D ^ 3 - H * D ^ 4 - H ^ 4 - 2 * H ^ 3 * D - 2 * H ^ 2 * D ^ 2 + H ^ 2 * D +
                (H * D ^ 4 + D ^ 5) * s,
              H ^ 4 + 2 * H ^ 3 * D + 3 * H ^ 2 * D ^ 2 + 3 * H * D ^ 3 + D ^ 4 - H ^ 2 * D - D ^ 3 +
                (H ^ 2 * D ^ 4 + 2 * H * D ^ 5 + D ^ 6 - H * D ^ 4 - 2 * D ^ 5 + H ^ 2 * D ^ 2 + 2 * H * D ^ 3 +
                      D ^ 4 -
                    D ^ 3) *
                  s,
              H ^ 4 * D ^ 2 + 3 * H ^ 3 * D ^ 3 + 3 * H ^ 2 * D ^ 4 + H * D ^ 5 + H ^ 5 + 3 * H ^ 4 * D +
                                4 * H ^ 3 * D ^ 2 +
                              H ^ 2 * D ^ 3 -
                            2 * H * D ^ 4 -
                          D ^ 5 -
                        2 * H ^ 3 * D -
                      3 * H ^ 2 * D ^ 2 -
                    2 * H * D ^ 3 +
                  H * D ^ 2 +
                (-H ^ 2 * D ^ 5 - 2 * H * D ^ 6 - D ^ 7 - H ^ 2 * D ^ 4 - 2 * H * D ^ 5 - H ^ 2 * D ^ 3 -
                        2 * H * D ^ 4 -
                      D ^ 5 +
                    D ^ 4) *
                  s] ∧
          PT4.HubN.fm15 H D s =
              ![H ^ 2 * D ^ 2 + 2 * H * D ^ 3 - D ^ 3 + H ^ 2 + 2 * H * D + D ^ 2 - D,
                -H * D ^ 2 - D ^ 3 - H ^ 2 - 2 * H * D - D ^ 2 + D +
                  (-H * D ^ 4 - 2 * D ^ 5 - H * D ^ 2 - 2 * D ^ 3) * s,
                -H ^ 2 * D ^ 2 - H * D ^ 3 - H ^ 3 - 2 * H ^ 2 * D - H * D ^ 2 + H * D + (-D ^ 5 + D ^ 4 - D ^ 3) * s,
                H ^ 3 + 2 * H ^ 2 * D + 2 * H * D ^ 2 + D ^ 3 - H * D +
                  (H * D ^ 4 + 2 * D ^ 5 - D ^ 4 + H * D ^ 2 + 2 * D ^ 3) * s,
                H ^ 3 * D ^ 2 + 2 * H ^ 2 * D ^ 3 + H * D ^ 4 + H ^ 4 + 3 * H ^ 3 * D + 3 * H ^ 2 * D ^ 2 -
                            H * D ^ 3 -
                          D ^ 4 -
                        2 * H ^ 2 * D -
                      3 * H * D ^ 2 +
                    D ^ 2 +
                  (-D ^ 6 - H * D ^ 4 - D ^ 4 + D ^ 3) * s] ∧
            PT4.HubN.fm16 H D s =
                ![H ^ 4 * D ^ 2 + 4 * H ^ 3 * D ^ 3 + 5 * H ^ 2 * D ^ 4 + 2 * H * D ^ 5 + H ^ 3 * D ^ 2 +
                                            H ^ 2 * D ^ 3 -
                                          2 * H * D ^ 4 -
                                        D ^ 5 +
                                      H ^ 4 +
                                    3 * H ^ 3 * D +
                                  4 * H ^ 2 * D ^ 2 +
                                2 * H * D ^ 3 +
                              D ^ 4 +
                            H ^ 3 +
                          H ^ 2 * D +
                        H * D ^ 2 -
                      H * D +
                    (-H ^ 2 * D ^ 5 - 2 * H * D ^ 6 - D ^ 7 - H * D ^ 5 - H ^ 2 * D ^ 3 - 2 * H * D ^ 4 - 2 * D ^ 5 -
                          H * D ^ 3 -
                        D ^ 3) *
                      s,
                  -H ^ 3 * D ^ 2 - 3 * H ^ 2 * D ^ 3 - 3 * H * D ^ 4 - D ^ 5 - H ^ 4 - 3 * H ^ 3 * D -
                                  5 * H ^ 2 * D ^ 2 -
                                4 * H * D ^ 3 -
                              D ^ 4 -
                            H ^ 3 -
                          H ^ 2 * D -
                        H * D ^ 2 +
                      H * D +
                    (-H ^ 3 * D ^ 4 - 3 * H ^ 2 * D ^ 5 - 3 * H * D ^ 6 - D ^ 7 - H ^ 2 * D ^ 4 - H * D ^ 5 -
                                  H ^ 3 * D ^ 2 -
                                3 * H ^ 2 * D ^ 3 -
                              3 * H * D ^ 4 -
                            H ^ 2 * D ^ 2 -
                          H * D ^ 3 +
                        D ^ 3) *
                      s,
                  -H ^ 4 * D ^ 2 - 3 * H ^ 3 * D ^ 3 - 3 * H ^ 2 * D ^ 4 - H * D ^ 5 - H ^ 5 - 3 * H ^ 4 * D -
                                  5 * H ^ 3 * D ^ 2 -
                                4 * H ^ 2 * D ^ 3 -
                              H * D ^ 4 -
                            H ^ 4 -
                          H ^ 3 * D -
                        H ^ 2 * D ^ 2 +
                      H ^ 2 * D +
                    (H ^ 2 * D ^ 4 + 2 * H * D ^ 5 + D ^ 6 + H * D ^ 4 + D ^ 5) * s,
                  H ^ 5 + 3 * H ^ 4 * D + 5 * H ^ 3 * D ^ 2 + 6 * H ^ 2 * D ^ 3 + 4 * H * D ^ 4 + D ^ 5 + H ^ 4 +
                            H ^ 3 * D +
                          2 * H ^ 2 * D ^ 2 +
                        H * D ^ 3 -
                      H ^ 2 * D +
                    (H ^ 3 * D ^ 4 + 3 * H ^ 2 * D ^ 5 + 3 * H * D ^ 6 + D ^ 7 - H * D ^ 5 - D ^ 6 + H ^ 3 * D ^ 2 +
                              3 * H ^ 2 * D ^ 3 +
                            2 * H * D ^ 4 +
                          H ^ 2 * D ^ 2 +
                        H * D ^ 3) *
                      s,
                  H ^ 5 * D ^ 2 + 4 * H ^ 4 * D ^ 3 + 6 * H ^ 3 * D ^ 4 + 4 * H ^ 2 * D ^ 5 + H * D ^ 6 + H ^ 6 +
                                              4 * H ^ 5 * D +
                                            8 * H ^ 4 * D ^ 2 +
                                          7 * H ^ 3 * D ^ 3 -
                                        3 * H * D ^ 5 -
                                      D ^ 6 +
                                    H ^ 5 +
                                  H ^ 4 * D -
                                H ^ 3 * D ^ 2 -
                              4 * H ^ 2 * D ^ 3 -
                            2 * H * D ^ 4 -
                          2 * H ^ 3 * D -
                        2 * H ^ 2 * D ^ 2 +
                      H * D ^ 2 +
                    (-H ^ 3 * D ^ 5 - 3 * H ^ 2 * D ^ 6 - 3 * H * D ^ 7 - D ^ 8 - H ^ 3 * D ^ 4 - 3 * H ^ 2 * D ^ 5 -
                                        2 * H * D ^ 6 -
                                      H ^ 3 * D ^ 3 -
                                    4 * H ^ 2 * D ^ 4 -
                                  4 * H * D ^ 5 -
                                D ^ 6 +
                              H * D ^ 4 +
                            D ^ 5 +
                          H * D ^ 3 +
                        D ^ 4) *
                      s] ∧
              PT4.HubN.fm19 H D s =
                ![0,
                  H ^ 4 + 3 * H ^ 3 * D + 4 * H ^ 2 * D ^ 2 + 3 * H * D ^ 3 + D ^ 4 + H ^ 3 + H ^ 2 * D + H * D ^ 2 -
                      H * D +
                    (H ^ 3 * D ^ 2 + 3 * H ^ 2 * D ^ 3 + 3 * H * D ^ 4 + D ^ 5 + H ^ 2 * D ^ 2 + H * D ^ 3 - D ^ 3) *
                      s,
                  H ^ 5 + 3 * H ^ 4 * D + 4 * H ^ 3 * D ^ 2 + 3 * H ^ 2 * D ^ 3 + H * D ^ 4 + H ^ 4 + H ^ 3 * D +
                        H ^ 2 * D ^ 2 -
                      H ^ 2 * D +
                    (-H ^ 2 * D ^ 4 - 2 * H * D ^ 5 - D ^ 6 - H * D ^ 4) * s,
                  -H ^ 4 - 3 * H ^ 3 * D - 4 * H ^ 2 * D ^ 2 - 3 * H * D ^ 3 - D ^ 4 - H ^ 3 - H ^ 2 * D - H * D ^ 2 +
                      H * D +
                    (-H ^ 3 * D ^ 2 - 3 * H ^ 2 * D ^ 3 - 3 * H * D ^ 4 - D ^ 5 - H ^ 2 * D ^ 2 - H * D ^ 3 + D ^ 3) *
                      s,
                  -H ^ 5 - 3 * H ^ 4 * D - 4 * H ^ 3 * D ^ 2 - 3 * H ^ 2 * D ^ 3 - H * D ^ 4 - H ^ 4 - H ^ 3 * D -
                        H ^ 2 * D ^ 2 +
                      H ^ 2 * D +
                    (H ^ 3 * D ^ 3 + 3 * H ^ 2 * D ^ 4 + 3 * H * D ^ 5 + D ^ 6 - H * D ^ 4 - D ^ 5) * s]
```

```text
'CountingPolytopes.HubSteps.printed_forms' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.HubAppendix.printed_other_forms` (file `CountingPolytopes/Remarks/HubAppendix.lean`):

```lean
theorem CountingPolytopes.HubAppendix.printed_other_forms (H D s T τ δ μ lam : ℝ) (hT : T = H + D)
  (hτ : τ = PT4.HubN.pt13 H D s 3 - PT4.HubN.pt13 H D s 0)
  (hδ : δ = (H + 2 * D) * PT4.HubN.pt13 H D s 0 - (H + D) * PT4.HubN.pt13 H D s 1 - D * PT4.HubN.pt13 H D s 2)
  (hμ : μ = (H + D) * PT4.HubN.pt10 H D s 3 + D * PT4.HubN.pt10 H D s 4)
  (hl : lam = (PT4.HubN.fm19 H D s 2 + PT4.HubN.fm19 H D s 4) * PT4.HubN.pt10 H D s 4) :
  PT4.HubN.fm2 H D s = ![1, -1, -(1 + s), 1 + s, H * (1 + s) + D * s] ∧
    PT4.HubN.fm3 H D s = ![D ^ 2 + 1, -(D ^ 2 + 1), -(D ^ 2 + H), D ^ 2 + H, H * D ^ 2 + H * T - D] ∧
      PT4.HubN.fm8 H D s =
          ![PT4.HubN.pt13 H D s 4, 0, 0, -PT4.HubN.pt13 H D s 4, PT4.HubN.pt13 H D s 3 - PT4.HubN.pt13 H D s 0] ∧
        PT4.HubN.fm9 H D s =
            ![PT4.HubN.pt13 H D s 3 - PT4.HubN.pt13 H D s 4, 0, 0, PT4.HubN.pt13 H D s 4 - PT4.HubN.pt13 H D s 0,
              PT4.HubN.pt13 H D s 0 - PT4.HubN.pt13 H D s 3] ∧
          PT4.HubN.fm10 H D = ![H + 2 * D, 0, 0, -(H + D), -D] ∧
            PT4.HubN.fm14 H D s = ![(H + 2 * D) * τ + δ, -(H + D) * τ, -D * τ, -δ, 0] ∧
              PT4.HubN.fm18 H D s =
                  ![(H + 2 * D) * lam, -PT4.HubN.fm19 H D s 1 * μ, -PT4.HubN.fm19 H D s 2 * μ,
                    PT4.HubN.fm19 H D s 1 * μ - (H + D) * lam, PT4.HubN.fm19 H D s 2 * μ - D * lam] ∧
                PT4.HubN.chi H D s = ![0, 1, H - D ^ 2 * s, -(1 + s), -H * (1 + s) - D * s] ∧
                  (∀ (i : Fin 5),
                      PT4.HubN.fm17 H D s i =
                        (PT4.HubN.chi H D s ⬝ᵥ PT4.HubN.PZ T D 4 - PT4.HubN.chi H D s ⬝ᵥ PT4.HubN.PZ T D 3) *
                            PT4.HubN.fm16 H D s i +
                          PT4.HubN.fm16 H D s ⬝ᵥ PT4.HubN.PZ T D 4 *
                            (PT4.HubN.chi H D s ⬝ᵥ PT4.HubN.PZ T D 3 * PT4.HubN.fm4 i - PT4.HubN.chi H D s i)) ∧
                    ∀ (i : Fin 5),
                      PT4.HubN.fm20 H D s i =
                        PT4.HubN.fm19 H D s ⬝ᵥ PT4.HubN.pt7 H D s * (PT4.HubN.fm11 H D s i - PT4.HubN.fm4 i) -
                          (PT4.HubN.fm11 H D s ⬝ᵥ PT4.HubN.pt7 H D s - PT4.HubN.fm4 ⬝ᵥ PT4.HubN.pt7 H D s) *
                            PT4.HubN.fm19 H D s i
```

```text
'CountingPolytopes.HubAppendix.printed_other_forms' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `T = H + D` (named `hT`)
  - `τ = PT4.HubN.pt13 H D s 3 - PT4.HubN.pt13 H D s 0` (named `hτ`)
  - `δ = (H + 2 * D) * PT4.HubN.pt13 H D s 0 - (H + D) * PT4.HubN.pt13 H D s 1 - D * PT4.HubN.pt13 H D s 2` (named `hδ`)
  - `μ = (H + D) * PT4.HubN.pt10 H D s 3 + D * PT4.HubN.pt10 H D s 4` (named `hμ`)
  - `lam = (PT4.HubN.fm19 H D s 2 + PT4.HubN.fm19 H D s 4) * PT4.HubN.pt10 H D s 4` (named `hl`)

**Lean theorem** `CountingPolytopes.HubAppendix.list_A1` (file `CountingPolytopes/Remarks/HubAppendix.lean`):

```lean
theorem CountingPolytopes.HubAppendix.list_A1 :
  PT4.HubN.N5 =
    [[1, 8, 28, 56, 70, 56, 28, 8, 1], [1, 12, 51, 110, 135, 96, 37, 6], [0, 12, 65, 148, 178, 118, 42, 8, 1],
      [0, 12, 69, 156, 181, 112, 37, 6], [0, 6, 34, 88, 102, 56, 13], [0, 2, 7, 24, 30, 12], [0, 0, -5, 0, 3],
      [0, 0, -3, -2], [0, 0, -1]]
```

```text
'CountingPolytopes.HubAppendix.list_A1' does not depend on any axioms
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.HubAppendix.list_A2` (file `CountingPolytopes/Remarks/HubAppendix.lean`):

```lean
theorem CountingPolytopes.HubAppendix.list_A2 :
  PT4.HubN.N6 =
    [[2, 23, 121, 385, 825, 1254, 1386, 1122, 660, 275, 77, 13, 1],
      [7, 90, 509, 1687, 3663, 5496, 5838, 4410, 2337, 838, 189, 23, 1],
      [21, 270, 1523, 4985, 10541, 15142, 15092, 10444, 4925, 1516, 281, 27, 1],
      [35, 519, 3096, 10230, 21156, 28948, 26793, 16762, 6940, 1821, 283, 24, 1],
      [31, 666, 4470, 15211, 30854, 39968, 33950, 18910, 6764, 1493, 191, 12],
      [-17, 475, 4530, 16609, 33238, 40399, 30942, 14956, 4448, 764, 62],
      [-100, -61, 2943, 13103, 26236, 29540, 19824, 7918, 1777, 181],
      [-167, -589, 811, 7201, 14877, 15207, 8510, 2539, 328], [-159, -714, -437, 2579, 5881, 5261, 2225, 379],
      [-97, -485, -594, 484, 1527, 1109, 272], [-38, -213, -320, -22, 226, 107], [-9, -61, -103, -35, 11],
      [-1, -11, -20, -7], [0, -1, -2]]
```

```text
'CountingPolytopes.HubAppendix.list_A2' does not depend on any axioms
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.HubAppendix.list_A3` (file `CountingPolytopes/Remarks/HubAppendix.lean`):

```lean
theorem CountingPolytopes.HubAppendix.list_A3 :
  PT4.HubN.M5 =
    [[1, 1], [8, 14, 12, 12, 6, 2], [28, 75, 113, 141, 82, 27, -5, -3, -1],
      [56, 212, 456, 714, 504, 174, -60, -44, -16], [70, 355, 1030, 2041, 1814, 710, -297, -280, -112],
      [56, 366, 1422, 3622, 4168, 1992, -764, -1008, -448], [28, 229, 1226, 4129, 6269, 3864, -1020, -2240, -1120],
      [8, 80, 648, 3020, 6120, 5024, -480, -3136, -1792], [1, 12, 201, 1376, 3736, 4128, 400, -2688, -1792],
      [0, 0, 36, 368, 1312, 1920, 576, -1280, -1024], [0, 0, 4, 48, 208, 384, 192, -256, -256]]
```

```text
'CountingPolytopes.HubAppendix.list_A3' does not depend on any axioms
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.HubAppendix.list_A4` (file `CountingPolytopes/Remarks/HubAppendix.lean`):

```lean
theorem CountingPolytopes.HubAppendix.list_A4 :
  PT4.HubN.M6 =
    [[-2, -7, -21, -35, -31, 17, 100, 167, 159, 97, 38, 9, 1],
      [-23, -104, -354, -729, -914, -305, 1261, 2927, 3258, 2231, 973, 259, 35, 1],
      [-121, -689, -2687, -6630, -10542, -8600, 3789, 21463, 29669, 23292, 11420, 3425, 548, 28],
      [-385, -2705, -12157, -35314, -67947, -79549, -28759, 77681, 155613, 145232, 81242, 27601, 5151, 364],
      [-825, -7037, -36573, -123840, -281630, -417168, -326292, 74625, 499751, 596769, 389974, 151459, 32728, 2912],
      [-1254, -12822, -77246, -303412, -805560, -1436995, -1567592, -613385, 892179, 1669741, 1328645, 598554, 149512,
        16016],
      [-1386, -16830, -117824, -536193, -1652462, -3470772, -4733152, -3470892, 153391, 3109126, 3281852, 1755556,
        508640, 64064],
      [-1122, -16086, -131380, -694144, -2480446, -6073056, -9921838, -9856931, -3922971, 3282864, 5864580, 3876840,
        1314192, 192192],
      [-660, -11157, -107069, -660612, -2745484, -7814136, -15013401, -18466802, -12265536, -162624, 7325568, 6461664,
        2601984, 439296],
      [-275, -5512, -62992, -458949, -2235333, -7414380, -16633929, -24443788, -21461616, -7273120, 5677216, 8053056,
        3948032, 768768],
      [-77, -1865, -26045, -228585, -1322791, -5150230, -13484216, -23309800, -25157280, -13842368, 1253504, 7323008,
        4550656, 1025024],
      [-13, -401, -7215, -79094, -556380, -2573644, -7892268, -15949392, -20521760, -14906112, -2799488, 4619776,
        3907840, 1025024],
      [-1, -47, -1233, -18109, -160680, -898032, -3244432, -7648864, -11559168, -10338560, -3806720, 1806080, 2414592,
        745472],
      [0, -2, -112, -2558, -30288, -208416, -891376, -2447168, -4304384, -4590336, -2367232, 295424, 1009664, 372736],
      [0, 0, -4, -204, -3440, -29408, -148480, -471936, -957696, -1194496, -779264, -52224, 253952, 114688],
      [0, 0, 0, -8, -192, -1984, -11584, -41984, -97024, -139264, -109568, -22528, 28672, 16384]]
```

```text
'CountingPolytopes.HubAppendix.list_A4' does not depend on any axioms
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.HubAppendix.rays` (file `CountingPolytopes/Remarks/HubAppendix.lean`):

```lean
theorem CountingPolytopes.HubAppendix.rays (w D c : ℝ) :
  PT4.HubN.F5 w D = PT4.HubN.evL (List.map (fun (r : List ℤ) ↦ PT4.HubN.evZ r w) PT4.HubN.N5) D ∧
    PT4.HubN.F6 w D = PT4.HubN.evL (List.map (fun (r : List ℤ) ↦ PT4.HubN.evZ r w) PT4.HubN.N6) D ∧
      PT4.HubN.F5 w (c * (2 * w + 1)) = PT4.HubN.evL (List.map (fun (r : List ℤ) ↦ PT4.HubN.evZ r c) PT4.HubN.M5) w ∧
        -PT4.HubN.F6 w (c * (2 * w + 1)) = PT4.HubN.evL (List.map (fun (r : List ℤ) ↦ PT4.HubN.evZ r c) PT4.HubN.M6) w
```

```text
'CountingPolytopes.HubAppendix.rays' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`CountingPolytopes.HubSteps.Ob`](#def-countingpolytopes-hubsteps-ob), [`CountingPolytopes.HubSteps.patterns`](#def-countingpolytopes-hubsteps-patterns), [`CountingPolytopes.HubSteps.tri`](#def-countingpolytopes-hubsteps-tri), [`PT4.HubN.V`](VERIFY.md#def-pt4-hubn-v), [`PT4.HubN.F`](VERIFY.md#def-pt4-hubn-f), [`PT4.E5`](#def-pt4-e5), [`PT4.HubN.pt3`](#def-pt4-hubn-pt3), [`PT4.HubN.pt6`](#def-pt4-hubn-pt6), [`PT4.HubN.pt7`](#def-pt4-hubn-pt7), [`PT4.HubN.pt8`](#def-pt4-hubn-pt8), [`PT4.HubN.pt9`](#def-pt4-hubn-pt9), [`PT4.HubN.pt10`](#def-pt4-hubn-pt10), [`PT4.HubN.pt12`](#def-pt4-hubn-pt12), [`PT4.HubN.fm1`](#def-pt4-hubn-fm1), [`PT4.HubN.fm11`](#def-pt4-hubn-fm11), [`PT4.HubN.fm12`](#def-pt4-hubn-fm12), [`PT4.HubN.fm13`](#def-pt4-hubn-fm13), [`PT4.HubN.fm15`](#def-pt4-hubn-fm15), [`PT4.HubN.fm16`](#def-pt4-hubn-fm16), [`PT4.HubN.fm19`](#def-pt4-hubn-fm19), [`PT4.HubN.pt13`](#def-pt4-hubn-pt13), [`PT4.HubN.fm2`](#def-pt4-hubn-fm2), [`PT4.HubN.fm3`](#def-pt4-hubn-fm3), [`PT4.HubN.fm8`](#def-pt4-hubn-fm8), [`PT4.HubN.fm9`](#def-pt4-hubn-fm9), [`PT4.HubN.fm10`](#def-pt4-hubn-fm10), [`PT4.HubN.fm14`](#def-pt4-hubn-fm14), [`PT4.HubN.fm18`](#def-pt4-hubn-fm18), [`PT4.HubN.chi`](#def-pt4-hubn-chi), [`PT4.HubN.fm17`](#def-pt4-hubn-fm17), [`PT4.HubN.PZ`](#def-pt4-hubn-pz), [`PT4.HubN.fm4`](#def-pt4-hubn-fm4), [`PT4.HubN.fm20`](#def-pt4-hubn-fm20), [`PT4.HubN.N5`](#def-pt4-hubn-n5), [`PT4.HubN.N6`](#def-pt4-hubn-n6), [`PT4.HubN.M5`](#def-pt4-hubn-m5), [`PT4.HubN.M6`](#def-pt4-hubn-m6), [`PT4.HubN.F5`](#def-pt4-hubn-f5), [`PT4.HubN.evL`](#def-pt4-hubn-evl), [`PT4.HubN.evZ`](VERIFY.md#def-pt4-hubn-evz), [`PT4.HubN.F6`](#def-pt4-hubn-f6).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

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

### Appendix B, text of the section: Table B.1

**Informal statement** (printed text):

Printed (proof of Lemma 9.3): "Table B.1 in Appendix B gives an order of the 36 remaining objects. In each line the new object satisfies four independent linear conditions; the triangular pattern in the last column shows the independence. Two of these conditions can come from objects that are not yet known. Then the third column gives three known objects. By Section 7 the new object is in their span, and the other two conditions are known. Thus the new object is determined up to a factor."
Printed (Appendix B): "In the third column there are three known objects whose span contains the new object, with a triangular pattern. The last column gives four independent conditions for the new object, with a triangular pattern. If the third column is not empty, then two of these four conditions are incidences that the new object has in common with the three objects. In lines 26 and 34 the new object is in the intersection of two spans, and each span gives two of the conditions."
* steps : the 36 lines of Table B.1, with the same text as in the source of the paper.
* table_checked : each line has the printed properties, for the objects that are known at that line; the 10 objects of Lemma 9.2 and the 36 new objects are all 46 objects, without repetition.
* two_spans : lines 26 and 34 are the two lines with two triples.
* table_B1 : if two realizations of T_21 agree up to factors different from 0 at the vertices 1, 7, 14, 3, 0, 15, 16 and at the rows F7, F10, F5, then they agree up to such factors at all 21 vertices and all 25 rows. The proof goes through the lines in the printed order.
Remark: the paper says that two of the conditions can come from objects that are not yet known. The check has "at most two". In some lines with a third column (for example line 20) all four conditions are known, and in others (for example line 6) one of them is not known; a check with "exactly two for each triple" fails.
Difference: the printed Lemma 9.3 says this with the six numbers x, q, a, u, k, C in place of the ten objects; by Lemma 9.2 the ten objects are determined by these numbers. The formulas of the lemma are not part of this module.

**Status:** proved.

**Lean theorem** `CountingPolytopes.StepOrder.table_checked` (file `CountingPolytopes/Remarks/StepOrder.lean`):

```lean
theorem CountingPolytopes.StepOrder.table_checked :
  CountingPolytopes.StepOrder.linesOk CountingPolytopes.StepOrder.start CountingPolytopes.StepOrder.steps = true ∧
    CountingPolytopes.StepOrder.steps.length = 36 ∧
      (CountingPolytopes.StepOrder.start ++ List.map Prod.fst CountingPolytopes.StepOrder.steps).Nodup ∧
        ∀ (a : ℕ),
          a ∈ CountingPolytopes.StepOrder.start ++ List.map Prod.fst CountingPolytopes.StepOrder.steps ↔
            a ∈ List.range 21 ++ List.map (fun (x : ℕ) ↦ 50 + x) (List.range 25)
```

```text
'CountingPolytopes.StepOrder.table_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.StepOrder.two_spans` (file `CountingPolytopes/Remarks/StepOrder.lean`):

```lean
theorem CountingPolytopes.StepOrder.two_spans :
  List.map (fun (x : ℕ) ↦ x + 1)
      (List.filter (fun (i : ℕ) ↦ decide ((CountingPolytopes.StepOrder.steps.getD i (0, [], [])).2.1.length = 2))
        (List.range 36)) =
    [26, 34]
```

```text
'CountingPolytopes.StepOrder.two_spans' depends on axioms: [propext]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.StepOrder.table_B1` (file `CountingPolytopes/Remarks/StepOrder.lean`):

```lean
theorem CountingPolytopes.StepOrder.table_B1 {x x' : Fin 21 → PT4.E5} {h h' : Fin 25 → Module.Dual ℝ PT4.E5}
  (R : Short.Table.Realization Short.Six.T21 4 x h) (R' : Short.Table.Realization Short.Six.T21 4 x' h')
  (hv : ∀ v ∈ [1, 7, 14, 3, 0, 15, 16], ∃ (s : ℝ), s ≠ 0 ∧ x' v = s • x v)
  (hf : ∀ f ∈ [7, 10, 5], ∃ (s : ℝ), s ≠ 0 ∧ h' f = s • h f) :
  (∀ (v : Fin 21), ∃ (s : ℝ), s ≠ 0 ∧ x' v = s • x v) ∧ ∀ (f : Fin 25), ∃ (s : ℝ), s ≠ 0 ∧ h' f = s • h f
```

```text
'CountingPolytopes.StepOrder.table_B1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Short.Table.Realization Short.Six.T21 4 x h` (named `R`)
  - `Short.Table.Realization Short.Six.T21 4 x' h'` (named `R'`)
  - `∀ v ∈ [1, 7, 14, 3, 0, 15, 16], ∃ (s : ℝ), s ≠ 0 ∧ x' v = s • x v` (named `hv`)
  - `∀ f ∈ [7, 10, 5], ∃ (s : ℝ), s ≠ 0 ∧ h' f = s • h f` (named `hf`)

**Definitions of the project:** [`CountingPolytopes.StepOrder.linesOk`](#def-countingpolytopes-steporder-linesok), [`CountingPolytopes.StepOrder.start`](#def-countingpolytopes-steporder-start), [`CountingPolytopes.StepOrder.steps`](#def-countingpolytopes-steporder-steps), [`CountingPolytopes.StepOrder.Line`](#def-countingpolytopes-steporder-line), [`PT4.E5`](#def-pt4-e5), [`Short.Table.Realization`](VERIFY.md#def-short-table-realization), [`Short.Six.T21`](#def-short-six-t21).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

Reader verdicts:

- `CountingPolytopes.StepOrder.table_checked`: SAME, Appendix B, Table B.1, the 36 lines: All 36 printed lines in the printed order; patterns, spans of three known objects and the four incidences are tested. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.StepOrder.two_spans`: SAME, Appendix B, Table B.1, lines with two spans: Exactly lines 26 and 34 have two spans. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.StepOrder.table_B1`: SAME, Appendix B, Table B.1, conclusion: The ten start objects determine all 21 vectors and 25 forms up to nonzero factors; the six numbers x,q,a,u,k,C are exactly the coordinates of these ten. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

### Appendix B, text of the section: the four polynomials R_0 to R_3

**Informal statement** (printed text):

Printed (Appendix B): the four polynomials $R_0$, $R_1$, $R_2$, $R_3$ in $x,u,P,Y$, with 45, 121, 141 and 146 terms.
* r0, r1, r2, r3 : for all real `x`, `u`, `P`, `Y` the polynomials that the library uses, `Cc.Z0`, `Cc.Z3`, `Cc.Z2`, `Cc.Z1`, have the values of `R0`, `R1`, `R2`, `R3`. These are the printed polynomials, in the printed order, in parts of at most 40 terms.
The link of the polynomials to the five values of display (9.1) is not in these theorems; it is `CountingPolytopes.SixPrinted.five` in the entry on Section 9.2.

**Status:** proved.

**Lean theorem** `CountingPolytopes.SixPrinted.r0` (file `CountingPolytopes/Remarks/PolynomialsR.lean`):

```lean
theorem CountingPolytopes.SixPrinted.r0 (x u P Y : ℝ) :
  PT4.T21.H.ev (CountingPolytopes.SixPrinted.at4 x u P Y) PT4.T21.Cc.Z0 = CountingPolytopes.SixPrinted.R0 x u P Y
```

```text
'CountingPolytopes.SixPrinted.r0' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.SixPrinted.r1` (file `CountingPolytopes/Remarks/PolynomialsR.lean`):

```lean
theorem CountingPolytopes.SixPrinted.r1 (x u P Y : ℝ) :
  PT4.T21.H.ev (CountingPolytopes.SixPrinted.at4 x u P Y) PT4.T21.Cc.Z3 = CountingPolytopes.SixPrinted.R1 x u P Y
```

```text
'CountingPolytopes.SixPrinted.r1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.SixPrinted.r2` (file `CountingPolytopes/Remarks/PolynomialsR.lean`):

```lean
theorem CountingPolytopes.SixPrinted.r2 (x u P Y : ℝ) :
  PT4.T21.H.ev (CountingPolytopes.SixPrinted.at4 x u P Y) PT4.T21.Cc.Z2 = CountingPolytopes.SixPrinted.R2 x u P Y
```

```text
'CountingPolytopes.SixPrinted.r2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `CountingPolytopes.SixPrinted.r3` (file `CountingPolytopes/Remarks/PolynomialsR.lean`):

```lean
theorem CountingPolytopes.SixPrinted.r3 (x u P Y : ℝ) :
  PT4.T21.H.ev (CountingPolytopes.SixPrinted.at4 x u P Y) PT4.T21.Cc.Z1 = CountingPolytopes.SixPrinted.R3 x u P Y
```

```text
'CountingPolytopes.SixPrinted.r3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PT4.T21.H.ev`](#def-pt4-t21-h-ev), [`CountingPolytopes.SixPrinted.at4`](#def-countingpolytopes-sixprinted-at4), [`PT4.T21.Cc.Z0`](#def-pt4-t21-cc-z0), [`CountingPolytopes.SixPrinted.R0`](#def-countingpolytopes-sixprinted-r0), [`PT4.T21.Cc.Z3`](#def-pt4-t21-cc-z3), [`CountingPolytopes.SixPrinted.R1`](#def-countingpolytopes-sixprinted-r1), [`PT4.T21.Cc.Z2`](#def-pt4-t21-cc-z2), [`CountingPolytopes.SixPrinted.R2`](#def-countingpolytopes-sixprinted-r2), [`PT4.T21.Cc.Z1`](#def-pt4-t21-cc-z1), [`CountingPolytopes.SixPrinted.R3`](#def-countingpolytopes-sixprinted-r3).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

Reader verdicts:

- `CountingPolytopes.SixPrinted.r0`: SAME, Appendix B, the polynomial R_0: For all real x, u, P, Y the library polynomial equals `R0`, and `R0` is the printed polynomial, all 45 terms; no hypothesis. That it comes from the values in (9.1) is `CountingPolytopes.SixPrinted.five`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.r1`: SAME, Appendix B, the polynomial R_1: For all real x, u, P, Y the library polynomial equals `R1`, and `R1` is the printed polynomial, all 121 terms; no hypothesis. That it comes from the values in (9.1) is `CountingPolytopes.SixPrinted.five`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.r2`: SAME, Appendix B, the polynomial R_2: For all real x, u, P, Y the library polynomial equals `R2`, and `R2` is the printed polynomial, all 141 terms; no hypothesis. That it comes from the values in (9.1) is `CountingPolytopes.SixPrinted.five`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CountingPolytopes.SixPrinted.r3`: SAME, Appendix B, the polynomial R_3: For all real x, u, P, Y the library polynomial equals `R3`, and `R3` is the printed polynomial, all 146 terms; no hypothesis. That it comes from the values in (9.1) is `CountingPolytopes.SixPrinted.five`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## The further definitions

### File `CountingPolytopes/AdmissibleCaps.lean`

<a id="def-countingpolytopes-generalcaps-angle"></a>
**`CountingPolytopes.GeneralCaps.angle`** (line 37). `θ = 2π/n`.

```lean
def CountingPolytopes.GeneralCaps.angle : ℕ → ℝ :=
fun (n : ℕ) ↦ 2 * Real.pi / ↑n
```

<a id="def-countingpolytopes-generalcaps-dir"></a>
**`CountingPolytopes.GeneralCaps.dir`** (line 40). `a_s = (cos sθ, sin sθ)`.

```lean
def CountingPolytopes.GeneralCaps.dir : ℕ → ℝ → Fin 2 → ℝ :=
fun (n : ℕ) (s : ℝ) ↦
  ![Real.cos (s * CountingPolytopes.GeneralCaps.angle n), Real.sin (s * CountingPolytopes.GeneralCaps.angle n)]
```

Uses: [`CountingPolytopes.GeneralCaps.angle`](#def-countingpolytopes-generalcaps-angle).

<a id="def-countingpolytopes-generalcaps-space"></a>
**`CountingPolytopes.GeneralCaps.Space`** (line 43). The space `(ℝ²)^k × ℝ^δ × ℝ`; its vectors are `(y; u; h)`.

```lean
@[reducible] def CountingPolytopes.GeneralCaps.Space : ℕ → ℕ → Type :=
fun (k δ : ℕ) ↦ (Fin k → Fin 2 → ℝ) × (Fin δ → ℝ) × ℝ
```

<a id="def-countingpolytopes-generalcaps-cell"></a>
**`CountingPolytopes.GeneralCaps.Cell`** (line 46). A cell `(t, σ)`: `k` residues modulo `n` and, for `δ = 1`, a sign.

```lean
@[reducible] def CountingPolytopes.GeneralCaps.Cell : ℕ → ℕ → ℕ → Type :=
fun (k δ n : ℕ) ↦ (Fin k → ZMod n) × (Fin δ → ℤˣ)
```

<a id="def-countingpolytopes-generalcaps-planeform"></a>
**`CountingPolytopes.GeneralCaps.planeForm`** (line 49). The form `h - ∑ a_{t_l} · y_l` on `(ℝ²)^k × ℝ`.

```lean
def CountingPolytopes.GeneralCaps.planeForm : {k n : ℕ} → (Fin k → ZMod n) → Module.Dual ℝ ((Fin k → Fin 2 → ℝ) × ℝ) :=
fun {k n : ℕ} (t : Fin k → ZMod n) ↦
  {
    toFun := fun (x : (Fin k → Fin 2 → ℝ) × ℝ) ↦
      x.2 - ∑ l : Fin k, CountingPolytopes.GeneralCaps.dir n ↑(t l).val ⬝ᵥ x.1 l,
    map_add' := CountingPolytopes.GeneralCaps.planeForm._proof_1 t,
    map_smul' := CountingPolytopes.GeneralCaps.planeForm._proof_2 t }
```

Uses: [`CountingPolytopes.GeneralCaps.dir`](#def-countingpolytopes-generalcaps-dir).

<a id="def-countingpolytopes-generalcaps-cellform"></a>
**`CountingPolytopes.GeneralCaps.cellForm`** (line 55). The form of a cell: `T_{t,σ}(y; u; h) = h - σ u - ∑ a_{t_l} · y_l`.

```lean
def CountingPolytopes.GeneralCaps.cellForm : {k δ n : ℕ} →
  CountingPolytopes.GeneralCaps.Cell k δ n → Module.Dual ℝ (CountingPolytopes.GeneralCaps.Space k δ) :=
fun {k δ n : ℕ} (s : CountingPolytopes.GeneralCaps.Cell k δ n) ↦
  {
    toFun := fun (x : CountingPolytopes.GeneralCaps.Space k δ) ↦
      x.2.2 - ∑ i : Fin δ, ↑↑(s.2 i) * x.2.1 i - ∑ l : Fin k, CountingPolytopes.GeneralCaps.dir n ↑(s.1 l).val ⬝ᵥ x.1 l,
    map_add' := CountingPolytopes.GeneralCaps.cellForm._proof_1 s,
    map_smul' := CountingPolytopes.GeneralCaps.cellForm._proof_2 s }
```

Uses: [`CountingPolytopes.GeneralCaps.dir`](#def-countingpolytopes-generalcaps-dir), [`CountingPolytopes.GeneralCaps.Cell`](#def-countingpolytopes-generalcaps-cell), [`CountingPolytopes.GeneralCaps.Space`](#def-countingpolytopes-generalcaps-space).

<a id="def-countingpolytopes-generalcaps-hole"></a>
**`CountingPolytopes.GeneralCaps.hole`** (line 62). The hole of a vector: the set of the cells whose forms are negative at it.

```lean
def CountingPolytopes.GeneralCaps.hole : {k δ : ℕ} →
  (n : ℕ) → CountingPolytopes.GeneralCaps.Space k δ → Set (CountingPolytopes.GeneralCaps.Cell k δ n) :=
fun {k δ : ℕ} (n : ℕ) (w : CountingPolytopes.GeneralCaps.Space k δ) ↦
  {s : CountingPolytopes.GeneralCaps.Cell k δ n | (CountingPolytopes.GeneralCaps.cellForm s) w < 0}
```

Uses: [`CountingPolytopes.GeneralCaps.cellForm`](#def-countingpolytopes-generalcaps-cellform), [`CountingPolytopes.GeneralCaps.Cell`](#def-countingpolytopes-generalcaps-cell), [`CountingPolytopes.GeneralCaps.Space`](#def-countingpolytopes-generalcaps-space).

<a id="def-countingpolytopes-generalcaps-capp"></a>
**`CountingPolytopes.GeneralCaps.capP`** (line 67). `p = 1 - cos θ`.

```lean
def CountingPolytopes.GeneralCaps.capP : ℕ → ℝ :=
fun (n : ℕ) ↦ 1 - Real.cos (CountingPolytopes.GeneralCaps.angle n)
```

Uses: [`CountingPolytopes.GeneralCaps.angle`](#def-countingpolytopes-generalcaps-angle).

<a id="def-countingpolytopes-generalcaps-capq"></a>
**`CountingPolytopes.GeneralCaps.capQ`** (line 69). `q = cos θ - cos 2θ`.

```lean
def CountingPolytopes.GeneralCaps.capQ : ℕ → ℝ :=
fun (n : ℕ) ↦ Real.cos (CountingPolytopes.GeneralCaps.angle n) - Real.cos (2 * CountingPolytopes.GeneralCaps.angle n)
```

Uses: [`CountingPolytopes.GeneralCaps.angle`](#def-countingpolytopes-generalcaps-angle).

<a id="def-countingpolytopes-generalcaps-capr"></a>
**`CountingPolytopes.GeneralCaps.capR`** (line 71). `ϱ = cos (θ/2) - cos (3θ/2)`.

```lean
def CountingPolytopes.GeneralCaps.capR : ℕ → ℝ :=
fun (n : ℕ) ↦
  Real.cos (CountingPolytopes.GeneralCaps.angle n / 2) - Real.cos (3 * CountingPolytopes.GeneralCaps.angle n / 2)
```

Uses: [`CountingPolytopes.GeneralCaps.angle`](#def-countingpolytopes-generalcaps-angle).

<a id="def-countingpolytopes-generalcaps-pairspace"></a>
**`CountingPolytopes.GeneralCaps.PairSpace`** (line 74). The space `ℝ² × ℝ² × ℝ` of the caps for `k = 2`, `δ = 0`.

```lean
@[reducible] def CountingPolytopes.GeneralCaps.PairSpace : Type :=
(Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ
```

<a id="def-countingpolytopes-generalcaps-capd"></a>
**`CountingPolytopes.GeneralCaps.capD`** (line 77). `D(i,j) = (p a_{i+1/2}, ϱ a_j, p cos (θ/2) + ϱ cos θ)`.

```lean
def CountingPolytopes.GeneralCaps.capD : {n : ℕ} → ZMod n → ZMod n → CountingPolytopes.GeneralCaps.PairSpace :=
fun {n : ℕ} (i j : ZMod n) ↦
  (CountingPolytopes.GeneralCaps.capP n • CountingPolytopes.GeneralCaps.dir n (↑i.val + 1 / 2),
    CountingPolytopes.GeneralCaps.capR n • CountingPolytopes.GeneralCaps.dir n ↑j.val,
    CountingPolytopes.GeneralCaps.capP n * Real.cos (CountingPolytopes.GeneralCaps.angle n / 2) +
      CountingPolytopes.GeneralCaps.capR n * Real.cos (CountingPolytopes.GeneralCaps.angle n))
```

Uses: [`CountingPolytopes.GeneralCaps.dir`](#def-countingpolytopes-generalcaps-dir), [`CountingPolytopes.GeneralCaps.capP`](#def-countingpolytopes-generalcaps-capp), [`CountingPolytopes.GeneralCaps.PairSpace`](#def-countingpolytopes-generalcaps-pairspace), [`CountingPolytopes.GeneralCaps.capR`](#def-countingpolytopes-generalcaps-capr), [`CountingPolytopes.GeneralCaps.angle`](#def-countingpolytopes-generalcaps-angle).

<a id="def-countingpolytopes-generalcaps-capd-prime"></a>
**`CountingPolytopes.GeneralCaps.capD'`** (line 79). `D'(i,j) = (ϱ a_i, p a_{j+1/2}, ϱ cos θ + p cos (θ/2))`.

```lean
def CountingPolytopes.GeneralCaps.capD' : {n : ℕ} → ZMod n → ZMod n → CountingPolytopes.GeneralCaps.PairSpace :=
fun {n : ℕ} (i j : ZMod n) ↦
  (CountingPolytopes.GeneralCaps.capR n • CountingPolytopes.GeneralCaps.dir n ↑i.val,
    CountingPolytopes.GeneralCaps.capP n • CountingPolytopes.GeneralCaps.dir n (↑j.val + 1 / 2),
    CountingPolytopes.GeneralCaps.capR n * Real.cos (CountingPolytopes.GeneralCaps.angle n) +
      CountingPolytopes.GeneralCaps.capP n * Real.cos (CountingPolytopes.GeneralCaps.angle n / 2))
```

Uses: [`CountingPolytopes.GeneralCaps.dir`](#def-countingpolytopes-generalcaps-dir), [`CountingPolytopes.GeneralCaps.capP`](#def-countingpolytopes-generalcaps-capp), [`CountingPolytopes.GeneralCaps.PairSpace`](#def-countingpolytopes-generalcaps-pairspace), [`CountingPolytopes.GeneralCaps.capR`](#def-countingpolytopes-generalcaps-capr), [`CountingPolytopes.GeneralCaps.angle`](#def-countingpolytopes-generalcaps-angle).

<a id="def-countingpolytopes-generalcaps-capx"></a>
**`CountingPolytopes.GeneralCaps.capX`** (line 81). `X(i,j) = (p a_i, q a_j, (p + q) cos θ)`.

```lean
def CountingPolytopes.GeneralCaps.capX : {n : ℕ} → ZMod n → ZMod n → CountingPolytopes.GeneralCaps.PairSpace :=
fun {n : ℕ} (i j : ZMod n) ↦
  (CountingPolytopes.GeneralCaps.capP n • CountingPolytopes.GeneralCaps.dir n ↑i.val,
    CountingPolytopes.GeneralCaps.capQ n • CountingPolytopes.GeneralCaps.dir n ↑j.val,
    (CountingPolytopes.GeneralCaps.capP n + CountingPolytopes.GeneralCaps.capQ n) *
      Real.cos (CountingPolytopes.GeneralCaps.angle n))
```

Uses: [`CountingPolytopes.GeneralCaps.dir`](#def-countingpolytopes-generalcaps-dir), [`CountingPolytopes.GeneralCaps.capP`](#def-countingpolytopes-generalcaps-capp), [`CountingPolytopes.GeneralCaps.PairSpace`](#def-countingpolytopes-generalcaps-pairspace), [`CountingPolytopes.GeneralCaps.capQ`](#def-countingpolytopes-generalcaps-capq), [`CountingPolytopes.GeneralCaps.angle`](#def-countingpolytopes-generalcaps-angle).

<a id="def-countingpolytopes-generalcaps-capx-prime"></a>
**`CountingPolytopes.GeneralCaps.capX'`** (line 83). `X'(i,j) = (q a_i, p a_j, (p + q) cos θ)`.

```lean
def CountingPolytopes.GeneralCaps.capX' : {n : ℕ} → ZMod n → ZMod n → CountingPolytopes.GeneralCaps.PairSpace :=
fun {n : ℕ} (i j : ZMod n) ↦
  (CountingPolytopes.GeneralCaps.capQ n • CountingPolytopes.GeneralCaps.dir n ↑i.val,
    CountingPolytopes.GeneralCaps.capP n • CountingPolytopes.GeneralCaps.dir n ↑j.val,
    (CountingPolytopes.GeneralCaps.capP n + CountingPolytopes.GeneralCaps.capQ n) *
      Real.cos (CountingPolytopes.GeneralCaps.angle n))
```

Uses: [`CountingPolytopes.GeneralCaps.dir`](#def-countingpolytopes-generalcaps-dir), [`CountingPolytopes.GeneralCaps.capP`](#def-countingpolytopes-generalcaps-capp), [`CountingPolytopes.GeneralCaps.PairSpace`](#def-countingpolytopes-generalcaps-pairspace), [`CountingPolytopes.GeneralCaps.capQ`](#def-countingpolytopes-generalcaps-capq), [`CountingPolytopes.GeneralCaps.angle`](#def-countingpolytopes-generalcaps-angle).

<a id="def-countingpolytopes-generalcaps-rowcap"></a>
**`CountingPolytopes.GeneralCaps.rowCap`** (line 86). The eight caps of the row `j`: `D(3j+b, j)` for `b = 0, 5, 10`, `D'(3j+b, j)` for `b = 18, 23, 28`, `X(3j+35, j)` and `X'(3j+45, j)`.

```lean
def CountingPolytopes.GeneralCaps.rowCap : {n : ℕ} → ZMod n → Fin 8 → CountingPolytopes.GeneralCaps.PairSpace :=
fun {n : ℕ} (j : ZMod n) ↦
  ![CountingPolytopes.GeneralCaps.capD (3 * j) j, CountingPolytopes.GeneralCaps.capD (3 * j + 5) j,
    CountingPolytopes.GeneralCaps.capD (3 * j + 10) j, CountingPolytopes.GeneralCaps.capD' (3 * j + 18) j,
    CountingPolytopes.GeneralCaps.capD' (3 * j + 23) j, CountingPolytopes.GeneralCaps.capD' (3 * j + 28) j,
    CountingPolytopes.GeneralCaps.capX (3 * j + 35) j, CountingPolytopes.GeneralCaps.capX' (3 * j + 45) j]
```

Uses: [`CountingPolytopes.GeneralCaps.PairSpace`](#def-countingpolytopes-generalcaps-pairspace), [`CountingPolytopes.GeneralCaps.capD'`](#def-countingpolytopes-generalcaps-capd-prime), [`CountingPolytopes.GeneralCaps.capX`](#def-countingpolytopes-generalcaps-capx), [`CountingPolytopes.GeneralCaps.capX'`](#def-countingpolytopes-generalcaps-capx-prime), [`CountingPolytopes.GeneralCaps.capD`](#def-countingpolytopes-generalcaps-capd).

<a id="def-countingpolytopes-generalcaps-place"></a>
**`CountingPolytopes.GeneralCaps.place`** (line 90). `ι_l` puts `y` in the place `1`, `z` in the place `l`, `h` in the last place, and `0` in all other places.

```lean
def CountingPolytopes.GeneralCaps.place : {m δ : ℕ} →
  Fin m → CountingPolytopes.GeneralCaps.PairSpace → CountingPolytopes.GeneralCaps.Space (m + 1) δ :=
fun {m δ : ℕ} (l : Fin m) (x : CountingPolytopes.GeneralCaps.PairSpace) ↦
  (fun (i : Fin (m + 1)) ↦ if i = 0 then x.1 else if i = l.succ then x.2.1 else 0, 0, x.2.2)
```

Uses: [`CountingPolytopes.GeneralCaps.Space`](#def-countingpolytopes-generalcaps-space), [`CountingPolytopes.GeneralCaps.PairSpace`](#def-countingpolytopes-generalcaps-pairspace).

<a id="def-countingpolytopes-generalcaps-freeregion"></a>
**`CountingPolytopes.GeneralCaps.freeRegion`** (line 94). The free region: the cells for which all classes `t_1 - 3 t_l`, `2 ≤ l ≤ k`, are in `{52, …, n - 5}`.

```lean
def CountingPolytopes.GeneralCaps.freeRegion : (m δ n : ℕ) → Set (CountingPolytopes.GeneralCaps.Cell (m + 1) δ n) :=
fun (m δ n : ℕ) ↦
  {s : CountingPolytopes.GeneralCaps.Cell (m + 1) δ n |
    ∀ (l : Fin m), ∃ (c : ℕ), 52 ≤ c ∧ c + 5 ≤ n ∧ s.1 0 - 3 * s.1 l.succ = ↑c}
```

Uses: [`CountingPolytopes.GeneralCaps.Cell`](#def-countingpolytopes-generalcaps-cell).

<a id="def-countingpolytopes-generalcaps-valid"></a>
**`CountingPolytopes.GeneralCaps.Valid`** (line 99). A cell is valid if it is in no hole of a pair cap or of one of the `w_m`.

```lean
def CountingPolytopes.GeneralCaps.Valid : {n m δ M : ℕ} →
  (Fin M → CountingPolytopes.GeneralCaps.Space (m + 1) δ) → CountingPolytopes.GeneralCaps.Cell (m + 1) δ n → Prop :=
fun {n m δ M : ℕ} (w : Fin M → CountingPolytopes.GeneralCaps.Space (m + 1) δ)
    (s : CountingPolytopes.GeneralCaps.Cell (m + 1) δ n) ↦
  (∀ (l : Fin m) (j : ZMod n) (c : Fin 8),
      s ∉
        CountingPolytopes.GeneralCaps.hole n
          (CountingPolytopes.GeneralCaps.place l (CountingPolytopes.GeneralCaps.rowCap j c))) ∧
    ∀ (a : Fin M), s ∉ CountingPolytopes.GeneralCaps.hole n (w a)
```

Uses: [`CountingPolytopes.GeneralCaps.Cell`](#def-countingpolytopes-generalcaps-cell), [`CountingPolytopes.GeneralCaps.place`](#def-countingpolytopes-generalcaps-place), [`CountingPolytopes.GeneralCaps.Space`](#def-countingpolytopes-generalcaps-space), [`CountingPolytopes.GeneralCaps.hole`](#def-countingpolytopes-generalcaps-hole), [`CountingPolytopes.GeneralCaps.rowCap`](#def-countingpolytopes-generalcaps-rowcap).

<a id="def-countingpolytopes-generalcaps-admissible"></a>
**`CountingPolytopes.GeneralCaps.Admissible`** (line 103). **Definition 3.2**, admissible vectors `w_1, …, w_M`, with `k = m + 1`, `δ` in `{0, 1}` and `d = 2k + δ`.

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
```

Uses: [`CountingPolytopes.GeneralCaps.cellForm`](#def-countingpolytopes-generalcaps-cellform), [`CountingPolytopes.GeneralCaps.Cell`](#def-countingpolytopes-generalcaps-cell), [`CountingPolytopes.GeneralCaps.Space`](#def-countingpolytopes-generalcaps-space), [`CountingPolytopes.GeneralCaps.hole`](#def-countingpolytopes-generalcaps-hole), [`CountingPolytopes.GeneralCaps.Valid`](#def-countingpolytopes-generalcaps-valid), [`CountingPolytopes.GeneralCaps.freeRegion`](#def-countingpolytopes-generalcaps-freeregion), [`CountingPolytopes.GeneralCaps.planeForm`](#def-countingpolytopes-generalcaps-planeform).

### File `CountingPolytopes/Remarks/DimsFourToSeven.lean`

<a id="def-countingpolytopes-dimsfourtoseven-openpairs"></a>
**`CountingPolytopes.DimsFourToSeven.openPairs`** is the set of 21 pairs in display (7.2).

```lean
def CountingPolytopes.DimsFourToSeven.openPairs : Finset (ℕ × ℕ) :=
  {4} ×ˢ Finset.Icc 10 18 ∪ {5} ×ˢ Finset.Icc 13 19 ∪ {6} ×ˢ Finset.Icc 17 20 ∪ ({7} : Finset ℕ) ×ˢ ({21} : Finset ℕ)
```

### File `CountingPolytopes/Remarks/DirectSum.lean`

<a id="def-countingpolytopes-directsum-inc"></a>
**`CountingPolytopes.DirectSum.inc`** (line 83). The inclusion of the `l`-th plane.

```lean
def CountingPolytopes.DirectSum.inc : {k : ℕ} → Fin k → (Fin 2 → ℝ) →ₗ[ℝ] Fin (k * 2) → ℝ :=
fun {k : ℕ} (l : Fin k) ↦
  {
    toFun := fun (y : Fin 2 → ℝ) (x : Fin (k * 2)) ↦
      if (finProdFinEquiv.symm x).1 = l then y (finProdFinEquiv.symm x).2 else 0,
    map_add' := CountingPolytopes.DirectSum.inc._proof_1 l, map_smul' := CountingPolytopes.DirectSum.inc._proof_2 l }
```

<a id="def-countingpolytopes-directsum-sumpoint"></a>
**`CountingPolytopes.DirectSum.sumPoint`** (line 109). **The vertices of the direct sum**: the vertex `j` of the polygon `l`, placed in the `l`-th plane.

```lean
def CountingPolytopes.DirectSum.sumPoint : {k n : ℕ} → (Fin k → Fin n → Fin 2 → ℝ) → Fin k × Fin n → Fin (k * 2) → ℝ :=
fun {k n : ℕ} (v : Fin k → Fin n → Fin 2 → ℝ) (i : Fin k × Fin n) ↦ (CountingPolytopes.DirectSum.inc i.1) (v i.1 i.2)
```

Uses: [`CountingPolytopes.DirectSum.inc`](#def-countingpolytopes-directsum-inc).

### File `CountingPolytopes/Remarks/Duals.lean`

<a id="def-countingpolytopes-duals-faces"></a>
**`CountingPolytopes.Duals.Faces`** (line 48). The face lattice: the vertex sets of the faces, ordered by inclusion.

```lean
@[reducible] def CountingPolytopes.Duals.Faces : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Type :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦ { Z : Set ι // PU6.IsFace v Z }
```

Uses: [`PU6.IsFace`](VERIFY.md#def-pu6-isface).

<a id="def-countingpolytopes-duals-isdual"></a>
**`CountingPolytopes.Duals.IsDual`** (line 51). `w` is a dual of `v`: there is an order-reversing bijection between the face lattices.

```lean
def CountingPolytopes.Duals.IsDual : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) ↦
  Nonempty (CountingPolytopes.Duals.Faces v ≃o (CountingPolytopes.Duals.Faces w)ᵒᵈ)
```

Uses: [`CountingPolytopes.Duals.Faces`](#def-countingpolytopes-duals-faces), [`PU6.IsFace`](VERIFY.md#def-pu6-isface).

<a id="def-countingpolytopes-duals-facetnumber"></a>
**`CountingPolytopes.Duals.facetNumber`** (line 54). The number of facets: the maximal proper faces.

```lean
def CountingPolytopes.Duals.facetNumber : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → ℕ :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  Nat.card
    { Z : Set ι // PU6.IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ (Z' : Set ι), PU6.IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ }
```

Uses: [`PU6.IsFace`](VERIFY.md#def-pu6-isface).

### File `CountingPolytopes/Remarks/ExcessSentences.lean`

<a id="def-countingpolytopes-excesssentences-realizes"></a>
**`CountingPolytopes.ExcessSentences.Realizes`** (line 37). `v` lists the vertices of a projectively unique polytope in `ℝ^d` whose vertex vectors `(1, v i)` are, after an invertible linear map and positive factors, the vectors `x`.

```lean
def CountingPolytopes.ExcessSentences.Realizes : {ι E I : Type} →
  [inst : AddCommGroup E] → [_root_.Module ℝ E] → {d : ℕ} → (ι → E) → (I → Fin d → ℝ) → Prop :=
fun {ι E I : Type} [AddCommGroup E] [_root_.Module ℝ E] {d : ℕ} (x : ι → E) (v : I → Fin d → ℝ) ↦
  PU6.IsPolytope v ∧
    PU6.ProjectivelyUnique v ∧
      ∃ (σ : I ≃ ι) (Θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] E) (t : I → ℝ), ∀ (i : I), 0 < t i ∧ x (σ i) = t i • Θ (1, v i)
```

Uses: [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique), [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope).

<a id="def-countingpolytopes-excesssentences-listed"></a>
**`CountingPolytopes.ExcessSentences.Listed`** (line 42). "these polytopes": the products of simplices for the nine printed pairs `(a,b)` and the polytopes of the second construction for the three printed pairs.

```lean
def CountingPolytopes.ExcessSentences.Listed : {I : Type} → {d : ℕ} → (I → Fin d → ℝ) → Prop :=
fun {I : Type} {d : ℕ} (v : I → Fin d → ℝ) ↦
  (∃ p ∈ [(1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (2, 4), (3, 3), (2, 5), (3, 4)],
      CountingPolytopes.ExcessSentences.Realizes (CountingPolytopes.SimplexExcess.product p.1 p.2) v) ∨
    ∃ p ∈ [(2, 3), (2, 4), (3, 4)],
      CountingPolytopes.ExcessSentences.Realizes (CountingPolytopes.SimplexExcess.second p.1 p.2) v
```

Uses: [`CountingPolytopes.SimplexExcess.product`](#def-countingpolytopes-simplexexcess-product), [`CountingPolytopes.SimplexExcess.second`](#def-countingpolytopes-simplexexcess-second), [`CountingPolytopes.SimplexExcess.Sp`](#def-countingpolytopes-simplexexcess-sp), [`CountingPolytopes.ExcessSentences.Realizes`](#def-countingpolytopes-excesssentences-realizes).

<a id="def-countingpolytopes-excesssentences-sums"></a>
**`CountingPolytopes.ExcessSentences.Sums`** (line 48). `Sums m d I u`: `u` lists the vertices of a polytope in `ℝ^d` obtained by `m` successive vertex sums with listed polytopes, starting from the point (the polytope of dimension 0).

```lean
inductive CountingPolytopes.ExcessSentences.Sums : ℕ → (d : ℕ) → (I : Type) → (I → Fin d → ℝ) → Prop
number of parameters: 0
constructors:
CountingPolytopes.ExcessSentences.Sums.point : ∀ (v : Unit → Fin 0 → ℝ),
  CountingPolytopes.ExcessSentences.Sums 0 0 Unit v
CountingPolytopes.ExcessSentences.Sums.add : ∀ {m d e : ℕ} {I J : Type} {v : I → Fin d → ℝ} {w : J → Fin e → ℝ} {i0 : I}
  {j0 : J} {A : (Fin d → ℝ) →ᵃ[ℝ] Fin (d + e) → ℝ} {B : (Fin e → ℝ) →ᵃ[ℝ] Fin (d + e) → ℝ}
  {u : I ⊕ { j : J // j ≠ j0 } → Fin (d + e) → ℝ},
  CountingPolytopes.ExcessSentences.Sums m d I v →
    CountingPolytopes.ExcessSentences.Listed w →
      CountingPolytopes.VertexSum.IsVertexSum v w i0 j0 A B u →
        CountingPolytopes.ExcessSentences.Sums (m + 1) (d + e) (I ⊕ { j : J // j ≠ j0 }) u
```

Uses: [`CountingPolytopes.VertexSum.IsVertexSum`](#def-countingpolytopes-vertexsum-isvertexsum), [`CountingPolytopes.ExcessSentences.Listed`](#def-countingpolytopes-excesssentences-listed).

<a id="def-countingpolytopes-excesssentences-pyramids"></a>
**`CountingPolytopes.ExcessSentences.Pyramids`** (line 56). `Pyramids v n J w`: `w` is obtained from `v` by successive pyramids.

```lean
inductive CountingPolytopes.ExcessSentences.Pyramids : {I : Type} →
  {d : ℕ} → (I → Fin d → ℝ) → (n : ℕ) → (J : Type) → (J → Fin n → ℝ) → Prop
number of parameters: 3
constructors:
CountingPolytopes.ExcessSentences.Pyramids.base : ∀ {I : Type} {d : ℕ} {v : I → Fin d → ℝ},
  CountingPolytopes.ExcessSentences.Pyramids v d I v
CountingPolytopes.ExcessSentences.Pyramids.step : ∀ {I : Type} {d : ℕ} {v : I → Fin d → ℝ} {n : ℕ} {J : Type}
  {w : J → Fin n → ℝ} {w' : Option J → Fin (n + 1) → ℝ},
  CountingPolytopes.ExcessSentences.Pyramids v n J w →
    PL.U1.IsPyramidOver w w' → CountingPolytopes.ExcessSentences.Pyramids v (n + 1) (Option J) w'
```

Uses: [`PL.U1.IsPyramidOver`](#def-pl-u1-ispyramidover).

### File `CountingPolytopes/Remarks/FacetNumber.lean`

<a id="def-countingpolytopes-facetnumber-point"></a>
**`CountingPolytopes.FacetNumber.point`** (line 38). The vertices of the direct sum of `k` regular `n`-gons: the point `(l, j)` is `(cos((j + 1/2)θ), sin((j + 1/2)θ))` in the `l`-th plane, `θ = 2π/n`.

```lean
def CountingPolytopes.FacetNumber.point : (k n : ℕ) → Fin k × ZMod n → Fin (k * 2) → ℝ :=
fun (k n : ℕ) (i : Fin k × ZMod n) (x : Fin (k * 2)) ↦
  if (finProdFinEquiv.symm x).1 = i.1 then
    ![Real.cos ((↑i.2.val + 1 / 2) * (2 * Real.pi / ↑n)), Real.sin ((↑i.2.val + 1 / 2) * (2 * Real.pi / ↑n))]
      (finProdFinEquiv.symm x).2
  else 0
```

### File `CountingPolytopes/Remarks/FiveFactors.lean`

<a id="def-countingpolytopes-sixprinted-isp"></a>
**`CountingPolytopes.SixPrinted.IsP`** (line 28). `φ` is a polynomial in `x, u, P, Y` with integer coefficients.

```lean
def CountingPolytopes.SixPrinted.IsP : (ℝ → ℝ → ℝ → ℝ → ℝ) → Prop :=
fun (φ : ℝ → ℝ → ℝ → ℝ → ℝ) ↦
  ∃ (q : PT4.T21.H), ∀ (x u P Y : ℝ), φ x u P Y = PT4.T21.H.ev (CountingPolytopes.SixPrinted.at4 x u P Y) q
```

Uses: [`PT4.T21.H`](#def-pt4-t21-h), [`CountingPolytopes.SixPrinted.at4`](#def-countingpolytopes-sixprinted-at4), [`PT4.T21.H.ev`](#def-pt4-t21-h-ev).

<a id="def-countingpolytopes-sixprinted-dividesoff"></a>
**`CountingPolytopes.SixPrinted.DividesOff`** (line 60). The factor `φ` divides, as a polynomial, the value of a form at a vertex that is off its row.

```lean
def CountingPolytopes.SixPrinted.DividesOff : (ℝ → ℝ → ℝ → ℝ → ℝ) → Prop :=
fun (φ : ℝ → ℝ → ℝ → ℝ → ℝ) ↦
  CountingPolytopes.SixPrinted.IsP φ ∧
    ∃ (f : Fin 25),
      ∃ v ∉ Short.Six.T21 f,
        ∃ (q : ℝ → ℝ → ℝ → ℝ → ℝ),
          CountingPolytopes.SixPrinted.IsP q ∧
            ∀ (x u P Y : ℝ), CountingPolytopes.SixPrinted.val (↑f) (↑v) x u P Y = φ x u P Y * q x u P Y
```

Uses: [`Short.Six.T21`](#def-short-six-t21), [`CountingPolytopes.SixPrinted.val`](#def-countingpolytopes-sixprinted-val), [`CountingPolytopes.SixPrinted.IsP`](#def-countingpolytopes-sixprinted-isp).

### File `CountingPolytopes/Remarks/HubAppendix.lean`

<a id="def-countingpolytopes-hubappendix-props"></a>
**`CountingPolytopes.HubAppendix.PropS`** (line 159). **Property (S)**: the coefficients in ascending order are first positive (`m ≥ 1` terms) and then nonpositive.

```lean
def CountingPolytopes.HubAppendix.PropS : List ℝ → Prop :=
fun (l : List ℝ) ↦ ∃ (m : ℕ), 1 ≤ m ∧ m ≤ l.length ∧ (∀ i < m, 0 < l.getD i 0) ∧ ∀ (i : ℕ), m ≤ i → l.getD i 0 ≤ 0
```

### File `CountingPolytopes/Remarks/HubPrinted.lean`

<a id="def-countingpolytopes-hubprinted-a1"></a>
**`CountingPolytopes.HubPrinted.a1`** (line 44). The coefficient `a_1` of `s` in the first equation, `E_1 = a_1 s - b_1`.

```lean
def CountingPolytopes.HubPrinted.a1 : ℝ → ℝ → ℝ :=
fun (H D : ℝ) ↦ H ^ 2 * D ^ 4 + 2 * H * D ^ 5 + D ^ 6 + H * D ^ 4 + D ^ 4
```

<a id="def-countingpolytopes-hubprinted-b1"></a>
**`CountingPolytopes.HubPrinted.b1`** (line 45). The term `b_1` without `s` in the first equation, `E_1 = a_1 s - b_1`.

```lean
def CountingPolytopes.HubPrinted.b1 : ℝ → ℝ → ℝ :=
fun (H D : ℝ) ↦
  -(-H ^ 5 - 4 * H ^ 4 * D - 5 * H ^ 3 * D ^ 2 - 2 * H ^ 2 * D ^ 3 + 3 * H ^ 3 * D + 7 * H ^ 2 * D ^ 2 + 3 * H * D ^ 3 -
        2 * H * D ^ 2 -
      D ^ 3)
```

<a id="def-countingpolytopes-hubprinted-a2"></a>
**`CountingPolytopes.HubPrinted.a2`** (line 46). The coefficient `a_2` of `s` in the second equation, `E_2 = a_2 s - b_2`.

```lean
def CountingPolytopes.HubPrinted.a2 : ℝ → ℝ → ℝ :=
fun (H D : ℝ) ↦
  H ^ 3 * D ^ 4 + 2 * H ^ 2 * D ^ 5 + H * D ^ 6 - 2 * H * D ^ 5 - D ^ 6 + H ^ 3 * D ^ 2 + 2 * H ^ 2 * D ^ 3 +
        H * D ^ 4 -
      2 * H * D ^ 3 -
    2 * D ^ 4
```

<a id="def-countingpolytopes-hubprinted-b2"></a>
**`CountingPolytopes.HubPrinted.b2`** (line 47). The term `b_2` without `s` in the second equation, `E_2 = a_2 s - b_2`.

```lean
def CountingPolytopes.HubPrinted.b2 : ℝ → ℝ → ℝ :=
fun (H D : ℝ) ↦
  -(-H ^ 4 * D ^ 2 - 2 * H ^ 3 * D ^ 3 - H ^ 2 * D ^ 4 + H ^ 3 * D ^ 2 + 4 * H ^ 2 * D ^ 3 + 2 * H * D ^ 4 -
                      2 * H * D ^ 3 -
                    D ^ 4 +
                  H ^ 3 +
                2 * H ^ 2 * D +
              H * D ^ 2 -
            H ^ 2 -
          3 * H * D -
        D ^ 2 +
      D)
```

<a id="def-countingpolytopes-hubprinted-th"></a>
**`CountingPolytopes.HubPrinted.Th`** (line 48). The number `Θ` of (8.7), with `T = H + D`.

```lean
def CountingPolytopes.HubPrinted.Th : ℝ → ℝ → ℝ :=
fun (H D : ℝ) ↦ H * (H + D) ^ 2 - 2 * H * D - D ^ 2
```

<a id="def-countingpolytopes-hubprinted-evq"></a>
**`CountingPolytopes.HubPrinted.evQ`** (line 86). The value of a row at a rational number.

```lean
def CountingPolytopes.HubPrinted.evQ : List ℤ → ℚ → ℚ :=
fun (x : List ℤ) (x_1 : ℚ) ↦ List.brecOn (motive := fun (x : List ℤ) ↦ ℚ → ℚ) x CountingPolytopes.HubPrinted.evQ._f x_1
```

<a id="def-countingpolytopes-hubprinted-block"></a>
**`CountingPolytopes.HubPrinted.block`** (line 91). The check of a block: the rows from the number `i` on, and the separators in their order.

```lean
def CountingPolytopes.HubPrinted.block : List (List ℤ) → ℕ → List ℚ → Prop :=
fun (N : List (List ℤ)) (x : ℕ) (x_1 : List ℚ) ↦
  List.brecOn (motive := fun (x : List ℚ) ↦ ℕ → Prop) x_1 (CountingPolytopes.HubPrinted.block._f N) x
```

<a id="def-countingpolytopes-hubprinted-gt"></a>
**`CountingPolytopes.HubPrinted.gT`** (line 103). The number `g` of Table 8.2.

```lean
def CountingPolytopes.HubPrinted.gT : ℝ → ℝ → ℝ → ℝ :=
fun (H D s : ℝ) ↦ H * (1 + s) + D * s
```

<a id="def-countingpolytopes-hubprinted-kap"></a>
**`CountingPolytopes.HubPrinted.kap`** (line 105). The number `κ₁` of (8.8).

```lean
def CountingPolytopes.HubPrinted.kap : ℝ → ℝ → ℝ → ℝ :=
fun (H D s : ℝ) ↦ H - D ^ 2 * s
```

<a id="def-countingpolytopes-hubprinted-entry"></a>
**`CountingPolytopes.HubPrinted.entry`** (line 107). The entry `a (Δ_i)₁ + b (Δ_i)₂`.

```lean
def CountingPolytopes.HubPrinted.entry : ℝ → ℝ → ℕ → ℝ → ℝ → ℝ :=
fun (H D : ℝ) (i : ℕ) (a b : ℝ) ↦ a * (PT4.HubN.ck (H + D) D i).1 + b * (PT4.HubN.ck (H + D) D i).2
```

Uses: [`PT4.HubN.ck`](#def-pt4-hubn-ck).

### File `CountingPolytopes/Remarks/HubSteps.lean`

<a id="def-countingpolytopes-hubsteps-ob"></a>
**`CountingPolytopes.HubSteps.Ob`** (line 67). A vertex or a row of the table `H_n`.

```lean
inductive CountingPolytopes.HubSteps.Ob : Type
number of parameters: 0
constructors:
CountingPolytopes.HubSteps.Ob.v : PT4.HubN.V → CountingPolytopes.HubSteps.Ob
CountingPolytopes.HubSteps.Ob.r : PT4.HubN.F → CountingPolytopes.HubSteps.Ob
```

Uses: [`PT4.HubN.V`](VERIFY.md#def-pt4-hubn-v), [`PT4.HubN.F`](VERIFY.md#def-pt4-hubn-f).

<a id="def-countingpolytopes-hubsteps-on"></a>
**`CountingPolytopes.HubSteps.on`** (line 70). `a` is on `b` in the table `H_n`.

```lean
def CountingPolytopes.HubSteps.on : ℕ → CountingPolytopes.HubSteps.Ob → CountingPolytopes.HubSteps.Ob → Bool :=
fun (n : ℕ) (x x_1 : CountingPolytopes.HubSteps.Ob) ↦
  match x, x_1 with
  | CountingPolytopes.HubSteps.Ob.v a, CountingPolytopes.HubSteps.Ob.r b => PT4.HubS.Inc n b a
  | CountingPolytopes.HubSteps.Ob.r b, CountingPolytopes.HubSteps.Ob.v a => PT4.HubS.Inc n b a
  | x, x_2 => false
```

Uses: [`PT4.HubN.V`](VERIFY.md#def-pt4-hubn-v), [`PT4.HubS.Inc`](VERIFY.md#def-pt4-hubs-inc), [`CountingPolytopes.HubSteps.Ob`](#def-countingpolytopes-hubsteps-ob), [`PT4.HubN.F`](VERIFY.md#def-pt4-hubn-f).

<a id="def-countingpolytopes-hubsteps-off"></a>
**`CountingPolytopes.HubSteps.off`** (line 73). `a` is off `b` in the table `H_n`.

```lean
def CountingPolytopes.HubSteps.off : ℕ → CountingPolytopes.HubSteps.Ob → CountingPolytopes.HubSteps.Ob → Bool :=
fun (n : ℕ) (x x_1 : CountingPolytopes.HubSteps.Ob) ↦
  match x, x_1 with
  | CountingPolytopes.HubSteps.Ob.v a, CountingPolytopes.HubSteps.Ob.r b => !PT4.HubS.Inc n b a
  | CountingPolytopes.HubSteps.Ob.r b, CountingPolytopes.HubSteps.Ob.v a => !PT4.HubS.Inc n b a
  | x, x_2 => false
```

Uses: [`PT4.HubN.V`](VERIFY.md#def-pt4-hubn-v), [`PT4.HubS.Inc`](VERIFY.md#def-pt4-hubs-inc), [`CountingPolytopes.HubSteps.Ob`](#def-countingpolytopes-hubsteps-ob), [`PT4.HubN.F`](VERIFY.md#def-pt4-hubn-f).

<a id="def-countingpolytopes-hubsteps-tri"></a>
**`CountingPolytopes.HubSteps.tri`** (line 76). A triangular pattern: in each pair the first object is off the second one, and the first objects of all later pairs are on it.

```lean
def CountingPolytopes.HubSteps.tri : ℕ → List (CountingPolytopes.HubSteps.Ob × CountingPolytopes.HubSteps.Ob) → Bool :=
fun (n : ℕ) (x : List (CountingPolytopes.HubSteps.Ob × CountingPolytopes.HubSteps.Ob)) ↦
  List.brecOn x (CountingPolytopes.HubSteps.tri._f n)
```

Uses: [`CountingPolytopes.HubSteps.Ob`](#def-countingpolytopes-hubsteps-ob).

<a id="def-countingpolytopes-hubsteps-patterns"></a>
**`CountingPolytopes.HubSteps.patterns`** (line 81). The independent sets of Appendix A, in the printed order, without the two that contain any chain vertex `z`.

```lean
def CountingPolytopes.HubSteps.patterns : List (List (CountingPolytopes.HubSteps.Ob × CountingPolytopes.HubSteps.Ob)) :=
have y :=
  have y :=
    have y :=
      [[(CountingPolytopes.HubSteps.Ob.r (PT4.HubN.F.f 8), CountingPolytopes.HubSteps.Ob.v (PT4.HubN.V.s 8)),
          (CountingPolytopes.HubSteps.Ob.r (PT4.HubN.F.f 9), CountingPolytopes.HubSteps.Ob.v (PT4.HubN.V.s 0))],
        [(CountingPolytopes.HubSteps.Ob.v (PT4.HubN.V.s 2), CountingPolytopes.HubSteps.Ob.r (PT4.HubN.F.f 18)),
          (CountingPolytopes.HubSteps.Ob.v (PT4.HubN.V.s 3), CountingPolytopes.HubSteps.Ob.r (PT4.HubN.F.f 1)),
          (CountingPolytopes.HubSteps.Ob.v (PT4.HubN.V.s 13), CountingPolytopes.HubSteps.Ob.r (PT4.HubN.F.f 0))],
        [(CountingPolytopes.HubSteps.Ob.v (PT4.HubN.V.Z 2), CountingPolytopes.HubSteps.Ob.r (PT4.HubN.F.f 1)),
          (CountingPolytopes.HubSteps.Ob.v (PT4.HubN.V.A 2), CountingPolytopes.HubSteps.Ob.r (PT4.HubN.F.f 8)),
          (CountingPolytopes.HubSteps.Ob.v (PT4.HubN.V.s 13), CountingPolytopes.HubSteps.Ob.r (PT4.HubN.F.f 0))],
…
```

This is a long table: Lean prints 146 lines, and here are the first 12. The whole text is in `CountingPolytopes/Remarks/HubSteps.lean`, from line 81 on.

Uses: [`PT4.HubN.F`](VERIFY.md#def-pt4-hubn-f), [`PT4.HubN.V`](VERIFY.md#def-pt4-hubn-v), [`CountingPolytopes.HubSteps.Ob`](#def-countingpolytopes-hubsteps-ob).

### File `CountingPolytopes/Remarks/HubStepsTogether.lean`

<a id="def-countingpolytopes-hubstepstogether-in3"></a>
**`CountingPolytopes.HubStepsTogether.In3`** (line 40). The vector `v` is in the span of `a, b, c`.

```lean
def CountingPolytopes.HubStepsTogether.In3 : PT4.E5 → PT4.E5 → PT4.E5 → PT4.E5 → Prop :=
fun (v a b c : PT4.E5) ↦ v ∈ Submodule.span ℝ {a, b, c}
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-countingpolytopes-hubstepstogether-steps"></a>
**`CountingPolytopes.HubStepsTogether.Steps`** (line 59). **The statements of the fourteen steps** for a realization `x, h` of the table `H_n` and the numbers of the text: `H = η₁`, `E = η₂`, `K = κ₁`, `K' = κ₂`, and `D, T, t, G, V, c, s, Λ, Θ`.

```lean
structure CountingPolytopes.HubStepsTogether.Steps (x : PT4.HubN.V → PT4.E5) (h : PT4.HubN.F → PT4.E5)
  (H D s E K K' t T G W c L Th : ℝ) : Prop
number of parameters: 15
fields:
  CountingPolytopes.HubStepsTogether.Steps.step1 : PT4.HubN.Pm (x (PT4.HubN.V.s 0)) ![0, 0, 0, -H, 1] ∧
      PT4.HubN.Pm (x (PT4.HubN.V.s 4)) ![0, -D, 0, -T, 1] ∧
        PT4.HubN.Pm (h (PT4.HubN.F.f 0)) ![0, 1, H, -1, -H] ∧ T = H + D ∧ 0 < D
  CountingPolytopes.HubStepsTogether.Steps.step2 : PT4.HubN.Pm (x (PT4.HubN.V.s 5)) ![0, -t, 1, -t, 1]
  CountingPolytopes.HubStepsTogether.Steps.step3 : (PT4.HubN.Pm (x (PT4.HubN.V.s 1)) ![0, 0, 0, -E, 1] ∧
        PT4.HubN.Pm (x (PT4.HubN.V.s 2)) ![0, -K, 1, 0, 0] ∧ H < E ∧ K < H) ∧
      (PT4.HubN.Pm (h (PT4.HubN.F.f 2)) ![T - E, E - T, -D, D, D * E] ∧ 0 < T - E ∧ 0 < K * (T - E) - D) ∧
        (CountingPolytopes.HubStepsTogether.In3 (x (PT4.HubN.V.s 5)) (x (PT4.HubN.V.s 1)) (x (PT4.HubN.V.s 2))
…
```

This is a long table: Lean prints 294 lines, and here are the first 12. The whole text is in `CountingPolytopes/Remarks/HubStepsTogether.lean`, from line 59 on.

Uses: [`PT4.HubN.fm1`](#def-pt4-hubn-fm1), [`PT4.HubN.fm16`](#def-pt4-hubn-fm16), [`PT4.HubN.PA`](#def-pt4-hubn-pa), [`PT4.HubN.fm19`](#def-pt4-hubn-fm19), [`PT4.HubN.E1`](VERIFY.md#def-pt4-hubn-e1), [`PT4.HubN.V`](VERIFY.md#def-pt4-hubn-v), [`PT4.HubN.pt9`](#def-pt4-hubn-pt9), [`PT4.E5`](#def-pt4-e5), [`PT4.HubN.pt11`](#def-pt4-hubn-pt11), [`PT4.HubN.fm15`](#def-pt4-hubn-fm15), [`PT4.HubN.pt13`](#def-pt4-hubn-pt13), [`PT4.HubN.PZ`](#def-pt4-hubn-pz), [`PT4.HubN.E3`](VERIFY.md#def-pt4-hubn-e3), [`PT4.HubN.fm12`](#def-pt4-hubn-fm12), [`CountingPolytopes.HubStepsTogether.In3`](#def-countingpolytopes-hubstepstogether-in3), [`PT4.HubN.F`](VERIFY.md#def-pt4-hubn-f), [`PT4.HubN.fm6`](#def-pt4-hubn-fm6), [`PT4.HubN.E2`](VERIFY.md#def-pt4-hubn-e2), [`PT4.HubN.pt10`](#def-pt4-hubn-pt10), [`PT4.HubN.pt2`](#def-pt4-hubn-pt2), [`PT4.HubN.pt12`](#def-pt4-hubn-pt12), [`PT4.HubN.fm11`](#def-pt4-hubn-fm11), [`PT4.HubN.z3`](#def-pt4-hubn-z3), [`PT4.HubN.pt14`](#def-pt4-hubn-pt14), [`PT4.HubN.Pm`](#def-pt4-hubn-pm), [`PT4.HubN.z2`](#def-pt4-hubn-z2), [`PT4.HubN.fm13`](#def-pt4-hubn-fm13).

### File `CountingPolytopes/Remarks/HubZeros.lean`

<a id="def-countingpolytopes-hubzeros-rowzeros"></a>
**`CountingPolytopes.HubZeros.RowZeros`** (line 160). `z i` is the only positive zero of the row `i` of the list `L`, for each row from `a` to `b`.

```lean
def CountingPolytopes.HubZeros.RowZeros : List (List ℤ) → ℕ → ℕ → (ℕ → ℝ) → Prop :=
fun (L : List (List ℤ)) (a b : ℕ) (z : ℕ → ℝ) ↦
  ∀ (i : ℕ), a ≤ i → i ≤ b → 0 < z i ∧ ∀ (t : ℝ), 0 < t → (PT4.HubN.evZ (L.getD i []) t = 0 ↔ t = z i)
```

Uses: [`PT4.HubN.evZ`](VERIFY.md#def-pt4-hubn-evz).

### File `CountingPolytopes/Remarks/Limits.lean`

<a id="def-countingpolytopes-limits-typecount"></a>
**`CountingPolytopes.Limits.typeCount`** (line 36). The number `u(d, N)` of the types of the projectively unique `d`-polytopes with `N` vertices.

```lean
def CountingPolytopes.Limits.typeCount : ℕ → ℕ → ℕ :=
fun (d N : ℕ) ↦ Nat.card (CountingPolytopes.Labelled.Types d N PU6.ProjectivelyUnique)
```

Uses: [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique), [`CountingPolytopes.Labelled.Types`](VERIFY.md#def-countingpolytopes-labelled-types).

<a id="def-countingpolytopes-limits-ratio"></a>
**`CountingPolytopes.Limits.ratio`** (line 39). `log u(d, N) / (N log N)` on the extended real line.

```lean
def CountingPolytopes.Limits.ratio : ℕ → ℕ → EReal :=
fun (d N : ℕ) ↦ ↑(Real.log ↑(CountingPolytopes.Limits.typeCount d N) / (↑N * Real.log ↑N))
```

Uses: [`CountingPolytopes.Limits.typeCount`](#def-countingpolytopes-limits-typecount).

<a id="def-countingpolytopes-limits-alpha"></a>
**`CountingPolytopes.Limits.alpha`** (line 42). The lower limit.

```lean
def CountingPolytopes.Limits.alpha : ℕ → EReal :=
fun (d : ℕ) ↦ Filter.liminf (CountingPolytopes.Limits.ratio d) Filter.atTop
```

Uses: [`CountingPolytopes.Limits.ratio`](#def-countingpolytopes-limits-ratio).

<a id="def-countingpolytopes-limits-beta"></a>
**`CountingPolytopes.Limits.beta`** (line 44). The upper limit.

```lean
def CountingPolytopes.Limits.beta : ℕ → EReal :=
fun (d : ℕ) ↦ Filter.limsup (CountingPolytopes.Limits.ratio d) Filter.atTop
```

Uses: [`CountingPolytopes.Limits.ratio`](#def-countingpolytopes-limits-ratio).

<a id="def-countingpolytopes-limits-alon-theorem-5-1"></a>
**`CountingPolytopes.Limits.Alon_Theorem_5_1`** (line 47). N.

```lean
def CountingPolytopes.Limits.Alon_Theorem_5_1 : ℕ → Prop :=
fun (d : ℕ) ↦
  ∀ (ε : ℝ),
    0 < ε →
      ∃ (N0 : ℕ),
        ∀ (N : ℕ),
          N0 ≤ N →
            ↑(Nat.card (CountingPolytopes.Labelled.LabelledTypes d N fun (x : Fin N → Fin d → ℝ) ↦ True)) ≤
              ↑N ^ ((↑d ^ 2 + ε) * ↑N)
```

Uses: [`CountingPolytopes.Labelled.LabelledTypes`](VERIFY.md#def-countingpolytopes-labelled-labelledtypes).

### File `CountingPolytopes/Remarks/MovingVertices.lean`

<a id="def-countingpolytopes-movingvertices-issimplicial"></a>
**`CountingPolytopes.MovingVertices.IsSimplicial`** (line 38). A polytope with the vertices `v i` is simplicial: the vertices of each proper face are affinely independent.

```lean
def CountingPolytopes.MovingVertices.IsSimplicial : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  ∀ (Z : Set ι), PU6.IsFace v Z → Z ≠ Set.univ → AffineIndependent ℝ fun (i : ↑Z) ↦ v ↑i
```

Uses: [`PU6.IsFace`](VERIFY.md#def-pu6-isface).

### File `CountingPolytopes/Remarks/NoCommonFactor.lean`

<a id="def-countingpolytopes-nocommonfactor-pol"></a>
**`CountingPolytopes.NoCommonFactor.pol`** (line 32). The polynomial that a term describes.

```lean
def CountingPolytopes.NoCommonFactor.pol : PT4.T21.H → MvPolynomial ℕ ℤ :=
fun (x : PT4.T21.H) ↦ PT4.T21.H.brecOn x CountingPolytopes.NoCommonFactor.pol._f
```

Uses: [`PT4.T21.H`](#def-pt4-t21-h).

### File `CountingPolytopes/Remarks/NonrationalExamples.lean`

<a id="def-countingpolytopes-slide-faceon"></a>
**`CountingPolytopes.Slide.FaceOn`** (line 50). `Y` is the set of the vectors `x i`, `i ∈ S`, at which some linear form is zero that is nonnegative at all `x i`, `i ∈ S`.

```lean
def CountingPolytopes.Slide.FaceOn : {E ι : Type} →
  [inst : AddCommGroup E] → [_root_.Module ℝ E] → (ι → E) → Finset ι → Finset ι → Prop :=
fun {E ι : Type} [AddCommGroup E] [_root_.Module ℝ E] (x : ι → E) (S Y : Finset ι) ↦
  Y ⊆ S ∧ ∃ (h : Module.Dual ℝ E), (∀ i ∈ Y, h (x i) = 0) ∧ ∀ i ∈ S, i ∉ Y → 0 < h (x i)
```

<a id="def-countingpolytopes-slide-slide"></a>
**`CountingPolytopes.Slide.slide`** (line 53). The vector `x w` moves to `(1 - r) x w + r x z`, and the other vectors stay.

```lean
def CountingPolytopes.Slide.slide : {E ι : Type} →
  [inst : AddCommGroup E] → [_root_.Module ℝ E] → [DecidableEq ι] → (ι → E) → ι → ι → ℝ → ι → E :=
fun {E ι : Type} [AddCommGroup E] [_root_.Module ℝ E] [DecidableEq ι] (x : ι → E) (w z : ι) (r : ℝ) ↦
  Function.update x w ((1 - r) • x w + r • x z)
```

<a id="def-countingpolytopes-slide-free"></a>
**`CountingPolytopes.Slide.Free`** (line 56). Each face that contains `w` and does not contain `z` has the vector `x w` outside the span of its other vectors; the form `k` shows this.

```lean
def CountingPolytopes.Slide.Free : {E ι : Type} →
  [inst : AddCommGroup E] → [_root_.Module ℝ E] → (ι → E) → Finset ι → ι → ι → Prop :=
fun {E ι : Type} [AddCommGroup E] [_root_.Module ℝ E] (x : ι → E) (S : Finset ι) (w z : ι) ↦
  ∀ (h : Module.Dual ℝ E),
    (∀ i ∈ S, 0 ≤ h (x i)) →
      h (x w) = 0 → 0 < h (x z) → ∃ (k : Module.Dual ℝ E), (∀ i ∈ S, i ≠ w → h (x i) = 0 → k (x i) = 0) ∧ 0 < k (x w)
```

<a id="def-countingpolytopes-slide-gold"></a>
**`CountingPolytopes.Slide.gold`** (line 634). The number `t = (√5 - 1)/2`.

```lean
def CountingPolytopes.Slide.gold : ℝ :=
(√5 - 1) / 2
```

<a id="def-countingpolytopes-slide-xuvec"></a>
**`CountingPolytopes.Slide.xuVec`** (line 649). The 13 vectors of the exact model in Table 3 of Xu's preprint, in his order `X, Y, Z, A, B, C, D, E, F, z, U, V, W`.

```lean
def CountingPolytopes.Slide.xuVec : ℝ → Fin 13 → Fin 5 → ℝ :=
fun (t : ℝ) ↦
  ![![3 * t, 1, t, 1, t], ![5 * t, 1, 1, 0, 2], ![1, 0, 0, t, 0], ![1 + 4 * t, 1 + t, t, 1, 2 * t],
    ![1 + t, 1 - t, 0, 1 - t, 0], ![6 - 2 * t, 1 + t, 1 + t, 2 + 2 * t, 1], ![1 + 3 * t, t, 0, 0, 3 * t],
    ![1 + t, 0, t, 0, t], ![1 + 6 * t, 2 * t, -2 + 4 * t, 4 * t, 0], ![1 + 3 * t, 0, 0, t, 4 * t], ![1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 1], ![2 + 5 * t, 0, 1, 4, 0]]
```

<a id="def-countingpolytopes-slide-fovec"></a>
**`CountingPolytopes.Slide.foVec`** (line 665). The 15 vectors in Section 3 of Folkerts's preprint, in the order `A, B, C, D, E, F, U, V, X₀, X₁, X₂, Y₁, Y₂, Z₁, Z₂`, with the parameters `a₁, a₂` of `X₁, X₂`, `b₁, b₂` of `Y₁, Y₂` and `c₁, c₂` of `Z₁, Z₂`.

```lean
def CountingPolytopes.Slide.foVec : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Fin 15 → Fin 5 → ℝ :=
fun (t a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) ↦
  ![![1, 1, 1, 0, 0], ![1, 1 + t, 1, 0, 0], ![0, 1, 1, 1, 1], ![t, 1, 1, 0, 0], ![t, 1 + t, 1, 0, t], ![1, 1, 0, t, 0],
    ![0, 0, 0, 3 + t, 1], ![0, 0, 0, 1, 1], ![1, 0, 0, 1, 1], ![1, 0, 0, 4 * (1 + t + a₁), a₁],
    ![1, 0, 0, 4 * (1 + t + a₂), a₂], ![0, 1, 0, 0, b₁], ![0, 1, 0, 0, b₂], ![0, 0, 1, c₁, 0], ![0, 0, 1, c₂, 0]]
```

<a id="def-countingpolytopes-slide-xupoint"></a>
**`CountingPolytopes.Slide.xuPoint`** (line 689). The 13 points in `ℝ⁴`.

```lean
def CountingPolytopes.Slide.xuPoint : Fin 13 → Fin 4 → ℝ :=
fun (i : Fin 13) (j : Fin 4) ↦
  CountingPolytopes.Slide.xuVec CountingPolytopes.Slide.gold i j.succ /
    CountingPolytopes.Slide.xuVec CountingPolytopes.Slide.gold i 0
```

Uses: [`CountingPolytopes.Slide.xuVec`](#def-countingpolytopes-slide-xuvec), [`CountingPolytopes.Slide.gold`](#def-countingpolytopes-slide-gold).

<a id="def-countingpolytopes-slide-fopoint"></a>
**`CountingPolytopes.Slide.foPoint`** (line 864). The points of the affine section `x + y + z + u + v = 1`, in the coordinates `x, y, z, u`.

```lean
def CountingPolytopes.Slide.foPoint : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Fin 15 → Fin 4 → ℝ :=
fun (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (i : Fin 15) (j : Fin 4) ↦
  CountingPolytopes.Slide.foVec CountingPolytopes.Slide.gold a₁ a₂ b₁ b₂ c₁ c₂ i j.castSucc /
    ∑ k : Fin 5, CountingPolytopes.Slide.foVec CountingPolytopes.Slide.gold a₁ a₂ b₁ b₂ c₁ c₂ i k
```

Uses: [`CountingPolytopes.Slide.gold`](#def-countingpolytopes-slide-gold), [`CountingPolytopes.Slide.foVec`](#def-countingpolytopes-slide-fovec).

<a id="def-countingpolytopes-slide-fopar"></a>
**`CountingPolytopes.Slide.FoPar`** (line 868). The conditions on the parameters: `X₁, X₂` with `0 < a₁ < a₂ < 1`, `Y₁, Y₂` with `2 - 1/(3 + t) < b₁ < b₂ < 2`, `Z₁, Z₂` with `2 < c₁ < c₂ < 2 + t`.

```lean
structure CountingPolytopes.Slide.FoPar (t a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) : Prop
number of parameters: 7
fields:
  CountingPolytopes.Slide.FoPar.a : 0 < a₁ ∧ a₁ < a₂ ∧ a₂ < 1
  CountingPolytopes.Slide.FoPar.b : 2 - 1 / (3 + t) < b₁ ∧ b₁ < b₂ ∧ b₂ < 2
  CountingPolytopes.Slide.FoPar.c : 2 < c₁ ∧ c₁ < c₂ ∧ c₂ < 2 + t
constructor:
  CountingPolytopes.Slide.FoPar.mk {t a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} (a : 0 < a₁ ∧ a₁ < a₂ ∧ a₂ < 1)
    (b : 2 - 1 / (3 + t) < b₁ ∧ b₁ < b₂ ∧ b₂ < 2) (c : 2 < c₁ ∧ c₁ < c₂ ∧ c₂ < 2 + t) :
    CountingPolytopes.Slide.FoPar t a₁ a₂ b₁ b₂ c₁ c₂
```

### File `CountingPolytopes/Remarks/OneSolutionText.lean`

<a id="def-countingpolytopes-onesolutiontext-minusplus"></a>
**`CountingPolytopes.OneSolutionText.MinusPlus`** (line 66). The row has the sign change `- → +`: up to a place all entries are `≤ 0`, then all are `≥ 0`, and there are a negative and a positive entry.

```lean
def CountingPolytopes.OneSolutionText.MinusPlus : List ℤ → Prop :=
fun (r : List ℤ) ↦
  (∃ k ∈ List.range (r.length + 1), (∀ a ∈ List.take k r, a ≤ 0) ∧ ∀ a ∈ List.drop k r, 0 ≤ a) ∧
    (∃ a ∈ r, a < 0) ∧ ∃ a ∈ r, 0 < a
```

<a id="def-countingpolytopes-onesolutiontext-plusminus"></a>
**`CountingPolytopes.OneSolutionText.PlusMinus`** (line 68). The row has the sign change `+ → -`.

```lean
def CountingPolytopes.OneSolutionText.PlusMinus : List ℤ → Prop :=
fun (r : List ℤ) ↦
  (∃ k ∈ List.range (r.length + 1), (∀ a ∈ List.take k r, 0 ≤ a) ∧ ∀ a ∈ List.drop k r, a ≤ 0) ∧
    (∃ a ∈ r, 0 < a) ∧ ∃ a ∈ r, a < 0
```

<a id="def-countingpolytopes-onesolutiontext-plus"></a>
**`CountingPolytopes.OneSolutionText.Plus`** (line 70). All entries of the row are `≥ 0`, and one is `> 0`.

```lean
def CountingPolytopes.OneSolutionText.Plus : List ℤ → Prop :=
fun (r : List ℤ) ↦ (∀ a ∈ r, 0 ≤ a) ∧ ∃ a ∈ r, 0 < a
```

<a id="def-countingpolytopes-onesolutiontext-minus"></a>
**`CountingPolytopes.OneSolutionText.Minus`** (line 72). All entries of the row are `≤ 0`, and one is `< 0`.

```lean
def CountingPolytopes.OneSolutionText.Minus : List ℤ → Prop :=
fun (r : List ℤ) ↦ (∀ a ∈ r, a ≤ 0) ∧ ∃ a ∈ r, a < 0
```

<a id="def-countingpolytopes-onesolutiontext-sep"></a>
**`CountingPolytopes.OneSolutionText.Sep`** (line 80). The separators `S` for the adjacent rows `i, i+1, …` of the list `L`.

```lean
def CountingPolytopes.OneSolutionText.Sep : List (List ℤ) → ℕ → List ℚ → Prop :=
fun (L : List (List ℤ)) (i : ℕ) (S : List ℚ) ↦
  ∀ j < S.length,
    0 < PT4.HubN.evZ (L.getD (i + j) []) ↑(S.getD j 0) ∧ PT4.HubN.evZ (L.getD (i + j + 1) []) ↑(S.getD j 0) < 0
```

Uses: [`PT4.HubN.evZ`](VERIFY.md#def-pt4-hubn-evz).

### File `CountingPolytopes/Remarks/ParameterCount.lean`

<a id="def-countingpolytopes-parametercount-realizations"></a>
**`CountingPolytopes.ParameterCount.Realizations`** (line 42). The realizations of the labelled type of `v`: the families `w` of points that are the vertices of a polytope with the same faces, with the same names of the vertices.

```lean
def CountingPolytopes.ParameterCount.Realizations : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Set (ι → Fin d → ℝ) :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦ {w : ι → Fin d → ℝ | PU6.IsPolytope w ∧ PU6.IsCombIso v w (Equiv.refl ι)}
```

Uses: [`PU6.IsCombIso`](VERIFY.md#def-pu6-iscombiso), [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope).

<a id="def-countingpolytopes-parametercount-images"></a>
**`CountingPolytopes.ParameterCount.Images`** (line 45). The images of `v` under the projective transformations that are admissible for `v`.

```lean
def CountingPolytopes.ParameterCount.Images : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Set (ι → Fin d → ℝ) :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦ {w : ι → Fin d → ℝ | PU6.IsProjIso v w (Equiv.refl ι)}
```

Uses: [`PU6.IsProjIso`](VERIFY.md#def-pu6-isprojiso).

<a id="def-countingpolytopes-parametercount-chart"></a>
**`CountingPolytopes.ParameterCount.chart`** (line 94). The matrix with the entry 1 at the place `p` and the entries `y` at the other places.

```lean
def CountingPolytopes.ParameterCount.chart : {n : ℕ} →
  (p : Fin n × Fin n) → ({ q : Fin n × Fin n // q ≠ p } → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
fun {n : ℕ} (p : Fin n × Fin n) (y : { q : Fin n × Fin n // q ≠ p } → ℝ) ↦
  Matrix.of fun (i j : Fin n) ↦ if h : (i, j) = p then 1 else y ⟨(i, j), h⟩
```

### File `CountingPolytopes/Remarks/PolynomialsR.lean`

<a id="def-countingpolytopes-sixprinted-r0a"></a>
**`CountingPolytopes.SixPrinted.R0a`** (line 31). The terms 1 to 40 of the printed polynomial `R_0`.

```lean
def CountingPolytopes.SixPrinted.R0a : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (x u P Y : ℝ) ↦
  2 * x ^ 5 * u ^ 2 - 5 * x ^ 4 * u ^ 3 + 4 * x ^ 3 * u ^ 4 - x ^ 2 * u ^ 5 - 4 * x ^ 5 * u + 4 * x ^ 4 * u ^ 2 +
                                                                      3 * x ^ 4 * u * P +
                                                                    x ^ 4 * u * Y +
                                                                  4 * x ^ 3 * u ^ 3 -
                                                                4 * x ^ 3 * u ^ 2 * P -
                                                              x ^ 3 * u ^ 2 * Y -
                                                            2 * x ^ 3 * u * P * Y -
                                                          5 * x ^ 2 * u ^ 4 +
                                                        x ^ 2 * u ^ 3 * P +
                                                      2 * x ^ 2 * u ^ 2 * P * Y +
                                                    x * u ^ 5 +
                                                  2 * x ^ 5 +
                                                3 * x ^ 4 * u -
                                              3 * x ^ 4 * P -
                                            x ^ 4 * Y -
                                          6 * x ^ 3 * u ^ 2 -
                                        3 * x ^ 3 * u * P +
                                      x ^ 3 * P ^ 2 +
                                    3 * x ^ 3 * P * Y -
                                  2 * x ^ 2 * u ^ 3 +
                                7 * x ^ 2 * u ^ 2 * P +
                              x ^ 2 * u ^ 2 * Y +
                            x ^ 2 * u * P * Y -
                          2 * x ^ 2 * P ^ 2 * Y -
                        x ^ 2 * P * Y ^ 2 +
                      3 * x * u ^ 4 -
                    2 * x * u ^ 3 * P -
                  2 * x * u ^ 2 * P * Y +
                x * P ^ 2 * Y ^ 2 -
              2 * x ^ 4 +
            4 * x ^ 3 * P +
          3 * x ^ 2 * u ^ 2 -
        2 * x ^ 2 * P ^ 2 -
      2 * x ^ 2 * P * Y -
    3 * x * u ^ 2 * P
```

<a id="def-countingpolytopes-sixprinted-r0b"></a>
**`CountingPolytopes.SixPrinted.R0b`** (line 34). The terms 41 to 45 of the printed polynomial `R_0`.

```lean
def CountingPolytopes.SixPrinted.R0b : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (x u P Y : ℝ) ↦ 2 * x * P ^ 2 * Y - u ^ 4 + u ^ 3 * P - x ^ 2 * P + x * P ^ 2
```

<a id="def-countingpolytopes-sixprinted-r0"></a>
**`CountingPolytopes.SixPrinted.R0`** (line 37). The printed polynomial `R_0`.

```lean
def CountingPolytopes.SixPrinted.R0 : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (x u P Y : ℝ) ↦ CountingPolytopes.SixPrinted.R0a x u P Y + CountingPolytopes.SixPrinted.R0b x u P Y
```

Uses: [`CountingPolytopes.SixPrinted.R0a`](#def-countingpolytopes-sixprinted-r0a), [`CountingPolytopes.SixPrinted.R0b`](#def-countingpolytopes-sixprinted-r0b).

<a id="def-countingpolytopes-sixprinted-r1a"></a>
**`CountingPolytopes.SixPrinted.R1a`** (line 40). The terms 1 to 40 of the printed polynomial `R_1`.

```lean
def CountingPolytopes.SixPrinted.R1a : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (x u P Y : ℝ) ↦
  x ^ 7 * u ^ 3 - 2 * x ^ 6 * u ^ 4 + x ^ 5 * u ^ 5 - 3 * x ^ 7 * u ^ 2 + 2 * x ^ 6 * u ^ 3 + 4 * x ^ 5 * u ^ 4 +
                                                                      x ^ 5 * u ^ 3 * P -
                                                                    3 * x ^ 4 * u ^ 5 -
                                                                  x ^ 4 * u ^ 4 * P +
                                                                x ^ 4 * u ^ 4 * Y -
                                                              x ^ 4 * u ^ 3 * P * Y -
                                                            x ^ 3 * u ^ 5 * Y +
                                                          x ^ 3 * u ^ 4 * P * Y +
                                                        3 * x ^ 7 * u +
                                                      3 * x ^ 6 * u ^ 2 -
                                                    x ^ 6 * u * P -
                                                  6 * x ^ 5 * u ^ 3 -
                                                x ^ 5 * u ^ 2 * P -
                                              x ^ 5 * u * P ^ 2 -
                                            x ^ 5 * u * P * Y -
                                          x ^ 4 * u ^ 4 -
                                        x ^ 4 * u ^ 3 * P -
                                      4 * x ^ 4 * u ^ 3 * Y +
                                    x ^ 4 * u ^ 2 * P ^ 2 +
                                  2 * x ^ 4 * u ^ 2 * P * Y +
                                2 * x ^ 4 * u * P ^ 2 * Y +
                              x ^ 4 * u * P * Y ^ 2 +
                            3 * x ^ 3 * u ^ 5 +
                          2 * x ^ 3 * u ^ 4 * P -
                        x ^ 3 * u ^ 4 * Y +
                      2 * x ^ 3 * u ^ 3 * P * Y -
                    2 * x ^ 3 * u ^ 2 * P ^ 2 * Y +
                  x ^ 3 * u ^ 2 * P * Y ^ 2 -
                x ^ 3 * u * P ^ 2 * Y ^ 2 +
              3 * x ^ 2 * u ^ 5 * Y -
            4 * x ^ 2 * u ^ 4 * P * Y +
          x ^ 2 * u ^ 3 * P ^ 2 * Y -
        x ^ 7 -
      4 * x ^ 6 * u +
    x ^ 6 * P
```

<a id="def-countingpolytopes-sixprinted-r1b"></a>
**`CountingPolytopes.SixPrinted.R1b`** (line 43). The terms 41 to 80 of the printed polynomial `R_1`.

```lean
def CountingPolytopes.SixPrinted.R1b : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (x u P Y : ℝ) ↦
  -x ^ 5 * u ^ 2 + 3 * x ^ 5 * u * P - x ^ 4 * u ^ 3 + 5 * x ^ 4 * u ^ 2 * P + 5 * x ^ 4 * u ^ 2 * Y +
                                                                        x ^ 4 * u * P ^ 2 -
                                                                      2 * x ^ 4 * u * P * Y -
                                                                    4 * x ^ 3 * u ^ 4 +
                                                                  4 * x ^ 3 * u ^ 3 * P +
                                                                8 * x ^ 3 * u ^ 3 * Y -
                                                              4 * x ^ 3 * u ^ 2 * P ^ 2 -
                                                            8 * x ^ 3 * u ^ 2 * P * Y -
                                                          x ^ 3 * u * P * Y ^ 2 -
                                                        x ^ 2 * u ^ 5 -
                                                      x ^ 2 * u ^ 4 * P -
                                                    2 * x ^ 2 * u ^ 3 * P * Y +
                                                  3 * x ^ 2 * u ^ 2 * P ^ 2 * Y -
                                                x ^ 2 * u ^ 2 * P * Y ^ 2 +
                                              x ^ 2 * u * P ^ 2 * Y ^ 2 -
                                            3 * x * u ^ 5 * Y +
                                          5 * x * u ^ 4 * P * Y -
                                        2 * x * u ^ 3 * P ^ 2 * Y +
                                      x ^ 6 +
                                    2 * x ^ 5 * u -
                                  2 * x ^ 5 * P +
                                6 * x ^ 4 * u ^ 2 -
                              7 * x ^ 4 * u * P -
                            2 * x ^ 4 * u * Y +
                          x ^ 4 * P ^ 2 +
                        2 * x ^ 4 * P * Y +
                      11 * x ^ 3 * u ^ 3 -
                    14 * x ^ 3 * u ^ 2 * P -
                  7 * x ^ 3 * u ^ 2 * Y +
                3 * x ^ 3 * u * P ^ 2 +
              7 * x ^ 3 * u * P * Y -
            2 * x ^ 3 * P ^ 2 * Y +
          6 * x ^ 2 * u ^ 4 -
        10 * x ^ 2 * u ^ 3 * P -
      7 * x ^ 2 * u ^ 3 * Y +
    6 * x ^ 2 * u ^ 2 * P ^ 2
```

<a id="def-countingpolytopes-sixprinted-r1c"></a>
**`CountingPolytopes.SixPrinted.R1c`** (line 46). The terms 81 to 120 of the printed polynomial `R_1`.

```lean
def CountingPolytopes.SixPrinted.R1c : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (x u P Y : ℝ) ↦
  10 * x ^ 2 * u ^ 2 * P * Y - 3 * x ^ 2 * u * P ^ 2 * Y - x * u ^ 4 * Y + 3 * x * u ^ 3 * P * Y -
                                                                          2 * x * u ^ 2 * P ^ 2 * Y +
                                                                        u ^ 5 * Y -
                                                                      2 * u ^ 4 * P * Y +
                                                                    u ^ 3 * P ^ 2 * Y -
                                                                  2 * x ^ 4 * u +
                                                                2 * x ^ 4 * P -
                                                              8 * x ^ 3 * u ^ 2 +
                                                            9 * x ^ 3 * u * P +
                                                          x ^ 3 * u * Y -
                                                        2 * x ^ 3 * P ^ 2 -
                                                      x ^ 3 * P * Y -
                                                    10 * x ^ 2 * u ^ 3 +
                                                  15 * x ^ 2 * u ^ 2 * P +
                                                3 * x ^ 2 * u ^ 2 * Y -
                                              5 * x ^ 2 * u * P ^ 2 -
                                            4 * x ^ 2 * u * P * Y +
                                          x ^ 2 * P ^ 2 * Y -
                                        4 * x * u ^ 4 +
                                      8 * x * u ^ 3 * P +
                                    3 * x * u ^ 3 * Y -
                                  4 * x * u ^ 2 * P ^ 2 -
                                5 * x * u ^ 2 * P * Y +
                              2 * x * u * P ^ 2 * Y +
                            u ^ 4 * Y -
                          2 * u ^ 3 * P * Y +
                        u ^ 2 * P ^ 2 * Y +
                      x ^ 3 * u -
                    x ^ 3 * P +
                  3 * x ^ 2 * u ^ 2 -
                4 * x ^ 2 * u * P +
              x ^ 2 * P ^ 2 +
            3 * x * u ^ 3 -
          5 * x * u ^ 2 * P +
        2 * x * u * P ^ 2 +
      u ^ 4 -
    2 * u ^ 3 * P
```

<a id="def-countingpolytopes-sixprinted-r1d"></a>
**`CountingPolytopes.SixPrinted.R1d`** (line 49). The terms 121 to 121 of the printed polynomial `R_1`.

```lean
def CountingPolytopes.SixPrinted.R1d : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (x u P Y : ℝ) ↦ u ^ 2 * P ^ 2
```

<a id="def-countingpolytopes-sixprinted-r1"></a>
**`CountingPolytopes.SixPrinted.R1`** (line 52). The printed polynomial `R_1`.

```lean
def CountingPolytopes.SixPrinted.R1 : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (x u P Y : ℝ) ↦
  CountingPolytopes.SixPrinted.R1a x u P Y + CountingPolytopes.SixPrinted.R1b x u P Y +
      CountingPolytopes.SixPrinted.R1c x u P Y +
    CountingPolytopes.SixPrinted.R1d x u P Y
```

Uses: [`CountingPolytopes.SixPrinted.R1c`](#def-countingpolytopes-sixprinted-r1c), [`CountingPolytopes.SixPrinted.R1b`](#def-countingpolytopes-sixprinted-r1b), [`CountingPolytopes.SixPrinted.R1d`](#def-countingpolytopes-sixprinted-r1d), [`CountingPolytopes.SixPrinted.R1a`](#def-countingpolytopes-sixprinted-r1a).

<a id="def-countingpolytopes-sixprinted-r2a"></a>
**`CountingPolytopes.SixPrinted.R2a`** (line 55). The terms 1 to 40 of the printed polynomial `R_2`.

```lean
def CountingPolytopes.SixPrinted.R2a : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (x u P Y : ℝ) ↦
  x ^ 7 * u ^ 3 - 3 * x ^ 6 * u ^ 4 + 3 * x ^ 5 * u ^ 5 - x ^ 4 * u ^ 6 - 2 * x ^ 7 * u ^ 2 + 3 * x ^ 6 * u ^ 3 +
                                                                      2 * x ^ 6 * u ^ 2 * P +
                                                                    2 * x ^ 5 * u ^ 4 -
                                                                  4 * x ^ 5 * u ^ 3 * P -
                                                                x ^ 5 * u ^ 2 * P * Y -
                                                              5 * x ^ 4 * u ^ 5 +
                                                            2 * x ^ 4 * u ^ 4 * P +
                                                          x ^ 4 * u ^ 4 * Y +
                                                        x ^ 4 * u ^ 3 * P * Y +
                                                      2 * x ^ 3 * u ^ 6 -
                                                    2 * x ^ 3 * u ^ 5 * Y +
                                                  x ^ 3 * u ^ 4 * P * Y +
                                                x ^ 2 * u ^ 6 * Y -
                                              x ^ 2 * u ^ 5 * P * Y +
                                            x ^ 7 * u +
                                          x ^ 6 * u ^ 2 -
                                        3 * x ^ 6 * u * P -
                                      4 * x ^ 5 * u ^ 3 -
                                    x ^ 5 * u ^ 2 * P +
                                  2 * x ^ 5 * u * P ^ 2 +
                                3 * x ^ 5 * u * P * Y +
                              2 * x ^ 4 * u ^ 4 +
                            7 * x ^ 4 * u ^ 3 * P -
                          3 * x ^ 4 * u ^ 3 * Y -
                        2 * x ^ 4 * u ^ 2 * P ^ 2 +
                      x ^ 4 * u ^ 2 * P * Y -
                    3 * x ^ 4 * u * P ^ 2 * Y -
                  x ^ 4 * u * P * Y ^ 2 +
                x ^ 3 * u ^ 5 -
              3 * x ^ 3 * u ^ 4 * P +
            2 * x ^ 3 * u ^ 4 * Y -
          3 * x ^ 3 * u ^ 3 * P * Y +
        2 * x ^ 3 * u ^ 2 * P ^ 2 * Y +
      x ^ 3 * u ^ 2 * P * Y ^ 2 +
    x ^ 3 * u * P ^ 2 * Y ^ 2
```

<a id="def-countingpolytopes-sixprinted-r2b"></a>
**`CountingPolytopes.SixPrinted.R2b`** (line 58). The terms 41 to 80 of the printed polynomial `R_2`.

```lean
def CountingPolytopes.SixPrinted.R2b : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (x u P Y : ℝ) ↦
  -x ^ 2 * u ^ 6 + 3 * x ^ 2 * u ^ 5 * Y - 4 * x ^ 2 * u ^ 4 * P * Y + 2 * x ^ 2 * u ^ 3 * P ^ 2 * Y -
                                                                          x ^ 2 * u ^ 2 * P ^ 2 * Y ^ 2 -
                                                                        2 * x * u ^ 6 * Y +
                                                                      3 * x * u ^ 5 * P * Y -
                                                                    x * u ^ 4 * P ^ 2 * Y -
                                                                  x ^ 6 * u +
                                                                x ^ 6 * P +
                                                              7 * x ^ 5 * u * P -
                                                            2 * x ^ 5 * P ^ 2 -
                                                          3 * x ^ 5 * P * Y -
                                                        2 * x ^ 4 * u ^ 3 +
                                                      2 * x ^ 4 * u ^ 2 * Y -
                                                    6 * x ^ 4 * u * P ^ 2 -
                                                  7 * x ^ 4 * u * P * Y +
                                                x ^ 4 * P ^ 3 +
                                              6 * x ^ 4 * P ^ 2 * Y +
                                            2 * x ^ 4 * P * Y ^ 2 -
                                          4 * x ^ 3 * u ^ 3 * P +
                                        2 * x ^ 3 * u ^ 3 * Y +
                                      4 * x ^ 3 * u ^ 2 * P ^ 2 +
                                    6 * x ^ 3 * u * P ^ 2 * Y +
                                  x ^ 3 * u * P * Y ^ 2 -
                                3 * x ^ 3 * P ^ 3 * Y -
                              4 * x ^ 3 * P ^ 2 * Y ^ 2 +
                            3 * x ^ 2 * u ^ 5 -
                          2 * x ^ 2 * u ^ 4 * P -
                        3 * x ^ 2 * u ^ 4 * Y +
                      x ^ 2 * u ^ 3 * P ^ 2 +
                    4 * x ^ 2 * u ^ 3 * P * Y -
                  5 * x ^ 2 * u ^ 2 * P ^ 2 * Y -
                x ^ 2 * u ^ 2 * P * Y ^ 2 +
              x ^ 2 * u * P ^ 3 * Y +
            2 * x ^ 2 * P ^ 3 * Y ^ 2 -
          2 * x * u ^ 5 * Y +
        4 * x * u ^ 4 * P * Y -
      2 * x * u ^ 3 * P ^ 2 * Y +
    x * u ^ 2 * P ^ 2 * Y ^ 2
```

<a id="def-countingpolytopes-sixprinted-r2c"></a>
**`CountingPolytopes.SixPrinted.R2c`** (line 61). The terms 81 to 120 of the printed polynomial `R_2`.

```lean
def CountingPolytopes.SixPrinted.R2c : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (x u P Y : ℝ) ↦
  -x * u * P ^ 3 * Y ^ 2 + u ^ 6 * Y - 2 * u ^ 5 * P * Y + u ^ 4 * P ^ 2 * Y - 3 * x ^ 5 * P + 2 * x ^ 4 * u ^ 2 -
                                                                      7 * x ^ 4 * u * P +
                                                                    6 * x ^ 4 * P ^ 2 +
                                                                  5 * x ^ 4 * P * Y +
                                                                3 * x ^ 3 * u ^ 3 -
                                                              3 * x ^ 3 * u ^ 2 * P -
                                                            x ^ 3 * u ^ 2 * Y +
                                                          7 * x ^ 3 * u * P ^ 2 +
                                                        5 * x ^ 3 * u * P * Y -
                                                      3 * x ^ 3 * P ^ 3 -
                                                    10 * x ^ 3 * P ^ 2 * Y -
                                                  x ^ 3 * P * Y ^ 2 -
                                                2 * x ^ 2 * u ^ 4 +
                                              2 * x ^ 2 * u ^ 3 * P -
                                            x ^ 2 * u ^ 3 * Y -
                                          2 * x ^ 2 * u ^ 2 * P ^ 2 +
                                        x ^ 2 * u ^ 2 * P * Y -
                                      4 * x ^ 2 * u * P ^ 2 * Y -
                                    x ^ 2 * u * P * Y ^ 2 +
                                  5 * x ^ 2 * P ^ 3 * Y +
                                2 * x ^ 2 * P ^ 2 * Y ^ 2 -
                              3 * x * u ^ 5 +
                            5 * x * u ^ 4 * P +
                          x * u ^ 4 * Y -
                        2 * x * u ^ 3 * P ^ 2 -
                      x * u ^ 3 * P * Y +
                    x * u ^ 2 * P ^ 2 * Y -
                  x * u * P ^ 3 * Y +
                x * u * P ^ 2 * Y ^ 2 -
              x * P ^ 3 * Y ^ 2 +
            u ^ 5 * Y -
          2 * u ^ 4 * P * Y +
        u ^ 3 * P ^ 2 * Y +
      3 * x ^ 4 * P -
    x ^ 3 * u ^ 2
```

<a id="def-countingpolytopes-sixprinted-r2d"></a>
**`CountingPolytopes.SixPrinted.R2d`** (line 64). The terms 121 to 141 of the printed polynomial `R_2`.

```lean
def CountingPolytopes.SixPrinted.R2d : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (x u P Y : ℝ) ↦
  4 * x ^ 3 * u * P - 6 * x ^ 3 * P ^ 2 - 2 * x ^ 3 * P * Y - x ^ 2 * u ^ 3 + 2 * x ^ 2 * u ^ 2 * P -
                                  4 * x ^ 2 * u * P ^ 2 -
                                2 * x ^ 2 * u * P * Y +
                              3 * x ^ 2 * P ^ 3 +
                            4 * x ^ 2 * P ^ 2 * Y +
                          x * u ^ 4 -
                        x * u ^ 3 * P +
                      2 * x * u * P ^ 2 * Y -
                    2 * x * P ^ 3 * Y +
                  u ^ 5 -
                2 * u ^ 4 * P +
              u ^ 3 * P ^ 2 -
            x ^ 3 * P -
          x ^ 2 * u * P +
        2 * x ^ 2 * P ^ 2 +
      x * u * P ^ 2 -
    x * P ^ 3
```

<a id="def-countingpolytopes-sixprinted-r2"></a>
**`CountingPolytopes.SixPrinted.R2`** (line 67). The printed polynomial `R_2`.

```lean
def CountingPolytopes.SixPrinted.R2 : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (x u P Y : ℝ) ↦
  CountingPolytopes.SixPrinted.R2a x u P Y + CountingPolytopes.SixPrinted.R2b x u P Y +
      CountingPolytopes.SixPrinted.R2c x u P Y +
    CountingPolytopes.SixPrinted.R2d x u P Y
```

Uses: [`CountingPolytopes.SixPrinted.R2a`](#def-countingpolytopes-sixprinted-r2a), [`CountingPolytopes.SixPrinted.R2b`](#def-countingpolytopes-sixprinted-r2b), [`CountingPolytopes.SixPrinted.R2d`](#def-countingpolytopes-sixprinted-r2d), [`CountingPolytopes.SixPrinted.R2c`](#def-countingpolytopes-sixprinted-r2c).

<a id="def-countingpolytopes-sixprinted-r3a"></a>
**`CountingPolytopes.SixPrinted.R3a`** (line 70). The terms 1 to 40 of the printed polynomial `R_3`.

```lean
def CountingPolytopes.SixPrinted.R3a : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (x u P Y : ℝ) ↦
  x ^ 6 * u ^ 3 * P - 3 * x ^ 5 * u ^ 4 * P + 3 * x ^ 4 * u ^ 5 * P - x ^ 3 * u ^ 6 * P - 3 * x ^ 6 * u ^ 2 * P -
                                                                        x ^ 6 * u ^ 2 * Y +
                                                                      4 * x ^ 5 * u ^ 3 * P +
                                                                    2 * x ^ 5 * u ^ 3 * Y +
                                                                  3 * x ^ 5 * u ^ 2 * P ^ 2 +
                                                                3 * x ^ 5 * u ^ 2 * P * Y +
                                                              4 * x ^ 4 * u ^ 4 * P -
                                                            6 * x ^ 4 * u ^ 3 * P ^ 2 -
                                                          7 * x ^ 4 * u ^ 3 * P * Y -
                                                        3 * x ^ 4 * u ^ 2 * P ^ 2 * Y -
                                                      8 * x ^ 3 * u ^ 5 * P -
                                                    2 * x ^ 3 * u ^ 5 * Y +
                                                  3 * x ^ 3 * u ^ 4 * P ^ 2 +
                                                5 * x ^ 3 * u ^ 4 * P * Y +
                                              6 * x ^ 3 * u ^ 3 * P ^ 2 * Y +
                                            3 * x ^ 2 * u ^ 6 * P +
                                          x ^ 2 * u ^ 6 * Y -
                                        x ^ 2 * u ^ 5 * P * Y -
                                      3 * x ^ 2 * u ^ 4 * P ^ 2 * Y +
                                    3 * x ^ 6 * u * P +
                                  2 * x ^ 6 * u * Y +
                                3 * x ^ 5 * u ^ 2 * P -
                              2 * x ^ 5 * u ^ 2 * Y -
                            6 * x ^ 5 * u * P ^ 2 -
                          7 * x ^ 5 * u * P * Y -
                        13 * x ^ 4 * u ^ 3 * P -
                      4 * x ^ 4 * u ^ 3 * Y -
                    x ^ 4 * u ^ 2 * P ^ 2 +
                  8 * x ^ 4 * u ^ 2 * P * Y +
                3 * x ^ 4 * u * P ^ 3 +
              11 * x ^ 4 * u * P ^ 2 * Y +
            x ^ 4 * u * P * Y ^ 2 +
          3 * x ^ 3 * u ^ 4 * P +
        4 * x ^ 3 * u ^ 4 * Y +
      16 * x ^ 3 * u ^ 3 * P ^ 2 +
    6 * x ^ 3 * u ^ 3 * P * Y
```

<a id="def-countingpolytopes-sixprinted-r3b"></a>
**`CountingPolytopes.SixPrinted.R3b`** (line 73). The terms 41 to 80 of the printed polynomial `R_3`.

```lean
def CountingPolytopes.SixPrinted.R3b : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (x u P Y : ℝ) ↦
  -3 * x ^ 3 * u ^ 2 * P ^ 3 - 9 * x ^ 3 * u ^ 2 * P ^ 2 * Y - x ^ 3 * u ^ 2 * P * Y ^ 2 - 6 * x ^ 3 * u * P ^ 3 * Y -
                                                                          4 * x ^ 3 * u * P ^ 2 * Y ^ 2 +
                                                                        7 * x ^ 2 * u ^ 5 * P +
                                                                      2 * x ^ 2 * u ^ 5 * Y -
                                                                    9 * x ^ 2 * u ^ 4 * P ^ 2 -
                                                                  10 * x ^ 2 * u ^ 4 * P * Y -
                                                                7 * x ^ 2 * u ^ 3 * P ^ 2 * Y +
                                                              6 * x ^ 2 * u ^ 2 * P ^ 3 * Y +
                                                            4 * x ^ 2 * u ^ 2 * P ^ 2 * Y ^ 2 +
                                                          3 * x ^ 2 * u * P ^ 3 * Y ^ 2 -
                                                        3 * x * u ^ 6 * P -
                                                      2 * x * u ^ 6 * Y +
                                                    3 * x * u ^ 5 * P * Y +
                                                  5 * x * u ^ 4 * P ^ 2 * Y -
                                                3 * x * u ^ 2 * P ^ 3 * Y ^ 2 -
                                              x ^ 6 * P -
                                            x ^ 6 * Y -
                                          6 * x ^ 5 * u * P +
                                        3 * x ^ 5 * P ^ 2 +
                                      4 * x ^ 5 * P * Y +
                                    4 * x ^ 4 * u ^ 2 * P +
                                  3 * x ^ 4 * u ^ 2 * Y +
                                14 * x ^ 4 * u * P ^ 2 +
                              2 * x ^ 4 * u * P * Y -
                            3 * x ^ 4 * P ^ 3 -
                          8 * x ^ 4 * P ^ 2 * Y -
                        x ^ 4 * P * Y ^ 2 +
                      10 * x ^ 3 * u ^ 3 * P -
                    11 * x ^ 3 * u ^ 2 * P ^ 2 -
                  10 * x ^ 3 * u ^ 2 * P * Y -
                8 * x ^ 3 * u * P ^ 3 -
              12 * x ^ 3 * u * P ^ 2 * Y +
            x ^ 3 * P ^ 4 +
          8 * x ^ 3 * P ^ 3 * Y +
        5 * x ^ 3 * P ^ 2 * Y ^ 2 -
      6 * x ^ 2 * u ^ 4 * P -
    3 * x ^ 2 * u ^ 4 * Y
```

<a id="def-countingpolytopes-sixprinted-r3c"></a>
**`CountingPolytopes.SixPrinted.R3c`** (line 76). The terms 81 to 120 of the printed polynomial `R_3`.

```lean
def CountingPolytopes.SixPrinted.R3c : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (x u P Y : ℝ) ↦
  -14 * x ^ 2 * u ^ 3 * P ^ 2 + 2 * x ^ 2 * u ^ 3 * P * Y + 9 * x ^ 2 * u ^ 2 * P ^ 3 + 17 * x ^ 2 * u ^ 2 * P ^ 2 * Y +
                                                                          x ^ 2 * u ^ 2 * P * Y ^ 2 +
                                                                        10 * x ^ 2 * u * P ^ 3 * Y +
                                                                      2 * x ^ 2 * u * P ^ 2 * Y ^ 2 -
                                                                    3 * x ^ 2 * P ^ 4 * Y -
                                                                  7 * x ^ 2 * P ^ 3 * Y ^ 2 -
                                                                x ^ 2 * P ^ 2 * Y ^ 3 -
                                                              2 * x * u ^ 5 * P +
                                                            9 * x * u ^ 4 * P ^ 2 +
                                                          4 * x * u ^ 4 * P * Y +
                                                        2 * x * u ^ 3 * P ^ 2 * Y -
                                                      12 * x * u ^ 2 * P ^ 3 * Y -
                                                    4 * x * u ^ 2 * P ^ 2 * Y ^ 2 -
                                                  2 * x * u * P ^ 3 * Y ^ 2 +
                                                3 * x * P ^ 4 * Y ^ 2 +
                                              2 * x * P ^ 3 * Y ^ 3 +
                                            u ^ 6 * P +
                                          u ^ 6 * Y -
                                        2 * u ^ 5 * P * Y -
                                      2 * u ^ 4 * P ^ 2 * Y +
                                    3 * u ^ 2 * P ^ 3 * Y ^ 2 -
                                  P ^ 4 * Y ^ 3 +
                                2 * x ^ 5 * P +
                              3 * x ^ 4 * u * P -
                            7 * x ^ 4 * P ^ 2 -
                          2 * x ^ 4 * P * Y -
                        5 * x ^ 3 * u ^ 2 * P -
                      10 * x ^ 3 * u * P ^ 2 +
                    8 * x ^ 3 * P ^ 3 +
                  10 * x ^ 3 * P ^ 2 * Y -
                2 * x ^ 2 * u ^ 3 * P +
              13 * x ^ 2 * u ^ 2 * P ^ 2 +
            2 * x ^ 2 * u ^ 2 * P * Y +
          7 * x ^ 2 * u * P ^ 3 +
        4 * x ^ 2 * u * P ^ 2 * Y -
      3 * x ^ 2 * P ^ 4 -
    14 * x ^ 2 * P ^ 3 * Y
```

<a id="def-countingpolytopes-sixprinted-r3d"></a>
**`CountingPolytopes.SixPrinted.R3d`** (line 79). The terms 121 to 146 of the printed polynomial `R_3`.

```lean
def CountingPolytopes.SixPrinted.R3d : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (x u P Y : ℝ) ↦
  -3 * x ^ 2 * P ^ 2 * Y ^ 2 + 2 * x * u ^ 4 * P + 4 * x * u ^ 3 * P ^ 2 - 9 * x * u ^ 2 * P ^ 3 -
                                              8 * x * u ^ 2 * P ^ 2 * Y -
                                            4 * x * u * P ^ 3 * Y +
                                          6 * x * P ^ 4 * Y +
                                        6 * x * P ^ 3 * Y ^ 2 -
                                      3 * u ^ 4 * P ^ 2 +
                                    6 * u ^ 2 * P ^ 3 * Y -
                                  3 * P ^ 4 * Y ^ 2 -
                                x ^ 4 * P +
                              5 * x ^ 3 * P ^ 2 +
                            x ^ 2 * u ^ 2 * P +
                          2 * x ^ 2 * u * P ^ 2 -
                        7 * x ^ 2 * P ^ 3 -
                      3 * x ^ 2 * P ^ 2 * Y -
                    4 * x * u ^ 2 * P ^ 2 -
                  2 * x * u * P ^ 3 +
                3 * x * P ^ 4 +
              6 * x * P ^ 3 * Y +
            3 * u ^ 2 * P ^ 3 -
          3 * P ^ 4 * Y -
        x ^ 2 * P ^ 2 +
      2 * x * P ^ 3 -
    P ^ 4
```

<a id="def-countingpolytopes-sixprinted-r3"></a>
**`CountingPolytopes.SixPrinted.R3`** (line 82). The printed polynomial `R_3`.

```lean
def CountingPolytopes.SixPrinted.R3 : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (x u P Y : ℝ) ↦
  CountingPolytopes.SixPrinted.R3a x u P Y + CountingPolytopes.SixPrinted.R3b x u P Y +
      CountingPolytopes.SixPrinted.R3c x u P Y +
    CountingPolytopes.SixPrinted.R3d x u P Y
```

Uses: [`CountingPolytopes.SixPrinted.R3c`](#def-countingpolytopes-sixprinted-r3c), [`CountingPolytopes.SixPrinted.R3b`](#def-countingpolytopes-sixprinted-r3b), [`CountingPolytopes.SixPrinted.R3d`](#def-countingpolytopes-sixprinted-r3d), [`CountingPolytopes.SixPrinted.R3a`](#def-countingpolytopes-sixprinted-r3a).

### File `CountingPolytopes/Remarks/ProductDual.lean`

<a id="def-countingpolytopes-productdual-dsum"></a>
**`CountingPolytopes.ProductDual.dsum`** (line 38). The vertex vectors of the direct sum: the vectors `D o` of a simplex of dimension `a` and the vectors `F p` of a simplex of dimension `b`, in the dual space.

```lean
def CountingPolytopes.ProductDual.dsum : (a b : ℕ) →
  Option (Fin a) ⊕ Option (Fin b) → Module.Dual ℝ (CountingPolytopes.SimplexExcess.Sp a b) :=
fun (a b : ℕ) ↦ Sum.elim (CountingPolytopes.SimplexExcess.D a b) (CountingPolytopes.SimplexExcess.F a b)
```

Uses: [`CountingPolytopes.SimplexExcess.D`](#def-countingpolytopes-simplexexcess-d), [`CountingPolytopes.SimplexExcess.Sp`](#def-countingpolytopes-simplexexcess-sp), [`CountingPolytopes.SimplexExcess.F`](#def-countingpolytopes-simplexexcess-f).

### File `CountingPolytopes/Remarks/PropertySign.lean`

<a id="def-countingpolytopes-propertysign-hass"></a>
**`CountingPolytopes.PropertySign.HasS`** (line 32). **Property (S)** with `m` positive terms.

```lean
def CountingPolytopes.PropertySign.HasS : Polynomial ℝ → ℕ → Prop :=
fun (p : Polynomial ℝ) (m : ℕ) ↦ 1 ≤ m ∧ (∀ i < m, 0 < p.coeff i) ∧ ∀ (i : ℕ), m ≤ i → p.coeff i ≤ 0
```

### File `CountingPolytopes/Remarks/RuleOfFour.lean`

<a id="def-countingpolytopes-sixprinted-prod4"></a>
**`CountingPolytopes.SixPrinted.prod4`** (line 86). The product of the rule of four.

```lean
def CountingPolytopes.SixPrinted.prod4 : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (v f w f' : ℕ) (x u P Y : ℝ) ↦
  CountingPolytopes.SixPrinted.val f v x u P Y * CountingPolytopes.SixPrinted.val f w x u P Y *
      CountingPolytopes.SixPrinted.val f' w x u P Y *
    CountingPolytopes.SixPrinted.val f' v x u P Y
```

Uses: [`CountingPolytopes.SixPrinted.val`](#def-countingpolytopes-sixprinted-val).

<a id="def-countingpolytopes-sixprinted-lines"></a>
**`CountingPolytopes.SixPrinted.lines`** (line 89). The twelve lines `v, F, w, F'` of Table 9.2.

```lean
def CountingPolytopes.SixPrinted.lines : List (ℕ × ℕ × ℕ × ℕ) :=
[(1, 4, 7, 7), (1, 2, 7, 7), (0, 3, 14, 14), (0, 11, 3, 14), (1, 4, 10, 14), (0, 7, 1, 13), (1, 5, 14, 14),
  (3, 10, 10, 14), (3, 10, 8, 17), (14, 0, 16, 3), (0, 3, 16, 10), (0, 10, 3, 20)]
```

### File `CountingPolytopes/Remarks/SecondConstruction.lean`

<a id="def-countingpolytopes-secondconstruction-cone"></a>
**`CountingPolytopes.SecondConstruction.Cone`** (line 37). The nonnegative combinations of the vectors `v`.

```lean
def CountingPolytopes.SecondConstruction.Cone : {I E : Type} →
  [Fintype I] → [inst : AddCommGroup E] → [_root_.Module ℝ E] → (I → E) → Set E :=
fun {I E : Type} [Fintype I] [AddCommGroup E] [_root_.Module ℝ E] (v : I → E) ↦
  {p : E | ∃ (c : I → ℝ), (∀ (i : I), 0 ≤ c i) ∧ p = ∑ i : I, c i • v i}
```

<a id="def-countingpolytopes-secondconstruction-prism"></a>
**`CountingPolytopes.SecondConstruction.prism`** (line 40). The prism over the simplex of dimension `a - 1`: the vertex vectors `(e_i, 0)` and `(e_i, 1)`; the homogenizing form is `∑ x_i`.

```lean
def CountingPolytopes.SecondConstruction.prism : (a : ℕ) → Fin a × Bool → (Fin a → ℝ) × ℝ :=
fun (a : ℕ) (p : Fin a × Bool) ↦ (Pi.single p.1 1, if p.2 = true then 1 else 0)
```

<a id="def-countingpolytopes-secondconstruction-prismform"></a>
**`CountingPolytopes.SecondConstruction.prismForm`** (line 43). The forms `x_i`, the form `t` of the base `t = 0`, and the form `∑ x_i - t` of the other base.

```lean
def CountingPolytopes.SecondConstruction.prismForm : (a : ℕ) → Fin a ⊕ Bool → Module.Dual ℝ ((Fin a → ℝ) × ℝ) :=
fun (a : ℕ) (x : Fin a ⊕ Bool) ↦
  match x with
  | Sum.inl i => LinearMap.proj i ∘ₗ LinearMap.fst ℝ (Fin a → ℝ) ℝ
  | Sum.inr false => LinearMap.snd ℝ (Fin a → ℝ) ℝ
  | Sum.inr true => ∑ i : Fin a, LinearMap.proj i ∘ₗ LinearMap.fst ℝ (Fin a → ℝ) ℝ - LinearMap.snd ℝ (Fin a → ℝ) ℝ
```

<a id="def-countingpolytopes-secondconstruction-in1"></a>
**`CountingPolytopes.SecondConstruction.in1`** (line 49). The first copy: a form in `(x, t)` as a form in `(x, y, t)`.

```lean
def CountingPolytopes.SecondConstruction.in1 : (a b : ℕ) →
  Module.Dual ℝ ((Fin a → ℝ) × ℝ) →ₗ[ℝ] Module.Dual ℝ (CountingPolytopes.SimplexExcess.Sp a b) :=
fun (a b : ℕ) ↦
  Module.Dual.transpose
    ((LinearMap.fst ℝ (Fin a → ℝ) ((Fin b → ℝ) × ℝ)).prod
      (LinearMap.snd ℝ (Fin b → ℝ) ℝ ∘ₗ LinearMap.snd ℝ (Fin a → ℝ) ((Fin b → ℝ) × ℝ)))
```

Uses: [`CountingPolytopes.SimplexExcess.Sp`](#def-countingpolytopes-simplexexcess-sp).

<a id="def-countingpolytopes-secondconstruction-in2"></a>
**`CountingPolytopes.SecondConstruction.in2`** (line 52). The second copy: a form in `(y, t)` as a form in `(x, y, t)`.

```lean
def CountingPolytopes.SecondConstruction.in2 : (a b : ℕ) →
  Module.Dual ℝ ((Fin b → ℝ) × ℝ) →ₗ[ℝ] Module.Dual ℝ (CountingPolytopes.SimplexExcess.Sp a b) :=
fun (a b : ℕ) ↦ Module.Dual.transpose (LinearMap.snd ℝ (Fin a → ℝ) ((Fin b → ℝ) × ℝ))
```

Uses: [`CountingPolytopes.SimplexExcess.Sp`](#def-countingpolytopes-simplexexcess-sp).

<a id="def-countingpolytopes-secondconstruction-vsum"></a>
**`CountingPolytopes.SecondConstruction.vsum`** (line 58). The vertices of the vertex sum: those of the two duals of prisms, in the two copies.

```lean
def CountingPolytopes.SecondConstruction.vsum : (a b : ℕ) →
  (Fin a ⊕ Bool) ⊕ Fin b ⊕ Bool → Module.Dual ℝ (CountingPolytopes.SimplexExcess.Sp a b) :=
fun (a b : ℕ) ↦
  Sum.elim
    (fun (f : Fin a ⊕ Bool) ↦
      (CountingPolytopes.SecondConstruction.in1 a b) (CountingPolytopes.SecondConstruction.prismForm a f))
    fun (f : Fin b ⊕ Bool) ↦
    (CountingPolytopes.SecondConstruction.in2 a b) (CountingPolytopes.SecondConstruction.prismForm b f)
```

Uses: [`CountingPolytopes.SecondConstruction.in2`](#def-countingpolytopes-secondconstruction-in2), [`CountingPolytopes.SecondConstruction.prismForm`](#def-countingpolytopes-secondconstruction-prismform), [`CountingPolytopes.SimplexExcess.Sp`](#def-countingpolytopes-simplexexcess-sp), [`CountingPolytopes.SecondConstruction.in1`](#def-countingpolytopes-secondconstruction-in1).

### File `CountingPolytopes/Remarks/SimplexExcess.lean`

<a id="def-countingpolytopes-simplexexcess-hasexcess"></a>
**`CountingPolytopes.SimplexExcess.HasExcess`** (line 59). There is a projectively unique `d`-polytope with `d + 1 + e` vertices, that is, with the excess `e`.

```lean
def CountingPolytopes.SimplexExcess.HasExcess : ℕ → ℕ → Prop :=
fun (d e : ℕ) ↦ ∃ (v : Fin (d + 1 + e) → Fin d → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

Uses: [`PU6.ProjectivelyUnique`](VERIFY.md#def-pu6-projectivelyunique), [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope).

<a id="def-countingpolytopes-simplexexcess-sp"></a>
**`CountingPolytopes.SimplexExcess.Sp`** (line 62). The space of the vertex vectors in dimension `a + b`.

```lean
@[reducible] def CountingPolytopes.SimplexExcess.Sp : ℕ → ℕ → Type :=
fun (a b : ℕ) ↦ (Fin a → ℝ) × (Fin b → ℝ) × ℝ
```

<a id="def-countingpolytopes-simplexexcess-x"></a>
**`CountingPolytopes.SimplexExcess.X`** (line 83). The coordinate `x_i`.

```lean
def CountingPolytopes.SimplexExcess.X : (a b : ℕ) → Fin a → Module.Dual ℝ (CountingPolytopes.SimplexExcess.Sp a b) :=
fun (a b : ℕ) (i : Fin a) ↦ LinearMap.proj i ∘ₗ LinearMap.fst ℝ (Fin a → ℝ) ((Fin b → ℝ) × ℝ)
```

Uses: [`CountingPolytopes.SimplexExcess.Sp`](#def-countingpolytopes-simplexexcess-sp).

<a id="def-countingpolytopes-simplexexcess-y"></a>
**`CountingPolytopes.SimplexExcess.Y`** (line 85). The coordinate `y_j`.

```lean
def CountingPolytopes.SimplexExcess.Y : (a b : ℕ) → Fin b → Module.Dual ℝ (CountingPolytopes.SimplexExcess.Sp a b) :=
fun (a b : ℕ) (j : Fin b) ↦
  LinearMap.proj j ∘ₗ LinearMap.fst ℝ (Fin b → ℝ) ℝ ∘ₗ LinearMap.snd ℝ (Fin a → ℝ) ((Fin b → ℝ) × ℝ)
```

Uses: [`CountingPolytopes.SimplexExcess.Sp`](#def-countingpolytopes-simplexexcess-sp).

<a id="def-countingpolytopes-simplexexcess-t"></a>
**`CountingPolytopes.SimplexExcess.T`** (line 87). The last coordinate.

```lean
def CountingPolytopes.SimplexExcess.T : (a b : ℕ) → Module.Dual ℝ (CountingPolytopes.SimplexExcess.Sp a b) :=
fun (a b : ℕ) ↦ LinearMap.snd ℝ (Fin b → ℝ) ℝ ∘ₗ LinearMap.snd ℝ (Fin a → ℝ) ((Fin b → ℝ) × ℝ)
```

Uses: [`CountingPolytopes.SimplexExcess.Sp`](#def-countingpolytopes-simplexexcess-sp).

<a id="def-countingpolytopes-simplexexcess-simplex"></a>
**`CountingPolytopes.SimplexExcess.simplex`** (line 108). The vertices of the simplex of dimension `a`: the origin and the unit vectors.

```lean
def CountingPolytopes.SimplexExcess.simplex : (a : ℕ) → Option (Fin a) → Fin a → ℝ :=
fun (a : ℕ) (x : Option (Fin a)) ↦
  match (motive := Option (Fin a) → Fin a → ℝ) x with
  | none => 0
  | some i => Pi.single i 1
```

<a id="def-countingpolytopes-simplexexcess-product"></a>
**`CountingPolytopes.SimplexExcess.product`** (line 113). The vertex vectors of the product of the simplices of dimensions `a` and `b`.

```lean
def CountingPolytopes.SimplexExcess.product : (a b : ℕ) →
  Option (Fin a) × Option (Fin b) → CountingPolytopes.SimplexExcess.Sp a b :=
fun (a b : ℕ) (p : Option (Fin a) × Option (Fin b)) ↦
  (CountingPolytopes.SimplexExcess.simplex a p.1, CountingPolytopes.SimplexExcess.simplex b p.2, 1)
```

Uses: [`CountingPolytopes.SimplexExcess.Sp`](#def-countingpolytopes-simplexexcess-sp), [`CountingPolytopes.SimplexExcess.simplex`](#def-countingpolytopes-simplexexcess-simplex).

<a id="def-countingpolytopes-simplexexcess-d"></a>
**`CountingPolytopes.SimplexExcess.D`** (line 116). The form of the facet opposite to the vertex `o` of the first simplex.

```lean
def CountingPolytopes.SimplexExcess.D : (a b : ℕ) →
  Option (Fin a) → Module.Dual ℝ (CountingPolytopes.SimplexExcess.Sp a b) :=
fun (a b : ℕ) (x : Option (Fin a)) ↦
  match x with
  | none => CountingPolytopes.SimplexExcess.T a b - ∑ i : Fin a, CountingPolytopes.SimplexExcess.X a b i
  | some i => CountingPolytopes.SimplexExcess.X a b i
```

Uses: [`CountingPolytopes.SimplexExcess.T`](#def-countingpolytopes-simplexexcess-t), [`CountingPolytopes.SimplexExcess.Sp`](#def-countingpolytopes-simplexexcess-sp), [`CountingPolytopes.SimplexExcess.X`](#def-countingpolytopes-simplexexcess-x).

<a id="def-countingpolytopes-simplexexcess-f"></a>
**`CountingPolytopes.SimplexExcess.F`** (line 120). The form of the facet opposite to the vertex `p` of the second simplex.

```lean
def CountingPolytopes.SimplexExcess.F : (a b : ℕ) →
  Option (Fin b) → Module.Dual ℝ (CountingPolytopes.SimplexExcess.Sp a b) :=
fun (a b : ℕ) (x : Option (Fin b)) ↦
  match x with
  | none => CountingPolytopes.SimplexExcess.T a b - ∑ j : Fin b, CountingPolytopes.SimplexExcess.Y a b j
  | some j => CountingPolytopes.SimplexExcess.Y a b j
```

Uses: [`CountingPolytopes.SimplexExcess.T`](#def-countingpolytopes-simplexexcess-t), [`CountingPolytopes.SimplexExcess.Sp`](#def-countingpolytopes-simplexexcess-sp), [`CountingPolytopes.SimplexExcess.Y`](#def-countingpolytopes-simplexexcess-y).

<a id="def-countingpolytopes-simplexexcess-second"></a>
**`CountingPolytopes.SimplexExcess.second`** (line 239). The vertex vectors of the second polytope: `(e_i, 0, 0)`, `(0, f_j, 0)` and `(e_i, f_j, 1)`.

```lean
def CountingPolytopes.SimplexExcess.second : (a b : ℕ) →
  (Fin a ⊕ Fin b) ⊕ Fin a × Fin b → CountingPolytopes.SimplexExcess.Sp a b :=
fun (a b : ℕ) (x : (Fin a ⊕ Fin b) ⊕ Fin a × Fin b) ↦
  match x with
  | Sum.inl (Sum.inl i) => (Pi.single i 1, 0, 0)
  | Sum.inl (Sum.inr j) => (0, Pi.single j 1, 0)
  | Sum.inr (i, j) => (Pi.single i 1, Pi.single j 1, 1)
```

Uses: [`CountingPolytopes.SimplexExcess.Sp`](#def-countingpolytopes-simplexexcess-sp).

### File `CountingPolytopes/Remarks/SimplexSum.lean`

<a id="def-countingpolytopes-simplexsum-inner"></a>
**`CountingPolytopes.SimplexSum.Inner`** (line 236). `c` is a point in the relative interior of the simplex with the vertices `p i`: all its barycentric coordinates are positive.

```lean
def CountingPolytopes.SimplexSum.Inner : {n m : ℕ} → (Fin (m + 1) → Fin n → ℝ) → (Fin n → ℝ) → Prop :=
fun {n m : ℕ} (p : Fin (m + 1) → Fin n → ℝ) (c : Fin n → ℝ) ↦
  ∃ (l : Fin (m + 1) → ℝ),
    (∀ (i : Fin (m + 1)), 0 < l i) ∧ ∑ i : Fin (m + 1), l i = 1 ∧ ∑ i : Fin (m + 1), l i • p i = c
```

<a id="def-countingpolytopes-simplexsum-isdirectsum"></a>
**`CountingPolytopes.SimplexSum.IsDirectSum`** (line 282). **The direct sum of two simplices**, given by the vertices `p` of a simplex of dimension `a` and `q` of a simplex of dimension `b` in `ℝ^n`: the affine spans of the two simplices meet in exactly one point `c`, and `c` is in the relative interior of both.

```lean
structure CountingPolytopes.SimplexSum.IsDirectSum {a b n : ℕ} (p : Fin (a + 1) → Fin n → ℝ)
  (q : Fin (b + 1) → Fin n → ℝ) (c : Fin n → ℝ) : Prop
number of parameters: 6
fields:
  CountingPolytopes.SimplexSum.IsDirectSum.ip : AffineIndependent ℝ p
  CountingPolytopes.SimplexSum.IsDirectSum.iq : AffineIndependent ℝ q
  CountingPolytopes.SimplexSum.IsDirectSum.meet : ↑(affineSpan ℝ (Set.range p)) ∩ ↑(affineSpan ℝ (Set.range q)) = {c}
  CountingPolytopes.SimplexSum.IsDirectSum.pc : CountingPolytopes.SimplexSum.Inner p c
  CountingPolytopes.SimplexSum.IsDirectSum.qc : CountingPolytopes.SimplexSum.Inner q c
constructor:
  CountingPolytopes.SimplexSum.IsDirectSum.mk {a b n : ℕ} {p : Fin (a + 1) → Fin n → ℝ} {q : Fin (b + 1) → Fin n → ℝ}
    {c : Fin n → ℝ} (ip : AffineIndependent ℝ p) (iq : AffineIndependent ℝ q)
    (meet : ↑(affineSpan ℝ (Set.range p)) ∩ ↑(affineSpan ℝ (Set.range q)) = {c})
    (pc : CountingPolytopes.SimplexSum.Inner p c) (qc : CountingPolytopes.SimplexSum.Inner q c) :
    CountingPolytopes.SimplexSum.IsDirectSum p q c
```

Uses: [`CountingPolytopes.SimplexSum.Inner`](#def-countingpolytopes-simplexsum-inner).

### File `CountingPolytopes/Remarks/SixNumbersPrinted.lean`

<a id="def-countingpolytopes-sixnumbersprinted-eqs"></a>
**`CountingPolytopes.SixNumbersPrinted.Eqs`** (line 72). The four equations of Lemma 9.6.

```lean
structure CountingPolytopes.SixNumbersPrinted.Eqs (x u P Y : ℝ) : Prop
number of parameters: 4
fields:
  CountingPolytopes.SixNumbersPrinted.Eqs.eP : P = x * u ^ 2 - u ^ 3 - x * u + x + u
  CountingPolytopes.SixNumbersPrinted.Eqs.eY : x * u * Y = x * u * P - x ^ 2 + x * P - u * P + u ^ 2 - P
  CountingPolytopes.SixNumbersPrinted.Eqs.ex : (2 * u ^ 5 - 4 * u ^ 3 - 2 * u ^ 2 + 4 * u - 1) * x =
      -u ^ 6 + 2 * u ^ 5 + u ^ 4 - 2 * u ^ 3 - 2 * u ^ 2 + u
  CountingPolytopes.SixNumbersPrinted.Eqs.ew : 0 =
      3 * u ^ 10 - 9 * u ^ 8 - 12 * u ^ 7 + 16 * u ^ 6 + 23 * u ^ 5 - 5 * u ^ 4 - 21 * u ^ 3 - u ^ 2 + 6 * u - 1
constructor:
  CountingPolytopes.SixNumbersPrinted.Eqs.mk {x u P Y : ℝ} (eP : P = x * u ^ 2 - u ^ 3 - x * u + x + u)
    (eY : x * u * Y = x * u * P - x ^ 2 + x * P - u * P + u ^ 2 - P)
    (ex : (2 * u ^ 5 - 4 * u ^ 3 - 2 * u ^ 2 + 4 * u - 1) * x = -u ^ 6 + 2 * u ^ 5 + u ^ 4 - 2 * u ^ 3 - 2 * u ^ 2 + u)
    (ew :
      0 = 3 * u ^ 10 - 9 * u ^ 8 - 12 * u ^ 7 + 16 * u ^ 6 + 23 * u ^ 5 - 5 * u ^ 4 - 21 * u ^ 3 - u ^ 2 + 6 * u - 1) :
    CountingPolytopes.SixNumbersPrinted.Eqs x u P Y
```

### File `CountingPolytopes/Remarks/SmallRemarks.lean`

<a id="def-countingpolytopes-smallremarks-height"></a>
**`CountingPolytopes.SmallRemarks.height`** (line 82). `H(j) = sin(jπ/n)/sin(π/n)` with `n = m + 1`: the numbers `h(j) = sin(jθ/2)/sin(θ/2)` for `θ = 2π/n`.

```lean
def CountingPolytopes.SmallRemarks.height : ℕ → ℕ → ℝ :=
fun (m j : ℕ) ↦ Real.sin (↑j * (Real.pi / (↑m + 1))) / Real.sin (Real.pi / (↑m + 1))
```

<a id="def-countingpolytopes-smallremarks-heights"></a>
**`CountingPolytopes.SmallRemarks.heights`** (line 85). The vector `(h(1), …, h(n-1))` on the path with `m = n - 1` vertices.

```lean
def CountingPolytopes.SmallRemarks.heights : (m : ℕ) → Fin m → ℝ :=
fun (m : ℕ) (i : Fin m) ↦ CountingPolytopes.SmallRemarks.height m (↑i + 1)
```

Uses: [`CountingPolytopes.SmallRemarks.height`](#def-countingpolytopes-smallremarks-height).

<a id="def-countingpolytopes-smallremarks-pathmatrix"></a>
**`CountingPolytopes.SmallRemarks.pathMatrix`** (line 106). The matrix of the path.

```lean
def CountingPolytopes.SmallRemarks.pathMatrix : (m : ℕ) → Matrix (Fin m) (Fin m) ℝ :=
fun (m : ℕ) ↦ SimpleGraph.adjMatrix ℝ (SimpleGraph.pathGraph m)
```

### File `CountingPolytopes/Remarks/StepOrder.lean`

<a id="def-countingpolytopes-steporder-onn"></a>
**`CountingPolytopes.StepOrder.onn`** (line 41). `a` is on `b`: one of them is a vertex `v < 21`, the other one is a row, with the number `50 + j`.

```lean
def CountingPolytopes.StepOrder.onn : ℕ → ℕ → Bool :=
fun (a b : ℕ) ↦
  decide (a < 21) && decide (50 ≤ b) && decide (b < 75) && (Short.Six.rows.getD (b - 50) []).contains a ||
    decide (b < 21) && decide (50 ≤ a) && decide (a < 75) && (Short.Six.rows.getD (a - 50) []).contains b
```

Uses: [`Short.Six.rows`](#def-short-six-rows).

<a id="def-countingpolytopes-steporder-offn"></a>
**`CountingPolytopes.StepOrder.offn`** (line 44). `a` is off `b`.

```lean
def CountingPolytopes.StepOrder.offn : ℕ → ℕ → Bool :=
fun (a b : ℕ) ↦
  decide (a < 21) && decide (50 ≤ b) && decide (b < 75) && !(Short.Six.rows.getD (b - 50) []).contains a ||
    decide (b < 21) && decide (50 ≤ a) && decide (a < 75) && !(Short.Six.rows.getD (a - 50) []).contains b
```

Uses: [`Short.Six.rows`](#def-short-six-rows).

<a id="def-countingpolytopes-steporder-line"></a>
**`CountingPolytopes.StepOrder.Line`** (line 48). A line: the new object, the triples (third column), and the four conditions (last column).

```lean
@[reducible] def CountingPolytopes.StepOrder.Line : Type :=
ℕ × List (List (ℕ × ℕ)) × List (ℕ × ℕ)
```

<a id="def-countingpolytopes-steporder-steps"></a>
**`CountingPolytopes.StepOrder.steps`** (line 51). Table B.1.

```lean
def CountingPolytopes.StepOrder.steps : List CountingPolytopes.StepOrder.Line :=
have y :=
  have y :=
    have y :=
      [(6, [[(8, 60), (14, 51), (9, 50)]], [(68, 8), (70, 0), (52, 1), (50, 2)]),
        (67, [[(52, 3), (51, 1), (66, 6)]], [(2, 50), (0, 68), (1, 52), (6, 51)]),
        (71, [[(68, 8), (74, 2), (70, 0)], [(58, 7), (60, 6), (64, 0)]], [(6, 72), (20, 58), (4, 65), (18, 50)]),
        (69, [[(66, 12), (70, 10), (73, 0)]], [(20, 51), (2, 53), (3, 58), (10, 50)]),
        (72, [[(58, 7), (60, 6), (64, 0)]], [(4, 73), (18, 69), (10, 66), (20, 50)])];
    (4, [[(1, 52), (13, 51), (9, 50)]], [(64, 1), (60, 5), (59, 0), (66, 6)]) ::
      (20, [], [(74, 2), (66, 12), (70, 10), (73, 0)]) ::
        (2, [[(8, 60), (14, 51), (9, 50)]], [(70, 0), (52, 3), (51, 1), (66, 6)]) ::
          (68, [], [(7, 66), (1, 69), (4, 67), (20, 50)]) :: y;
  have y :=
    (51, [[(53, 13), (55, 14), (57, 0)]], [(12, 55), (10, 50), (3, 52), (0, 53)]) ::
      (65, [[(54, 17), (57, 1), (62, 0)]], [(16, 60), (14, 64), (7, 58), (18, 50)]) ::
        (73, [[(55, 15), (61, 16), (63, 0)]], [(10, 59), (11, 60), (18, 51), (12, 50)]) ::
          (58, [[(64, 1), (60, 5), (59, 0)], [(55, 15), (61, 16), (63, 0)]], [(4, 73), (18, 51), (10, 56), (11, 50)]) ::
            (5, [[(1, 64), (7, 54), (15, 50)]], [(58, 1), (61, 3), (53, 0), (66, 6)]) :: y;
  (18, [[(1, 52), (13, 51), (9, 50)]], [(64, 12), (74, 1), (59, 7), (60, 0)]) ::
    (59, [[(60, 0), (55, 2), (52, 1)]], [(9, 56), (13, 61), (1, 51), (11, 50)]) ::
      (66, [[(53, 11), (61, 4), (59, 0)]], [(5, 50), (1, 51), (0, 53), (3, 52)]) ::
        (12, [[(1, 52), (13, 51), (9, 50)]], [(74, 9), (59, 14), (60, 2), (70, 0)]) :: y;
have y :=
  have y :=
    (74, [], [(8, 63), (15, 62), (16, 61), (19, 50)]) ::
      (64, [], [(7, 74), (8, 61), (15, 62), (19, 50)]) ::
        (52, [[(50, 15), (74, 4), (64, 0)]], [(6, 54), (0, 70), (8, 56), (14, 50)]) ::
          (70, [[(74, 0), (50, 2), (52, 1)]], [(6, 54), (8, 57), (14, 63), (16, 50)]) ::
            (9, [[(0, 53), (3, 58), (10, 50)]], [(51, 13), (55, 14), (60, 0), (52, 1)]) :: y;
  (63, [[(55, 1), (62, 13), (56, 0)]], [(11, 57), (17, 54), (15, 62), (16, 50)]) ::
    (11, [[(0, 53), (3, 58), (10, 50)]], [(51, 17), (55, 1), (62, 13), (56, 0)]) ::
      (61, [], [(15, 62), (7, 56), (1, 51), (11, 50)]) ::
        (19, [[(7, 54), (14, 63), (16, 50)]], [(65, 11), (62, 10), (61, 16), (63, 0)]) :: y;
have y :=
  (13, [], [(60, 3), (54, 10), (55, 14), (57, 0)]) ::
    (8, [[(0, 56), (14, 55), (13, 50)]], [(52, 3), (54, 1), (50, 5), (53, 0)]) ::
      (10, [[(1, 64), (7, 54), (15, 50)]], [(61, 3), (53, 13), (55, 14), (57, 0)]) ::
        (17, [[(16, 53), (15, 51), (10, 50)]], [(57, 11), (55, 16), (63, 1), (62, 0)]) ::
          (56, [], [(1, 57), (14, 55), (13, 62), (17, 50)]) :: y;
(50, [], [(0, 53), (3, 60), (1, 64), (7, 51)]) ::
  (53, [], [(3, 61), (1, 64), (7, 54), (15, 50)]) ::
    (54, [], [(0, 57), (14, 53), (3, 61), (15, 50)]) :: (62, [], [(1, 65), (7, 54), (14, 63), (16, 50)]) :: y
```

Uses: [`CountingPolytopes.StepOrder.Line`](#def-countingpolytopes-steporder-line).

<a id="def-countingpolytopes-steporder-tri"></a>
**`CountingPolytopes.StepOrder.tri`** (line 90). A triangular pattern: in each pair the first object is off the second one, and the first objects of all later pairs are on it.

```lean
def CountingPolytopes.StepOrder.tri : List (ℕ × ℕ) → Bool :=
fun (x : List (ℕ × ℕ)) ↦ List.brecOn x CountingPolytopes.StepOrder.tri._f
```

<a id="def-countingpolytopes-steporder-common"></a>
**`CountingPolytopes.StepOrder.common`** (line 95). The triple `s` lies on two of the conditions `co`, which are independent.

```lean
def CountingPolytopes.StepOrder.common : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool :=
fun (co s : List (ℕ × ℕ)) ↦
  co.any fun (p : ℕ × ℕ) ↦
    co.any fun (q : ℕ × ℕ) ↦
      CountingPolytopes.StepOrder.offn p.1 p.2 && CountingPolytopes.StepOrder.onn q.1 p.2 &&
        s.all fun (a : ℕ × ℕ) ↦ CountingPolytopes.StepOrder.onn a.1 p.1 && CountingPolytopes.StepOrder.onn a.1 q.1
```

Uses: [`CountingPolytopes.StepOrder.offn`](#def-countingpolytopes-steporder-offn), [`CountingPolytopes.StepOrder.onn`](#def-countingpolytopes-steporder-onn).

<a id="def-countingpolytopes-steporder-lineok"></a>
**`CountingPolytopes.StepOrder.lineOk`** (line 98). The check of a line for the list `K` of known objects.

```lean
def CountingPolytopes.StepOrder.lineOk : List ℕ → CountingPolytopes.StepOrder.Line → Bool :=
fun (K : List ℕ) (l : CountingPolytopes.StepOrder.Line) ↦
  (((!K.contains l.1 && decide (l.2.2.length = 4) && CountingPolytopes.StepOrder.tri l.2.2 &&
          l.2.2.all fun (p : ℕ × ℕ) ↦ CountingPolytopes.StepOrder.onn p.1 l.1) &&
        l.2.1.all fun (s : List (ℕ × ℕ)) ↦
          (decide (s.length = 3) && CountingPolytopes.StepOrder.tri s && s.all fun (a : ℕ × ℕ) ↦ K.contains a.1) &&
            CountingPolytopes.StepOrder.common l.2.2 s) &&
      l.2.2.all fun (p : ℕ × ℕ) ↦
        K.contains p.1 ||
          l.2.1.any fun (s : List (ℕ × ℕ)) ↦ s.all fun (a : ℕ × ℕ) ↦ CountingPolytopes.StepOrder.onn a.1 p.1) &&
    decide ((List.filter (fun (p : ℕ × ℕ) ↦ !K.contains p.1) l.2.2).length ≤ 2)
```

Uses: [`CountingPolytopes.StepOrder.Line`](#def-countingpolytopes-steporder-line), [`CountingPolytopes.StepOrder.onn`](#def-countingpolytopes-steporder-onn), [`CountingPolytopes.StepOrder.tri`](#def-countingpolytopes-steporder-tri), [`CountingPolytopes.StepOrder.common`](#def-countingpolytopes-steporder-common).

<a id="def-countingpolytopes-steporder-linesok"></a>
**`CountingPolytopes.StepOrder.linesOk`** (line 105). The check of a list of lines.

```lean
def CountingPolytopes.StepOrder.linesOk : List ℕ → List CountingPolytopes.StepOrder.Line → Bool :=
fun (x : List ℕ) (x_1 : List CountingPolytopes.StepOrder.Line) ↦
  List.brecOn (motive := fun (x : List CountingPolytopes.StepOrder.Line) ↦ List ℕ → Bool) x_1
    CountingPolytopes.StepOrder.linesOk._f x
```

Uses: [`CountingPolytopes.StepOrder.Line`](#def-countingpolytopes-steporder-line).

<a id="def-countingpolytopes-steporder-start"></a>
**`CountingPolytopes.StepOrder.start`** (line 110). The objects of Lemma 9.2: the vertices 1, 7, 14, 3, 0, 15, the rows `F₇`, `F₁₀`, the vertex 16 and the row `F₅`.

```lean
def CountingPolytopes.StepOrder.start : List ℕ :=
[1, 7, 14, 3, 0, 15, 57, 60, 16, 55]
```

### File `CountingPolytopes/Remarks/SumPrinted.lean`

<a id="def-countingpolytopes-sumprinted-edge"></a>
**`CountingPolytopes.SumPrinted.edge`** (line 48). The place `t_l` for `false` and `t_l - 1` for `true`.

```lean
def CountingPolytopes.SumPrinted.edge : {n k : ℕ} → PT4.Dim.Ce k n → Fin k × Bool → ZMod n :=
fun {n k : ℕ} (t : PT4.Dim.Ce k n) (a : Fin k × Bool) ↦ if a.2 = true then t a.1 - 1 else t a.1
```

Uses: [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce).

<a id="def-countingpolytopes-sumprinted-holeclasses"></a>
**`CountingPolytopes.SumPrinted.holeClasses`** (line 123). The printed set `𝖧`.

```lean
def CountingPolytopes.SumPrinted.holeClasses : List ℤ :=
[0, 1, 5, 6, 10, 11, 15, 18, 20, 23, 25, 28, 32, 34, 35, 36, 38, 42, 44, 45, 46, 48]
```

<a id="def-countingpolytopes-sumprinted-rimclasses"></a>
**`CountingPolytopes.SumPrinted.rimClasses`** (line 125). The printed set `𝖡`.

```lean
def CountingPolytopes.SumPrinted.rimClasses : List ℤ :=
[-3, -2, -1, 2, 3, 4, 7, 8, 9, 12, 13, 14, 16, 17, 19, 21, 22, 24, 26, 27, 29, 31, 33, 37, 39, 41, 43, 47, 49, 51]
```

### File `CountingPolytopes/Remarks/TableBounds.lean`

<a id="def-countingpolytopes-tablebounds-table"></a>
**`CountingPolytopes.TableBounds.table`** (line 63). **Table 1.1** as it is printed: the columns `(d, row 1, row 2, row 3)`.

```lean
def CountingPolytopes.TableBounds.table : List (ℕ × ℕ × ℕ × ℕ) :=
[(4, 1, 4, 15), (5, 2, 5, 24), (6, 3, 12, 35), (7, 4, 14, 48), (8, 5, 24, 63), (9, 6, 27, 80), (10, 7, 40, 99),
  (11, 8, 44, 120)]
```

### File `CountingPolytopes/Remarks/TableObjects.lean`

<a id="def-countingpolytopes-sixprinted-w"></a>
**`CountingPolytopes.SixPrinted.W`** (line 26). The 46 printed vectors in `x, P, Y, u`, in this order: the vertices `0, …, 20`, then the forms `F₀, …, F₂₄` (the file `table21.txt` of the paper).

```lean
def CountingPolytopes.SixPrinted.W : List PT4.T21.HV :=
have y :=
  have y :=
    have y :=
      [((PT4.T21.H.c (Int.ofNat 0)).h
            (((((PT4.T21.H.c (Int.ofNat 0)).h
                          ((PT4.T21.H.c (Int.ofNat 0)).h
                            ((PT4.T21.H.c (Int.ofNat 0)).h
                              ((PT4.T21.H.c (Int.ofNat 0)).h
                                ((PT4.T21.H.c (Int.ofNat 0)).h
                                  ((PT4.T21.H.c (Int.ofNat 0)).h
                                    ((PT4.T21.H.c (Int.ofNat 0)).h (PT4.T21.H.c (Int.ofNat 1))))))))).h
…
```

This is a long table: Lean prints 8976 lines, and here are the first 12. The whole text is in `CountingPolytopes/Remarks/TableObjects.lean`, from line 26 on.

Uses: [`PT4.T21.H`](#def-pt4-t21-h), [`PT4.T21.HV`](#def-pt4-t21-hv).

<a id="def-countingpolytopes-sixprinted-vtx"></a>
**`CountingPolytopes.SixPrinted.vtx`** (line 75). The vector of the vertex `v`.

```lean
def CountingPolytopes.SixPrinted.vtx : ℕ → PT4.T21.HV :=
fun (v : ℕ) ↦ CountingPolytopes.SixPrinted.W.getD v PT4.T21.zeroV
```

Uses: [`PT4.T21.HV`](#def-pt4-t21-hv), [`CountingPolytopes.SixPrinted.W`](#def-countingpolytopes-sixprinted-w), [`PT4.T21.zeroV`](#def-pt4-t21-zerov).

<a id="def-countingpolytopes-sixprinted-frm"></a>
**`CountingPolytopes.SixPrinted.frm`** (line 77). The form of the row `F_f`.

```lean
def CountingPolytopes.SixPrinted.frm : ℕ → PT4.T21.HV :=
fun (f : ℕ) ↦ CountingPolytopes.SixPrinted.W.getD (21 + f) PT4.T21.zeroV
```

Uses: [`PT4.T21.HV`](#def-pt4-t21-hv), [`CountingPolytopes.SixPrinted.W`](#def-countingpolytopes-sixprinted-w), [`PT4.T21.zeroV`](#def-pt4-t21-zerov).

<a id="def-countingpolytopes-sixprinted-at4"></a>
**`CountingPolytopes.SixPrinted.at4`** (line 79). The values of the variables.

```lean
@[reducible] def CountingPolytopes.SixPrinted.at4 : ℝ → ℝ → ℝ → ℝ → ℕ → ℝ :=
fun (x u P Y : ℝ) ↦ PT4.T21.rr x P Y u 0 0
```

Uses: [`PT4.T21.rr`](#def-pt4-t21-rr).

<a id="def-countingpolytopes-sixprinted-pv"></a>
**`CountingPolytopes.SixPrinted.pv`** (line 81). The printed vector of the vertex `v` at the numbers `x, u, P, Y`.

```lean
def CountingPolytopes.SixPrinted.pv : ℕ → ℝ → ℝ → ℝ → ℝ → PT4.E5 :=
fun (v : ℕ) (x u P Y : ℝ) ↦ PT4.T21.evV (CountingPolytopes.SixPrinted.at4 x u P Y) (CountingPolytopes.SixPrinted.vtx v)
```

Uses: [`CountingPolytopes.SixPrinted.vtx`](#def-countingpolytopes-sixprinted-vtx), [`PT4.E5`](#def-pt4-e5), [`PT4.T21.evV`](#def-pt4-t21-evv), [`CountingPolytopes.SixPrinted.at4`](#def-countingpolytopes-sixprinted-at4).

<a id="def-countingpolytopes-sixprinted-pf"></a>
**`CountingPolytopes.SixPrinted.pf`** (line 83). The printed form of the row `F_f` at the numbers `x, u, P, Y`.

```lean
def CountingPolytopes.SixPrinted.pf : ℕ → ℝ → ℝ → ℝ → ℝ → PT4.E5 :=
fun (f : ℕ) (x u P Y : ℝ) ↦ PT4.T21.evV (CountingPolytopes.SixPrinted.at4 x u P Y) (CountingPolytopes.SixPrinted.frm f)
```

Uses: [`CountingPolytopes.SixPrinted.frm`](#def-countingpolytopes-sixprinted-frm), [`PT4.E5`](#def-pt4-e5), [`PT4.T21.evV`](#def-pt4-t21-evv), [`CountingPolytopes.SixPrinted.at4`](#def-countingpolytopes-sixprinted-at4).

<a id="def-countingpolytopes-sixprinted-val"></a>
**`CountingPolytopes.SixPrinted.val`** (line 85). The value `F_f(v)` of the printed form at the printed vector.

```lean
def CountingPolytopes.SixPrinted.val : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (f v : ℕ) (x u P Y : ℝ) ↦ CountingPolytopes.SixPrinted.pf f x u P Y ⬝ᵥ CountingPolytopes.SixPrinted.pv v x u P Y
```

Uses: [`CountingPolytopes.SixPrinted.pv`](#def-countingpolytopes-sixprinted-pv), [`CountingPolytopes.SixPrinted.pf`](#def-countingpolytopes-sixprinted-pf).

<a id="def-countingpolytopes-sixprinted-mm"></a>
**`CountingPolytopes.SixPrinted.mm`** (line 87). The number `m = xu - x - u`.

```lean
def CountingPolytopes.SixPrinted.mm : ℝ → ℝ → ℝ :=
fun (x u : ℝ) ↦ x * u - x - u
```

<a id="def-countingpolytopes-sixprinted-ll"></a>
**`CountingPolytopes.SixPrinted.LL`** (line 89). The number `L` of the proof of Lemma 9.5.

```lean
def CountingPolytopes.SixPrinted.LL : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (x u P Y : ℝ) ↦ x ^ 2 - x ^ 2 * u + x * u ^ 2 - x * P - u ^ 2 + P * Y + P
```

<a id="def-countingpolytopes-sixprinted-ss"></a>
**`CountingPolytopes.SixPrinted.SS`** (line 91). The number `S₁` of the proof of Lemma 9.5, a product of three polynomials.

```lean
def CountingPolytopes.SixPrinted.SS : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (x u P Y : ℝ) ↦
  CountingPolytopes.SixPrinted.mm x u * -CountingPolytopes.SixPrinted.LL x u P Y *
    (x ^ 2 * u - x ^ 2 + x * P + x * Y - x * u ^ 2 - x * u + x - P * Y - P + u ^ 2)
```

Uses: [`CountingPolytopes.SixPrinted.mm`](#def-countingpolytopes-sixprinted-mm), [`CountingPolytopes.SixPrinted.LL`](#def-countingpolytopes-sixprinted-ll).

<a id="def-countingpolytopes-sixprinted-others"></a>
**`CountingPolytopes.SixPrinted.others`** (line 94). The five incidences that are not identities: pairs of a row and a vertex.

```lean
def CountingPolytopes.SixPrinted.others : List (ℕ × ℕ) :=
[(19, 2), (23, 2), (19, 5), (19, 4), (17, 20)]
```

### File `CountingPolytopes/Remarks/TypeBounds.lean`

<a id="def-countingpolytopes-typebounds-constant"></a>
**`CountingPolytopes.TypeBounds.constant`** (line 58). The constant `d (⌊d/2⌋ - 1)` of Theorem 1.1.

```lean
def CountingPolytopes.TypeBounds.constant : ℕ → ℝ :=
fun (d : ℕ) ↦ ↑d * (↑(d / 2) - 1)
```

### File `CountingPolytopes/Remarks/VertexSum.lean`

<a id="def-countingpolytopes-vertexsum-isvertexsum"></a>
**`CountingPolytopes.VertexSum.IsVertexSum`** (line 453). **The vertex sum** of the polytopes with the vertices `v` and `w`, at the vertices `v i₀` and `w j₀`, in `ℝ^n`, made with the copies `A` and `B`: the affine maps `A` and `B` are injective, their images (the affine spans of the two copies) meet in exactly one point, and this point is `A (v i₀)` and `B (w j₀)`.

```lean
structure CountingPolytopes.VertexSum.IsVertexSum {I J : Type} {d e n : ℕ} (v : I → Fin d → ℝ) (w : J → Fin e → ℝ)
  (i0 : I) (j0 : J) (A : (Fin d → ℝ) →ᵃ[ℝ] Fin n → ℝ) (B : (Fin e → ℝ) →ᵃ[ℝ] Fin n → ℝ)
  (u : I ⊕ { j : J // j ≠ j0 } → Fin n → ℝ) : Prop
number of parameters: 12
fields:
  CountingPolytopes.VertexSum.IsVertexSum.ia : Function.Injective ⇑A
  CountingPolytopes.VertexSum.IsVertexSum.ib : Function.Injective ⇑B
  CountingPolytopes.VertexSum.IsVertexSum.meet : Set.range ⇑A ∩ Set.range ⇑B = {A (v i0)}
  CountingPolytopes.VertexSum.IsVertexSum.common : A (v i0) = B (w j0)
  CountingPolytopes.VertexSum.IsVertexSum.left : ∀ (i : I), u (Sum.inl i) = A (v i)
  CountingPolytopes.VertexSum.IsVertexSum.right : ∀ (j : { j : J // j ≠ j0 }), u (Sum.inr j) = B (w ↑j)
constructor:
  CountingPolytopes.VertexSum.IsVertexSum.mk {I J : Type} {d e n : ℕ} {v : I → Fin d → ℝ} {w : J → Fin e → ℝ} {i0 : I}
    {j0 : J} {A : (Fin d → ℝ) →ᵃ[ℝ] Fin n → ℝ} {B : (Fin e → ℝ) →ᵃ[ℝ] Fin n → ℝ}
    {u : I ⊕ { j : J // j ≠ j0 } → Fin n → ℝ} (ia : Function.Injective ⇑A) (ib : Function.Injective ⇑B)
    (meet : Set.range ⇑A ∩ Set.range ⇑B = {A (v i0)}) (common : A (v i0) = B (w j0))
    (left : ∀ (i : I), u (Sum.inl i) = A (v i)) (right : ∀ (j : { j : J // j ≠ j0 }), u (Sum.inr j) = B (w ↑j)) :
    CountingPolytopes.VertexSum.IsVertexSum v w i0 j0 A B u
```

### File `CountingPolytopes/ShortProofs/Admissible.lean`

<a id="def-short-adm-admpe"></a>
**`Short.Adm.AdmPE`** (line 84). **Definition 3.2 as it is printed, even `d = 2k`, `k = m + 1`.** `Vl w t` says that the cell `t` is valid.

```lean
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
```

Uses: [`PT4.Dim.Vl`](VERIFY.md#def-pt4-dim-vl), [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce), [`PT4.Dim.Fr`](VERIFY.md#def-pt4-dim-fr), [`PT4.Dim.TT`](VERIFY.md#def-pt4-dim-tt).

<a id="def-short-adm-lkp"></a>
**`Short.Adm.LkP`** (line 92). A linking cap as it is printed: `u ≠ 0`, and for each sign `2k` of the forms of the valid cells with this sign that are 0 at the vector are independent on `ℝ^(2k+1)`.

```lean
def Short.Adm.LkP : ℕ → {m : ℕ} → {κ : Type} → (κ → PT4.Dim.Sp (m + 1) × ℝ) → κ → Prop :=
fun (n : ℕ) {m : ℕ} {κ : Type} (w : κ → PT4.Dim.Sp (m + 1) × ℝ) (a : κ) ↦
  (w a).2 ≠ 0 ∧
    ∀ (b : Bool),
      ∃ (s : Fin (2 * (m + 1)) → PT4.Dim.Ce (m + 1) n),
        (∀ (i : Fin (2 * (m + 1))), PT4.Dim.Vlo w (s i, b) ∧ (PT4.Dim.TO (s i, b)) (w a) = 0) ∧
          LinearIndependent ℝ fun (i : Fin (2 * (m + 1))) ↦ PT4.Dim.TT (s i)
```

Uses: [`PT4.Dim.Vlo`](VERIFY.md#def-pt4-dim-vlo), [`PT4.Dim.TO`](VERIFY.md#def-pt4-dim-to), [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce), [`PT4.Dim.TT`](VERIFY.md#def-pt4-dim-tt).

<a id="def-short-adm-admpo"></a>
**`Short.Adm.AdmPO`** (line 96). **Definition 3.2 as it is printed, odd `d = 2k + 1`.**.

```lean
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
```

Uses: [`Short.Adm.LkP`](#def-short-adm-lkp), [`PT4.Dim.Vlo`](VERIFY.md#def-pt4-dim-vlo), [`PT4.Dim.TO`](VERIFY.md#def-pt4-dim-to), [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce), [`PT4.Dim.Fr`](VERIFY.md#def-pt4-dim-fr).

### File `CountingPolytopes/ShortProofs/BoxCaps.lean`

<a id="def-short-box-place"></a>
**`Short.Box.place`** (line 57). The offset `± R e_l + a_{l, ±}`.

```lean
def Short.Box.place : {k : ℕ} → ℕ → PT4.Dim.Of k → Fin k → Bool → Fin k → ℤ :=
fun {k : ℕ} (R : ℕ) (e : PT4.Dim.Of k) (l : Fin k) (b : Bool) (i : Fin k) ↦
  (if i = l then if b = true then ↑R else -↑R else 0) + e l b i
```

Uses: [`PT4.Dim.Of`](#def-pt4-dim-of).

<a id="def-short-box-pt"></a>
**`Short.Box.pt`** (line 59). The point `p_{l, ±} = c ± R e_l + a_{l, ±}`.

```lean
def Short.Box.pt : {n k : ℕ} → ℕ → PT4.Dim.Ce k n → PT4.Dim.Of k → Fin k → Bool → PT4.Dim.Ce k n :=
fun {n k : ℕ} (R : ℕ) (c : PT4.Dim.Ce k n) (e : PT4.Dim.Of k) (l : Fin k) (b : Bool) (i : Fin k) ↦
  c i + ↑(Short.Box.place R e l b i)
```

Uses: [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce), [`Short.Box.place`](#def-short-box-place), [`PT4.Dim.Of`](#def-pt4-dim-of).

<a id="def-short-box-inbox"></a>
**`Short.Box.InBox`** (line 61). The box `Q(c)`.

```lean
def Short.Box.InBox : {n k : ℕ} → ℕ → PT4.Dim.Ce k n → PT4.Dim.Ce k n → Prop :=
fun {n k : ℕ} (R : ℕ) (c t : PT4.Dim.Ce k n) ↦
  ∃ (a : Fin k → ℤ), (∀ (i : Fin k), |↑(a i)| < 3 / 2 * ↑R) ∧ ∀ (i : Fin k), t i = c i + ↑(a i)
```

Uses: [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce).

### File `CountingPolytopes/ShortProofs/BoxCapsOdd.lean`

<a id="def-short-box-pto"></a>
**`Short.Box.ptO`** (line 48). The `d = 2k + 1` signed cells: the `2k` points `p_(m,±)` with the sign `+` (`false`), and `p' = c + a'` with the sign `-` (`true`).

```lean
def Short.Box.ptO : {n k : ℕ} →
  ℕ → PT4.Dim.Ce k n → PT4.Dim.Of k → (Fin k → ℤ) → Option (Fin k × Bool) → PT4.Dim.Ce k n × Bool :=
fun {n k : ℕ} (R : ℕ) (c : PT4.Dim.Ce k n) (e : PT4.Dim.Of k) (e' : Fin k → ℤ) (x : Option (Fin k × Bool)) ↦
  match x with
  | none => (fun (i : Fin k) ↦ c i + ↑(e' i), true)
  | some p => (Short.Box.pt R c e p.1 p.2, false)
```

Uses: [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce), [`Short.Box.pt`](#def-short-box-pt), [`PT4.Dim.Of`](#def-pt4-dim-of).

<a id="def-short-box-capray"></a>
**`Short.Box.capRay`** (line 53). The ray of Lemma 5.1: `T_p(w) = 0` at the `2k` points and `T_c(w) < 0`.

```lean
def Short.Box.capRay : {n k : ℕ} → ℕ → PT4.Dim.Ce k n → PT4.Dim.Of k → Set (PT4.Dim.Sp k) :=
fun {n k : ℕ} (R : ℕ) (c : PT4.Dim.Ce k n) (e : PT4.Dim.Of k) ↦
  {w : PT4.Dim.Sp k | (∀ (l : Fin k) (b : Bool), (PT4.Dim.TT (Short.Box.pt R c e l b)) w = 0) ∧ (PT4.Dim.TT c) w < 0}
```

Uses: [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce), [`PT4.Dim.TT`](VERIFY.md#def-pt4-dim-tt), [`Short.Box.pt`](#def-short-box-pt), [`PT4.Dim.Of`](#def-pt4-dim-of).

<a id="def-short-box-caprayo"></a>
**`Short.Box.capRayO`** (line 56). The ray of Lemma 5.2: the `d` forms are 0 at `w`, and `T_(c,+)(w) < 0`.

```lean
def Short.Box.capRayO : {n k : ℕ} → ℕ → PT4.Dim.Ce k n → PT4.Dim.Of k → (Fin k → ℤ) → Set (PT4.Dim.Sp k × ℝ) :=
fun {n k : ℕ} (R : ℕ) (c : PT4.Dim.Ce k n) (e : PT4.Dim.Of k) (e' : Fin k → ℤ) ↦
  {w : PT4.Dim.Sp k × ℝ |
    (∀ (o : Option (Fin k × Bool)), (PT4.Dim.TO (Short.Box.ptO R c e e' o)) w = 0) ∧ (PT4.Dim.TO (c, false)) w < 0}
```

Uses: [`PT4.Dim.TO`](VERIFY.md#def-pt4-dim-to), [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`Short.Box.ptO`](#def-short-box-pto), [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce), [`PT4.Dim.Of`](#def-pt4-dim-of).

### File `CountingPolytopes/ShortProofs/BoxFamilies.lean`

<a id="def-short-fam-om0"></a>
**`Short.Fam.Om0`** (line 52). The set `Ω₀`, with `h₀ = (n+1)/2` and `L = ⌊n/16⌋`: `t_1 ∈ h₀ + {0, …, L-1}` and `t_l ∈ {0, …, L-1}` for `l ≥ 2`.

```lean
def Short.Fam.Om0 : {n m : ℕ} → PT4.Dim.Ce (m + 1) n → Prop :=
fun {n m : ℕ} (t : PT4.Dim.Ce (m + 1) n) ↦
  (∃ j < n / 16, t 0 = ↑((n + 1) / 2 + j)) ∧ ∀ (l : Fin m), ∃ j < n / 16, t l.succ = ↑j
```

Uses: [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce).

### File `CountingPolytopes/ShortProofs/GlueMap.lean`

<a id="def-short-glue-gluemap"></a>
**`Short.Glue.glueMap`** (line 52). The map `g` of the paper: `g (y; h) = g_2 (y_1, 0, h) + ∑ g_l (0, y_l, 0)`.

```lean
def Short.Glue.glueMap : {m : ℕ} →
  {E : Type} →
    [inst : AddCommGroup E] →
      [inst_1 : _root_.Module ℝ E] → 1 ≤ m → (Fin m → PT4.Cap.E5 →ₗ[ℝ] E) → PT4.Dim.Sp (m + 1) →ₗ[ℝ] E :=
fun {m : ℕ} {E : Type} [AddCommGroup E] [_root_.Module ℝ E] (hm : 1 ≤ m) (g : Fin m → PT4.Cap.E5 →ₗ[ℝ] E) ↦
  g ⟨0, hm⟩ ∘ₗ PT4.Dim.Glue.p0 + ∑ l : Fin m, g l ∘ₗ PT4.Dim.Glue.p1 l
```

Uses: [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`PT4.Dim.Glue.p0`](#def-pt4-dim-glue-p0), [`PT4.Dim.Glue.p1`](#def-pt4-dim-glue-p1), [`PT4.Cap.E5`](VERIFY.md#def-pt4-cap-e5).

### File `CountingPolytopes/ShortProofs/LinkingCaps.lean`

<a id="def-short-link-cap"></a>
**`Short.Link.cap`** (line 320). The linking cap `(y; u; h)` of the paper in the coordinates `((y; h - u), 2u)`: `y_m = a_{c_m}`, `u = (B₀(2) - B₀(1)) / 2`, `h = k - (B₀(1) + B₀(2)) / 2`.

```lean
def Short.Link.cap : {k n : ℕ} → PT4.Dim.Ce k n → PT4.Dim.Sp k × ℝ :=
fun {k n : ℕ} (c : PT4.Dim.Ce k n) ↦
  ((fun (m : Fin k) ↦ PT4.Dim.DLk.dv (c m), ↑k - PT4.Dim.DLk.V n 2), PT4.Dim.DLk.V n 2 - PT4.Dim.DLk.V n 1)
```

Uses: [`PT4.Dim.DLk.V`](#def-pt4-dim-dlk-v), [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce), [`PT4.Dim.DLk.dv`](#def-pt4-dim-dlk-dv).

### File `CountingPolytopes/ShortProofs/RaysInBox.lean`

<a id="def-short-rays-qb"></a>
**`Short.Rays.qb`** (line 44). The number `q̄ = ⌊ηR⌋` with `η = 1/(100k)`.

```lean
def Short.Rays.qb : ℕ → ℕ → ℕ :=
fun (k R : ℕ) ↦ ⌊1 / (100 * ↑k) * ↑R⌋₊
```

<a id="def-short-rays-ch"></a>
**`Short.Rays.Ch`** (line 46). The choices of the `2k` vectors `a_(m,±)`: integer vectors with entries of absolute value at most `ηR`.

```lean
def Short.Rays.Ch : (k : ℕ) → ℕ → Set (PT4.Dim.Of k) :=
fun (k R : ℕ) ↦ {e : PT4.Dim.Of k | ∀ (l : Fin k) (b : Bool) (i : Fin k), |↑(e l b i)| ≤ 1 / (100 * ↑k) * ↑R}
```

Uses: [`PT4.Dim.Of`](#def-pt4-dim-of).

<a id="def-short-rays-cho"></a>
**`Short.Rays.ChO`** (line 48). The choices of the `2k + 1` vectors `a_(m,±)` and `a'`.

```lean
def Short.Rays.ChO : (k : ℕ) → ℕ → Set (PT4.Dim.Of k × (Fin k → ℤ)) :=
fun (k R : ℕ) ↦
  {e : PT4.Dim.Of k × (Fin k → ℤ) | e.1 ∈ Short.Rays.Ch k R ∧ ∀ (i : Fin k), |↑(e.2 i)| ≤ 1 / (100 * ↑k) * ↑R}
```

Uses: [`Short.Rays.Ch`](#def-short-rays-ch), [`PT4.Dim.Of`](#def-pt4-dim-of).

<a id="def-short-rays-cd"></a>
**`Short.Rays.Cd`** (line 50). The number `C_d`; it depends only on `d`.

```lean
def Short.Rays.Cd : ℕ → ℕ :=
fun (d : ℕ) ↦ (((5 * (d + 1).factorial ^ 2) ^ (d / 2)) ^ (d / 2)) ^ d
```

### File `CountingPolytopes/ShortProofs/SixNumbers.lean`

<a id="def-short-six-rows"></a>
**`Short.Six.rows`** (line 47). The rows `F₀, …, F₂₄` of the printed table.

```lean
def Short.Six.rows : List (List ℕ) :=
[[0, 1, 3, 6, 7, 8], [0, 2, 3, 9, 10, 11, 12], [0, 2, 6, 8, 9, 13, 14], [1, 3, 5, 7, 8, 10, 15],
  [0, 3, 8, 13, 14, 15, 16], [0, 3, 9, 10, 11, 13, 17], [1, 11, 13, 14, 17], [3, 10, 13, 14, 15, 16, 17],
  [4, 5, 10, 11, 18], [1, 4, 5, 9, 11, 12, 13, 18], [1, 4, 7, 9, 12, 13, 14, 18], [1, 5, 7, 10, 11, 15, 19],
  [1, 7, 11, 14, 16, 17, 19], [10, 11, 15, 16, 17, 19], [4, 6, 7, 8, 15, 18, 19], [7, 12, 14, 16, 18, 19],
  [0, 1, 2, 3, 4, 5, 20], [0, 1, 2, 6, 20], [1, 4, 6, 7, 20], [2, 3, 4, 5, 10, 20], [2, 6, 8, 9, 12, 14, 16, 20],
  [4, 6, 18, 20], [4, 10, 18, 20], [2, 10, 11, 12, 18, 20], [6, 8, 12, 15, 16, 18, 19, 20]]
```

<a id="def-short-six-t21"></a>
**`Short.Six.T21`** (line 55). The table `𝒯₂₁` with the vertices `0, …, 20` and the rows `F₀, …, F₂₄`.

```lean
def Short.Six.T21 : Short.Table.IncidenceTable (Fin 21) (Fin 25) :=
fun (f : Fin 25) ↦ {v : Fin 21 | ↑v ∈ Short.Six.rows.getD ↑f []}
```

Uses: [`Short.Six.rows`](#def-short-six-rows), [`Short.Table.IncidenceTable`](VERIFY.md#def-short-table-incidencetable).

<a id="def-short-six-numbers"></a>
**`Short.Six.Numbers`** (line 60). The six numbers of the lemma.

```lean
structure Short.Six.Numbers : Type
number of parameters: 0
fields:
  Short.Six.Numbers.x : ℝ
  Short.Six.Numbers.q : ℝ
  Short.Six.Numbers.a : ℝ
  Short.Six.Numbers.u : ℝ
  Short.Six.Numbers.k : ℝ
  Short.Six.Numbers.C : ℝ
constructor:
  Short.Six.Numbers.mk (x q a u k C : ℝ) : Short.Six.Numbers
```

<a id="def-short-six-frame"></a>
**`Short.Six.Frame`** (line 64). In the coordinates given by the linear bijection `g`, the vectors `v₁, v₇, v₁₄, v₃, v₀` are the standard basis and `v₁₅` is `(1,1,1,1,1)`, up to factors that are not 0.

```lean
structure Short.Six.Frame (g : PT4.E5 ≃ₗ[ℝ] PT4.E5) (x : Fin 21 → PT4.E5) : Prop
number of parameters: 2
fields:
  Short.Six.Frame.v1 : ∃ (s : ℝ), s ≠ 0 ∧ x 1 = s • g ![1, 0, 0, 0, 0]
  Short.Six.Frame.v7 : ∃ (s : ℝ), s ≠ 0 ∧ x 7 = s • g ![0, 1, 0, 0, 0]
  Short.Six.Frame.v14 : ∃ (s : ℝ), s ≠ 0 ∧ x 14 = s • g ![0, 0, 1, 0, 0]
  Short.Six.Frame.v3 : ∃ (s : ℝ), s ≠ 0 ∧ x 3 = s • g ![0, 0, 0, 1, 0]
  Short.Six.Frame.v0 : ∃ (s : ℝ), s ≠ 0 ∧ x 0 = s • g ![0, 0, 0, 0, 1]
  Short.Six.Frame.v15 : ∃ (s : ℝ), s ≠ 0 ∧ x 15 = s • g ![1, 1, 1, 1, 1]
constructor:
  Short.Six.Frame.mk {g : PT4.E5 ≃ₗ[ℝ] PT4.E5} {x : Fin 21 → PT4.E5}
    (v1 : ∃ (s : ℝ), s ≠ 0 ∧ x 1 = s • g ![1, 0, 0, 0, 0]) (v7 : ∃ (s : ℝ), s ≠ 0 ∧ x 7 = s • g ![0, 1, 0, 0, 0])
    (v14 : ∃ (s : ℝ), s ≠ 0 ∧ x 14 = s • g ![0, 0, 1, 0, 0]) (v3 : ∃ (s : ℝ), s ≠ 0 ∧ x 3 = s • g ![0, 0, 0, 1, 0])
    (v0 : ∃ (s : ℝ), s ≠ 0 ∧ x 0 = s • g ![0, 0, 0, 0, 1]) (v15 : ∃ (s : ℝ), s ≠ 0 ∧ x 15 = s • g ![1, 1, 1, 1, 1]) :
    Short.Six.Frame g x
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-short-six-shape"></a>
**`Short.Six.Shape`** (line 73). In the coordinates given by `g`, the forms `F₇`, `F₁₀`, `F₅` and the vector `v₁₆` have the printed shape with the six numbers `p`, up to factors that are not 0.

```lean
structure Short.Six.Shape (g : PT4.E5 ≃ₗ[ℝ] PT4.E5) (x : Fin 21 → PT4.E5) (h : Fin 25 → Module.Dual ℝ PT4.E5)
  (p : Short.Six.Numbers) : Prop
number of parameters: 4
fields:
  Short.Six.Shape.F7 : ∃ (s : ℝ), s ≠ 0 ∧ ∀ (y : PT4.E5), (h 7) (g y) = s * ![1, -p.x, 0, 0, p.x - 1] ⬝ᵥ y
  Short.Six.Shape.F10 : ∃ (s : ℝ), s ≠ 0 ∧ ∀ (y : PT4.E5), (h 10) (g y) = s * ![0, 0, 0, -p.q, 1] ⬝ᵥ y
  Short.Six.Shape.v16 : ∃ (s : ℝ), s ≠ 0 ∧ x 16 = s • g ![p.a, p.a, 1, p.k, p.a]
  Short.Six.Shape.F5 : ∃ (s : ℝ),
      s ≠ 0 ∧ ∀ (y : PT4.E5), (h 5) (g y) = s * ![-p.x, p.x ^ 2 - p.x * p.u + p.x + p.C, p.x * (p.u - p.x), 0, 0] ⬝ᵥ y
constructor:
  Short.Six.Shape.mk {g : PT4.E5 ≃ₗ[ℝ] PT4.E5} {x : Fin 21 → PT4.E5} {h : Fin 25 → Module.Dual ℝ PT4.E5}
    {p : Short.Six.Numbers} (F7 : ∃ (s : ℝ), s ≠ 0 ∧ ∀ (y : PT4.E5), (h 7) (g y) = s * ![1, -p.x, 0, 0, p.x - 1] ⬝ᵥ y)
    (F10 : ∃ (s : ℝ), s ≠ 0 ∧ ∀ (y : PT4.E5), (h 10) (g y) = s * ![0, 0, 0, -p.q, 1] ⬝ᵥ y)
    (v16 : ∃ (s : ℝ), s ≠ 0 ∧ x 16 = s • g ![p.a, p.a, 1, p.k, p.a])
    (F5 :
      ∃ (s : ℝ),
        s ≠ 0 ∧
          ∀ (y : PT4.E5), (h 5) (g y) = s * ![-p.x, p.x ^ 2 - p.x * p.u + p.x + p.C, p.x * (p.u - p.x), 0, 0] ⬝ᵥ y) :
    Short.Six.Shape g x h p
```

Uses: [`PT4.E5`](#def-pt4-e5), [`Short.Six.Numbers`](#def-short-six-numbers).

### File `CountingPolytopes/ShortProofs/TableCriterion.lean`

<a id="def-short-table-separating"></a>
**`Short.Table.Separating`** (line 49). For each two different vertices `v`, `w` there is a row that `v` is on and `w` is off.

```lean
def Short.Table.Separating : {V F : Type} → Short.Table.IncidenceTable V F → Prop :=
fun {V F : Type} (T : Short.Table.IncidenceTable V F) ↦ ∀ (v w : V), v ≠ w → ∃ (f : F), v ∈ T f ∧ w ∉ T f
```

Uses: [`Short.Table.IncidenceTable`](VERIFY.md#def-short-table-incidencetable).

<a id="def-short-table-rigid"></a>
**`Short.Table.Rigid`** (line 52). For each two realizations in `ℝ^(d+1)` there are a linear bijection `g` and numbers `c v > 0` with `x' v = c v • g (x v)`.

```lean
def Short.Table.Rigid : {V F : Type} → Short.Table.IncidenceTable V F → ℕ → Prop :=
fun {V F : Type} (T : Short.Table.IncidenceTable V F) (d : ℕ) ↦
  ∀ (x : V → Fin (d + 1) → ℝ) (h : F → Module.Dual ℝ (Fin (d + 1) → ℝ)) (x' : V → Fin (d + 1) → ℝ)
    (h' : F → Module.Dual ℝ (Fin (d + 1) → ℝ)),
    Short.Table.Realization T d x h →
      Short.Table.Realization T d x' h' →
        ∃ (g : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] Fin (d + 1) → ℝ) (c : V → ℝ), ∀ (v : V), 0 < c v ∧ x' v = c v • g (x v)
```

Uses: [`Short.Table.Realization`](VERIFY.md#def-short-table-realization), [`Short.Table.IncidenceTable`](VERIFY.md#def-short-table-incidencetable).

### File `CountingPolytopes/ShortProofs/UniqueState.lean`

<a id="def-short-hub-up"></a>
**`Short.Hub.Up`** (line 137). The row has its change `- → +` at place `m`, ignoring zero entries.

```lean
def Short.Hub.Up : ℕ → List ℤ → Prop :=
fun (m : ℕ) (r : List ℤ) ↦
  (∃ i < r.length, i < m ∧ r.getD i 0 < 0) ∧ (∀ i < m, r.getD i 0 ≤ 0) ∧ ∀ i < r.length, m ≤ i → 0 ≤ r.getD i 0
```

<a id="def-short-hub-zero"></a>
**`Short.Hub.Zero`** (line 141). **Descartes' rule for a row**: one positive zero `z`, between two given points; the row is negative before `z` and positive after `z`.

```lean
def Short.Hub.Zero : List ℤ → ℝ → Prop :=
fun (r : List ℤ) (z : ℝ) ↦
  PT4.HubN.evZ r z = 0 ∧ (∀ (t : ℝ), 0 < t → t < z → PT4.HubN.evZ r t < 0) ∧ ∀ (t : ℝ), z < t → 0 < PT4.HubN.evZ r t
```

Uses: [`PT4.HubN.evZ`](VERIFY.md#def-pt4-hubn-evz).

<a id="def-short-hub-block"></a>
**`Short.Hub.Block`** (line 168). The separators of a block: row after row the signs at two successive points are `-, +`.

```lean
def Short.Hub.Block : (List ℤ → ℕ) → ℝ → List (List ℤ) → List ℝ → Prop :=
fun (m : List ℤ → ℕ) (x : ℝ) (x_1 : List (List ℤ)) (x_2 : List ℝ) ↦
  List.brecOn (motive := fun (x : List (List ℤ)) ↦ ℝ → List ℝ → Prop) x_1 (Short.Hub.Block._f m) x x_2
```

<a id="def-short-hub-falls"></a>
**`Short.Hub.Falls`** (line 183). hence, in an increasing block, a nonpositive row forces every later row to be negative.

```lean
def Short.Hub.Falls : List ℝ → Prop :=
fun (l : List ℝ) ↦ List.Pairwise (fun (x y : ℝ) ↦ x ≤ 0 → y < 0) l
```

### File `Library/Caps/Defs.lean`

<a id="def-pt4-cap-t"></a>
**`PT4.Cap.T`** (line 45). The linear form on `ℝ^5` that belongs to a cell.

```lean
def PT4.Cap.T : {n : ℕ} → PT4.Cap.Cl n → Module.Dual ℝ PT4.Cap.E5 :=
fun {n : ℕ} (s : PT4.Cap.Cl n) ↦
  LinearMap.proj 4 - Real.cos (PT4.Cap.ang s.1) • LinearMap.proj 0 - Real.sin (PT4.Cap.ang s.1) • LinearMap.proj 1 -
      Real.cos (PT4.Cap.ang s.2) • LinearMap.proj 2 -
    Real.sin (PT4.Cap.ang s.2) • LinearMap.proj 3
```

Uses: [`PT4.Cap.Cl`](VERIFY.md#def-pt4-cap-cl), [`PT4.Cap.ang`](VERIFY.md#def-pt4-cap-ang), [`PT4.Cap.E5`](VERIFY.md#def-pt4-cap-e5).

<a id="def-pt4-cap-a"></a>
**`PT4.Cap.A`** (line 65). The level of a polygon vertex.

```lean
def PT4.Cap.A : {n : ℕ} → ZMod n → ℝ :=
fun {n : ℕ} (k : ZMod n) ↦ Real.cos (PT4.Cap.th n / 2) - Real.cos (PT4.Cap.ang k - PT4.Cap.th n / 2)
```

Uses: [`PT4.Cap.th`](VERIFY.md#def-pt4-cap-th), [`PT4.Cap.ang`](VERIFY.md#def-pt4-cap-ang).

<a id="def-pt4-cap-kind-bd"></a>
**`PT4.Cap.Kind.bd`** (line 88). The rim of a cap of each kind: the cells whose form is 0 at the cap, as differences to its centre.

```lean
def PT4.Cap.Kind.bd : PT4.Cap.Kind → List (ℤ × ℤ) :=
fun (x : PT4.Cap.Kind) ↦
  match x with
  | PT4.Cap.Kind.D => [(-1, 0), (2, 0), (0, 1), (0, -1), (1, 1), (1, -1)]
  | PT4.Cap.Kind.D' => [(0, -1), (0, 2), (1, 0), (-1, 0), (1, 1), (-1, 1)]
  | PT4.Cap.Kind.X => [(2, 0), (-2, 0), (1, 1), (1, -1), (-1, 1), (-1, -1)]
  | PT4.Cap.Kind.X' => [(0, 2), (0, -2), (1, 1), (1, -1), (-1, 1), (-1, -1)]
  | PT4.Cap.Kind.O => [(1, 0), (-1, 0), (0, 1), (0, -1)]
```

Uses: [`PT4.Cap.Kind`](VERIFY.md#def-pt4-cap-kind).

<a id="def-pt4-cap-inbd"></a>
**`PT4.Cap.InBd`** (line 100). The cell s carries the cap of kind k with centre c.

```lean
def PT4.Cap.InBd : {n : ℕ} → PT4.Cap.Kind → PT4.Cap.Cl n → PT4.Cap.Cl n → Prop :=
fun {n : ℕ} (k : PT4.Cap.Kind) (c s : PT4.Cap.Cl n) ↦ ∃ e ∈ k.bd, s = PT4.Cap.shift c e
```

Uses: [`PT4.Cap.shift`](VERIFY.md#def-pt4-cap-shift), [`PT4.Cap.Kind.bd`](#def-pt4-cap-kind-bd), [`PT4.Cap.Cl`](VERIFY.md#def-pt4-cap-cl), [`PT4.Cap.Kind`](VERIFY.md#def-pt4-cap-kind).

<a id="def-pt4-cap-far"></a>
**`PT4.Cap.Far`** (line 140). Residues at distance at least 3.

```lean
def PT4.Cap.Far : {n : ℕ} → ZMod n → ZMod n → Prop :=
fun {n : ℕ} (a b : ZMod n) ↦ a ≠ b ∧ a ≠ b + 1 ∧ a ≠ b + 2 ∧ b ≠ a + 1 ∧ b ≠ a + 2
```

<a id="def-pt4-cap-dom"></a>
**`PT4.Cap.Dom`** (line 143). A domino cap with centre (i,j).

```lean
def PT4.Cap.Dom : {n : ℕ} →
  {E : Type} →
    [inst : AddCommGroup E] →
      [inst_1 : _root_.Module ℝ E] →
        (ZMod n → ZMod n → Module.Dual ℝ E) → (ZMod n → ZMod n → Prop) → ZMod n → ZMod n → Prop :=
fun {n : ℕ} {E : Type} [AddCommGroup E] [_root_.Module ℝ E] (F : ZMod n → ZMod n → Module.Dual ℝ E)
    (ok : ZMod n → ZMod n → Prop) (i j : ZMod n) ↦
  (ok (i - 1) j ∧ ok (i + 2) j ∧ ok i (j + 1) ∧ ok (i + 1) (j + 1) ∧ ok i (j - 1) ∧ ok (i + 1) (j - 1)) ∧
    ∃ (W : E),
      ∀ (t r : ZMod n),
        ok t r →
          0 ≤ (F t r) W ∧
            ((F t r) W = 0 ↔ r = j ∧ (t = i - 1 ∨ t = i + 2) ∨ (r = j + 1 ∨ r = j - 1) ∧ (t = i ∨ t = i + 1))
```

<a id="def-pt4-cap-plus"></a>
**`PT4.Cap.Plus`** (line 149). A plus cap with centre (i,j).

```lean
def PT4.Cap.Plus : {n : ℕ} →
  {E : Type} →
    [inst : AddCommGroup E] →
      [inst_1 : _root_.Module ℝ E] →
        (ZMod n → ZMod n → Module.Dual ℝ E) → (ZMod n → ZMod n → Prop) → ZMod n → ZMod n → Prop :=
fun {n : ℕ} {E : Type} [AddCommGroup E] [_root_.Module ℝ E] (F : ZMod n → ZMod n → Module.Dual ℝ E)
    (ok : ZMod n → ZMod n → Prop) (i j : ZMod n) ↦
  (ok (i - 2) j ∧ ok (i + 2) j ∧ ok (i - 1) (j + 1) ∧ ok (i + 1) (j + 1) ∧ ok (i - 1) (j - 1) ∧ ok (i + 1) (j - 1)) ∧
    ∃ (W : E),
      ∀ (t r : ZMod n),
        ok t r →
          0 ≤ (F t r) W ∧
            ((F t r) W = 0 ↔ r = j ∧ (t = i - 2 ∨ t = i + 2) ∨ (r = j + 1 ∨ r = j - 1) ∧ (t = i - 1 ∨ t = i + 1))
```

<a id="def-pt4-cap-side"></a>
**`PT4.Cap.Side`** (line 155). One factor: V are the polygon vertices of this factor (columns t), U those of the other one (rows r).

```lean
structure PT4.Cap.Side {n : ℕ} {E : Type} [AddCommGroup E] [_root_.Module ℝ E] (V U : ZMod n → E)
  (F : ZMod n → ZMod n → Module.Dual ℝ E) (ok : ZMod n → ZMod n → Prop) : Prop
number of parameters: 8
fields:
  PT4.Cap.Side.fv : ∀ (t r : ZMod n),
      ok t r → ∀ (i : ZMod n), 0 ≤ (F t r) (V i) ∧ ((F t r) (V i) = 0 ↔ t = i ∨ t = i + 1)
  PT4.Cap.Side.fu : ∀ (t r : ZMod n),
      ok t r → ∀ (j : ZMod n), 0 ≤ (F t r) (U j) ∧ ((F t r) (U j) = 0 ↔ r = j ∨ r = j + 1)
  PT4.Cap.Side.dom3 : ∀ (j : ZMod n),
      ∃ (i₁ : ZMod n) (i₂ : ZMod n) (i₃ : ZMod n),
        PT4.Cap.Far i₁ i₂ ∧
          PT4.Cap.Far i₁ i₃ ∧ PT4.Cap.Far i₂ i₃ ∧ PT4.Cap.Dom F ok i₁ j ∧ PT4.Cap.Dom F ok i₂ j ∧ PT4.Cap.Dom F ok i₃ j
  PT4.Cap.Side.dom1 : ∀ (i : ZMod n), ∃ (j : ZMod n), PT4.Cap.Dom F ok i j
  PT4.Cap.Side.plus : ∀ (i : ZMod n), ∃ (j : ZMod n), PT4.Cap.Plus F ok i j
constructor:
  PT4.Cap.Side.mk {n : ℕ} {E : Type} [AddCommGroup E] [_root_.Module ℝ E] {V U : ZMod n → E}
    {F : ZMod n → ZMod n → Module.Dual ℝ E} {ok : ZMod n → ZMod n → Prop}
    (fv : ∀ (t r : ZMod n), ok t r → ∀ (i : ZMod n), 0 ≤ (F t r) (V i) ∧ ((F t r) (V i) = 0 ↔ t = i ∨ t = i + 1))
    (fu : ∀ (t r : ZMod n), ok t r → ∀ (j : ZMod n), 0 ≤ (F t r) (U j) ∧ ((F t r) (U j) = 0 ↔ r = j ∨ r = j + 1))
    (dom3 :
      ∀ (j : ZMod n),
        ∃ (i₁ : ZMod n) (i₂ : ZMod n) (i₃ : ZMod n),
          PT4.Cap.Far i₁ i₂ ∧
            PT4.Cap.Far i₁ i₃ ∧
              PT4.Cap.Far i₂ i₃ ∧ PT4.Cap.Dom F ok i₁ j ∧ PT4.Cap.Dom F ok i₂ j ∧ PT4.Cap.Dom F ok i₃ j)
    (dom1 : ∀ (i : ZMod n), ∃ (j : ZMod n), PT4.Cap.Dom F ok i j)
    (plus : ∀ (i : ZMod n), ∃ (j : ZMod n), PT4.Cap.Plus F ok i j) : PT4.Cap.Side V U F ok
```

Uses: [`PT4.Cap.Dom`](#def-pt4-cap-dom), [`PT4.Cap.Far`](#def-pt4-cap-far), [`PT4.Cap.Plus`](#def-pt4-cap-plus).

### File `Library/CapsAllDims/Base.lean`

<a id="def-pt4-dim-crs"></a>
**`PT4.Dim.crs`** (line 226). The cells of a cross over the pair cell (t, r) of the place l.

```lean
def PT4.Dim.crs : {m n : ℕ} → Fin m → ZMod n → ZMod n → ZMod n → (Fin m → ZMod n) → PT4.Dim.Ce (m + 1) n :=
fun {m n : ℕ} (l : Fin m) (t r c : ZMod n) (e : Fin m → ZMod n) ↦
  Fin.cons t (Function.update (fun (j : Fin m) ↦ c + e j) l r)
```

Uses: [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce).

### File `Library/CapsAllDims/Cross.lean`

<a id="def-pt4-dim-cross-sg"></a>
**`PT4.Dim.Cross.sg`** (line 98). The two steps of a cross.

```lean
def PT4.Dim.Cross.sg : (n : ℕ) → Bool → ZMod n :=
fun (n : ℕ) (x : Bool) ↦
  match x with
  | true => 1
  | false => -1
```

<a id="def-pt4-dim-cross-off"></a>
**`PT4.Dim.Cross.off`** (line 102). The cells of the cross next to the middle cell.

```lean
def PT4.Dim.Cross.off : {m : ℕ} → (n : ℕ) → Fin m → Bool → Fin m → ZMod n :=
fun {m : ℕ} (n : ℕ) (j : Fin m) (b : Bool) ↦ Pi.single j (PT4.Dim.Cross.sg n b)
```

Uses: [`PT4.Dim.Cross.sg`](#def-pt4-dim-cross-sg).

### File `Library/CapsAllDims/Defs.lean`

<a id="def-pt4-dim-v4"></a>
**`PT4.Dim.V4`** (line 100). The labels of the vectors that belong to one pair of planes: the vertices of two regular `n`-gons, and eight families of `n` caps.

```lean
@[reducible] def PT4.Dim.V4 : ℕ → Type :=
fun (n : ℕ) ↦ (ZMod n ⊕ ZMod n) ⊕ Fin 8 × ZMod n
```

<a id="def-pt4-dim-g4"></a>
**`PT4.Dim.g4`** (line 101). The vectors in `ℝ^5` with the labels `V4 n`: the vertices of the two polygons, and the caps.

```lean
def PT4.Dim.g4 : (n : ℕ) → PT4.Dim.V4 n → PT4.Cap.E5 :=
fun (n : ℕ) (x : PT4.Dim.V4 n) ↦
  match x with
  | Sum.inl (Sum.inl i) => PT4.Cap.VE i
  | Sum.inl (Sum.inr j) => PT4.Cap.UE j
  | Sum.inr a => PT4.Cap.cap (PT4.Cap.fam a.1).1 (PT4.Cap.fce a)
```

Uses: [`PT4.Cap.fce`](VERIFY.md#def-pt4-cap-fce), [`PT4.Cap.VE`](VERIFY.md#def-pt4-cap-ve), [`PT4.Cap.fam`](VERIFY.md#def-pt4-cap-fam), [`PT4.Cap.UE`](VERIFY.md#def-pt4-cap-ue), [`PT4.Cap.cap`](VERIFY.md#def-pt4-cap-cap), [`PT4.Dim.V4`](#def-pt4-dim-v4), [`PT4.Cap.Kind`](VERIFY.md#def-pt4-cap-kind), [`PT4.Cap.E5`](VERIFY.md#def-pt4-cap-e5).

<a id="def-pt4-dim-i4"></a>
**`PT4.Dim.I4`** (line 105). The table of a pair: the vector a is on the cell s.

```lean
def PT4.Dim.I4 : {n : ℕ} → PT4.Cap.Cl n → PT4.Dim.V4 n → Prop :=
fun {n : ℕ} (s : PT4.Cap.Cl n) (x : PT4.Dim.V4 n) ↦
  match x with
  | Sum.inl (Sum.inl i) => s.1 = i ∨ s.1 = i + 1
  | Sum.inl (Sum.inr j) => s.2 = j ∨ s.2 = j + 1
  | Sum.inr a => PT4.Cap.InBd (PT4.Cap.fam a.1).1 (PT4.Cap.fce a) s
```

Uses: [`PT4.Cap.fce`](VERIFY.md#def-pt4-cap-fce), [`PT4.Cap.InBd`](#def-pt4-cap-inbd), [`PT4.Cap.Cl`](VERIFY.md#def-pt4-cap-cl), [`PT4.Cap.fam`](VERIFY.md#def-pt4-cap-fam), [`PT4.Dim.V4`](#def-pt4-dim-v4), [`PT4.Cap.Kind`](VERIFY.md#def-pt4-cap-kind).

<a id="def-pt4-dim-pr"></a>
**`PT4.Dim.pr`** (line 110). The labels of the pair (0, l.succ) among the forced vectors.

```lean
def PT4.Dim.pr : {m n : ℕ} → Fin m → PT4.Dim.V4 n → PT4.Dim.Bs m n :=
fun {m n : ℕ} (l : Fin m) (x : PT4.Dim.V4 n) ↦
  match x with
  | Sum.inl (Sum.inl i) => Sum.inl (0, i)
  | Sum.inl (Sum.inr j) => Sum.inl (l.succ, j)
  | Sum.inr a => Sum.inr (l, a)
```

Uses: [`PT4.Dim.Bs`](VERIFY.md#def-pt4-dim-bs-2), [`PT4.Dim.V4`](#def-pt4-dim-v4).

<a id="def-pt4-dim-bx"></a>
**`PT4.Dim.Bx`** (line 163). The box with centre c and half side 150 k q.

```lean
def PT4.Dim.Bx : {k n : ℕ} → ℕ → PT4.Dim.Ce k n → PT4.Dim.Ce k n → Prop :=
fun {k n : ℕ} (q : ℕ) (c t : PT4.Dim.Ce k n) ↦
  ∃ (a : Fin k → ℤ), (∀ (i : Fin k), |a i| < 150 * ↑k * ↑q) ∧ ∀ (i : Fin k), t i = c i + ↑(a i)
```

Uses: [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce).

<a id="def-pt4-dim-of"></a>
**`PT4.Dim.Of`** (line 165). Offsets of the 2k cells, one integer vector for each place and each sign.

```lean
@[reducible] def PT4.Dim.Of : ℕ → Type :=
fun (k : ℕ) ↦ Fin k → Bool → Fin k → ℤ
```

<a id="def-pt4-dim-small"></a>
**`PT4.Dim.Small`** (line 167). Each coordinate of each offset has an absolute value of at most `q`.

```lean
def PT4.Dim.Small : {k : ℕ} → ℕ → PT4.Dim.Of k → Prop :=
fun {k : ℕ} (q : ℕ) (e : PT4.Dim.Of k) ↦ ∀ (l : Fin k) (b : Bool) (i : Fin k), |e l b i| ≤ ↑q
```

Uses: [`PT4.Dim.Of`](#def-pt4-dim-of).

<a id="def-pt4-dim-pc"></a>
**`PT4.Dim.pc`** (line 168). The cells c +- 100 k q e_l + offset.

```lean
def PT4.Dim.pc : {k n : ℕ} → ℕ → PT4.Dim.Ce k n → PT4.Dim.Of k → Fin k → Bool → PT4.Dim.Ce k n :=
fun {k n : ℕ} (q : ℕ) (c : PT4.Dim.Ce k n) (e : PT4.Dim.Of k) (l : Fin k) (b : Bool) (i : Fin k) ↦
  c i + ↑((if i = l then if b = true then 100 * ↑k * ↑q else -(100 * ↑k * ↑q) else 0) + e l b i)
```

Uses: [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce), [`PT4.Dim.Of`](#def-pt4-dim-of).

<a id="def-pt4-dim-inbx"></a>
**`PT4.Dim.InBx`** (line 172). The vector is a general cap (even d) with centre c inside the box, normalized by the value -1 at the centre.

```lean
structure PT4.Dim.InBx {k n : ℕ} (q : ℕ) (c : PT4.Dim.Ce k n) (w : PT4.Dim.Sp k) : Prop
number of parameters: 5
fields:
  PT4.Dim.InBx.ctr : (PT4.Dim.TT c) w = -1
  PT4.Dim.InBx.ht : 0 < w.2
  PT4.Dim.InBx.box : ∀ (t : PT4.Dim.Ce k n), (PT4.Dim.TT t) w ≤ 0 → PT4.Dim.Bx q c t
  PT4.Dim.InBx.ker : ∀ (x : PT4.Dim.Sp k),
      (∀ (t : PT4.Dim.Ce k n), (PT4.Dim.TT t) w = 0 → (PT4.Dim.TT t) x = 0) → ∃ (r : ℝ), x = r • w
constructor:
  PT4.Dim.InBx.mk {k n q : ℕ} {c : PT4.Dim.Ce k n} {w : PT4.Dim.Sp k} (ctr : (PT4.Dim.TT c) w = -1) (ht : 0 < w.2)
    (box : ∀ (t : PT4.Dim.Ce k n), (PT4.Dim.TT t) w ≤ 0 → PT4.Dim.Bx q c t)
    (ker :
      ∀ (x : PT4.Dim.Sp k),
        (∀ (t : PT4.Dim.Ce k n), (PT4.Dim.TT t) w = 0 → (PT4.Dim.TT t) x = 0) → ∃ (r : ℝ), x = r • w) :
    PT4.Dim.InBx q c w
```

Uses: [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce), [`PT4.Dim.TT`](VERIFY.md#def-pt4-dim-tt), [`PT4.Dim.Bx`](#def-pt4-dim-bx).

<a id="def-pt4-dim-inbxo"></a>
**`PT4.Dim.InBxO`** (line 178). The same for odd d; the value -1 is taken at the centre with the sign +.

```lean
structure PT4.Dim.InBxO {k n : ℕ} (q : ℕ) (c : PT4.Dim.Ce k n) (w : PT4.Dim.Sp k × ℝ) : Prop
number of parameters: 5
fields:
  PT4.Dim.InBxO.ctr : (PT4.Dim.TT c) w.1 = -1
  PT4.Dim.InBxO.ht : 0 < 2 * w.1.2 + w.2
  PT4.Dim.InBxO.up : 0 < w.2
  PT4.Dim.InBxO.box : ∀ (s : PT4.Dim.Ce k n × Bool), (PT4.Dim.TO s) w ≤ 0 → PT4.Dim.Bx q c s.1
  PT4.Dim.InBxO.ker : ∀ (x : PT4.Dim.Sp k × ℝ),
      (∀ (s : PT4.Dim.Ce k n × Bool), (PT4.Dim.TO s) w = 0 → (PT4.Dim.TO s) x = 0) → ∃ (r : ℝ), x = r • w
constructor:
  PT4.Dim.InBxO.mk {k n q : ℕ} {c : PT4.Dim.Ce k n} {w : PT4.Dim.Sp k × ℝ} (ctr : (PT4.Dim.TT c) w.1 = -1)
    (ht : 0 < 2 * w.1.2 + w.2) (up : 0 < w.2)
    (box : ∀ (s : PT4.Dim.Ce k n × Bool), (PT4.Dim.TO s) w ≤ 0 → PT4.Dim.Bx q c s.1)
    (ker :
      ∀ (x : PT4.Dim.Sp k × ℝ),
        (∀ (s : PT4.Dim.Ce k n × Bool), (PT4.Dim.TO s) w = 0 → (PT4.Dim.TO s) x = 0) → ∃ (r : ℝ), x = r • w) :
    PT4.Dim.InBxO q c w
```

Uses: [`PT4.Dim.TO`](VERIFY.md#def-pt4-dim-to), [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce), [`PT4.Dim.TT`](VERIFY.md#def-pt4-dim-tt), [`PT4.Dim.Bx`](#def-pt4-dim-bx).

### File `Library/CapsAllDims/Glue.lean`

<a id="def-pt4-dim-glue-p0"></a>
**`PT4.Dim.Glue.p0`** (line 224). The part of the polygon 0 and the height, as a vector of a pair.

```lean
def PT4.Dim.Glue.p0 : {m : ℕ} → PT4.Dim.Sp (m + 1) →ₗ[ℝ] PT4.Cap.E5 :=
fun {m : ℕ} ↦
  { toFun := fun (y : PT4.Dim.Sp (m + 1)) ↦ ![y.1 0 0, y.1 0 1, 0, 0, y.2], map_add' := PT4.Dim.Glue.p0._proof_3,
    map_smul' := PT4.Dim.Glue.p0._proof_4 }
```

Uses: [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`PT4.Cap.E5`](VERIFY.md#def-pt4-cap-e5).

<a id="def-pt4-dim-glue-p1"></a>
**`PT4.Dim.Glue.p1`** (line 229). The part of the polygon l.succ, as a vector of a pair.

```lean
def PT4.Dim.Glue.p1 : {m : ℕ} → Fin m → PT4.Dim.Sp (m + 1) →ₗ[ℝ] PT4.Cap.E5 :=
fun {m : ℕ} (l : Fin m) ↦
  { toFun := fun (y : PT4.Dim.Sp (m + 1)) ↦ ![0, 0, y.1 l.succ 0, y.1 l.succ 1, 0],
    map_add' := PT4.Dim.Glue.p1._proof_1 l, map_smul' := PT4.Dim.Glue.p1._proof_2 l }
```

Uses: [`PT4.Dim.Sp`](VERIFY.md#def-pt4-dim-sp), [`PT4.Cap.E5`](VERIFY.md#def-pt4-cap-e5).

### File `Library/CapsAllDims/Link.lean`

<a id="def-pt4-dim-dlk-dv"></a>
**`PT4.Dim.DLk.dv`** (line 56). The unit vector of a residue.

```lean
def PT4.Dim.DLk.dv : {n : ℕ} → ZMod n → Fin 2 → ℝ :=
fun {n : ℕ} (t : ZMod n) ↦ ![Real.cos (PT4.Cap.ang t), Real.sin (PT4.Cap.ang t)]
```

Uses: [`PT4.Cap.ang`](VERIFY.md#def-pt4-cap-ang).

<a id="def-pt4-dim-dlk-v"></a>
**`PT4.Dim.DLk.V`** (line 58). The level 1 - cos (j th).

```lean
def PT4.Dim.DLk.V : ℕ → ℤ → ℝ :=
fun (n : ℕ) (j : ℤ) ↦ 1 - Real.cos (↑j * PT4.Cap.th n)
```

Uses: [`PT4.Cap.th`](VERIFY.md#def-pt4-cap-th).

<a id="def-pt4-dim-dlk-cu"></a>
**`PT4.Dim.DLk.cu`** (line 154). The cell c + a e_m.

```lean
def PT4.Dim.DLk.cu : {n k : ℕ} → PT4.Dim.Ce k n → Fin k → ℤ → PT4.Dim.Ce k n :=
fun {n k : ℕ} (c : PT4.Dim.Ce k n) (m : Fin k) (a : ℤ) ↦ Function.update c m (c m + ↑a)
```

Uses: [`PT4.Dim.Ce`](VERIFY.md#def-pt4-dim-ce).

### File `Library/CapsFour/Defs.lean`

<a id="def-pt4-cap-fb"></a>
**`PT4.Cap.FB`** (line 39). The cell is a boundary cell of a forced cap.

```lean
def PT4.Cap.FB : {n : ℕ} → PT4.Cap.Cl n → Prop :=
fun {n : ℕ} (s : PT4.Cap.Cl n) ↦ ∃ (a : Fin 8 × ZMod n), PT4.Cap.InBd (PT4.Cap.fam a.1).1 (PT4.Cap.fce a) s
```

Uses: [`PT4.Cap.fce`](VERIFY.md#def-pt4-cap-fce), [`PT4.Cap.InBd`](#def-pt4-cap-inbd), [`PT4.Cap.Cl`](VERIFY.md#def-pt4-cap-cl), [`PT4.Cap.fam`](VERIFY.md#def-pt4-cap-fam), [`PT4.Cap.Kind`](VERIFY.md#def-pt4-cap-kind).

### File `Library/CompanionPaper/TypeNumbers.lean`

<a id="def-uniquepolytopes-remark13-typenumber"></a>
**`UniquePolytopes.Remark13.typeNumber`** (line 72). The number of the types without labels.

```lean
def UniquePolytopes.Remark13.typeNumber : ℕ → ℕ → ℕ :=
fun (N d : ℕ) ↦ Nat.card (UniquePolytopes.Remark13.Types N d)
```

Uses: [`UniquePolytopes.Remark13.Types`](VERIFY.md#def-uniquepolytopes-remark13-types).

<a id="def-uniquepolytopes-remark13-padrolphilippesantos-theorem-1-1"></a>
**`UniquePolytopes.Remark13.PadrolPhilippeSantos_Theorem_1_1`** (line 127). The statement of a published theorem, Padrol, Philippe and Santos 2024, Theorem 1.1: a lower bound for the number of the labelled types. It is assumed where it is used, and it is not proved here.

```lean
def UniquePolytopes.Remark13.PadrolPhilippeSantos_Theorem_1_1 : Prop :=
∀ (d : ℕ),
  3 < d →
    ∀ (δ : ℝ),
      0 < δ →
        ∃ (N0 : ℕ), ∀ (N : ℕ), N0 ≤ N → ↑N.factorial ^ (↑d - 2 - δ) ≤ ↑(UniquePolytopes.Remark13.labelledNumber N d)
```

Uses: [`UniquePolytopes.Remark13.labelledNumber`](VERIFY.md#def-uniquepolytopes-remark13-labellednumber).

### File `Library/ComplexSolutions/SlackIdeal.lean`

<a id="def-pl-f2-ni"></a>
**`PL.F2.NI`** (line 48). The non-incident pairs (facet, vertex): the variables of the slack ideal.

```lean
@[reducible] def PL.F2.NI : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Type :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦ { p : PT4Fin.Fct v × ι // p.2 ∉ ↑p.1 }
```

Uses: [`PT4Fin.hom`](#def-pt4fin-hom), [`PU6.IsFace`](VERIFY.md#def-pu6-isface), [`PT4Fin.Fct`](#def-pt4fin-fct), [`PT4Fin.Eh`](#def-pt4fin-eh).

<a id="def-pl-f2-symslack"></a>
**`PL.F2.symSlack`** (line 52). The symbolic slack matrix.

```lean
def PL.F2.symSlack : {ι : Type} →
  {d : ℕ} → (v : ι → Fin d → ℝ) → Matrix (PT4Fin.Fct v) ι (MvPolynomial (PL.F2.NI v) ℂ) :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (F : PT4Fin.Fct v) (i : ι) ↦
  if h : i ∉ ↑F then MvPolynomial.X ⟨(F, i), h⟩ else 0
```

Uses: [`PL.F2.NI`](#def-pl-f2-ni), [`PT4Fin.hom`](#def-pt4fin-hom), [`PU6.IsFace`](VERIFY.md#def-pu6-isface), [`PT4Fin.Fct`](#def-pt4fin-fct), [`PT4Fin.Eh`](#def-pt4fin-eh).

<a id="def-pl-f2-minorideal"></a>
**`PL.F2.minorIdeal`** (line 55). The ideal of the (d+2)-minors of the symbolic slack matrix.

```lean
def PL.F2.minorIdeal : {ι : Type} → {d : ℕ} → (v : ι → Fin d → ℝ) → Ideal (MvPolynomial (PL.F2.NI v) ℂ) :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  Ideal.span
    {f : MvPolynomial (PL.F2.NI v) ℂ |
      ∃ (r : Fin (d + 2) → PT4Fin.Fct v) (c : Fin (d + 2) → ι), f = ((PL.F2.symSlack v).submatrix r c).det}
```

Uses: [`PL.F2.NI`](#def-pl-f2-ni), [`PT4Fin.Fct`](#def-pt4fin-fct), [`PL.F2.symSlack`](#def-pl-f2-symslack).

<a id="def-pl-f2-slackideal"></a>
**`PL.F2.slackIdeal`** (line 59). **the slack ideal**: the saturation by the product of all variables.

```lean
def PL.F2.slackIdeal : {ι : Type} → {d : ℕ} → (v : ι → Fin d → ℝ) → Ideal (MvPolynomial (PL.F2.NI v) ℂ) :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  {
    carrier :=
      {f : MvPolynomial (PL.F2.NI v) ℂ |
        ∃ (k : ℕ), (∏ᶠ (p : PL.F2.NI v), MvPolynomial.X p) ^ k * f ∈ PL.F2.minorIdeal v},
    add_mem' := @PL.F2.slackIdeal._proof_1 ι d v, zero_mem' := PL.F2.slackIdeal._proof_2 v,
    smul_mem' := PL.F2.slackIdeal._proof_3 v }
```

Uses: [`PL.F2.NI`](#def-pl-f2-ni), [`PL.F2.minorIdeal`](#def-pl-f2-minorideal).

<a id="def-pl-f2-istoric"></a>
**`PL.F2.IsToric`** (line 83). A toric ideal: the kernel of a map x_j -> t^(A_j) into a Laurent polynomial ring.

```lean
def PL.F2.IsToric : {σ : Type} → Ideal (MvPolynomial σ ℂ) → Prop :=
fun {σ : Type} (I : Ideal (MvPolynomial σ ℂ)) ↦
  ∃ (n : ℕ) (A : σ → Fin n → ℤ), I = RingHom.ker (MvPolynomial.aeval fun (j : σ) ↦ AddMonoidAlgebra.single (A j) 1)
```

### File `Library/DimFour/Defs.lean`

<a id="def-pt4-e5"></a>
**`PT4.E5`** (line 22). The space `ℝ^5`: five real coordinates.

```lean
@[reducible] def PT4.E5 : Type :=
Fin 5 → ℝ
```

### File `Library/DimFour/Zero.lean`

<a id="def-pt4-z-pull"></a>
**`PT4.Z.pull`** (line 212). The coordinates of the form f in the frame g.

```lean
def PT4.Z.pull : (PT4.E5 ≃ₗ[ℝ] PT4.E5) → PT4.E5 → PT4.E5 :=
fun (g : PT4.E5 ≃ₗ[ℝ] PT4.E5) (f : PT4.E5) (k : Fin 5) ↦ f ⬝ᵥ g fun (j : Fin 5) ↦ if k = j then 1 else 0
```

Uses: [`PT4.E5`](#def-pt4-e5).

### File `Library/FinitelyManyFacets/Main.lean`

<a id="def-pt4fin-eh"></a>
**`PT4Fin.Eh`** (line 83). The space `ℝ × ℝ^d`, in which the point `x` of `ℝ^d` is the vector `(1, x)`.

```lean
@[reducible] def PT4Fin.Eh : ℕ → Type :=
fun (d : ℕ) ↦ ℝ × (Fin d → ℝ)
```

<a id="def-pt4fin-isfacet"></a>
**`PT4Fin.IsFacet`** (line 407). `Z` is the vertex set of a facet: a maximal proper face.

```lean
def PT4Fin.IsFacet : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Set ι → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) ↦
  PU6.IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ (Z' : Set ι), PU6.IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ
```

Uses: [`PU6.IsFace`](VERIFY.md#def-pu6-isface).

<a id="def-pt4fin-hom"></a>
**`PT4Fin.hom`** (line 412). The homogenized vertices.

```lean
@[reducible] def PT4Fin.hom : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → ι → PT4Fin.Eh d :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (i : ι) ↦ (1, v i)
```

Uses: [`PT4Fin.Eh`](#def-pt4fin-eh).

<a id="def-pt4fin-fct"></a>
**`PT4Fin.Fct`** (line 418). The faces of rank `d` (affine dimension `d - 1`).

```lean
@[reducible] def PT4Fin.Fct : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Type :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  { Z : Set ι // PU6.IsFace v Z ∧ Module.finrank ℝ ↥(Submodule.span ℝ (PT4Fin.hom v '' Z)) = d }
```

Uses: [`PT4Fin.hom`](#def-pt4fin-hom), [`PU6.IsFace`](VERIFY.md#def-pu6-isface), [`PT4Fin.Eh`](#def-pt4fin-eh).

### File `Library/Hub/Chain.lean`

<a id="def-pt4-hubn-fr"></a>
**`PT4.HubN.Fr`** (line 36). The five frame points and the two lines, as given by `Real.basis`.

```lean
structure PT4.HubN.Fr (x : PT4.HubN.V → PT4.E5) : Prop
number of parameters: 1
fields:
  PT4.HubN.Fr.A0 : PT4.HubN.Pm (x (PT4.HubN.V.A 0)) ![1, 0, 0, 0, 0]
  PT4.HubN.Fr.Z0 : PT4.HubN.Pm (x (PT4.HubN.V.Z 0)) ![1, 1, 0, 0, 0]
  PT4.HubN.Fr.A1 : PT4.HubN.Pm (x (PT4.HubN.V.A 1)) ![1, 1, 0, 1, 0]
  PT4.HubN.Fr.Z1 : PT4.HubN.Pm (x (PT4.HubN.V.Z 1)) ![1, 1, 1, 1, 0]
  PT4.HubN.Fr.A2 : PT4.HubN.Pm (x (PT4.HubN.V.A 2)) ![1, 1, 1, 1, 1]
  PT4.HubN.Fr.lk : ∀ (B : PT4.E5), B ⬝ᵥ x (PT4.HubN.V.s 2) = 0 → B ⬝ᵥ x (PT4.HubN.V.s 3) = 0 → B 1 = 0 ∧ B 2 = 0
  PT4.HubN.Fr.lh : ∀ (B : PT4.E5), B ⬝ᵥ x (PT4.HubN.V.s 0) = 0 → B ⬝ᵥ x (PT4.HubN.V.s 1) = 0 → B 3 = 0 ∧ B 4 = 0
constructor:
  PT4.HubN.Fr.mk {x : PT4.HubN.V → PT4.E5} (A0 : PT4.HubN.Pm (x (PT4.HubN.V.A 0)) ![1, 0, 0, 0, 0])
    (Z0 : PT4.HubN.Pm (x (PT4.HubN.V.Z 0)) ![1, 1, 0, 0, 0]) (A1 : PT4.HubN.Pm (x (PT4.HubN.V.A 1)) ![1, 1, 0, 1, 0])
    (Z1 : PT4.HubN.Pm (x (PT4.HubN.V.Z 1)) ![1, 1, 1, 1, 0]) (A2 : PT4.HubN.Pm (x (PT4.HubN.V.A 2)) ![1, 1, 1, 1, 1])
    (lk : ∀ (B : PT4.E5), B ⬝ᵥ x (PT4.HubN.V.s 2) = 0 → B ⬝ᵥ x (PT4.HubN.V.s 3) = 0 → B 1 = 0 ∧ B 2 = 0)
    (lh : ∀ (B : PT4.E5), B ⬝ᵥ x (PT4.HubN.V.s 0) = 0 → B ⬝ᵥ x (PT4.HubN.V.s 1) = 0 → B 3 = 0 ∧ B 4 = 0) : PT4.HubN.Fr x
```

Uses: [`PT4.HubN.V`](VERIFY.md#def-pt4-hubn-v), [`PT4.E5`](#def-pt4-e5), [`PT4.HubN.Pm`](#def-pt4-hubn-pm).

### File `Library/Hub/Closure.lean`

<a id="def-pt4-hubn-pt"></a>
**`PT4.HubN.Pt`** (line 32). The explicit points.

```lean
def PT4.HubN.Pt : ℝ → ℝ → ℝ → PT4.HubN.V → PT4.E5 :=
fun (H D s : ℝ) (x : PT4.HubN.V) ↦
  match x with
  | PT4.HubN.V.s 0 => PT4.HubN.pt0 H D s
  | PT4.HubN.V.s 1 => PT4.HubN.pt1 H D s
  | PT4.HubN.V.s 2 => PT4.HubN.pt2 H D s
  | PT4.HubN.V.s 3 => PT4.HubN.pt3 H D s
  | PT4.HubN.V.s 4 => PT4.HubN.pt4 H D s
  | PT4.HubN.V.s 5 => PT4.HubN.pt5 H D s
  | PT4.HubN.V.s 6 => PT4.HubN.pt6 H D s
  | PT4.HubN.V.s 7 => PT4.HubN.pt7 H D s
  | PT4.HubN.V.s 8 => PT4.HubN.pt8 H D s
  | PT4.HubN.V.s 9 => PT4.HubN.pt9 H D s
  | PT4.HubN.V.s 10 => PT4.HubN.pt10 H D s
  | PT4.HubN.V.s 11 => PT4.HubN.pt11 H D s
  | PT4.HubN.V.s 12 => PT4.HubN.pt12 H D s
  | PT4.HubN.V.s 13 => PT4.HubN.pt13 H D s
  | PT4.HubN.V.s 14 => PT4.HubN.pt14 H D s
  | PT4.HubN.V.s i => 0
  | PT4.HubN.V.A k => PT4.HubN.PA (H + D) D k
  | PT4.HubN.V.Z k => PT4.HubN.PZ (H + D) D k
```

Uses: [`PT4.HubN.pt8`](#def-pt4-hubn-pt8), [`PT4.HubN.PA`](#def-pt4-hubn-pa), [`PT4.HubN.V`](VERIFY.md#def-pt4-hubn-v), [`PT4.HubN.pt0`](#def-pt4-hubn-pt0), [`PT4.HubN.pt9`](#def-pt4-hubn-pt9), [`PT4.E5`](#def-pt4-e5), [`PT4.HubN.pt11`](#def-pt4-hubn-pt11), [`PT4.HubN.pt5`](#def-pt4-hubn-pt5), [`PT4.HubN.pt13`](#def-pt4-hubn-pt13), [`PT4.HubN.PZ`](#def-pt4-hubn-pz), [`PT4.HubN.pt1`](#def-pt4-hubn-pt1), [`PT4.HubN.pt10`](#def-pt4-hubn-pt10), [`PT4.HubN.pt7`](#def-pt4-hubn-pt7), [`PT4.HubN.pt4`](#def-pt4-hubn-pt4), [`PT4.HubN.pt2`](#def-pt4-hubn-pt2), [`PT4.HubN.pt12`](#def-pt4-hubn-pt12), [`PT4.HubN.pt6`](#def-pt4-hubn-pt6), [`PT4.HubN.pt14`](#def-pt4-hubn-pt14), [`PT4.HubN.pt3`](#def-pt4-hubn-pt3).

### File `Library/Hub/Defs.lean`

<a id="def-pt4-hubn-pm"></a>
**`PT4.HubN.Pm`** (line 75). `u` is a positive multiple of `P`.

```lean
def PT4.HubN.Pm : PT4.E5 → PT4.E5 → Prop :=
fun (u P : PT4.E5) ↦ ∃ (c : ℝ), 0 < c ∧ u = c • P
```

Uses: [`PT4.E5`](#def-pt4-e5).

### File `Library/Hub/Forms.lean`

<a id="def-pt4-hubn-fm2"></a>
**`PT4.HubN.fm2`** (line 53). FZ1.

```lean
def PT4.HubN.fm2 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦ ![1, -1, -(1 + s), 1 + s, H * (1 + s) + D * s]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-fm3"></a>
**`PT4.HubN.fm3`** (line 55). FZ2.

```lean
def PT4.HubN.fm3 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D _s : ℝ) ↦ ![D ^ 2 + 1, -(D ^ 2 + 1), -(D ^ 2 + H), D ^ 2 + H, H * D ^ 2 + H * (H + D) - D]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-fm4"></a>
**`PT4.HubN.fm4`** (line 57). H, L_(-1), L_0, L'_0.

```lean
def PT4.HubN.fm4 : PT4.E5 :=
![1, 0, 0, 0, 0]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-fm5"></a>
**`PT4.HubN.fm5`** (line 59). The fixed form `f_5`: the third coordinate.

```lean
def PT4.HubN.fm5 : PT4.E5 :=
![0, 0, 1, 0, 0]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-fm6"></a>
**`PT4.HubN.fm6`** (line 60). The fixed form `f_6`: the first coordinate minus the second one.

```lean
def PT4.HubN.fm6 : PT4.E5 :=
![1, -1, 0, 0, 0]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-fm7"></a>
**`PT4.HubN.fm7`** (line 61). The fixed form `f_7`: the last coordinate.

```lean
def PT4.HubN.fm7 : PT4.E5 :=
![0, 0, 0, 0, 1]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-fm8"></a>
**`PT4.HubN.fm8`** (line 62). k1 k2 y11 y12 A1 Z1.

```lean
def PT4.HubN.fm8 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦ ![PT4.HubN.pt13 H D s 4, 0, 0, -PT4.HubN.pt13 H D s 4, PT4.HubN.pt13 H D s 3 - PT4.HubN.pt13 H D s 0]
```

Uses: [`PT4.E5`](#def-pt4-e5), [`PT4.HubN.pt13`](#def-pt4-hubn-pt13).

<a id="def-pt4-hubn-fm9"></a>
**`PT4.HubN.fm9`** (line 64). k1 k2 y6 y11 y12 A2 Z2.

```lean
def PT4.HubN.fm9 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦
  ![PT4.HubN.pt13 H D s 3 - PT4.HubN.pt13 H D s 4, 0, 0, PT4.HubN.pt13 H D s 4 - PT4.HubN.pt13 H D s 0,
    PT4.HubN.pt13 H D s 0 - PT4.HubN.pt13 H D s 3]
```

Uses: [`PT4.E5`](#def-pt4-e5), [`PT4.HubN.pt13`](#def-pt4-hubn-pt13).

<a id="def-pt4-hubn-fm10"></a>
**`PT4.HubN.fm10`** (line 66). k1 k2 y6 A2 Z2 A3 Z3.

```lean
def PT4.HubN.fm10 : ℝ → ℝ → PT4.E5 :=
fun (H D : ℝ) ↦ ![H + D + D, 0, 0, -(H + D), -D]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-t14"></a>
**`PT4.HubN.t14`** (line 68). An auxiliary number in the coordinates of the form `f_14`: the fourth coordinate minus the first coordinate of the point `s_13`.

```lean
def PT4.HubN.t14 : ℝ → ℝ → ℝ → ℝ :=
fun (H D s : ℝ) ↦ PT4.HubN.pt13 H D s 3 - PT4.HubN.pt13 H D s 0
```

Uses: [`PT4.HubN.pt13`](#def-pt4-hubn-pt13).

<a id="def-pt4-hubn-d14"></a>
**`PT4.HubN.d14`** (line 69). An auxiliary number in the coordinates of the form `f_14`, made from the first three coordinates of the point `s_13`.

```lean
def PT4.HubN.d14 : ℝ → ℝ → ℝ → ℝ :=
fun (H D s : ℝ) ↦ (H + D + D) * PT4.HubN.pt13 H D s 0 - (H + D) * PT4.HubN.pt13 H D s 1 - D * PT4.HubN.pt13 H D s 2
```

Uses: [`PT4.HubN.pt13`](#def-pt4-hubn-pt13).

<a id="def-pt4-hubn-fm14"></a>
**`PT4.HubN.fm14`** (line 70). Xi: y11 y12 Z1 A2 Z2.

```lean
def PT4.HubN.fm14 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦
  ![(H + D + D) * PT4.HubN.t14 H D s + PT4.HubN.d14 H D s, -((H + D) * PT4.HubN.t14 H D s), -(D * PT4.HubN.t14 H D s),
    -PT4.HubN.d14 H D s, 0]
```

Uses: [`PT4.HubN.d14`](#def-pt4-hubn-d14), [`PT4.HubN.t14`](#def-pt4-hubn-t14), [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-chi"></a>
**`PT4.HubN.chi`** (line 72). The form of h2, k1, y2 at height 0.

```lean
def PT4.HubN.chi : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦ ![0, 1, H - D ^ 2 * s, -(1 + s), -(H * (1 + s) + D * s)]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-cw"></a>
**`PT4.HubN.cw`** (line 74). The form of h1, k1, k2 at height 0.

```lean
def PT4.HubN.cw : ℝ → PT4.E5 :=
fun (H : ℝ) ↦ ![0, 0, 0, 1, H]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-cu"></a>
**`PT4.HubN.cu`** (line 76). The form of h1, h2, k1 at height 0.

```lean
def PT4.HubN.cu : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦ ![0, 1, H - D ^ 2 * s, 0, 0]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-z4"></a>
**`PT4.HubN.z4`** (line 78). The chain point `Z_4` for `T = H + D`.

```lean
def PT4.HubN.z4 : ℝ → ℝ → PT4.E5 :=
fun (H D : ℝ) ↦ PT4.HubN.PZ (H + D) D 4
```

Uses: [`PT4.E5`](#def-pt4-e5), [`PT4.HubN.PZ`](#def-pt4-hubn-pz).

<a id="def-pt4-hubn-nn"></a>
**`PT4.HubN.nn`** (line 79). An auxiliary form: `(χ · Z_3) f_4 - χ`, where `χ` is the form `chi H D s`. It is 0 at `Z_3`.

```lean
def PT4.HubN.nn : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) (i : Fin 5) ↦ PT4.HubN.chi H D s ⬝ᵥ PT4.HubN.z3 H D * PT4.HubN.fm4 i - 1 * PT4.HubN.chi H D s i
```

Uses: [`PT4.HubN.chi`](#def-pt4-hubn-chi), [`PT4.HubN.fm4`](#def-pt4-hubn-fm4), [`PT4.E5`](#def-pt4-e5), [`PT4.HubN.z3`](#def-pt4-hubn-z3).

<a id="def-pt4-hubn-fm17"></a>
**`PT4.HubN.fm17`** (line 80). E23: y6 y7 y8 Z3 Z4.

```lean
def PT4.HubN.fm17 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) (i : Fin 5) ↦
  (PT4.HubN.chi H D s ⬝ᵥ PT4.HubN.z4 H D - PT4.HubN.chi H D s ⬝ᵥ PT4.HubN.z3 H D) * PT4.HubN.fm16 H D s i -
    -(PT4.HubN.fm16 H D s ⬝ᵥ PT4.HubN.z4 H D) * PT4.HubN.nn H D s i
```

Uses: [`PT4.HubN.chi`](#def-pt4-hubn-chi), [`PT4.HubN.fm16`](#def-pt4-hubn-fm16), [`PT4.E5`](#def-pt4-e5), [`PT4.HubN.nn`](#def-pt4-hubn-nn), [`PT4.HubN.z4`](#def-pt4-hubn-z4), [`PT4.HubN.z3`](#def-pt4-hubn-z3).

<a id="def-pt4-hubn-m18"></a>
**`PT4.HubN.m18`** (line 82). An auxiliary number in the coordinates of the form `f_18`.

```lean
def PT4.HubN.m18 : ℝ → ℝ → ℝ → ℝ :=
fun (H D s : ℝ) ↦ (H + D) * PT4.HubN.pt10 H D s 3 + D * PT4.HubN.pt10 H D s 4
```

Uses: [`PT4.HubN.pt10`](#def-pt4-hubn-pt10).

<a id="def-pt4-hubn-t18"></a>
**`PT4.HubN.t18`** (line 83). An auxiliary number in the coordinates of the form `f_18`.

```lean
def PT4.HubN.t18 : ℝ → ℝ → ℝ → ℝ :=
fun (H D s : ℝ) ↦ (PT4.HubN.fm19 H D s 2 + PT4.HubN.fm19 H D s 4) * PT4.HubN.pt10 H D s 4
```

Uses: [`PT4.HubN.fm19`](#def-pt4-hubn-fm19), [`PT4.HubN.pt10`](#def-pt4-hubn-pt10).

<a id="def-pt4-hubn-fm18"></a>
**`PT4.HubN.fm18`** (line 84). O12: k2 y8 y11 A2 A3.

```lean
def PT4.HubN.fm18 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦
  ![(H + D + D) * PT4.HubN.t18 H D s, -(PT4.HubN.fm19 H D s 1 * PT4.HubN.m18 H D s),
    -(PT4.HubN.fm19 H D s 2 * PT4.HubN.m18 H D s),
    PT4.HubN.fm19 H D s 1 * PT4.HubN.m18 H D s - (H + D) * PT4.HubN.t18 H D s,
    PT4.HubN.fm19 H D s 2 * PT4.HubN.m18 H D s - D * PT4.HubN.t18 H D s]
```

Uses: [`PT4.HubN.fm19`](#def-pt4-hubn-fm19), [`PT4.HubN.t18`](#def-pt4-hubn-t18), [`PT4.E5`](#def-pt4-e5), [`PT4.HubN.m18`](#def-pt4-hubn-m18).

<a id="def-pt4-hubn-cc"></a>
**`PT4.HubN.cc`** (line 87). G1 - alpha.

```lean
def PT4.HubN.cc : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) (i : Fin 5) ↦ 1 * PT4.HubN.fm11 H D s i - 1 * PT4.HubN.fm4 i
```

Uses: [`PT4.HubN.fm4`](#def-pt4-hubn-fm4), [`PT4.E5`](#def-pt4-e5), [`PT4.HubN.fm11`](#def-pt4-hubn-fm11).

<a id="def-pt4-hubn-fm20"></a>
**`PT4.HubN.fm20`** (line 89). Theta: y5 y7 y9 y10 A0.

```lean
def PT4.HubN.fm20 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) (i : Fin 5) ↦
  PT4.HubN.fm19 H D s ⬝ᵥ PT4.HubN.pt7 H D s * PT4.HubN.cc H D s i -
    PT4.HubN.cc H D s ⬝ᵥ PT4.HubN.pt7 H D s * PT4.HubN.fm19 H D s i
```

Uses: [`PT4.HubN.fm19`](#def-pt4-hubn-fm19), [`PT4.E5`](#def-pt4-e5), [`PT4.HubN.cc`](#def-pt4-hubn-cc), [`PT4.HubN.pt7`](#def-pt4-hubn-pt7).

<a id="def-pt4-hubn-fo"></a>
**`PT4.HubN.fo`** (line 299). The fixed forms of the model.

```lean
def PT4.HubN.fo : ℝ → ℝ → ℝ → ℕ → PT4.E5 :=
fun (H D s : ℝ) (x : ℕ) ↦
  match x with
  | 0 => PT4.HubN.fm0 H D s
  | 1 => PT4.HubN.fm1 H D s
  | 2 => PT4.HubN.fm2 H D s
  | 3 => PT4.HubN.fm3 H D s
  | 4 => PT4.HubN.fm4
  | 5 => PT4.HubN.fm5
  | 6 => PT4.HubN.fm6
  | 7 => PT4.HubN.fm7
  | 8 => PT4.HubN.fm8 H D s
  | 9 => PT4.HubN.fm9 H D s
  | 10 => PT4.HubN.fm10 H D
  | 11 => PT4.HubN.fm11 H D s
  | 12 => PT4.HubN.fm12 H D s
  | 13 => PT4.HubN.fm13 H D s
  | 14 => PT4.HubN.fm14 H D s
  | 15 => PT4.HubN.fm15 H D s
  | 16 => PT4.HubN.fm16 H D s
  | 17 => PT4.HubN.fm17 H D s
  | 18 => PT4.HubN.fm18 H D s
  | 19 => PT4.HubN.fm19 H D s
  | 20 => PT4.HubN.fm20 H D s
  | x => 0
```

Uses: [`PT4.HubN.fm1`](#def-pt4-hubn-fm1), [`PT4.HubN.fm16`](#def-pt4-hubn-fm16), [`PT4.HubN.fm0`](#def-pt4-hubn-fm0), [`PT4.HubN.fm19`](#def-pt4-hubn-fm19), [`PT4.HubN.fm4`](#def-pt4-hubn-fm4), [`PT4.HubN.fm17`](#def-pt4-hubn-fm17), [`PT4.HubN.fm18`](#def-pt4-hubn-fm18), [`PT4.HubN.fm14`](#def-pt4-hubn-fm14), [`PT4.HubN.fm3`](#def-pt4-hubn-fm3), [`PT4.HubN.fm7`](#def-pt4-hubn-fm7), [`PT4.E5`](#def-pt4-e5), [`PT4.HubN.fm8`](#def-pt4-hubn-fm8), [`PT4.HubN.fm15`](#def-pt4-hubn-fm15), [`PT4.HubN.fm12`](#def-pt4-hubn-fm12), [`PT4.HubN.fm6`](#def-pt4-hubn-fm6), [`PT4.HubN.fm20`](#def-pt4-hubn-fm20), [`PT4.HubN.fm9`](#def-pt4-hubn-fm9), [`PT4.HubN.fm2`](#def-pt4-hubn-fm2), [`PT4.HubN.fm11`](#def-pt4-hubn-fm11), [`PT4.HubN.fm10`](#def-pt4-hubn-fm10), [`PT4.HubN.fm5`](#def-pt4-hubn-fm5), [`PT4.HubN.fm13`](#def-pt4-hubn-fm13).

### File `Library/Hub/Frame.lean`

<a id="def-pt4-hubn-sg"></a>
**`PT4.HubN.sg`** (line 38). c_0 + .. + c_(k-1), where c_0 = (1,0), c_1 = (0,1), c_(k+1) = T c_k - D c_(k-1).

```lean
def PT4.HubN.sg : ℝ → ℝ → ℕ → ℝ × ℝ :=
fun (T D : ℝ) (x : ℕ) ↦ Nat.brecOn x (PT4.HubN.sg._f T D)
```

<a id="def-pt4-hubn-pa"></a>
**`PT4.HubN.PA`** (line 43). The chain point `A_k`, for the parameters `T` and `D`: the vector `(1, σ_k, σ_k)`, where `σ_k` is the pair `sg T D k`.

```lean
def PT4.HubN.PA : ℝ → ℝ → ℕ → PT4.E5 :=
fun (T D : ℝ) (k : ℕ) ↦ ![1, (PT4.HubN.sg T D k).1, (PT4.HubN.sg T D k).2, (PT4.HubN.sg T D k).1, (PT4.HubN.sg T D k).2]
```

Uses: [`PT4.E5`](#def-pt4-e5), [`PT4.HubN.sg`](#def-pt4-hubn-sg).

<a id="def-pt4-hubn-pz"></a>
**`PT4.HubN.PZ`** (line 45). The chain point `Z_k`, for the parameters `T` and `D`: the vector `(1, σ_(k+1), σ_k)`, where `σ_k` is the pair `sg T D k`.

```lean
def PT4.HubN.PZ : ℝ → ℝ → ℕ → PT4.E5 :=
fun (T D : ℝ) (k : ℕ) ↦
  ![1, (PT4.HubN.sg T D (k + 1)).1, (PT4.HubN.sg T D (k + 1)).2, (PT4.HubN.sg T D k).1, (PT4.HubN.sg T D k).2]
```

Uses: [`PT4.E5`](#def-pt4-e5), [`PT4.HubN.sg`](#def-pt4-hubn-sg).

### File `Library/Hub/Grow.lean`

<a id="def-pt4-hubn-ck"></a>
**`PT4.HubN.ck`** (line 58). c_k.

```lean
def PT4.HubN.ck : ℝ → ℝ → ℕ → ℝ × ℝ :=
fun (T D : ℝ) (x : ℕ) ↦ Nat.brecOn x (PT4.HubN.ck._f T D)
```

### File `Library/Hub/Points.lean`

<a id="def-pt4-hubn-p2"></a>
**`PT4.HubN.p2`** (line 35). p_2 = Z_2 - A_2.

```lean
def PT4.HubN.p2 : ℝ → ℝ → PT4.E5 :=
fun (H D : ℝ) ↦ ![0, -D, H + D, 0, 0]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-vv"></a>
**`PT4.HubN.vv`** (line 37). The common point of the lines A_0 A_1 and A_2 A_3.

```lean
def PT4.HubN.vv : ℝ → ℝ → PT4.E5 :=
fun (H D : ℝ) ↦ ![H + D, H + D + D, 0, H + D + D, 0]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-z2"></a>
**`PT4.HubN.z2`** (line 39). Z_2 and Z_3.

```lean
def PT4.HubN.z2 : ℝ → ℝ → PT4.E5 :=
fun (H D : ℝ) ↦ ![1, 1 - D, 1 + (H + D), 1, 1]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-z3"></a>
**`PT4.HubN.z3`** (line 41). The coordinates of the chain point `Z_3` for `T = H + D`, written out.

```lean
def PT4.HubN.z3 : ℝ → ℝ → PT4.E5 :=
fun (H D : ℝ) ↦ ![1, 1 - D * (1 + (H + D)), 1 - D + (H + D) * (1 + (H + D)), 1 - D, 1 + (H + D)]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-pt0"></a>
**`PT4.HubN.pt0`** (line 42). The coordinates of the fixed point `s_0`, as polynomials in the three parameters `H`, `D` and `s`.

```lean
def PT4.HubN.pt0 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦ ![0, 0, 0, -H, 1]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-pt1"></a>
**`PT4.HubN.pt1`** (line 43). The coordinates of the fixed point `s_1`, as polynomials in the three parameters `H`, `D` and `s`.

```lean
def PT4.HubN.pt1 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦ ![0, 0, 0, -H + (-H - D) * s, 1 + 1 * s]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-pt2"></a>
**`PT4.HubN.pt2`** (line 44). The coordinates of the fixed point `s_2`, as polynomials in the three parameters `H`, `D` and `s`.

```lean
def PT4.HubN.pt2 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦ ![0, -H + D ^ 2 * s, 1, 0, 0]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-pt3"></a>
**`PT4.HubN.pt3`** (line 45). The coordinates of the fixed point `s_3`, as polynomials in the three parameters `H`, `D` and `s`.

```lean
def PT4.HubN.pt3 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦
  ![0,
    -H ^ 5 - 3 * H ^ 4 * D - H ^ 4 - 4 * H ^ 3 * D ^ 2 - H ^ 3 * D - 3 * H ^ 2 * D ^ 3 - H ^ 2 * D ^ 2 + H ^ 2 * D -
        H * D ^ 4 +
      (H ^ 2 * D ^ 4 + 2 * H * D ^ 5 + H * D ^ 4 + D ^ 6) * s,
    H ^ 4 + 3 * H ^ 3 * D + H ^ 3 + 4 * H ^ 2 * D ^ 2 + H ^ 2 * D + 3 * H * D ^ 3 + H * D ^ 2 - H * D + D ^ 4 +
      (H ^ 3 * D ^ 2 + 3 * H ^ 2 * D ^ 3 + H ^ 2 * D ^ 2 + 3 * H * D ^ 4 + H * D ^ 3 + D ^ 5 - D ^ 3) * s,
    0, 0]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-pt4"></a>
**`PT4.HubN.pt4`** (line 50). The coordinates of the fixed point `s_4`, as polynomials in the three parameters `H`, `D` and `s`.

```lean
def PT4.HubN.pt4 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦ ![0, -D, 0, -H - D, 1]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-pt5"></a>
**`PT4.HubN.pt5`** (line 51). The coordinates of the fixed point `s_5`, as polynomials in the three parameters `H`, `D` and `s`.

```lean
def PT4.HubN.pt5 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦ ![0, -H - D ^ 2 - D, 1, -H - D ^ 2 - D, 1]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-pt6"></a>
**`PT4.HubN.pt6`** (line 52). The coordinates of the fixed point `s_6`, as polynomials in the three parameters `H`, `D` and `s`.

```lean
def PT4.HubN.pt6 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦
  ![H ^ 3 + 2 * H ^ 2 * D - H ^ 2 + H * D ^ 2 - 3 * H * D - D ^ 2 + D,
    -H ^ 2 * D ^ 2 - H ^ 2 - 2 * H * D ^ 3 - 2 * H * D - D ^ 4 - D ^ 2 + D, 0,
    -H ^ 2 * D ^ 2 - H ^ 2 - 2 * H * D ^ 3 - H * D ^ 2 - 2 * H * D - D ^ 4 - D ^ 2 + D, D ^ 2]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-pt7"></a>
**`PT4.HubN.pt7`** (line 53). The coordinates of the fixed point `s_7`, as polynomials in the three parameters `H`, `D` and `s`.

```lean
def PT4.HubN.pt7 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦
  ![H ^ 3 + 2 * H ^ 2 * D - H ^ 2 + H * D ^ 2 - 3 * H * D - D ^ 2 + D + -D ^ 4 * s,
    -H ^ 2 * D ^ 2 - H ^ 2 - 2 * H * D ^ 3 - H * D ^ 2 - 2 * H * D - D ^ 4 - D ^ 2 + D, D ^ 2,
    -H ^ 2 * D ^ 2 - H ^ 2 - 2 * H * D ^ 3 - H * D ^ 2 - 2 * H * D - D ^ 4 - D ^ 2 + D, D ^ 2]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-pt8"></a>
**`PT4.HubN.pt8`** (line 54). The coordinates of the fixed point `s_8`, as polynomials in the three parameters `H`, `D` and `s`.

```lean
def PT4.HubN.pt8 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦
  ![D ^ 4 * s,
    -H ^ 4 - H ^ 3 * D ^ 2 - 2 * H ^ 3 * D - 2 * H ^ 2 * D ^ 3 - 2 * H ^ 2 * D ^ 2 + H ^ 2 * D - H * D ^ 4 +
      (H * D ^ 4 + D ^ 4) * s,
    H ^ 3 + H ^ 2 * D ^ 2 + 2 * H ^ 2 * D + 2 * H * D ^ 3 + 2 * H * D ^ 2 - H * D + D ^ 4 +
      (H ^ 2 * D ^ 4 + H ^ 2 * D ^ 2 + 2 * H * D ^ 5 + H * D ^ 4 + 2 * H * D ^ 3 + D ^ 6 + 2 * D ^ 4 - D ^ 3) * s,
    D ^ 4 * s, D ^ 4 * s]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-pt9"></a>
**`PT4.HubN.pt9`** (line 59). The coordinates of the fixed point `s_9`, as polynomials in the three parameters `H`, `D` and `s`.

```lean
def PT4.HubN.pt9 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦
  ![0, -H ^ 4 - 2 * H ^ 3 * D - H ^ 2 * D ^ 2 + H ^ 2 * D + (-H ^ 2 * D ^ 4 - 2 * H * D ^ 5 - D ^ 6) * s,
    H ^ 3 + 2 * H ^ 2 * D + H * D ^ 2 - H * D + (H ^ 2 * D ^ 2 + 2 * H * D ^ 3 + D ^ 4 - D ^ 3) * s,
    (-H ^ 2 * D ^ 4 - 2 * H * D ^ 5 - H * D ^ 4 - D ^ 6) * s, D ^ 4 * s]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-pt10"></a>
**`PT4.HubN.pt10`** (line 60). The coordinates of the fixed point `s_10`, as polynomials in the three parameters `H`, `D` and `s`.

```lean
def PT4.HubN.pt10 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦
  ![0,
    -H ^ 6 - 4 * H ^ 5 * D - 6 * H ^ 4 * D ^ 2 + 3 * H ^ 4 * D - 4 * H ^ 3 * D ^ 3 + 7 * H ^ 3 * D ^ 2 - H ^ 2 * D ^ 4 +
              5 * H ^ 2 * D ^ 3 -
            2 * H ^ 2 * D ^ 2 +
          H * D ^ 4 -
        H * D ^ 3 +
      (-H ^ 4 * D ^ 4 - H ^ 4 * D ^ 2 - 4 * H ^ 3 * D ^ 5 - H ^ 3 * D ^ 4 - 5 * H ^ 3 * D ^ 3 - H ^ 3 * D ^ 2 -
                                6 * H ^ 2 * D ^ 6 -
                              2 * H ^ 2 * D ^ 5 -
                            10 * H ^ 2 * D ^ 4 -
                          2 * H ^ 2 * D ^ 3 -
                        4 * H * D ^ 7 -
                      H * D ^ 6 -
                    9 * H * D ^ 5 +
                  H * D ^ 3 -
                D ^ 8 -
              3 * D ^ 6 +
            D ^ 5 +
          D ^ 4) *
        s,
    H ^ 5 + 4 * H ^ 4 * D + 6 * H ^ 3 * D ^ 2 - 3 * H ^ 3 * D + 4 * H ^ 2 * D ^ 3 - 7 * H ^ 2 * D ^ 2 + H * D ^ 4 -
              5 * H * D ^ 3 +
            2 * H * D ^ 2 -
          D ^ 4 +
        D ^ 3 +
      (H ^ 4 * D ^ 2 + 4 * H ^ 3 * D ^ 3 + H ^ 3 * D ^ 2 + 6 * H ^ 2 * D ^ 4 + H ^ 2 * D ^ 3 + H ^ 2 * D ^ 2 +
                      4 * H * D ^ 5 -
                    H * D ^ 4 +
                  H * D ^ 3 +
                D ^ 6 -
              D ^ 5 +
            D ^ 4 -
          D ^ 3) *
        s,
    (-H ^ 4 * D ^ 4 - H ^ 4 * D ^ 2 - 4 * H ^ 3 * D ^ 5 - 2 * H ^ 3 * D ^ 4 - 4 * H ^ 3 * D ^ 3 - H ^ 3 * D ^ 2 -
                              6 * H ^ 2 * D ^ 6 -
                            4 * H ^ 2 * D ^ 5 -
                          8 * H ^ 2 * D ^ 4 -
                        2 * H ^ 2 * D ^ 3 -
                      4 * H * D ^ 7 -
                    2 * H * D ^ 6 -
                  6 * H * D ^ 5 -
                2 * H * D ^ 4 +
              H * D ^ 3 -
            D ^ 8 -
          2 * D ^ 6 +
        D ^ 4) *
      s,
    (H ^ 3 * D ^ 2 + H ^ 2 * D ^ 4 + 3 * H ^ 2 * D ^ 3 + H ^ 2 * D ^ 2 + 2 * H * D ^ 5 + 4 * H * D ^ 4 + H * D ^ 3 +
              D ^ 6 +
            D ^ 5 +
          D ^ 4 -
        D ^ 3) *
      s]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-pt12"></a>
**`PT4.HubN.pt12`** (line 65). The coordinates of the fixed point `s_12`, as polynomials in the three parameters `H`, `D` and `s`.

```lean
def PT4.HubN.pt12 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦
  ![0,
    -H ^ 6 - 3 * H ^ 5 * D - 4 * H ^ 4 * D ^ 2 + 2 * H ^ 4 * D + H ^ 4 - 3 * H ^ 3 * D ^ 3 + 3 * H ^ 3 * D ^ 2 +
                    2 * H ^ 3 * D -
                  H ^ 2 * D ^ 4 +
                3 * H ^ 2 * D ^ 3 +
              H ^ 2 * D ^ 2 -
            H ^ 2 * D +
          H * D ^ 4 +
        (2 * H ^ 3 * D ^ 4 + 4 * H ^ 2 * D ^ 5 + H ^ 2 * D ^ 4 + 2 * H * D ^ 6 - 2 * H * D ^ 5 - H * D ^ 4 - D ^ 6) *
          s +
      (-H ^ 3 * D ^ 6 - H ^ 3 * D ^ 4 - 3 * H ^ 2 * D ^ 7 - 2 * H ^ 2 * D ^ 6 - 3 * H ^ 2 * D ^ 5 - H ^ 2 * D ^ 4 -
                        3 * H * D ^ 8 -
                      4 * H * D ^ 7 -
                    4 * H * D ^ 6 -
                  H * D ^ 5 -
                D ^ 9 -
              2 * D ^ 8 -
            D ^ 7 +
          D ^ 5) *
        s ^ 2,
    H ^ 5 + 3 * H ^ 4 * D + 4 * H ^ 3 * D ^ 2 - 2 * H ^ 3 * D - H ^ 3 + 3 * H ^ 2 * D ^ 3 - 3 * H ^ 2 * D ^ 2 -
                  2 * H ^ 2 * D +
                H * D ^ 4 -
              3 * H * D ^ 3 -
            H * D ^ 2 +
          H * D -
        D ^ 4 +
      (H ^ 4 * D ^ 2 + 3 * H ^ 3 * D ^ 3 + 2 * H ^ 2 * D ^ 4 - 2 * H ^ 2 * D ^ 3 - H ^ 2 * D ^ 2 - H * D ^ 5 -
                  4 * H * D ^ 4 -
                2 * H * D ^ 3 -
              D ^ 6 -
            D ^ 5 +
          D ^ 3) *
        s,
    (-H ^ 3 * D ^ 6 - H ^ 3 * D ^ 4 - 3 * H ^ 2 * D ^ 7 - 2 * H ^ 2 * D ^ 6 - 3 * H ^ 2 * D ^ 5 - H ^ 2 * D ^ 4 -
                      3 * H * D ^ 8 -
                    3 * H * D ^ 7 -
                  4 * H * D ^ 6 -
                H * D ^ 5 -
              D ^ 9 -
            D ^ 8 -
          D ^ 7 +
        D ^ 5) *
      s ^ 2,
    H * D ^ 6 * s ^ 2 + D ^ 7 * s ^ 2 + D ^ 6 * s ^ 2]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-fm0"></a>
**`PT4.HubN.fm0`** (line 70). FA1.

```lean
def PT4.HubN.fm0 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦ ![0, 1, H, -1, -H]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-fm1"></a>
**`PT4.HubN.fm1`** (line 72). FA2.

```lean
def PT4.HubN.fm1 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦
  ![0, H ^ 2 + 2 * H * D + D ^ 2 - D + (H * D ^ 2 + 2 * D ^ 3) * s,
    H ^ 3 + 2 * H ^ 2 * D + H * D ^ 2 - H * D + (-D ^ 4 + D ^ 3) * s,
    -H ^ 2 - 2 * H * D - D ^ 2 + D + (-H * D ^ 2 - 2 * D ^ 3) * s,
    -H ^ 3 - 2 * H ^ 2 * D - H * D ^ 2 + H * D + (D ^ 4 - D ^ 3) * s]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-fm11"></a>
**`PT4.HubN.fm11`** (line 74). G1.

```lean
def PT4.HubN.fm11 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦
  ![1, -1, -H + D ^ 2 * s, H + -D ^ 2 * s,
    H ^ 3 + 2 * H ^ 2 * D + H * D ^ 2 - 2 * H * D - D ^ 2 +
      (-H ^ 2 * D ^ 2 - H ^ 2 - 2 * H * D ^ 3 - H * D ^ 2 - 2 * H * D - D ^ 4 - D ^ 2 + D) * s]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-fm12"></a>
**`PT4.HubN.fm12`** (line 76). G2.

```lean
def PT4.HubN.fm12 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦ ![0, 0, 0, D ^ 2, H ^ 2 * D ^ 2 + H ^ 2 + 2 * H * D ^ 3 + H * D ^ 2 + 2 * H * D + D ^ 4 + D ^ 2 - D]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-fm13"></a>
**`PT4.HubN.fm13`** (line 78). G3.

```lean
def PT4.HubN.fm13 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦
  ![H ^ 3 * D ^ 2 + H ^ 3 + 2 * H ^ 2 * D ^ 3 + 2 * H ^ 2 * D + H * D ^ 4 - H * D ^ 3 + 2 * H * D ^ 2 - H * D + D ^ 3,
    -H ^ 3 - H ^ 2 * D ^ 2 - 2 * H ^ 2 * D - 2 * H * D ^ 3 - 2 * H * D ^ 2 + H * D - D ^ 4 +
      (-H ^ 2 * D ^ 4 - H ^ 2 * D ^ 2 - 2 * H * D ^ 5 - 2 * H * D ^ 3 - D ^ 6 + D ^ 5 - D ^ 4 + D ^ 3) * s,
    -H ^ 4 - H ^ 3 * D ^ 2 - 2 * H ^ 3 * D - 2 * H ^ 2 * D ^ 3 - 2 * H ^ 2 * D ^ 2 + H ^ 2 * D - H * D ^ 4 +
      (H * D ^ 4 + D ^ 5) * s,
    H ^ 4 + 2 * H ^ 3 * D + 3 * H ^ 2 * D ^ 2 - H ^ 2 * D + 3 * H * D ^ 3 + D ^ 4 - D ^ 3 +
      (H ^ 2 * D ^ 4 + H ^ 2 * D ^ 2 + 2 * H * D ^ 5 - H * D ^ 4 + 2 * H * D ^ 3 + D ^ 6 - 2 * D ^ 5 + D ^ 4 - D ^ 3) *
        s,
    H ^ 5 + H ^ 4 * D ^ 2 + 3 * H ^ 4 * D + 3 * H ^ 3 * D ^ 3 + 4 * H ^ 3 * D ^ 2 - 2 * H ^ 3 * D + 3 * H ^ 2 * D ^ 4 +
                    H ^ 2 * D ^ 3 -
                  3 * H ^ 2 * D ^ 2 +
                H * D ^ 5 -
              2 * H * D ^ 4 -
            2 * H * D ^ 3 +
          H * D ^ 2 -
        D ^ 5 +
      (-H ^ 2 * D ^ 5 - H ^ 2 * D ^ 4 - H ^ 2 * D ^ 3 - 2 * H * D ^ 6 - 2 * H * D ^ 5 - 2 * H * D ^ 4 - D ^ 7 - D ^ 5 +
          D ^ 4) *
        s]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-fm15"></a>
**`PT4.HubN.fm15`** (line 84). E42.

```lean
def PT4.HubN.fm15 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦
  ![H ^ 2 * D ^ 2 + H ^ 2 + 2 * H * D ^ 3 + 2 * H * D - D ^ 3 + D ^ 2 - D,
    -H ^ 2 - H * D ^ 2 - 2 * H * D - D ^ 3 - D ^ 2 + D + (-H * D ^ 4 - H * D ^ 2 - 2 * D ^ 5 - 2 * D ^ 3) * s,
    -H ^ 3 - H ^ 2 * D ^ 2 - 2 * H ^ 2 * D - H * D ^ 3 - H * D ^ 2 + H * D + (-D ^ 5 + D ^ 4 - D ^ 3) * s,
    H ^ 3 + 2 * H ^ 2 * D + 2 * H * D ^ 2 - H * D + D ^ 3 + (H * D ^ 4 + H * D ^ 2 + 2 * D ^ 5 - D ^ 4 + 2 * D ^ 3) * s,
    H ^ 4 + H ^ 3 * D ^ 2 + 3 * H ^ 3 * D + 2 * H ^ 2 * D ^ 3 + 3 * H ^ 2 * D ^ 2 - 2 * H ^ 2 * D + H * D ^ 4 -
              H * D ^ 3 -
            3 * H * D ^ 2 -
          D ^ 4 +
        D ^ 2 +
      (-H * D ^ 4 - D ^ 6 - D ^ 4 + D ^ 3) * s]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-fm16"></a>
**`PT4.HubN.fm16`** (line 90). E22.

```lean
def PT4.HubN.fm16 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦
  ![H ^ 4 * D ^ 2 + H ^ 4 + 4 * H ^ 3 * D ^ 3 + H ^ 3 * D ^ 2 + 3 * H ^ 3 * D + H ^ 3 + 5 * H ^ 2 * D ^ 4 +
                          H ^ 2 * D ^ 3 +
                        4 * H ^ 2 * D ^ 2 +
                      H ^ 2 * D +
                    2 * H * D ^ 5 -
                  2 * H * D ^ 4 +
                2 * H * D ^ 3 +
              H * D ^ 2 -
            H * D -
          D ^ 5 +
…
```

This is a long table: Lean prints 73 lines, and here are the first 12. The whole text is in `Library/Hub/Points.lean`, from line 90 on.

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-fm19"></a>
**`PT4.HubN.fm19`** (line 96). Psi.

```lean
def PT4.HubN.fm19 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) ↦
  ![0,
    H ^ 4 + 3 * H ^ 3 * D + H ^ 3 + 4 * H ^ 2 * D ^ 2 + H ^ 2 * D + 3 * H * D ^ 3 + H * D ^ 2 - H * D + D ^ 4 +
      (H ^ 3 * D ^ 2 + 3 * H ^ 2 * D ^ 3 + H ^ 2 * D ^ 2 + 3 * H * D ^ 4 + H * D ^ 3 + D ^ 5 - D ^ 3) * s,
    H ^ 5 + 3 * H ^ 4 * D + H ^ 4 + 4 * H ^ 3 * D ^ 2 + H ^ 3 * D + 3 * H ^ 2 * D ^ 3 + H ^ 2 * D ^ 2 - H ^ 2 * D +
        H * D ^ 4 +
      (-H ^ 2 * D ^ 4 - 2 * H * D ^ 5 - H * D ^ 4 - D ^ 6) * s,
    -H ^ 4 - 3 * H ^ 3 * D - H ^ 3 - 4 * H ^ 2 * D ^ 2 - H ^ 2 * D - 3 * H * D ^ 3 - H * D ^ 2 + H * D - D ^ 4 +
      (-H ^ 3 * D ^ 2 - 3 * H ^ 2 * D ^ 3 - H ^ 2 * D ^ 2 - 3 * H * D ^ 4 - H * D ^ 3 - D ^ 5 + D ^ 3) * s,
    -H ^ 5 - 3 * H ^ 4 * D - H ^ 4 - 4 * H ^ 3 * D ^ 2 - H ^ 3 * D - 3 * H ^ 2 * D ^ 3 - H ^ 2 * D ^ 2 + H ^ 2 * D -
        H * D ^ 4 +
      (H ^ 3 * D ^ 3 + 3 * H ^ 2 * D ^ 4 + 3 * H * D ^ 5 - H * D ^ 4 + D ^ 6 - D ^ 5) * s]
```

Uses: [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-hubn-pt11"></a>
**`PT4.HubN.pt11`** (line 102). y9 in the plane of Z_2, Z_3, y8.

```lean
def PT4.HubN.pt11 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) (i : Fin 5) ↦
  PT4.HubN.fm13 H D s ⬝ᵥ PT4.HubN.pt10 H D s * PT4.HubN.fm1 H D s ⬝ᵥ PT4.HubN.z3 H D * PT4.HubN.z2 H D i -
      PT4.HubN.fm13 H D s ⬝ᵥ PT4.HubN.pt10 H D s * PT4.HubN.fm1 H D s ⬝ᵥ PT4.HubN.z2 H D * PT4.HubN.z3 H D i +
    PT4.HubN.fm1 H D s ⬝ᵥ PT4.HubN.z2 H D * PT4.HubN.fm13 H D s ⬝ᵥ PT4.HubN.z3 H D * PT4.HubN.pt10 H D s i
```

Uses: [`PT4.HubN.fm1`](#def-pt4-hubn-fm1), [`PT4.E5`](#def-pt4-e5), [`PT4.HubN.pt10`](#def-pt4-hubn-pt10), [`PT4.HubN.z3`](#def-pt4-hubn-z3), [`PT4.HubN.z2`](#def-pt4-hubn-z2), [`PT4.HubN.fm13`](#def-pt4-hubn-fm13).

<a id="def-pt4-hubn-pt13"></a>
**`PT4.HubN.pt13`** (line 105). y11 on the line of y8 and vv.

```lean
def PT4.HubN.pt13 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) (i : Fin 5) ↦ -PT4.HubN.pt10 H D s 1 * PT4.HubN.vv H D i + D * PT4.HubN.pt10 H D s i
```

Uses: [`PT4.HubN.vv`](#def-pt4-hubn-vv), [`PT4.E5`](#def-pt4-e5), [`PT4.HubN.pt10`](#def-pt4-hubn-pt10).

<a id="def-pt4-hubn-pt14"></a>
**`PT4.HubN.pt14`** (line 107). y12 = a p_2 - b y11 with a, b the values of G3 at y11 and p_2.

```lean
def PT4.HubN.pt14 : ℝ → ℝ → ℝ → PT4.E5 :=
fun (H D s : ℝ) (i : Fin 5) ↦
  PT4.HubN.fm13 H D s ⬝ᵥ PT4.HubN.pt13 H D s * PT4.HubN.p2 H D i -
    PT4.HubN.fm13 H D s ⬝ᵥ PT4.HubN.p2 H D * PT4.HubN.pt13 H D s i
```

Uses: [`PT4.HubN.p2`](#def-pt4-hubn-p2), [`PT4.E5`](#def-pt4-e5), [`PT4.HubN.pt13`](#def-pt4-hubn-pt13), [`PT4.HubN.fm13`](#def-pt4-hubn-fm13).

### File `Library/Hub/Start3.lean`

<a id="def-pt4-hubn-sg-2"></a>
**`PT4.HubN.Sg`** (line 30). The signs that every realization gives.

```lean
structure PT4.HubN.Sg (H D s : ℝ) : Prop
number of parameters: 3
fields:
  PT4.HubN.Sg.D0 : 0 < D
  PT4.HubN.Sg.s0 : 0 < s
  PT4.HubN.Sg.H0 : 0 < H
  PT4.HubN.Sg.X0 : 0 < H - 1 - s * (D ^ 2 + 1)
  PT4.HubN.Sg.R0 : 0 < (H + D) ^ 2 - D
  PT4.HubN.Sg.G0 : 0 < H * (H + D) - D
  PT4.HubN.Sg.J0 : 0 < H * (H + D) ^ 2 - 2 * H * D - D ^ 2
constructor:
  PT4.HubN.Sg.mk {H D s : ℝ} (D0 : 0 < D) (s0 : 0 < s) (H0 : 0 < H) (X0 : 0 < H - 1 - s * (D ^ 2 + 1))
    (R0 : 0 < (H + D) ^ 2 - D) (G0 : 0 < H * (H + D) - D) (J0 : 0 < H * (H + D) ^ 2 - 2 * H * D - D ^ 2) :
    PT4.HubN.Sg H D s
```

<a id="def-pt4-hubn-st1"></a>
**`PT4.HubN.St1`** (line 49). Everything that stage 1 gives, in the coordinates of the frame.

```lean
structure PT4.HubN.St1 (n : ℕ) (x : PT4.HubN.V → PT4.E5) (H D s : ℝ) : Prop
number of parameters: 5
fields:
  PT4.HubN.St1.fr : PT4.HubN.Fr x
  PT4.HubN.St1.sg : PT4.HubN.Sg H D s
  PT4.HubN.St1.chA : ∀ (k : ℕ), 2 * k ≤ n + 1 → PT4.HubN.Pm (x (PT4.HubN.V.A k)) (PT4.HubN.PA (H + D) D k)
  PT4.HubN.St1.chZ : ∀ (k : ℕ), 2 * k ≤ n → PT4.HubN.Pm (x (PT4.HubN.V.Z k)) (PT4.HubN.PZ (H + D) D k)
  PT4.HubN.St1.p0 : PT4.HubN.Pm (x (PT4.HubN.V.s 0)) (PT4.HubN.pt0 H D s)
  PT4.HubN.St1.p1 : PT4.HubN.Pm (x (PT4.HubN.V.s 1)) (PT4.HubN.pt1 H D s)
  PT4.HubN.St1.p2 : PT4.HubN.Pm (x (PT4.HubN.V.s 2)) (PT4.HubN.pt2 H D s)
  PT4.HubN.St1.p3 : ∃ (K : ℝ), PT4.HubN.Pm (x (PT4.HubN.V.s 3)) ![0, -K, 1, 0, 0]
  PT4.HubN.St1.p4 : PT4.HubN.Pm (x (PT4.HubN.V.s 4)) (PT4.HubN.pt4 H D s)
  PT4.HubN.St1.p5 : PT4.HubN.Pm (x (PT4.HubN.V.s 5)) (PT4.HubN.pt5 H D s)
  PT4.HubN.St1.p6 : PT4.HubN.Pm (x (PT4.HubN.V.s 6)) (PT4.HubN.pt6 H D s)
  PT4.HubN.St1.p7 : PT4.HubN.Pm (x (PT4.HubN.V.s 7)) (PT4.HubN.pt7 H D s)
  PT4.HubN.St1.p8 : PT4.HubN.Pm (x (PT4.HubN.V.s 8)) (PT4.HubN.pt8 H D s)
constructor:
  PT4.HubN.St1.mk {n : ℕ} {x : PT4.HubN.V → PT4.E5} {H D s : ℝ} (fr : PT4.HubN.Fr x) (sg : PT4.HubN.Sg H D s)
    (chA : ∀ (k : ℕ), 2 * k ≤ n + 1 → PT4.HubN.Pm (x (PT4.HubN.V.A k)) (PT4.HubN.PA (H + D) D k))
    (chZ : ∀ (k : ℕ), 2 * k ≤ n → PT4.HubN.Pm (x (PT4.HubN.V.Z k)) (PT4.HubN.PZ (H + D) D k))
    (p0 : PT4.HubN.Pm (x (PT4.HubN.V.s 0)) (PT4.HubN.pt0 H D s))
    (p1 : PT4.HubN.Pm (x (PT4.HubN.V.s 1)) (PT4.HubN.pt1 H D s))
    (p2 : PT4.HubN.Pm (x (PT4.HubN.V.s 2)) (PT4.HubN.pt2 H D s))
    (p3 : ∃ (K : ℝ), PT4.HubN.Pm (x (PT4.HubN.V.s 3)) ![0, -K, 1, 0, 0])
    (p4 : PT4.HubN.Pm (x (PT4.HubN.V.s 4)) (PT4.HubN.pt4 H D s))
    (p5 : PT4.HubN.Pm (x (PT4.HubN.V.s 5)) (PT4.HubN.pt5 H D s))
    (p6 : PT4.HubN.Pm (x (PT4.HubN.V.s 6)) (PT4.HubN.pt6 H D s))
    (p7 : PT4.HubN.Pm (x (PT4.HubN.V.s 7)) (PT4.HubN.pt7 H D s))
    (p8 : PT4.HubN.Pm (x (PT4.HubN.V.s 8)) (PT4.HubN.pt8 H D s)) : PT4.HubN.St1 n x H D s
```

Uses: [`PT4.HubN.Fr`](#def-pt4-hubn-fr), [`PT4.HubN.pt8`](#def-pt4-hubn-pt8), [`PT4.HubN.PA`](#def-pt4-hubn-pa), [`PT4.HubN.V`](VERIFY.md#def-pt4-hubn-v), [`PT4.HubN.pt0`](#def-pt4-hubn-pt0), [`PT4.E5`](#def-pt4-e5), [`PT4.HubN.pt5`](#def-pt4-hubn-pt5), [`PT4.HubN.PZ`](#def-pt4-hubn-pz), [`PT4.HubN.pt1`](#def-pt4-hubn-pt1), [`PT4.HubN.pt7`](#def-pt4-hubn-pt7), [`PT4.HubN.pt4`](#def-pt4-hubn-pt4), [`PT4.HubN.pt2`](#def-pt4-hubn-pt2), [`PT4.HubN.pt6`](#def-pt4-hubn-pt6), [`PT4.HubN.Sg`](#def-pt4-hubn-sg-2), [`PT4.HubN.Pm`](#def-pt4-hubn-pm).

### File `Library/Hub/State.lean`

<a id="def-pt4-hubn-evl"></a>
**`PT4.HubN.evL`** (line 49). The value of a list of coefficients.

```lean
def PT4.HubN.evL : List ℝ → ℝ → ℝ :=
fun (x : List ℝ) (x_1 : ℝ) ↦ List.brecOn (motive := fun (x : List ℝ) ↦ ℝ → ℝ) x PT4.HubN.evL._f x_1
```

<a id="def-pt4-hubn-des"></a>
**`PT4.HubN.Des`** (line 56). Once <= 0, then <= 0 for ever.

```lean
def PT4.HubN.Des : List ℝ → Prop :=
fun (x : List ℝ) ↦ List.brecOn x PT4.HubN.Des._f
```

<a id="def-pt4-hubn-m5"></a>
**`PT4.HubN.M5`** (line 235). F5 at D = c (2w+1): rows w^k, entries c^m.

```lean
def PT4.HubN.M5 : List (List ℤ) :=
[[1, 1], [8, 14, 12, 12, 6, 2], [28, 75, 113, 141, 82, 27, -5, -3, -1], [56, 212, 456, 714, 504, 174, -60, -44, -16],
  [70, 355, 1030, 2041, 1814, 710, -297, -280, -112], [56, 366, 1422, 3622, 4168, 1992, -764, -1008, -448],
  [28, 229, 1226, 4129, 6269, 3864, -1020, -2240, -1120], [8, 80, 648, 3020, 6120, 5024, -480, -3136, -1792],
  [1, 12, 201, 1376, 3736, 4128, 400, -2688, -1792], [0, 0, 36, 368, 1312, 1920, 576, -1280, -1024],
  [0, 0, 4, 48, 208, 384, 192, -256, -256]]
```

<a id="def-pt4-hubn-m6"></a>
**`PT4.HubN.M6`** (line 248). Minus F6 at D = c (2w+1): rows w^k, entries c^m.

```lean
def PT4.HubN.M6 : List (List ℤ) :=
[[-2, -7, -21, -35, -31, 17, 100, 167, 159, 97, 38, 9, 1],
  [-23, -104, -354, -729, -914, -305, 1261, 2927, 3258, 2231, 973, 259, 35, 1],
  [-121, -689, -2687, -6630, -10542, -8600, 3789, 21463, 29669, 23292, 11420, 3425, 548, 28],
  [-385, -2705, -12157, -35314, -67947, -79549, -28759, 77681, 155613, 145232, 81242, 27601, 5151, 364],
  [-825, -7037, -36573, -123840, -281630, -417168, -326292, 74625, 499751, 596769, 389974, 151459, 32728, 2912],
  [-1254, -12822, -77246, -303412, -805560, -1436995, -1567592, -613385, 892179, 1669741, 1328645, 598554, 149512,
    16016],
  [-1386, -16830, -117824, -536193, -1652462, -3470772, -4733152, -3470892, 153391, 3109126, 3281852, 1755556, 508640,
    64064],
  [-1122, -16086, -131380, -694144, -2480446, -6073056, -9921838, -9856931, -3922971, 3282864, 5864580, 3876840,
    1314192, 192192],
  [-660, -11157, -107069, -660612, -2745484, -7814136, -15013401, -18466802, -12265536, -162624, 7325568, 6461664,
    2601984, 439296],
  [-275, -5512, -62992, -458949, -2235333, -7414380, -16633929, -24443788, -21461616, -7273120, 5677216, 8053056,
    3948032, 768768],
  [-77, -1865, -26045, -228585, -1322791, -5150230, -13484216, -23309800, -25157280, -13842368, 1253504, 7323008,
    4550656, 1025024],
  [-13, -401, -7215, -79094, -556380, -2573644, -7892268, -15949392, -20521760, -14906112, -2799488, 4619776, 3907840,
    1025024],
  [-1, -47, -1233, -18109, -160680, -898032, -3244432, -7648864, -11559168, -10338560, -3806720, 1806080, 2414592,
    745472],
  [0, -2, -112, -2558, -30288, -208416, -891376, -2447168, -4304384, -4590336, -2367232, 295424, 1009664, 372736],
  [0, 0, -4, -204, -3440, -29408, -148480, -471936, -957696, -1194496, -779264, -52224, 253952, 114688],
  [0, 0, 0, -8, -192, -1984, -11584, -41984, -97024, -139264, -109568, -22528, 28672, 16384]]
```

<a id="def-pt4-hubn-n5"></a>
**`PT4.HubN.N5`** (line 266). F5: rows D^m, entries w^k.

```lean
def PT4.HubN.N5 : List (List ℤ) :=
[[1, 8, 28, 56, 70, 56, 28, 8, 1], [1, 12, 51, 110, 135, 96, 37, 6], [0, 12, 65, 148, 178, 118, 42, 8, 1],
  [0, 12, 69, 156, 181, 112, 37, 6], [0, 6, 34, 88, 102, 56, 13], [0, 2, 7, 24, 30, 12], [0, 0, -5, 0, 3],
  [0, 0, -3, -2], [0, 0, -1]]
```

<a id="def-pt4-hubn-n6"></a>
**`PT4.HubN.N6`** (line 277). F6: rows D^m, entries w^k.

```lean
def PT4.HubN.N6 : List (List ℤ) :=
[[2, 23, 121, 385, 825, 1254, 1386, 1122, 660, 275, 77, 13, 1],
  [7, 90, 509, 1687, 3663, 5496, 5838, 4410, 2337, 838, 189, 23, 1],
  [21, 270, 1523, 4985, 10541, 15142, 15092, 10444, 4925, 1516, 281, 27, 1],
  [35, 519, 3096, 10230, 21156, 28948, 26793, 16762, 6940, 1821, 283, 24, 1],
  [31, 666, 4470, 15211, 30854, 39968, 33950, 18910, 6764, 1493, 191, 12],
  [-17, 475, 4530, 16609, 33238, 40399, 30942, 14956, 4448, 764, 62],
  [-100, -61, 2943, 13103, 26236, 29540, 19824, 7918, 1777, 181],
  [-167, -589, 811, 7201, 14877, 15207, 8510, 2539, 328], [-159, -714, -437, 2579, 5881, 5261, 2225, 379],
  [-97, -485, -594, 484, 1527, 1109, 272], [-38, -213, -320, -22, 226, 107], [-9, -61, -103, -35, 11],
  [-1, -11, -20, -7], [0, -1, -2]]
```

<a id="def-pt4-hubn-f5"></a>
**`PT4.HubN.F5`** (line 293). The polynomial `F_5(w, D)`: the row `m` of the table `N5` is the polynomial in `w` that is the coefficient of `D^m`.

```lean
def PT4.HubN.F5 : ℝ → ℝ → ℝ :=
fun (w D : ℝ) ↦ PT4.HubN.evL (List.map (fun (r : List ℤ) ↦ PT4.HubN.evZ r w) PT4.HubN.N5) D
```

Uses: [`PT4.HubN.evZ`](VERIFY.md#def-pt4-hubn-evz), [`PT4.HubN.N5`](#def-pt4-hubn-n5), [`PT4.HubN.evL`](#def-pt4-hubn-evl).

<a id="def-pt4-hubn-f6"></a>
**`PT4.HubN.F6`** (line 294). The polynomial `F_6(w, D)`: the row `m` of the table `N6` is the polynomial in `w` that is the coefficient of `D^m`.

```lean
def PT4.HubN.F6 : ℝ → ℝ → ℝ :=
fun (w D : ℝ) ↦ PT4.HubN.evL (List.map (fun (r : List ℤ) ↦ PT4.HubN.evZ r w) PT4.HubN.N6) D
```

Uses: [`PT4.HubN.N6`](#def-pt4-hubn-n6), [`PT4.HubN.evZ`](VERIFY.md#def-pt4-hubn-evz), [`PT4.HubN.evL`](#def-pt4-hubn-evl).

### File `Library/HubSix/Defs.lean`

<a id="def-pt4-hubs-real"></a>
**`PT4.HubS.Real`** (line 79). `x` and `h` realize the table.

```lean
def PT4.HubS.Real : ℕ → (PT4.HubN.V → PT4.E5) → (PT4.HubN.F → PT4.E5) → Prop :=
fun (n : ℕ) (x : PT4.HubN.V → PT4.E5) (h : PT4.HubN.F → PT4.E5) ↦
  ∀ (f : PT4.HubN.F) (v : PT4.HubN.V),
    PT4.HubN.OkF n f → PT4.HubN.Ok n v → 0 ≤ h f ⬝ᵥ x v ∧ (h f ⬝ᵥ x v = 0 ↔ PT4.HubS.Inc n f v = true)
```

Uses: [`PT4.HubN.OkF`](VERIFY.md#def-pt4-hubn-okf), [`PT4.HubN.V`](VERIFY.md#def-pt4-hubn-v), [`PT4.HubN.Ok`](VERIFY.md#def-pt4-hubn-ok), [`PT4.E5`](#def-pt4-e5), [`PT4.HubS.Inc`](VERIFY.md#def-pt4-hubs-inc), [`PT4.HubN.F`](VERIFY.md#def-pt4-hubn-f).

### File `Library/Nineteen/Table.lean`

<a id="def-pt4-r19-tab19"></a>
**`PT4.R19.Tab19`** lists the facet vertex sets in order from row 0 to row 25.

```lean
def PT4.R19.Tab19 : List (List Nat) :=
  [[0, 2, 3, 4, 5],
   [0, 3, 4, 7, 8],
   [1, 2, 3, 8, 11],
   [0, 2, 3, 10, 11],
   [0, 4, 5, 10, 11],
   [1, 3, 6, 8, 12],
   [3, 4, 6, 8, 12, 14],
   [1, 2, 3, 4, 5, 9, 15],
   [1, 2, 6, 7, 10, 12, 15],
   [0, 2, 5, 9, 14, 15],
   [0, 2, 10, 14, 15],
   [1, 3, 4, 9, 12, 14, 15],
   [1, 2, 6, 7, 8, 10, 16],
   [0, 3, 7, 8, 11, 16],
   [2, 8, 10, 11, 16],
   [0, 4, 7, 11, 13, 16],
   [7, 10, 12, 13, 15, 16],
   [4, 6, 8, 9, 14, 17],
   [0, 5, 9, 10, 14, 17],
   [6, 7, 12, 13, 14, 17],
   [4, 5, 7, 8, 9, 13, 18],
   [4, 5, 11, 13, 16, 18],
   [5, 9, 10, 11, 17, 18],
   [6, 7, 8, 9, 13, 17, 18],
   [10, 11, 14, 15, 16, 17, 18],
   [12, 13, 14, 15, 16, 17, 18]]
```

### File `Library/PaperForms/Pyramids.lean`

<a id="def-pl-u1-ispyramidover"></a>
**`PL.U1.IsPyramidOver`** (line 43). `w` is a pyramid over `v`: an injective affine map A of R^d into R^(d+1) carries the vertices of the base to the vertices `some i`, and the apex `none` is not in the hyperplane A(R^d).

```lean
def PL.U1.IsPyramidOver : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → (Option V → Fin (d + 1) → ℝ) → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : Option V → Fin (d + 1) → ℝ) ↦
  ∃ (A : (Fin d → ℝ) →ᵃ[ℝ] Fin (d + 1) → ℝ),
    Function.Injective ⇑A ∧ (∀ (i : V), w (some i) = A (v i)) ∧ w none ∉ Set.range ⇑A
```

### File `Library/TwentyOne/Closure.lean`

<a id="def-pt4-t21-okv"></a>
**`PT4.T21.okV`** (line 56). The number `a` is the number of a vertex of T21: `a < 21`.

```lean
def PT4.T21.okV : ℕ → Bool :=
fun (a : ℕ) ↦ decide (a < 21)
```

<a id="def-pt4-t21-okf"></a>
**`PT4.T21.okF`** (line 57). The number `b` is the number of a facet object: `50 ≤ b < 75`, and not 71. The facet `F` has the number `50 + F`, and the facet 21 is left out.

```lean
def PT4.T21.okF : ℕ → Bool :=
fun (b : ℕ) ↦ decide (50 ≤ b) && decide (b < 75) && !decide (b = 71)
```

<a id="def-pt4-t21-on"></a>
**`PT4.T21.on`** (line 58). One of the two objects is a vertex and the other one is a facet, and the table says that the vertex is on the facet.

```lean
def PT4.T21.on : ℕ → ℕ → Bool :=
fun (a b : ℕ) ↦
  PT4.T21.okV a && PT4.T21.okF b && (PT4.T21.Tab.getD (b - 50) []).contains a ||
    PT4.T21.okV b && PT4.T21.okF a && (PT4.T21.Tab.getD (a - 50) []).contains b
```

Uses: [`PT4.T21.okV`](#def-pt4-t21-okv), [`PT4.T21.Tab`](VERIFY.md#def-pt4-t21-tab), [`PT4.T21.okF`](#def-pt4-t21-okf).

<a id="def-pt4-t21-off"></a>
**`PT4.T21.off`** (line 59). One of the two objects is a vertex and the other one is a facet, and the table says that the vertex is not on the facet.

```lean
def PT4.T21.off : ℕ → ℕ → Bool :=
fun (a b : ℕ) ↦
  PT4.T21.okV a && PT4.T21.okF b && !(PT4.T21.Tab.getD (b - 50) []).contains a ||
    PT4.T21.okV b && PT4.T21.okF a && !(PT4.T21.Tab.getD (a - 50) []).contains b
```

Uses: [`PT4.T21.okV`](#def-pt4-t21-okv), [`PT4.T21.Tab`](VERIFY.md#def-pt4-t21-tab), [`PT4.T21.okF`](#def-pt4-t21-okf).

<a id="def-pt4-t21-geo"></a>
**`PT4.T21.Geo`** (line 61). The signs of the table without facet 21.

```lean
structure PT4.T21.Geo (X : ℕ → PT4.E5) : Prop
number of parameters: 1
fields:
  PT4.T21.Geo.z : ∀ (a b : ℕ), PT4.T21.on a b = true → X a ⬝ᵥ X b = 0
  PT4.T21.Geo.p : ∀ (a b : ℕ), PT4.T21.off a b = true → 0 < X a ⬝ᵥ X b
constructor:
  PT4.T21.Geo.mk {X : ℕ → PT4.E5} (z : ∀ (a b : ℕ), PT4.T21.on a b = true → X a ⬝ᵥ X b = 0)
    (p : ∀ (a b : ℕ), PT4.T21.off a b = true → 0 < X a ⬝ᵥ X b) : PT4.T21.Geo X
```

Uses: [`PT4.T21.off`](#def-pt4-t21-off), [`PT4.E5`](#def-pt4-e5), [`PT4.T21.on`](#def-pt4-t21-on).

<a id="def-pt4-t21-hv"></a>
**`PT4.T21.HV`** (line 66). Vectors of five polynomials.

```lean
@[reducible] def PT4.T21.HV : Type :=
PT4.T21.H × PT4.T21.H × PT4.T21.H × PT4.T21.H × PT4.T21.H
```

Uses: [`PT4.T21.H`](#def-pt4-t21-h).

<a id="def-pt4-t21-evv"></a>
**`PT4.T21.evV`** (line 68). The vector in `ℝ^5` of the values of five polynomials at one sequence of real numbers.

```lean
def PT4.T21.evV : (ℕ → ℝ) → PT4.T21.HV → PT4.E5 :=
fun (r : ℕ → ℝ) (w : PT4.T21.HV) ↦
  ![PT4.T21.H.ev r w.1, PT4.T21.H.ev r w.2.1, PT4.T21.H.ev r w.2.2.1, PT4.T21.H.ev r w.2.2.2.1,
    PT4.T21.H.ev r w.2.2.2.2]
```

Uses: [`PT4.T21.H`](#def-pt4-t21-h), [`PT4.T21.HV`](#def-pt4-t21-hv), [`PT4.E5`](#def-pt4-e5), [`PT4.T21.H.ev`](#def-pt4-t21-h-ev).

<a id="def-pt4-t21-doth"></a>
**`PT4.T21.dotH`** (line 69). The scalar product of two vectors of five polynomials, as a polynomial.

```lean
def PT4.T21.dotH : PT4.T21.HV → PT4.T21.HV → PT4.T21.H :=
fun (v w : PT4.T21.HV) ↦
  (v.1.mul w.1).add
    ((v.2.1.mul w.2.1).add ((v.2.2.1.mul w.2.2.1).add ((v.2.2.2.1.mul w.2.2.2.1).add (v.2.2.2.2.mul w.2.2.2.2))))
```

Uses: [`PT4.T21.H.mul`](#def-pt4-t21-h-mul), [`PT4.T21.H`](#def-pt4-t21-h), [`PT4.T21.HV`](#def-pt4-t21-hv), [`PT4.T21.H.add`](#def-pt4-t21-h-add).

<a id="def-pt4-t21-zerov"></a>
**`PT4.T21.zeroV`** (line 96). The vector of five polynomials that are 0.

```lean
def PT4.T21.zeroV : PT4.T21.HV :=
(PT4.T21.H.c 0, PT4.T21.H.c 0, PT4.T21.H.c 0, PT4.T21.H.c 0, PT4.T21.H.c 0)
```

Uses: [`PT4.T21.H`](#def-pt4-t21-h), [`PT4.T21.HV`](#def-pt4-t21-hv).

<a id="def-pt4-t21-ob"></a>
**`PT4.T21.ob`** (line 121). The number of the object at the place `i` of a list of known objects.

```lean
def PT4.T21.ob : List (ℕ × PT4.T21.HV) → ℕ → ℕ :=
fun (K : List (ℕ × PT4.T21.HV)) (i : ℕ) ↦ (K.getD i (0, PT4.T21.zeroV)).1
```

Uses: [`PT4.T21.HV`](#def-pt4-t21-hv), [`PT4.T21.zeroV`](#def-pt4-t21-zerov).

<a id="def-pt4-t21-vc"></a>
**`PT4.T21.vc`** (line 122). The vector of polynomials of the object at the place `i` of a list of known objects.

```lean
def PT4.T21.vc : List (ℕ × PT4.T21.HV) → ℕ → PT4.T21.HV :=
fun (K : List (ℕ × PT4.T21.HV)) (i : ℕ) ↦ (K.getD i (0, PT4.T21.zeroV)).2
```

Uses: [`PT4.T21.HV`](#def-pt4-t21-hv), [`PT4.T21.zeroV`](#def-pt4-t21-zerov).

### File `Library/TwentyOne/Normal.lean`

<a id="def-pt4-t21-cell"></a>
**`PT4.T21.Cell`** (line 45). The open cell.

```lean
structure PT4.T21.Cell (x P Y u : ℝ) : Prop
number of parameters: 4
fields:
  PT4.T21.Cell.x1 : 1 < x
  PT4.T21.Cell.xu : x < u
  PT4.T21.Cell.P0 : 0 < P
  PT4.T21.Cell.Yu : u - 1 < Y
  PT4.T21.Cell.s : x * u + P < x + u
constructor:
  PT4.T21.Cell.mk {x P Y u : ℝ} (x1 : 1 < x) (xu : x < u) (P0 : 0 < P) (Yu : u - 1 < Y) (s : x * u + P < x + u) :
    PT4.T21.Cell x P Y u
```

### File `Library/TwentyOne/Param.lean`

<a id="def-pt4-t21-pl"></a>
**`PT4.T21.pl`** (line 47). The objects in the frame g.

```lean
def PT4.T21.pl : (PT4.E5 ≃ₗ[ℝ] PT4.E5) → (ℕ → PT4.E5) → ℕ → PT4.E5 :=
fun (g : PT4.E5 ≃ₗ[ℝ] PT4.E5) (X : ℕ → PT4.E5) (a : ℕ) ↦ if a < 50 then g.symm (X a) else PT4.Z.pull g (X a)
```

Uses: [`PT4.Z.pull`](#def-pt4-z-pull), [`PT4.E5`](#def-pt4-e5).

<a id="def-pt4-t21-rr"></a>
**`PT4.T21.rr`** (line 157). Six numbers as an assignment.

```lean
def PT4.T21.rr : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ :=
fun (a b c d e f : ℝ) (x : ℕ) ↦
  match x with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | x => 0
```

<a id="def-pt4-t21-raw"></a>
**`PT4.T21.Raw`** (line 161). The data that all runs share: frame, F7, and what is known about the others.

```lean
structure PT4.T21.Raw (Y : ℕ → PT4.E5) (x q a u k C : ℝ) : Prop
number of parameters: 7
fields:
  PT4.T21.Raw.G : PT4.T21.Geo Y
  PT4.T21.Raw.p0 : ∃ (s : ℝ), s ≠ 0 ∧ Y 0 = s • ![0, 0, 0, 0, 1]
  PT4.T21.Raw.p1 : ∃ (s : ℝ), s ≠ 0 ∧ Y 1 = s • ![1, 0, 0, 0, 0]
  PT4.T21.Raw.p3 : ∃ (s : ℝ), s ≠ 0 ∧ Y 3 = s • ![0, 0, 0, 1, 0]
  PT4.T21.Raw.p7 : ∃ (s : ℝ), s ≠ 0 ∧ Y 7 = s • ![0, 1, 0, 0, 0]
  PT4.T21.Raw.p14 : ∃ (s : ℝ), s ≠ 0 ∧ Y 14 = s • ![0, 0, 1, 0, 0]
  PT4.T21.Raw.p15 : ∃ (s : ℝ), s ≠ 0 ∧ Y 15 = s • ![1, 1, 1, 1, 1]
  PT4.T21.Raw.f7 : ∃ (s : ℝ), s ≠ 0 ∧ Y 57 = s • ![1, -x, 0, 0, x - 1]
  PT4.T21.Raw.f10 : ∃ (s : ℝ), s ≠ 0 ∧ Y 60 = s • ![0, 0, 0, -q, 1]
  PT4.T21.Raw.f5 : ∃ (s : ℝ), s ≠ 0 ∧ Y 55 = s • ![-x, x ^ 2 - x * u + x + C, x * (u - x), 0, 0]
  PT4.T21.Raw.f0 : ∃ (s : ℝ), s ≠ 0 ∧ Y 50 = s • ![0, 0, 1, 0, 0]
  PT4.T21.Raw.f3 : ∃ (s : ℝ), s ≠ 0 ∧ Y 53 = s • ![0, 0, -1, 0, 1]
  PT4.T21.Raw.f4 : ∃ (s : ℝ), s ≠ 0 ∧ Y 54 = s • ![1, -1, 0, 0, 0]
  PT4.T21.Raw.p16 : ∃ (s : ℝ), s ≠ 0 ∧ Y 16 = s • ![a, a, 1, k, a]
constructor:
  PT4.T21.Raw.mk {Y : ℕ → PT4.E5} {x q a u k C : ℝ} (G : PT4.T21.Geo Y)
    (p0 : ∃ (s : ℝ), s ≠ 0 ∧ Y 0 = s • ![0, 0, 0, 0, 1]) (p1 : ∃ (s : ℝ), s ≠ 0 ∧ Y 1 = s • ![1, 0, 0, 0, 0])
    (p3 : ∃ (s : ℝ), s ≠ 0 ∧ Y 3 = s • ![0, 0, 0, 1, 0]) (p7 : ∃ (s : ℝ), s ≠ 0 ∧ Y 7 = s • ![0, 1, 0, 0, 0])
    (p14 : ∃ (s : ℝ), s ≠ 0 ∧ Y 14 = s • ![0, 0, 1, 0, 0]) (p15 : ∃ (s : ℝ), s ≠ 0 ∧ Y 15 = s • ![1, 1, 1, 1, 1])
    (f7 : ∃ (s : ℝ), s ≠ 0 ∧ Y 57 = s • ![1, -x, 0, 0, x - 1]) (f10 : ∃ (s : ℝ), s ≠ 0 ∧ Y 60 = s • ![0, 0, 0, -q, 1])
    (f5 : ∃ (s : ℝ), s ≠ 0 ∧ Y 55 = s • ![-x, x ^ 2 - x * u + x + C, x * (u - x), 0, 0])
    (f0 : ∃ (s : ℝ), s ≠ 0 ∧ Y 50 = s • ![0, 0, 1, 0, 0]) (f3 : ∃ (s : ℝ), s ≠ 0 ∧ Y 53 = s • ![0, 0, -1, 0, 1])
    (f4 : ∃ (s : ℝ), s ≠ 0 ∧ Y 54 = s • ![1, -1, 0, 0, 0]) (p16 : ∃ (s : ℝ), s ≠ 0 ∧ Y 16 = s • ![a, a, 1, k, a]) :
    PT4.T21.Raw Y x q a u k C
```

Uses: [`PT4.E5`](#def-pt4-e5), [`PT4.T21.Geo`](#def-pt4-t21-geo).

### File `Library/TwentyOne/Ring.lean`

<a id="def-pt4-t21-h"></a>
**`PT4.T21.H`** (line 50). Polynomials with integer coefficients in the variables `r_0, r_1, …`, as data: `c a` is the constant `a`, and `h a b` is `a + r_0 b`, where `a` uses the variables from `r_1` on.

```lean
inductive PT4.T21.H : Type
number of parameters: 0
constructors:
PT4.T21.H.c : ℤ → PT4.T21.H
PT4.T21.H.h : PT4.T21.H → PT4.T21.H → PT4.T21.H
```

<a id="def-pt4-t21-h-ev"></a>
**`PT4.T21.H.ev`** (line 54). The value of such a polynomial at a sequence of real numbers.

```lean
def PT4.T21.H.ev : (ℕ → ℝ) → PT4.T21.H → ℝ :=
fun (x : ℕ → ℝ) (x_1 : PT4.T21.H) ↦ PT4.T21.H.brecOn (motive := fun (x : PT4.T21.H) ↦ (ℕ → ℝ) → ℝ) x_1 PT4.T21.H.ev._f x
```

Uses: [`PT4.T21.H`](#def-pt4-t21-h).

<a id="def-pt4-t21-h-addc"></a>
**`PT4.T21.H.addC`** (line 58). The sum of an integer and a polynomial.

```lean
def PT4.T21.H.addC : ℤ → PT4.T21.H → PT4.T21.H :=
fun (k : ℤ) (x : PT4.T21.H) ↦ PT4.T21.H.brecOn x (PT4.T21.H.addC._f k)
```

Uses: [`PT4.T21.H`](#def-pt4-t21-h).

<a id="def-pt4-t21-h-add"></a>
**`PT4.T21.H.add`** (line 62). The sum of two polynomials.

```lean
def PT4.T21.H.add : PT4.T21.H → PT4.T21.H → PT4.T21.H :=
fun (x x_1 : PT4.T21.H) ↦
  PT4.T21.H.brecOn (motive := fun (x : PT4.T21.H) ↦ PT4.T21.H → PT4.T21.H) x PT4.T21.H.add._f x_1
```

Uses: [`PT4.T21.H`](#def-pt4-t21-h).

<a id="def-pt4-t21-h-smul"></a>
**`PT4.T21.H.smul`** (line 67). The product of an integer and a polynomial.

```lean
def PT4.T21.H.smul : ℤ → PT4.T21.H → PT4.T21.H :=
fun (k : ℤ) (x : PT4.T21.H) ↦ PT4.T21.H.brecOn x (PT4.T21.H.smul._f k)
```

Uses: [`PT4.T21.H`](#def-pt4-t21-h).

<a id="def-pt4-t21-h-mp"></a>
**`PT4.T21.H.mp`** (line 71). An auxiliary function of the multiplication: it applies a function to each coefficient of the powers of `r_0`.

```lean
def PT4.T21.H.mp : (PT4.T21.H → PT4.T21.H) → PT4.T21.H → PT4.T21.H :=
fun (f : PT4.T21.H → PT4.T21.H) (x : PT4.T21.H) ↦ PT4.T21.H.brecOn x (PT4.T21.H.mp._f f)
```

Uses: [`PT4.T21.H`](#def-pt4-t21-h).

<a id="def-pt4-t21-h-iszi"></a>
**`PT4.T21.H.isZi`** (line 75). The test if an integer is 0.

```lean
def PT4.T21.H.isZi : ℤ → Bool :=
fun (x : ℤ) ↦
  match x with
  | Int.ofNat 0 => true
  | x => false
```

<a id="def-pt4-t21-h-mul"></a>
**`PT4.T21.H.mul`** (line 84). The product of two polynomials.

```lean
def PT4.T21.H.mul : PT4.T21.H → PT4.T21.H → PT4.T21.H :=
fun (x x_1 : PT4.T21.H) ↦
  PT4.T21.H.brecOn (motive := fun (x : PT4.T21.H) ↦ PT4.T21.H → PT4.T21.H) x PT4.T21.H.mul._f x_1
```

Uses: [`PT4.T21.H`](#def-pt4-t21-h).

<a id="def-pt4-t21-h-isz"></a>
**`PT4.T21.H.isZ`** (line 88). The test if all coefficients of a polynomial are 0.

```lean
def PT4.T21.H.isZ : PT4.T21.H → Bool :=
fun (x : PT4.T21.H) ↦ PT4.T21.H.brecOn x PT4.T21.H.isZ._f
```

Uses: [`PT4.T21.H`](#def-pt4-t21-h).

### File `Library/TwentyOne/RunC.lean`

<a id="def-pt4-t21-cc-kn"></a>
**`PT4.T21.Cc.KN`** (line 57). The list of the 44 known objects of case C: each entry has the number of a point or a facet and a vector of five polynomials. In a realization, the vector of the object is a non-zero multiple of the value.

```lean
def PT4.T21.Cc.KN : List (ℕ × PT4.T21.HV) :=
have y :=
  have y :=
    have y :=
      [(20,
          ((PT4.T21.H.c (Int.ofNat 0)).h
                (((PT4.T21.H.c (Int.ofNat 0)).h
                      (((PT4.T21.H.c (Int.ofNat 0)).h
                            ((PT4.T21.H.c (Int.ofNat 0)).h
                              ((PT4.T21.H.c (Int.ofNat 0)).h
                                ((PT4.T21.H.c (Int.ofNat 0)).h
                                  ((PT4.T21.H.c (Int.ofNat 0)).h (PT4.T21.H.c (Int.ofNat 1))))))).h
…
```

This is a long table: Lean prints 6431 lines, and here are the first 12. The whole text is in `Library/TwentyOne/RunC.lean`, from line 57 on.

Uses: [`PT4.T21.H`](#def-pt4-t21-h), [`PT4.T21.HV`](#def-pt4-t21-hv).

<a id="def-pt4-t21-cc-z0"></a>
**`PT4.T21.Cc.Z0`** (line 275). A polynomial of case C. The product of the vectors of the point 2 and the facet 23, which are incident, is this polynomial times factors that are not 0. So its value is 0 in a realization.

```lean
def PT4.T21.Cc.Z0 : PT4.T21.H :=
((((PT4.T21.H.c (Int.ofNat 0)).h
              ((PT4.T21.H.c (Int.ofNat 0)).h
                ((PT4.T21.H.c (Int.ofNat 0)).h ((PT4.T21.H.c (Int.ofNat 0)).h (PT4.T21.H.c (Int.negSucc 0)))))).h
          (PT4.T21.H.c (Int.ofNat 0))).h
      ((((PT4.T21.H.c (Int.ofNat 0)).h
                ((PT4.T21.H.c (Int.ofNat 0)).h ((PT4.T21.H.c (Int.ofNat 0)).h (PT4.T21.H.c (Int.ofNat 1))))).h
            (PT4.T21.H.c (Int.ofNat 0))).h
        (PT4.T21.H.c (Int.ofNat 0)))).h
  (((((PT4.T21.H.c (Int.ofNat 0)).h
                ((PT4.T21.H.c (Int.ofNat 0)).h
                  ((PT4.T21.H.c (Int.ofNat 0)).h
                    ((PT4.T21.H.c (Int.ofNat 0)).h ((PT4.T21.H.c (Int.ofNat 3)).h (PT4.T21.H.c (Int.ofNat 1))))))).h
            (PT4.T21.H.c (Int.ofNat 0))).h
        ((((PT4.T21.H.c (Int.ofNat 0)).h
                  ((PT4.T21.H.c (Int.ofNat 0)).h ((PT4.T21.H.c (Int.negSucc 2)).h (PT4.T21.H.c (Int.negSucc 1))))).h
              (((PT4.T21.H.c (Int.ofNat 0)).h ((PT4.T21.H.c (Int.ofNat 0)).h (PT4.T21.H.c (Int.negSucc 1)))).h
                (PT4.T21.H.c (Int.ofNat 0)))).h
          (((PT4.T21.H.c (Int.ofNat 1)).h ((PT4.T21.H.c (Int.ofNat 2)).h (PT4.T21.H.c (Int.ofNat 1)))).h
            (PT4.T21.H.c (Int.ofNat 0))))).h
    (((((PT4.T21.H.c (Int.ofNat 0)).h
                  ((PT4.T21.H.c (Int.ofNat 0)).h
                    ((PT4.T21.H.c (Int.ofNat 3)).h
                      ((PT4.T21.H.c (Int.negSucc 1)).h
                        ((PT4.T21.H.c (Int.negSucc 4)).h (PT4.T21.H.c (Int.negSucc 0))))))).h
              (((PT4.T21.H.c (Int.ofNat 0)).h ((PT4.T21.H.c (Int.ofNat 0)).h (PT4.T21.H.c (Int.ofNat 1)))).h
                (PT4.T21.H.c (Int.ofNat 0)))).h
          ((((PT4.T21.H.c (Int.negSucc 0)).h
                    ((PT4.T21.H.c (Int.ofNat 0)).h ((PT4.T21.H.c (Int.ofNat 7)).h (PT4.T21.H.c (Int.ofNat 1))))).h
                (((PT4.T21.H.c (Int.negSucc 1)).h ((PT4.T21.H.c (Int.ofNat 1)).h (PT4.T21.H.c (Int.ofNat 2)))).h
                  (PT4.T21.H.c (Int.negSucc 0)))).h
            (((PT4.T21.H.c (Int.negSucc 1)).h (PT4.T21.H.c (Int.negSucc 1))).h (PT4.T21.H.c (Int.ofNat 0))))).h
      (((((PT4.T21.H.c (Int.ofNat 0)).h
                    ((PT4.T21.H.c (Int.ofNat 0)).h
                      ((PT4.T21.H.c (Int.negSucc 5)).h ((PT4.T21.H.c (Int.ofNat 4)).h (PT4.T21.H.c (Int.ofNat 4)))))).h
                (((PT4.T21.H.c (Int.ofNat 0)).h ((PT4.T21.H.c (Int.ofNat 0)).h (PT4.T21.H.c (Int.negSucc 0)))).h
                  (PT4.T21.H.c (Int.ofNat 0)))).h
            ((((PT4.T21.H.c (Int.ofNat 4)).h ((PT4.T21.H.c (Int.negSucc 2)).h (PT4.T21.H.c (Int.negSucc 3)))).h
                  (((PT4.T21.H.c (Int.ofNat 3)).h (PT4.T21.H.c (Int.negSucc 1))).h (PT4.T21.H.c (Int.ofNat 0)))).h
              (PT4.T21.H.c (Int.ofNat 1)))).h
        (((((PT4.T21.H.c (Int.negSucc 1)).h
                      ((PT4.T21.H.c (Int.ofNat 3)).h ((PT4.T21.H.c (Int.ofNat 4)).h (PT4.T21.H.c (Int.negSucc 4))))).h
                  (((PT4.T21.H.c (Int.negSucc 0)).h (PT4.T21.H.c (Int.ofNat 1))).h (PT4.T21.H.c (Int.ofNat 0)))).h
              ((((PT4.T21.H.c (Int.negSucc 2)).h (PT4.T21.H.c (Int.ofNat 3))).h (PT4.T21.H.c (Int.ofNat 0))).h
                (PT4.T21.H.c (Int.ofNat 0)))).h
          (((((PT4.T21.H.c (Int.ofNat 2)).h ((PT4.T21.H.c (Int.negSucc 3)).h (PT4.T21.H.c (Int.ofNat 2)))).h
                    (PT4.T21.H.c (Int.ofNat 0))).h
                (PT4.T21.H.c (Int.ofNat 0))).h
            (PT4.T21.H.c (Int.ofNat 0)))))))
```

Uses: [`PT4.T21.H`](#def-pt4-t21-h).

<a id="def-pt4-t21-cc-z1"></a>
**`PT4.T21.Cc.Z1`** (line 278). A polynomial of case C. The product of the vectors of the point 20 and the facet 17, which are incident, is this polynomial times factors that are not 0. So its value is 0 in a realization.

```lean
def PT4.T21.Cc.Z1 : PT4.T21.H :=
(((PT4.T21.H.c (Int.ofNat 0)).h
          (((PT4.T21.H.c (Int.ofNat 0)).h
                ((PT4.T21.H.c (Int.ofNat 0)).h
                  ((PT4.T21.H.c (Int.ofNat 0)).h
                    ((PT4.T21.H.c (Int.ofNat 0)).h
                      ((PT4.T21.H.c (Int.ofNat 0)).h ((PT4.T21.H.c (Int.ofNat 0)).h (PT4.T21.H.c (Int.ofNat 1)))))))).h
            (PT4.T21.H.c (Int.ofNat 0)))).h
      ((((PT4.T21.H.c (Int.ofNat 0)).h
                ((PT4.T21.H.c (Int.ofNat 0)).h
                  ((PT4.T21.H.c (Int.ofNat 0)).h
                    ((PT4.T21.H.c (Int.ofNat 0)).h
…
```

This is a long table: Lean prints 175 lines, and here are the first 12. The whole text is in `Library/TwentyOne/RunC.lean`, from line 278 on.

Uses: [`PT4.T21.H`](#def-pt4-t21-h).

<a id="def-pt4-t21-cc-z2"></a>
**`PT4.T21.Cc.Z2`** (line 284). A polynomial of case C. The product of the vectors of the point 4 and the facet 19, which are incident, is this polynomial times factors that are not 0. So its value is 0 in a realization.

```lean
def PT4.T21.Cc.Z2 : PT4.T21.H :=
((((PT4.T21.H.c (Int.ofNat 0)).h
              ((PT4.T21.H.c (Int.ofNat 0)).h
                ((PT4.T21.H.c (Int.ofNat 0)).h
                  ((PT4.T21.H.c (Int.ofNat 0)).h ((PT4.T21.H.c (Int.ofNat 0)).h (PT4.T21.H.c (Int.ofNat 1))))))).h
          (((PT4.T21.H.c (Int.ofNat 0)).h
                ((PT4.T21.H.c (Int.ofNat 0)).h
                  ((PT4.T21.H.c (Int.ofNat 0)).h
                    ((PT4.T21.H.c (Int.ofNat 0)).h
                      ((PT4.T21.H.c (Int.ofNat 0)).h ((PT4.T21.H.c (Int.ofNat 1)).h (PT4.T21.H.c (Int.ofNat 1)))))))).h
            (PT4.T21.H.c (Int.ofNat 0)))).h
      ((((PT4.T21.H.c (Int.ofNat 0)).h
…
```

This is a long table: Lean prints 167 lines, and here are the first 12. The whole text is in `Library/TwentyOne/RunC.lean`, from line 284 on.

Uses: [`PT4.T21.H`](#def-pt4-t21-h).

<a id="def-pt4-t21-cc-z3"></a>
**`PT4.T21.Cc.Z3`** (line 290). A polynomial of case C. The product of the vectors of the point 5 and the facet 19, which are incident, is this polynomial times factors that are not 0. So its value is 0 in a realization.

```lean
def PT4.T21.Cc.Z3 : PT4.T21.H :=
((((PT4.T21.H.c (Int.ofNat 0)).h
              ((PT4.T21.H.c (Int.ofNat 0)).h
                ((PT4.T21.H.c (Int.ofNat 0)).h ((PT4.T21.H.c (Int.ofNat 0)).h (PT4.T21.H.c (Int.ofNat 1)))))).h
          (((PT4.T21.H.c (Int.ofNat 0)).h
                ((PT4.T21.H.c (Int.ofNat 0)).h
                  ((PT4.T21.H.c (Int.ofNat 0)).h
                    ((PT4.T21.H.c (Int.ofNat 0)).h ((PT4.T21.H.c (Int.ofNat 1)).h (PT4.T21.H.c (Int.ofNat 1))))))).h
            (PT4.T21.H.c (Int.ofNat 0)))).h
      ((((PT4.T21.H.c (Int.ofNat 0)).h
                ((PT4.T21.H.c (Int.ofNat 0)).h ((PT4.T21.H.c (Int.ofNat 0)).h (PT4.T21.H.c (Int.negSucc 1))))).h
            (((PT4.T21.H.c (Int.ofNat 0)).h
…
```

This is a long table: Lean prints 137 lines, and here are the first 12. The whole text is in `Library/TwentyOne/RunC.lean`, from line 290 on.

Uses: [`PT4.T21.H`](#def-pt4-t21-h).
