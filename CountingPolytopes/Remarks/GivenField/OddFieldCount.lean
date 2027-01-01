/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.GivenField.OddCount
public import CountingPolytopes.Remarks.GivenField.GivenFieldCount

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Theorem 6.2: many types with a given least field

=== STATEMENTS
`odd_dimensions`: all odd `d ≥ 5`, with the exponent of Theorem 1.1. `every_dimension`: all `d ≥ 4`, with the exponent of Theorem 1.1. This is Theorem 6.2.

=== HAND PROOF
It is in the comments of the two theorems. The steps are in the other modules of this folder and in the modules for even dimensions.

=== FIDELITY
Printed text (Theorem 6.2): "Let d ≥ 4, and let e = d(⌊d/2⌋-1). Let F ⊂ ℝ be a number field, and let ε > 0. For all sufficiently large N there are at least N^((e-ε)N) combinatorial types of projectively unique d-polytopes with exactly N vertices and with the least field F. For F = ℚ each of these types has a realization with rational coordinates."
* `every_dimension` : the theorem, for all `d ≥ 4`.
* `odd_dimensions` : the theorem for odd `d`. The least odd `d` with `d ≥ 4` is 5.
* The last sentence of the theorem, on `F = ℚ`, is the case `L = F` of the last property.
No published result is assumed. The other differences are in the comments of the theorems.
-/

namespace UniquePolytopes.Seg

/-- **Odd dimensions.** Let `d ≥ 5` be odd, let `F ⊂ ℝ` be a number field and let `ε > 0`. For all sufficiently large `N` there are at least `N^((d(⌊d/2⌋-1)-ε)N)` combinatorial types of projectively unique `d`-polytopes with exactly `N` vertices and with the least field `F`.

HAND PROOF. Let `d = 2m + 3` with `m ≥ 1`.
1. As in even dimensions, one arithmetic system with the least field `F` contains generic dyadic columns. Take `m` copies of its column polygon, one row polygon, and a segment. A cell has one column at each of the `m` places, a row, and a sign for the end of the segment. The vectors are the functions of the columns, the row and the sign, and they have dimension `2m + 4` (`SegBase`).
2. Put caps in boxes. A cap has the value `-1` at the centre of its box with the sign `+` and is zero at `2m + 3` cells: two near the ends of each axis with the sign `+`, and one near the centre with the sign `-`. Each of these cells has `m` free columns, so a box has about `q^(m(2m+3))` caps, where `q` is the number of columns of a cluster (`SegBox`, `SegCount`). This is the exponent `d(⌊d/2⌋-1)`.
3. Add two linking caps in rows of their own. They are `H - 4` at the sign `+` and `H - 1` at the sign `-`, where `H` is the square of the distance to an integer point; the two points differ in the row.
4. The fixed vertices, the linking caps and one cap for each box are the vertices of a projectively unique polytope. Each pair of a column polygon and the row polygon is rigid. For this only the cells outside the rows and columns of the boxes are used: the layout of the pair permits a function that marks the cells of the boxes and is not a vertex (`PairPart`). So the product is determined up to a projective map, and the two ends of the segment are determined up to one point `Z` of the space of the product. Each linking cap shows that `Z` is a combination of `1` and its function `H`, so `Z` is a constant. This fixes the segment (`SegUnique`).
5. The polytope has a realization over `L` if and only if `F ⊆ L` (`SegLeast`). With `q = N/log³ N` there are `O(N/log N)` fixed vertices and more than `N` boxes, and one type comes from at most `N^O(1)` choices (`box_count`). This gives the bound (`odd_core`).

FIDELITY. The printed text is in the first comment of the file. A number field in `ℝ` is a subfield `F` of `ℝ` of finite degree over `ℚ`. The types are a list of `k` polytopes with the vertex set `Fin N`, no two of them combinatorially equivalent. The least field is written out as in Section 2: for each subfield `L` of `ℝ`, some polytope of the type has all coordinates in `L` if and only if `F ⊆ L`. `N0` depends on `d`, `F` and `ε`. For `F = ℚ` the types have rational coordinates. No published result is a hypothesis. Even `d` is not in this statement. -/
theorem odd_dimensions (d : ℕ) (hd : 5 ≤ d) (h2 : Odd d) (F : Subfield ℝ) (hF : FiniteDimensional ℚ F) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (k : ℕ) (v : Fin k → Fin N → Fin d → ℝ), (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ k ∧
      (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ F ≤ L) ∧
      ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t') := by
  obtain ⟨m, rfl⟩ : ∃ m, d = 2 * m + 3 := by obtain ⟨r, hr⟩ := h2; exact ⟨r - 1, by omega⟩
  have e : ((2 * m + 3) / 2 : ℕ) = m + 1 := by omega
  rw [e]
  obtain ⟨N0, h⟩ := odd_field_count F hF m (by omega) ε hε
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨k, v, h1, h3, h4⟩ := h N hN
  refine ⟨k, v, le_trans (le_of_eq ?_) h1, h3, h4⟩
  congr 2; push_cast; ring

/-- **All dimensions.** Let `d ≥ 4`, let `F ⊂ ℝ` be a number field and let `ε > 0`. For all sufficiently large `N` there are at least `N^((d(⌊d/2⌋-1)-ε)N)` combinatorial types of projectively unique `d`-polytopes with exactly `N` vertices and with the least field `F`.

HAND PROOF. For even `d` this is `even_dimensions`, for odd `d` it is `odd_dimensions`.

FIDELITY. This is Theorem 6.2: the bound of Theorem 1.1 for all `d ≥ 4` with one more property, the prescribed least field. The other remarks are at `odd_dimensions`. -/
theorem every_dimension (d : ℕ) (hd : 4 ≤ d) (F : Subfield ℝ) (hF : FiniteDimensional ℚ F) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (k : ℕ) (v : Fin k → Fin N → Fin d → ℝ), (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ k ∧
      (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ F ≤ L) ∧
      ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t') := by
  rcases Nat.even_or_odd d with h | h
  · exact Product.even_dimensions d hd h F hF ε hε
  · exact odd_dimensions d (by obtain ⟨r, hr⟩ := h; omega) h F hF ε hε

end UniquePolytopes.Seg

#print axioms UniquePolytopes.Seg.odd_dimensions
#print axioms UniquePolytopes.Seg.every_dimension
