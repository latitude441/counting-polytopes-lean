/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.GivenField.EvenCount
public import CountingPolytopes.Remarks.GivenLeastField

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Theorem 6.2 for even dimensions, and a weaker bound for odd dimensions

=== STATEMENTS
`even_dimensions`: all even `d ≥ 4`, with the exponent of Theorem 1.1. This is Theorem 6.2 for even `d`. `odd_dimensions`: odd `d ≥ 5`, with the exponent `(d-1)(⌊d/2⌋-1)`, which is smaller than the exponent of Theorem 6.2. Theorem 6.2 for all `d` is `UniquePolytopes.Seg.every_dimension` in `OddFieldCount.lean`.

=== HAND PROOF
It is in the comments of the two theorems. The steps are in the other modules of this folder.

=== FIDELITY
Printed text (Theorem 6.2): "Let d ≥ 4, and let e = d(⌊d/2⌋-1). Let F ⊂ ℝ be a number field, and let ε > 0. For all sufficiently large N there are at least N^((e-ε)N) combinatorial types of projectively unique d-polytopes with exactly N vertices and with the least field F. For F = ℚ each of these types has a realization with rational coordinates."
* `even_dimensions` : the theorem for even `d`. The differences are in the comment of the theorem.
* `odd_dimensions` : WEAKER than the theorem for odd `d`, because the exponent is `(d-1)(⌊d/2⌋-1)` and not `d(⌊d/2⌋-1)`. It has a short proof by pyramids. The paper does not state it, and nothing here uses it.
* The last sentence of the theorem, on `F = ℚ`, is the case `L = F` of the last property.
No published result is assumed.
Reader. A separate AI reader compared the Lean statement of `even_dimensions`, without its proof, with a text for all `d ≥ 4` with the exponent `2⌊d/2⌋(⌊d/2⌋-1)`, which is `d(⌊d/2⌋-1)` for even `d`: SAME for even `d`.
-/

open CountingPolytopes.FieldTypes CountingPolytopes.HubField

namespace UniquePolytopes.Product

/-- **Even dimensions.** Let `d ≥ 4` be even, let `F ⊂ ℝ` be a number field and let `ε > 0`. For all sufficiently large `N` there are at least `N^((d(⌊d/2⌋-1)-ε)N)` combinatorial types of projectively unique `d`-polytopes with exactly `N` vertices
and with the least field `F`.

HAND PROOF. For `d = 4` this is Proposition 11.6 of the companion paper (`types_with_field`). Let `d = 2m + 2` with `m ≥ 2`.
1. One arithmetic system with the least field `F` contains generic dyadic columns (`dyadic_columns`, `generic_columns`). Take `m` copies of its column polygon and one row polygon. A cell has one column at each of the `m` places and a row.
2. Put caps in boxes. A box has a cluster of columns at each place and three free rows. A cap has the value `-1` at the centre and is zero at `2m + 2` cells near the ends of the axes. Each of these cells has `m` free columns, so a box has about `q^(m(2m+2))` caps, where `q` is the number of
   columns of a cluster (`many_caps`). Different boxes do not meet (`BoxD.adm`).
3. The fixed vertices and one cap for each box give a projectively unique polytope (`hpoly`, `hpu`). It has a realization over `L` if and only if `F ⊆ L` (`cols_in`, `chart_L`).
4. With `q = N/log³ N` there are `O(N/log N)` fixed vertices and more than `N` boxes, and one type comes from at most `N^O(1)` choices (`box_count`). This gives the bound (`even_core`).

FIDELITY. The printed text is in the first comment of the file. The exponent has the natural number `⌊d/2⌋`, as in the paper. So this is the bound of Theorem 1.1 for even `d` with one more property. A number field in `ℝ` is a subfield `F` of `ℝ` of finite degree over `ℚ`. The types are a list of `k` polytopes with the vertex set `Fin N`, no two of them combinatorially equivalent. The least field is written out as in
Section 2: for each subfield `L` of `ℝ`, some polytope of the type has all coordinates in `L` if and only if `F ⊆ L`. `N0` depends on `d`, `F` and `ε`. For `F = ℚ` the types have rational coordinates. No published result is a hypothesis. Odd `d` is in `OddFieldCount.lean`. -/
theorem even_dimensions (d : ℕ) (hd : 4 ≤ d) (h2 : Even d) (F : Subfield ℝ) (hF : FiniteDimensional ℚ F) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (k : ℕ) (v : Fin k → Fin N → Fin d → ℝ), (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ k ∧
      (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ F ≤ L) ∧
      ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t') := by
  obtain ⟨m, rfl⟩ : ∃ m, d = 2 * m + 2 := by obtain ⟨r, hr⟩ := h2; exact ⟨r - 1, by omega⟩
  have e : ((2 * m + 2) / 2 : ℕ) = m + 1 := by omega
  rw [e]
  rcases Nat.lt_or_ge m 2 with hm | hm
  · obtain rfl : m = 1 := by omega
    obtain ⟨N0, h⟩ := types_with_field 4 le_rfl F hF ε hε
    refine ⟨N0, fun N hN => ?_⟩
    obtain ⟨k, v, h1, h3, h4⟩ := h N hN
    refine ⟨k, v, le_trans (le_of_eq ?_) h1, h3, h4⟩
    congr 2; push_cast; ring
  · obtain ⟨N0, h⟩ := even_field_count F hF m hm ε hε
    refine ⟨N0, fun N hN => ?_⟩
    obtain ⟨k, v, h1, h3, h4⟩ := h N hN
    refine ⟨k, v, le_trans (le_of_eq ?_) h1, h3, h4⟩
    congr 2; push_cast; ring

/-- one vertex more costs an arbitrarily small part of the exponent -/
theorem one_more (c : ℝ) (hc : 1 ≤ c) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) : ∃ N0 : ℕ, ∀ M : ℕ, N0 ≤ M → 1 ≤ M ∧
    ((M + 1 : ℕ) : ℝ) ^ ((c - δ) * ((M + 1 : ℕ) : ℝ)) ≤ (M : ℝ) ^ ((c - δ / 2) * M) := by
  obtain ⟨N1, hN1⟩ := exists_nat_ge (6 * c / δ)
  refine ⟨max N1 3, fun M hM => ?_⟩
  obtain ⟨g1, g2⟩ := max_le_iff.1 hM
  have M3 : (3 : ℝ) ≤ M := by exact_mod_cast g2
  have M0 : (0 : ℝ) < M := by linarith
  have g3 : 6 * c ≤ δ * M := by
    have : 6 * c / δ ≤ M := hN1.trans (by exact_mod_cast g1)
    rw [div_le_iff₀ h0] at this; linarith
  refine ⟨by omega, ?_⟩
  have l1 : 1 ≤ Real.log M := by
    rw [Real.le_log_iff_exp_le M0]; linarith [Real.exp_one_lt_d9]
  have l2 : Real.log ((M + 1 : ℕ) : ℝ) ≤ Real.log M + 1 / M := by
    have e : (((M + 1 : ℕ) : ℝ)) = M * (1 + 1 / M) := by push_cast; field_simp
    rw [e, Real.log_mul M0.ne' (by positivity)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / M by positivity)
    linarith
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow (by positivity), Real.log_rpow M0]
  have l3 : (1 : ℝ) / M ≤ 1 := by rw [div_le_one M0]; linarith
  have cd : 0 ≤ c - δ := by linarith
  calc (c - δ) * ((M + 1 : ℕ) : ℝ) * Real.log ((M + 1 : ℕ) : ℝ) ≤ (c - δ) * ((M + 1 : ℕ) : ℝ) * (Real.log M + 1 / M) := by gcongr
    _ = (c - δ) * (M * Real.log M) + (c - δ) * (Real.log M + 1 + 1 / M) := by push_cast; field_simp; ring
    _ ≤ (c - δ) * (M * Real.log M) + c * (3 * Real.log M) := by
        have : (c - δ) * (Real.log M + 1 + 1 / M) ≤ c * (3 * Real.log M) := by
          apply mul_le_mul <;> first | linarith | positivity
        linarith
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right g3 (by linarith : 0 ≤ Real.log M)]

/-- **Odd dimensions, by pyramids.** Let `d ≥ 5` be odd, let `F ⊂ ℝ` be a number field and let `ε > 0`. For all sufficiently large `N` there are at least `N^(((d-1)(⌊d/2⌋-1)-ε)N)` combinatorial types of projectively unique `d`-polytopes with exactly `N` vertices
and with the least field `F`.

HAND PROOF. Take the pyramids over the polytopes of `even_dimensions` in dimension `d - 1` with `N - 1` vertices. They are projectively unique, they have the same least field, and pyramids over inequivalent polytopes are inequivalent (`family_step`). The change from `N - 1` to `N` costs an arbitrarily small part of the
exponent (`one_more`).

FIDELITY. As `even_dimensions`. The exponent is `(d-1)(⌊d/2⌋-1)`, not the exponent `d(⌊d/2⌋-1)` of Theorem 1.1. So this is weaker than Theorem 6.2 for odd `d`, which is `UniquePolytopes.Seg.odd_dimensions` in `OddFieldCount.lean`. For `d = 5` the exponent is the 4 of Proposition 6.1. -/
theorem odd_dimensions (d : ℕ) (hd : 5 ≤ d) (h2 : Odd d) (F : Subfield ℝ) (hF : FiniteDimensional ℚ F) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (k : ℕ) (v : Fin k → Fin N → Fin d → ℝ), (N : ℝ) ^ ((((d : ℝ) - 1) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ k ∧
      (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ F ≤ L) ∧
      ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t') := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : Even n := by rcases h2 with ⟨r, hr⟩; exact ⟨r, by omega⟩
  have e : (n + 1) / 2 = n / 2 := by obtain ⟨r, hr⟩ := hn; omega
  rw [e]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min ε 1 := ⟨_, rfl⟩
  have d0 : 0 < δ := by rw [hδ]; exact lt_min hε one_pos
  have d1 : δ ≤ 1 := by rw [hδ]; exact min_le_right _ _
  have dε : δ ≤ ε := by rw [hδ]; exact min_le_left _ _
  let K : IntermediateField ℚ ℝ := F.toIntermediateField fun q => by simp
  have n4 : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
  have n2 : (2 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n / 2)
  obtain ⟨N1, h1⟩ := even_dimensions n (by omega) hn F hF (δ / 2) (by positivity)
  obtain ⟨N2, h2⟩ := one_more ((n : ℝ) * (((n / 2 : ℕ) : ℝ) - 1)) (by nlinarith) d0 d1
  refine ⟨max N1 N2 + 1, fun N hN => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨hN1, hN2⟩ := max_le_iff.1 (Nat.le_of_succ_le_succ hN)
  obtain ⟨M1, est⟩ := h2 M hN2
  obtain ⟨k, v, hk, hv, ne⟩ := h1 M hN1
  have ex : ∀ t, ∃ y : Fin M → Fin n → ℝ, Good y K ∧ PU6.CombEquiv (v t) y := by
    intro t
    obtain ⟨p, u, fld⟩ := hv t
    have lf : IsLeastField (v t) K := fun L => fld L
    obtain ⟨κ, _, y, y1, y2, y3⟩ := (lf K.toSubfield).2 le_rfl
    obtain ⟨σ, hσ⟩ := y2
    have g : Good y K := ⟨y1, PL.U3.proj_unique (u κ y y1 σ hσ) u, y3, least_congr ⟨σ, hσ⟩ lf⟩
    exact ⟨y ∘ σ, good_rename σ g, PT4.Cap.Cnt.ce_trans ⟨σ, hσ⟩ (ce_rename σ y)⟩
  choose y y1 y2 using ex
  have base : Family k M n K := ⟨y, y1, fun t t' h c => ne t t' h (PT4.Cap.Cnt.ce_trans (y2 t) (PT4.Cap.Cnt.ce_trans c (PT4.Cap.Cnt.ce_symm (y2 t'))))⟩
  obtain ⟨w, w1, w2⟩ := family_step base
  refine ⟨k, w, le_trans (le_trans ?_ est) hk, fun t => ⟨(w1 t).1, (w1 t).2.1, fun L => (w1 t).2.2.2 L⟩, w2⟩
  have : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M + 1)
  refine Real.rpow_le_rpow_of_exponent_le this (mul_le_mul_of_nonneg_right ?_ (by positivity))
  push_cast; linarith

end UniquePolytopes.Product

#print axioms UniquePolytopes.Product.even_dimensions
#print axioms UniquePolytopes.Product.odd_dimensions
