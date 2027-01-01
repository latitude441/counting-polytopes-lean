/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SignPatterns.AlonBound

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

"Projective uniqueness and the number of convex polytopes", abstract and introduction: display (1.2), the order N log N, the comparison with the published lower bound, and the values of the constant.

=== HAND PROOF
Write c(d) = d (⌊d/2⌋ - 1), let t(d, N) be the number of the types without labels of d-polytopes with N vertices, and let u(d, N) be the number of those types that are projectively unique.

constants. The ten values are computed. For d = 2e the number c(d) is d (d - 2)/2, and for d = 2e + 1 it is d (d - 3)/2.

constants_quadratic. ⌊d/2⌋ ≥ (d - 1)/2, so c(d) ≥ d (d - 3)/2, and d - 3 ≥ d/4 for d ≥ 4. So d²/8 ≤ c(d). Also c(d) ≤ d²/2. The second constant is d² itself.

lower. By Theorem 1.1 there are, for large N, at least N^((c(d) - ε) N) projectively unique d-polytopes with N vertices of different types. Each of them gives one of the types that u(d, N) counts.

display_1_2. The left half is `lower`. For the right half: u(d, N) ≤ t(d, N), because it counts some of the types; t(d, N) is at most the number of the labelled types, because each type has a labelling; and the last number is at most N^((d² + ε) N) for large N by the theorem of Alon, which `Library/SignPatterns/AlonBound.lean` proves.

log_order. Use display (1.2) with ε = 1. For d ≥ 4 we have c(d) - 1 ≥ 3 > 0. Take logarithms: (c(d) - 1) N log N ≤ log u(d, N) ≤ (d² + 1) N log N for large N. So log u(d, N) has the order N log N. For all types, t(d, N) lies between u(d, N) and the bound of Alon, so the same two inequalities hold for log t(d, N).

published_lower. Let d ≥ 4, so c(d) ≥ d. By `lower` with ε = 1, for large N, u(d, N) ≥ N^((c(d) - 1) N) ≥ N^((d - 2) N) = (N^N)^(d - 2) ≥ (N!)^(d - 2) ≥ (N!)^(d - 2 - δ), because N^N ≥ N! ≥ 1. There are at least as many labelled types of d-polytopes with N vertices as types without labels, and u(d, N) counts some of the latter. This is the inequality in Theorem 1.1 of Padrol, Philippe and Santos. The proof here is not theirs: it uses the count of the projectively unique polytopes.

larger_bound. For d ≥ 4 we have ⌊d/2⌋ ≥ 2, so c(d) ≥ d > d - 3; for d = 4 the two numbers are 4 and 1. By `published_lower` there are at least (N!)^(d - 2 - o(1)) labelled types. Each type has at most N! labellings. So there are at least (N!)^(d - 3 - o(1)) types, and this is at least N^((d - 3 - ε) N) for large N.

comparison. This is the comparison in the library file TypeNumbers, with `published_lower` and `SignPatterns.alon` in the place of its two hypotheses.

larger_number. Let 0 < ε < 3/2, and use `lower`. Since c(d) - ε > d - 3 + ε, the number u(d, N) is larger than N^((d - 3 + ε) N) for large N. This part uses no published theorem.

=== STATEMENTS
Printed (introduction): "The constant d(⌊d/2⌋-1) is d(d-2)/2 for even d and d(d-3)/2 for odd d." The values for d=4,…,11 are in Table 1.1.
* constants : the values 4, 5, 12, 14, 24, 27, 40, 44, 60, 65 for d=4,…,13, and the two formulas for each even and each odd d.
Printed (introduction): "For each d≥4, each ε>0 and all large N we have N^{(d(⌊d/2⌋-1)-ε)N} ≤ u(d,N) ≤ N^{(d²-1+ε)N}, where the second inequality uses [Al, Theorem 5.1]." (1.2) Here "u(d,N) is the number of types of projectively unique d-polytopes with N vertices".
* lower : the left inequality alone, with no hypothesis. The right half is `Labelled.unique_types_upper` in the module LabelledTypes, and `display_1_2_printed` in the module Display12 has both.
* display_1_2 : the two inequalities with the larger number d² in the place of d² - 1, for each d ≥ 4, each ε > 0 and all large N. The published bound (N. Alon, The number of polytopes, configurations and real matroids, Mathematika 33 (1986), Theorem 5.1) is proved in the library (`SignPatterns.alon`), so there is no hypothesis.
Printed (introduction): "Therefore log u(d,N) has the order N log N for each d≥4." and the constant "grows quadratically and not linearly with d, as the constant d^2-1 in the upper bound does."
* log_order : for d ≥ 4, log u(d, N) = Θ(N log N) for N → ∞, and the same for the number of all types. No hypothesis.
* constants_quadratic : d²/8 ≤ d(⌊d/2⌋-1) ≤ d²/2 for each d ≥ 4.
Printed (introduction): "Each type has at most N! labellings. So there are at least N^{(d-3-ε)N} types without labels for all large N." and "So the constant d-3 is replaced by d(⌊d/2⌋-1), which is larger for each d≥4".
Printed (abstract): "So the projectively unique types alone improve this lower bound for all polytopes in each dimension d≥4".
* larger_bound : the comparison of the constants for each d ≥ 4, the two numbers for d = 4, the bound by N! labellings, and the bound N^{(d-3-ε)N} for the number of types without labels. No hypothesis: `published_lower` proves the published bound that the print divides by N!.
Printed (introduction): "Padrol, Philippe and Santos proved that for each fixed d>3 there are at least (N!)^{d-2-o(1)} labelled types".
* published_lower : this lower bound for the number of the labelled types (A. Padrol, E. Philippe, F. Santos, Many regular triangulations and many polytopes, Math. Ann. 389 (2024), Theorem 1.1): for each d > 3, each δ > 0 and all large N there are at least (N!)^(d-2-δ) of them. No hypothesis. It is the inequality alone. Their construction from regular triangulations is not formalized.
* comparison : for each d ≥ 4 and all large N, the lower bounds N^{(d-3-ε)N} for all types and N^{(d(⌊d/2⌋-1)-ε)N} for the projectively unique ones, and the upper bound N^{(d²+ε)N}, together with the values of the constant. No hypothesis.
* larger_number : for each d ≥ 4 and each ε with 0 < ε < 3/2, and all large N, N^{(d-3+ε)N} < u(d,N). No hypothesis.
Differences: (1) "the best such bound by other authors that we know" and "Apart from this we know no better published lower bound" are statements about the literature and are not stated. (2) log u(d,N) is the natural logarithm.
Reader verdicts:
- `CountingPolytopes.TypeBounds.constants_quadratic`: SAME, Section 1 and the abstract, the constant is quadratic in d: "Quadratic in d" is given as d^2/8 <= constant <= d^2/2. The other constant of display (1.2) is d^2-1 itself.
- `CountingPolytopes.TypeBounds.constants`: SAME, Section 1, constants for d = 4 to 13: The ten printed values and the two formulas for even and odd d.
- `CountingPolytopes.TypeBounds.lower`: SAME, Section 1, display (1.2), lower half, no hypothesis: The lower half of (1.2), also the count of Theorem 1.1; no cited hypothesis.
- `CountingPolytopes.TypeBounds.display_1_2`: WEAKER, Section 1, display (1.2): The lower half as printed, and the upper half with the constant d^2. Missing: the upper constant d^2-1. `CountingPolytopes.Labelled.unique_types_upper` has this.
- `CountingPolytopes.TypeBounds.larger_number`: WEAKER, Abstract and Section 1, comparison with the published bound (numbers): Compares the number of types with exponent d-3+eps (eps<3/2); missing: the comparison of the two bounds and their constants. `TypeBounds.larger_bound` has it.
- `CountingPolytopes.TypeBounds.log_order`: SAME, Abstract and Section 1, order N log N: Log of the number of types has order N log N, for projectively unique and for all polytopes. When this verdict was given, the bound of Alon was a named hypothesis; it is now proved (`SignPatterns.labelled_upper`), and nothing else in the statement changed.
- `CountingPolytopes.TypeBounds.larger_bound`: SAME, Abstract and Section 1, comparison with the published bound: d-3 < constant, 4 and 1 for d=4, N! labellings, and N^((d-3-eps)N) types. When this verdict was given, the Padrol-Philippe-Santos bound was a named hypothesis; it is now proved (`published_lower`), and nothing else in the statement changed.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/

namespace CountingPolytopes.TypeBounds

open UniquePolytopes.Remark13 Filter Asymptotics

/-- The constant `d (⌊d/2⌋ - 1)` of Theorem 1.1. -/
noncomputable def constant (d : ℕ) : ℝ := d * (((d / 2 : ℕ) : ℝ) - 1)

/-- The values of the constant for `d = 4, …, 13`, and the formulas for even and for odd `d`. -/
theorem constants :
    (constant 4 = 4 ∧ constant 5 = 5 ∧ constant 6 = 12 ∧ constant 7 = 14 ∧ constant 8 = 24 ∧ constant 9 = 27 ∧ constant 10 = 40 ∧ constant 11 = 44 ∧
      constant 12 = 60 ∧ constant 13 = 65) ∧
    (∀ d : ℕ, Even d → constant d = d * (d - 2) / 2) ∧ ∀ d : ℕ, Odd d → constant d = d * (d - 3) / 2 := by
  refine ⟨by norm_num [constant], ?_, ?_⟩
  · rintro d ⟨e, rfl⟩
    rw [constant, show (e + e) / 2 = e by omega]; push_cast; ring
  · rintro d ⟨e, rfl⟩
    rw [constant, show (2 * e + 1) / 2 = e by omega]; push_cast; ring

/-- Both constants of display (1.2) are quadratic in `d`: the first one is between `d²/8` and `d²/2`, and the second one is `d² - 1`. -/
theorem constants_quadratic (d : ℕ) (hd : 4 ≤ d) : (d : ℝ) ^ 2 / 8 ≤ constant d ∧ constant d ≤ (d : ℝ) ^ 2 / 2 := by
  have h1 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (d : ℝ) ≤ 2 * ((d / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : d ≤ 2 * (d / 2) + 1)
  have h3 : 2 * ((d / 2 : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : 2 * (d / 2) ≤ d)
  constructor <;> unfold constant <;> nlinarith

theorem constant_large (d : ℕ) (hd : 4 ≤ d) : (d : ℝ) ≤ constant d := by
  have h1 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (2 : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d / 2)
  unfold constant; nlinarith

/-- The left half of display (1.2). -/
theorem lower (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) ^ ((constant d - ε) * N) ≤ uniqueNumber N d := by
  obtain ⟨N4, h4⟩ := PT4.Dim.count_dim d hd ε hε
  refine ⟨N4, fun N hN => ?_⟩
  obtain ⟨K, v, h5, h6, h7⟩ := h4 N hN
  refine h5.trans ?_
  have h8 : K ≤ uniqueNumber N d := by
    let f : Fin K → Types N d := fun t => ⟦⟨v t, (h6 t).1⟩⟧
    have hf : Function.Injective f := fun t t' h => by
      by_contra hne
      exact h7 t t' hne (Quotient.exact h)
    have h9 : (Set.range f).ncard = K := by rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hf, Nat.card_fin]
    rw [← h9]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨v t, (h6 t).1⟩, (h6 t).2, rfl⟩
  exact_mod_cast h8

/-- **Display (1.2) with the older constant `d²`** in the upper bound. The printed upper bound has `d² - 1`; it is `Labelled.unique_types_upper`. -/
theorem display_1_2 (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ uniqueNumber N d ∧ (uniqueNumber N d : ℝ) ≤ (N : ℝ) ^ (((d : ℝ) ^ 2 + ε) * N) := by
  obtain ⟨N1, h1⟩ := lower d hd ε hε
  obtain ⟨N2, h2⟩ := SignPatterns.alon d hd ε hε
  exact ⟨max N1 N2, fun N hN => ⟨h1 N ((le_max_left _ _).trans hN),
    le_trans (by exact_mod_cast (unique_le N d).trans (type_le N d)) (h2 N ((le_max_right _ _).trans hN))⟩⟩

/-- Two bounds with positive constants in the exponent give the order `N log N` of the logarithm. -/
theorem order_of {f : ℕ → ℕ} {a b : ℝ} (ha : 0 < a) (h : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) ^ (a * N) ≤ f N ∧ (f N : ℝ) ≤ (N : ℝ) ^ (b * N)) :
    (fun N : ℕ => Real.log (f N)) =Θ[atTop] fun N : ℕ => (N : ℝ) * Real.log N := by
  obtain ⟨N0, h⟩ := h
  have key : ∀ N : ℕ, N0 + 1 ≤ N → 0 ≤ (N : ℝ) * Real.log N ∧ a * (N * Real.log N) ≤ Real.log (f N) ∧ Real.log (f N) ≤ b * (N * Real.log N) := by
    intro N hN
    have h0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    obtain ⟨h2, h3⟩ := h N (by omega)
    have h4 : (0 : ℝ) < (N : ℝ) ^ (a * N) := Real.rpow_pos_of_pos h0 _
    refine ⟨mul_nonneg h0.le (Real.log_nonneg h1), ?_, ?_⟩
    · have := Real.log_le_log h4 h2
      rw [Real.log_rpow h0] at this; linarith
    · have := Real.log_le_log (h4.trans_le h2) h3
      rw [Real.log_rpow h0] at this; linarith
  constructor
  · refine IsBigO.of_bound b ?_
    filter_upwards [eventually_ge_atTop (N0 + 1)] with N hN
    obtain ⟨h1, h2, h3⟩ := key N hN
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg ((mul_nonneg ha.le h1).trans h2)]
    exact h3
  · refine IsBigO.of_bound a⁻¹ ?_
    filter_upwards [eventually_ge_atTop (N0 + 1)] with N hN
    obtain ⟨h1, h2, h3⟩ := key N hN
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg ((mul_nonneg ha.le h1).trans h2), inv_mul_eq_div, le_div_iff₀ ha]
    linarith

/-- For each `d ≥ 4` the logarithm of the number of the types of projectively unique `d`-polytopes with `N` vertices has the order `N log N`, and so has the
logarithm of the number of all types. -/
theorem log_order (d : ℕ) (hd : 4 ≤ d) :
    ((fun N : ℕ => Real.log (uniqueNumber N d)) =Θ[atTop] fun N : ℕ => (N : ℝ) * Real.log N) ∧
      (fun N : ℕ => Real.log (typeNumber N d)) =Θ[atTop] fun N : ℕ => (N : ℝ) * Real.log N := by
  have h0 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 0 < constant d - 1 := by have := constant_large d hd; linarith
  obtain ⟨N1, h2⟩ := lower d hd 1 one_pos
  obtain ⟨N2, h3⟩ := SignPatterns.alon d hd 1 one_pos
  refine ⟨order_of (b := (d : ℝ) ^ 2 + 1) h1 ⟨max N1 N2, fun N hN => ⟨h2 N ((le_max_left _ _).trans hN), ?_⟩⟩,
    order_of (b := (d : ℝ) ^ 2 + 1) h1 ⟨max N1 N2, fun N hN => ⟨(h2 N ((le_max_left _ _).trans hN)).trans (by exact_mod_cast unique_le N d), ?_⟩⟩⟩
  · exact le_trans (by exact_mod_cast (unique_le N d).trans (type_le N d)) (h3 N ((le_max_right _ _).trans hN))
  · exact le_trans (by exact_mod_cast type_le N d) (h3 N ((le_max_right _ _).trans hN))

/-- The inequality of Padrol, Philippe and Santos (Math. Ann. 389 (2024), Theorem 1.1): for each `d > 3` and each `δ > 0` there are, for all large `N`, at least
`(N!)^(d - 2 - δ)` labelled types of `d`-polytopes with `N` vertices. Here it follows from the count of the projectively unique polytopes (`lower`). -/
theorem published_lower : PadrolPhilippeSantos_Theorem_1_1 := by
  intro d hd δ hδ
  have h4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hc := constant_large d hd
  obtain ⟨N1, h1⟩ := lower d hd 1 one_pos
  refine ⟨N1 + 1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hf : (1 : ℝ) ≤ N.factorial := by exact_mod_cast N.factorial_pos
  have h2 : (N.factorial : ℝ) ≤ (N : ℝ) ^ (N : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast N.factorial_le_pow
  calc (N.factorial : ℝ) ^ ((d : ℝ) - 2 - δ) ≤ (N.factorial : ℝ) ^ ((d : ℝ) - 2) := Real.rpow_le_rpow_of_exponent_le hf (by linarith)
    _ ≤ ((N : ℝ) ^ (N : ℝ)) ^ ((d : ℝ) - 2) := Real.rpow_le_rpow (by linarith) h2 (by linarith)
    _ = (N : ℝ) ^ ((N : ℝ) * ((d : ℝ) - 2)) := (Real.rpow_mul (by linarith) _ _).symm
    _ ≤ (N : ℝ) ^ ((constant d - 1) * N) := Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
    _ ≤ uniqueNumber N d := h1 N (by omega)
    _ ≤ labelledNumber N d := by exact_mod_cast (unique_le N d).trans (type_le N d)

/-- The comparison with the published lower bound for the number of all types. -/
theorem larger_bound :
    (∀ d : ℕ, 4 ≤ d → (d : ℝ) - 3 < constant d) ∧ (constant 4 = 4 ∧ ((4 : ℕ) : ℝ) - 3 = 1) ∧
    (∀ N d : ℕ, labelledNumber N d ≤ N.factorial * typeNumber N d) ∧
    ∀ d : ℕ, 4 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) ^ (((d : ℝ) - 3 - ε) * N) ≤ typeNumber N d := by
  refine ⟨fun d hd => by have := constant_large d hd; linarith, by norm_num [constant], labelled_le, ?_⟩
  intro d hd ε hε
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  set δ : ℝ := min (ε / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ ε / 2 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨N1, h1⟩ := published_lower d (by omega) δ hδ0
  obtain ⟨N2, h2⟩ := factorial_lower (ε / (2 * d)) (by positivity)
  refine ⟨N1 + N2 + 1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have h5 := h1 N (by omega)
  have h6 : (labelledNumber N d : ℝ) ≤ N.factorial * typeNumber N d := by exact_mod_cast labelled_le N d
  have h7 : (N.factorial : ℝ) ^ ((d : ℝ) - 3 - δ) ≤ typeNumber N d := by
    refine le_of_mul_le_mul_left ?_ hf
    refine le_trans (le_of_eq ?_) (h5.trans h6)
    rw [show (d : ℝ) - 2 - δ = 1 + ((d : ℝ) - 3 - δ) by ring, Real.rpow_add hf, Real.rpow_one]
  refine le_trans ?_ h7
  have h8 : ((N : ℝ) ^ ((1 - ε / (2 * d)) * N)) ^ ((d : ℝ) - 3 - δ) ≤ (N.factorial : ℝ) ^ ((d : ℝ) - 3 - δ) :=
    Real.rpow_le_rpow (by positivity) (h2 N (by omega)) (by linarith)
  refine le_trans ?_ h8
  rw [← Real.rpow_mul (by positivity)]
  refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
  have h9 : ε / (2 * d) * ((d : ℝ) - 3 - δ) ≤ ε / 2 := by
    have : ε / (2 * d) * d = ε / 2 := by field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

/-- The constant `d (⌊d/2⌋ - 1)`, the lower bounds for the number of all types and of the projectively unique ones, and the upper bound with the constant `d²`. -/
theorem comparison :
    ((4 * (4 / 2 - 1) = 4 ∧ 5 * (5 / 2 - 1) = 5 ∧ 6 * (6 / 2 - 1) = 12 ∧ 7 * (7 / 2 - 1) = 14 ∧ 8 * (8 / 2 - 1) = 24 ∧ 9 * (9 / 2 - 1) = 27) ∧
      (∀ d : ℕ, Even d → (d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) = d * (d - 2) / 2) ∧
      (∀ d : ℕ, Odd d → (d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) = d * (d - 3) / 2) ∧
      ∀ d : ℕ, 4 ≤ d → (d : ℝ) - 3 < d * (((d / 2 : ℕ) : ℝ) - 1)) ∧
    ∀ d : ℕ, 4 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (N : ℝ) ^ (((d : ℝ) - 3 - ε) * N) ≤ typeNumber N d ∧
      (typeNumber N d : ℝ) ≤ (N : ℝ) ^ (((d : ℝ) ^ 2 + ε) * N) ∧
      (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ uniqueNumber N d ∧
      uniqueNumber N d ≤ typeNumber N d :=
  remark_1_3_comparison published_lower SignPatterns.alon

/-- For each `d ≥ 4` and all large `N` there are more than `N^((d - 3 + ε) N)` types of projectively unique `d`-polytopes with `N` vertices, if `0 < ε < 3/2`. -/
theorem larger_number (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 3 / 2) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) ^ (((d : ℝ) - 3 + ε) * N) < uniqueNumber N d := by
  obtain ⟨N1, h1⟩ := lower d hd ε hε
  refine ⟨N1 + 2, fun N hN => lt_of_lt_of_le ?_ (h1 N (by omega))⟩
  have h2 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have h3 := constant_large d hd
  exact Real.rpow_lt_rpow_of_exponent_lt h2 (mul_lt_mul_of_pos_right (by linarith) (by linarith))

end CountingPolytopes.TypeBounds
