/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CountingPolytopes.Remarks.LabelledTypes

/-!
# Hand proof and fidelity statement

"Projective uniqueness and the number of convex polytopes", Section 10, "The number of types": the numbers α_d and β_d.

=== HAND PROOF
Let c = d(⌊d/2⌋-1) and let r(N) = log u(d,N)/(N log N).
Lower half. Let z < c be real. By Theorem 1.1 with ε = c - z we have u(d,N) ≥ N^(zN) for all large N. So r(N) ≥ z for all large N, and the lower limit is at least z. This holds for each z < c, so the lower limit is at least c.
Upper half. Let z > d²-1 be real. By the right half of (1.2) with ε = z - (d²-1) we have u(d,N) ≤ N^(zN) for all large N. So r(N) ≤ z for all large N, and the upper limit is at most z. This holds for each z > d²-1.

=== STATEMENTS AND FIDELITY
Reader verdicts:
- `CountingPolytopes.Limits.alpha_lower`: SAME, Section 10, the first inequality: d >= 4, no hypothesis.
- `CountingPolytopes.Limits.limits`: SAME, Section 10, the whole display: All three inequalities for d >= 4, relative to the theorem of Alon as the paper quotes it; only the last inequality needs it.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
Printed: "Let α_d and β_d be the lower and the upper limit of log u(d,N)/(N log N) for N→∞. By (1.2), d(⌊d/2⌋-1) ≤ α_d ≤ β_d ≤ d²-1 (d≥4)."
* typeCount d N : the number u(d,N) of the types without labels of the projectively unique d-polytopes with N vertices.
* ratio d N : log u(d,N)/(N log N), as an element of the extended real line, so that both limits exist without a further condition.
* alpha d, beta d : the lower and the upper limit.
* alpha_lower : the first inequality, with no hypothesis.
* limits : the three inequalities. The right one has the named hypothesis Alon_Theorem_5_1 d (N. Alon, The number of polytopes, configurations and real matroids, Mathematika 33 (1986), Theorem 5.1), as (1.2) has in the paper. It is the hypothesis of `Labelled.types_upper`, word for word. The source was not read again for this file.
-/

open Filter Topology

namespace CountingPolytopes.Limits

open Labelled

/-- The number `u(d, N)` of the types of the projectively unique `d`-polytopes with `N` vertices. -/
noncomputable def typeCount (d N : ℕ) : ℕ := Nat.card (Types d N PU6.ProjectivelyUnique)

/-- `log u(d, N) / (N log N)` on the extended real line -/
noncomputable def ratio (d N : ℕ) : EReal := ((Real.log (typeCount d N) / (N * Real.log N) : ℝ) : EReal)

/-- The lower limit. -/
noncomputable def alpha (d : ℕ) : EReal := liminf (ratio d) atTop
/-- The upper limit. -/
noncomputable def beta (d : ℕ) : EReal := limsup (ratio d) atTop

/-- N. Alon, The number of polytopes, configurations and real matroids, Mathematika 33 (1986), Theorem 5.1: for each `ε > 0` and all large `N` there are at most
`N^((d² + ε) N)` labelled types of `d`-polytopes with `N` vertices. -/
def Alon_Theorem_5_1 (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (Nat.card (LabelledTypes d N fun _ => True) : ℝ) ≤ (N : ℝ) ^ (((d : ℝ) ^ 2 + ε) * N)

theorem denom_pos {N : ℕ} (h : 2 ≤ N) : 0 < (N : ℝ) * Real.log N := by
  have h1 : (1 : ℝ) < N := by exact_mod_cast h
  exact mul_pos (by linarith) (Real.log_pos h1)

/-- the lower half of (1.2) for the number of types -/
theorem count_lower (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ typeCount d N := by
  obtain ⟨N0, h⟩ := PT4.Dim.count_dim d hd ε hε
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨K, v, a1, a2, a3⟩ := h N hN
  refine a1.trans ?_
  have : K ≤ typeCount d N := by
    have inj : Function.Injective fun t : Fin K => (Quotient.mk (typeSetoid d N PU6.ProjectivelyUnique) ⟨v t, (a2 t).1, (a2 t).2⟩ : Types d N PU6.ProjectivelyUnique) := by
      intro s t e
      by_contra hne
      exact a3 s t hne (Quotient.exact (s := typeSetoid d N PU6.ProjectivelyUnique) e)
    have fin : Finite (Types d N PU6.ProjectivelyUnique) := finite_types
    have := @Nat.card_le_card_of_injective _ _ fin _ inj
    rwa [Nat.card_fin] at this
  exact_mod_cast this

/-- **`d(⌊d/2⌋ - 1) ≤ α_d`**, with no hypothesis. -/
theorem alpha_lower (d : ℕ) (hd : 4 ≤ d) : (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) : ℝ) : EReal) ≤ alpha d := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz => ?_
  have hz' := EReal.coe_lt_coe_iff.1 hz
  obtain ⟨N0, h⟩ := count_lower d hd _ (sub_pos.2 hz')
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop N0, eventually_ge_atTop 2] with N h1 h2
  have h3 := h N h1
  rw [sub_sub_cancel] at h3
  have p : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine EReal.coe_le_coe_iff.2 ((le_div_iff₀ (denom_pos h2)).2 ?_)
  have := Real.log_le_log (Real.rpow_pos_of_pos p _) h3
  rw [Real.log_rpow p] at this; linarith

/-- **`β_d ≤ d² - 1`**, with the theorem of Alon as a hypothesis. -/
theorem beta_upper (d : ℕ) (hd : 1 ≤ d) (alon : Alon_Theorem_5_1 d) : beta d ≤ (((d : ℝ) ^ 2 - 1 : ℝ) : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
  have hz' := EReal.coe_lt_coe_iff.1 hz
  obtain ⟨N0, h⟩ := unique_types_upper d alon _ (sub_pos.2 hz')
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop N0, eventually_ge_atTop 2] with N h1 h2
  have h3 := h N h1
  rw [add_sub_cancel] at h3
  have p : (1 : ℝ) < N := by exact_mod_cast h2
  refine EReal.coe_le_coe_iff.2 ((div_le_iff₀ (denom_pos h2)).2 ?_)
  show Real.log (Nat.card (Types d N PU6.ProjectivelyUnique)) ≤ _
  by_cases h0 : Nat.card (Types d N PU6.ProjectivelyUnique) = 0
  · have q : (1 : ℝ) ≤ d := by exact_mod_cast hd
    rw [h0, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by nlinarith) (denom_pos h2).le
  have := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0) h3
  rw [Real.log_rpow (by linarith)] at this; linarith

/-- **Section 10.** `d(⌊d/2⌋ - 1) ≤ α_d ≤ β_d ≤ d² - 1` for `d ≥ 4`. -/
theorem limits (d : ℕ) (hd : 4 ≤ d) (alon : Alon_Theorem_5_1 d) :
    (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) : ℝ) : EReal) ≤ alpha d ∧ alpha d ≤ beta d ∧ beta d ≤ (((d : ℝ) ^ 2 - 1 : ℝ) : EReal) :=
  ⟨alpha_lower d hd, liminf_le_limsup, beta_upper d (by omega) alon⟩

end CountingPolytopes.Limits
