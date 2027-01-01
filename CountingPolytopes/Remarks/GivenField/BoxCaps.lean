/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.GivenField.ProductLeast
public import CountingPolytopes.Remarks.GivenField.GenericColumns

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Forms near a sphere

=== STATEMENTS
`near`: a form that is zero near the two ends of each axis is near a multiple of the sphere. `region`: where a form near the sphere is not positive, all coordinates are smaller than 2. `Phi_box`: the form of a cell in the coordinates of a box.

=== HAND PROOF
Let `M` be the sum of the absolute values of the coefficients and `v` the value at the centre. The two equations for one axis give `|a + v|, |b| ≤ 3 δ M`, so `M ≤ 2 (m+1) |v|`, and the claim follows. For `region`: each term `A x² + B x` is at least `-κ`, and at least `3` for `|x| ≥ 2`.

=== FIDELITY
A step of the proof of `even_dimensions` in `GivenFieldCount.lean`, which is Theorem 6.2 of the paper for even `d`. The printed proof takes the same way; nobody has compared this module with it line by line. No published result is assumed.
-/

open Module

namespace UniquePolytopes.Product

open PT4.Red PT4.Arith PT4.PapLay UniquePolytopes.Generic

/-! ## 1. Forms that are zero near the ends of the axes -/

/-- a form that is zero near the ends of the axes is near a multiple of the sphere -/
theorem near {m : ℕ} (a b : Fin m → ℝ) (a' b' v δ : ℝ) (h0 : 0 ≤ δ) (h1 : 48 * (m + 1) ^ 2 * δ ≤ 1)
    (hr : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∃ x : Fin m → ℝ, (∀ j, |x j| ≤ δ) ∧ ∑ j, (a j * x j ^ 2 + b j * x j) + a' * s ^ 2 + b' * s + v = 0)
    (hc : ∀ i, ∀ s : ℝ, (s = 1 ∨ s = -1) → ∃ x : Fin m → ℝ, |x i - s| ≤ δ ∧ (∀ j, j ≠ i → |x j| ≤ δ) ∧ ∑ j, (a j * x j ^ 2 + b j * x j) + v = 0) :
    (∀ i, |a i + v| ≤ |v| / (8 * (m + 1)) ∧ |b i| ≤ |v| / (8 * (m + 1))) ∧ |a' + v| ≤ |v| / (8 * (m + 1)) ∧ |b'| ≤ |v| / (8 * (m + 1)) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ i, (|a i| + |b i|) + |a'| + |b'| := ⟨_, rfl⟩
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have δ1 : δ ≤ 1 := by nlinarith [mul_nonneg m0 h0, mul_nonneg (mul_nonneg m0 m0) h0]
  have S0 : 0 ≤ ∑ i, (|a i| + |b i|) := Finset.sum_nonneg fun i _ => by positivity
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have SM : ∑ i, (|a i| + |b i|) ≤ M := by rw [hM]; linarith [abs_nonneg a', abs_nonneg b']
  have term : ∀ j x, |x| ≤ δ → |a j * x ^ 2 + b j * x| ≤ δ * (|a j| + |b j|) := by
    intro j x hx
    have x2 : x ^ 2 ≤ δ := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    calc _ ≤ |a j * x ^ 2| + |b j * x| := abs_add_le _ _
      _ = |a j| * x ^ 2 + |b j| * |x| := by rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x)]
      _ ≤ |a j| * δ + |b j| * δ := by gcongr
      _ = _ := by ring
  have r1 : ∀ s : ℝ, (s = 1 ∨ s = -1) → |a' + v + s * b'| ≤ 3 * δ * M := by
    intro s hs
    obtain ⟨x, h2, h3⟩ := hr s hs
    have s2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [show a' + v + s * b' = -∑ j, (a j * x j ^ 2 + b j * x j) by rw [s2] at h3; linarith, abs_neg]
    calc _ ≤ ∑ j, |a j * x j ^ 2 + b j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, δ * (|a j| + |b j|) := Finset.sum_le_sum fun j _ => term j _ (h2 j)
      _ = δ * ∑ j, (|a j| + |b j|) := by rw [Finset.mul_sum]
      _ ≤ δ * M := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg h0 M0]
  have r2 : ∀ i, ∀ s : ℝ, (s = 1 ∨ s = -1) → |a i + v + s * b i| ≤ 3 * δ * M := by
    intro i s hs
    obtain ⟨x, h2, h3, h4⟩ := hc i s hs
    have s2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have s1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    rw [Fintype.sum_eq_add_sum_compl i] at h4
    have e : a i + v + s * b i = -(a i * (x i ^ 2 - s ^ 2) + b i * (x i - s) + ∑ j ∈ {i}ᶜ, (a j * x j ^ 2 + b j * x j)) := by
      linear_combination h4 - a i * s2 + 0 * h4
    rw [e, abs_neg]
    have q1 : |x i ^ 2 - s ^ 2| ≤ 3 * δ := by
      rw [show x i ^ 2 - s ^ 2 = (x i - s) * ((x i - s) + 2 * s) by ring, abs_mul]
      have : |x i - s + 2 * s| ≤ 3 := (abs_add_le _ _).trans (by rw [abs_mul, s1]; norm_num; linarith)
      nlinarith [abs_nonneg (x i - s), abs_nonneg (x i - s + 2 * s)]
    calc _ ≤ |a i * (x i ^ 2 - s ^ 2)| + |b i * (x i - s)| + |∑ j ∈ {i}ᶜ, (a j * x j ^ 2 + b j * x j)| := abs_add_three _ _ _
      _ ≤ |a i| * (3 * δ) + |b i| * δ + ∑ j ∈ {i}ᶜ, δ * (|a j| + |b j|) := by
          rw [abs_mul, abs_mul]
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => term j _ (h3 j (by simpa using hj)))
      _ ≤ 3 * δ * (|a i| + |b i|) + 3 * δ * ∑ j ∈ {i}ᶜ, (|a j| + |b j|) := by
          rw [← Finset.mul_sum]
          have : 0 ≤ ∑ j ∈ {i}ᶜ, (|a j| + |b j|) := Finset.sum_nonneg fun i _ => by positivity
          nlinarith [mul_nonneg h0 (abs_nonneg (b i)), mul_nonneg h0 this]
      _ = 3 * δ * ∑ j, (|a j| + |b j|) := by rw [Fintype.sum_eq_add_sum_compl i]; ring
      _ ≤ _ := by gcongr
  have two : ∀ p q : ℝ, (∀ s : ℝ, (s = 1 ∨ s = -1) → |p + v + s * q| ≤ 3 * δ * M) → |p + v| ≤ 3 * δ * M ∧ |q| ≤ 3 * δ * M := by
    intro p q h
    have := abs_le.1 (h 1 (.inl rfl)); have := abs_le.1 (h (-1) (.inr rfl))
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have t1 := two _ _ r1
  have t2 := fun i => two _ _ (r2 i)
  have sm : ∀ p : ℝ, |p + v| ≤ 3 * δ * M → |p| ≤ |v| + 3 * δ * M := fun p h => by
    calc |p| = |(p + v) - v| := by ring_nf
      _ ≤ |p + v| + |v| := abs_sub _ _
      _ ≤ _ := by linarith
  have big : M ≤ (m + 1) * (|v| + 6 * δ * M) := by
    have : ∑ i, (|a i| + |b i|) ≤ ∑ _i : Fin m, (|v| + 6 * δ * M) := Finset.sum_le_sum fun i _ => by linarith [sm _ (t2 i).1, (t2 i).2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [hM] at *
    linarith [sm _ t1.1, t1.2]
  have fin : 3 * δ * M ≤ |v| / (8 * (m + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    have k1 : (m + 1 : ℝ) * δ * 48 ≤ 1 := by nlinarith [mul_nonneg m0 h0, mul_nonneg (mul_nonneg m0 m0) h0]
    have k2 : M ≤ 2 * (m + 1) * |v| := by nlinarith [mul_le_mul_of_nonneg_right k1 M0]
    calc 3 * δ * M * (8 * (m + 1)) ≤ 3 * δ * (2 * (m + 1) * |v|) * (8 * (m + 1)) := by gcongr
      _ = (48 * (m + 1) ^ 2 * δ) * |v| := by ring
      _ ≤ 1 * |v| := by gcongr
      _ = _ := one_mul _
  exact ⟨fun i => ⟨(t2 i).1.trans fin, (t2 i).2.trans fin⟩, t1.1.trans fin, t1.2.trans fin⟩

/-- where a form near the sphere is not positive, all coordinates are smaller than 2 -/
theorem region {m : ℕ} (A B' : Fin m → ℝ) (A1 B1 : ℝ) (hA : ∀ i, |A i - 1| ≤ 1 / (8 * (m + 1)) ∧ |B' i| ≤ 1 / (8 * (m + 1))) (hA1 : |A1 - 1| ≤ 1 / (8 * (m + 1))) (hB1 : |B1| ≤ 1 / (8 * (m + 1)))
    (x : Fin m → ℝ) (z : ℝ) (h : ∑ i, (A i * x i ^ 2 + B' i * x i) + A1 * z ^ 2 + B1 * z - 1 ≤ 0) : (∀ i, |x i| < 2) ∧ |z| < 2 := by
  classical
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 / (8 * (m + 1)) := ⟨_, rfl⟩
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have κ1 : κ * (m + 1) = 1 / 8 := by rw [hκ]; field_simp
  have κ2 : κ ≤ 1 / 8 := by nlinarith
  rw [← hκ] at hA1 hB1
  simp only [← hκ] at hA
  have low : ∀ p q y : ℝ, |p - 1| ≤ κ → |q| ≤ κ → -κ ≤ p * y ^ 2 + q * y := by
    intro p q y hp hq
    have := abs_le.1 hp; have := abs_le.1 hq
    have e1 : |q * y| ≤ κ * |y| := by rw [abs_mul]; gcongr
    have e2 := (abs_le.1 e1).1
    have e3 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    rw [e3]
    nlinarith [sq_nonneg (|y| - 1), abs_nonneg y, sq_nonneg |y|]
  have high : ∀ p q y : ℝ, |p - 1| ≤ κ → |q| ≤ κ → 2 ≤ |y| → 3 ≤ p * y ^ 2 + q * y := by
    intro p q y hp hq hy
    have := abs_le.1 hp; have := abs_le.1 hq
    have e1 : |q * y| ≤ κ * |y| := by rw [abs_mul]; gcongr
    have e2 := (abs_le.1 e1).1
    have e3 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    rw [e3]
    nlinarith [sq_nonneg |y|]
  constructor
  · intro i
    by_contra hc
    have h3 := high _ _ _ (hA i).1 (hA i).2 (not_lt.1 hc)
    have h4 := low _ _ z hA1 hB1
    rw [Fintype.sum_eq_add_sum_compl i] at h
    have h5 : ∑ j ∈ ({i}ᶜ : Finset (Fin m)), -κ ≤ ∑ j ∈ ({i}ᶜ : Finset (Fin m)), (A j * x j ^ 2 + B' j * x j) := Finset.sum_le_sum fun j _ => low _ _ _ (hA j).1 (hA j).2
    have h6 : (({i}ᶜ : Finset (Fin m)).card : ℝ) ≤ m := by exact_mod_cast (Finset.card_le_univ _).trans (by simp)
    rw [Finset.sum_const, nsmul_eq_mul] at h5
    nlinarith
  · by_contra hc
    have h3 := high _ _ _ hA1 hB1 (not_lt.1 hc)
    have h5 : ∑ _j : Fin m, -κ ≤ ∑ j, (A j * x j ^ 2 + B' j * x j) := Finset.sum_le_sum fun j _ => low _ _ _ (hA j).1 (hA j).2
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at h5
    nlinarith

/-- the form of a cell in the coordinates of a box with the centre `(c, z0)` and the width `ρ` -/
theorem Phi_box {m : ℕ} (y : Sp m) (c x : Fin m → ℝ) (z0 z : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) : Phi x z y =
    ∑ i, (y (some (.inl (i, 1))) * ρ ^ 2 * ((x i - c i) / ρ) ^ 2 + (y (some (.inl (i, 0))) + 2 * c i * y (some (.inl (i, 1)))) * ρ * ((x i - c i) / ρ)) +
      y (some (.inr 1)) * (z - z0) ^ 2 + (y (some (.inr 0)) + 2 * z0 * y (some (.inr 1))) * (z - z0) + Phi c z0 y := by
  rw [Phi_apply, Phi_apply]
  have : ∀ i, y (some (.inl (i, 1))) * ρ ^ 2 * ((x i - c i) / ρ) ^ 2 + (y (some (.inl (i, 0))) + 2 * c i * y (some (.inl (i, 1)))) * ρ * ((x i - c i) / ρ) =
      (y (some (.inl (i, 0))) * x i + y (some (.inl (i, 1))) * x i ^ 2) - (y (some (.inl (i, 0))) * c i + y (some (.inl (i, 1))) * c i ^ 2) := fun i => by field_simp; ring
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib]
  ring

end UniquePolytopes.Product

#print axioms UniquePolytopes.Product.near
#print axioms UniquePolytopes.Product.region
#print axioms UniquePolytopes.Product.Phi_box
