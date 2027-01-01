/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

A polynomial with one change of sign

=== HAND PROOF
Let c₀, ..., c_{N-1} be real numbers and let m be an index such that cᵢ ≤ 0 for i < m, cᵢ ≥ 0 for i ≥ m, and at least one cᵢ with i < m is negative. Let p(t) = Σ cᵢ tⁱ. For 0 < s < t we compare p(s) / s^m with p(t) / t^m term by term. For i ≥ m the term cᵢ t^(i-m) does not decrease. For i < m the term cᵢ / t^(m-i) does not decrease, and it increases strictly if cᵢ < 0. So p(t) / t^m increases strictly, and p has at most one positive zero. This is the case of one change of sign in the rule of Descartes.

=== STATEMENTS
* oneChange : the strict increase, multiplied out: p(s) t^m < p(t) s^m for 0 < s < t. It is a tool for Lemma 8.3 of "Projective uniqueness and the number of convex polytopes".
-/

/-! Descartes' rule for one sign change, in the form that the short proofs use: `p(t) / t ^ m` is strictly monotone. -/

namespace Short

/-- Coefficients `≤ 0` below `m` and `≥ 0` from `m` on, one of the first kind negative: `p(t) / t ^ m` increases strictly on `t > 0`. -/
theorem oneChange (N m : ℕ) (c : ℕ → ℝ) (h0 : ∃ i < N, i < m ∧ c i < 0) (h1 : ∀ i < m, c i ≤ 0) (h2 : ∀ i, m ≤ i → 0 ≤ c i) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    (∑ i ∈ Finset.range N, c i * s ^ i) * t ^ m < (∑ i ∈ Finset.range N, c i * t ^ i) * s ^ m := by
  have ht := hs.trans hst
  have low : ∀ i d : ℕ, s ^ i * t ^ (i + d + 1) - t ^ i * s ^ (i + d + 1) = (t ^ i * s ^ i) * (t ^ (d + 1) - s ^ (d + 1)) := fun i d => by ring
  have pos : ∀ i d : ℕ, 0 < s ^ i * t ^ (i + d + 1) - t ^ i * s ^ (i + d + 1) := fun i d => by
    rw [low]
    have := pow_lt_pow_left₀ hst hs.le (Nat.succ_ne_zero d)
    exact mul_pos (by positivity) (sub_pos.2 this)
  rw [Finset.sum_mul, Finset.sum_mul]
  obtain ⟨i0, hN, hm, hc⟩ := h0
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i0, Finset.mem_range.2 hN, ?_⟩
  · rcases lt_or_ge i m with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
      nlinarith [mul_nonneg (neg_nonneg.2 (h1 i h)) (pos i d).le]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have k : s ^ (m + d) * t ^ m ≤ t ^ (m + d) * s ^ m := by
        have := pow_le_pow_left₀ hs.le hst.le d
        calc s ^ (m + d) * t ^ m = (t ^ m * s ^ m) * s ^ d := by ring
          _ ≤ (t ^ m * s ^ m) * t ^ d := by gcongr
          _ = _ := by ring
      have := mul_le_mul_of_nonneg_left k (h2 _ h)
      linarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hm
    nlinarith [mul_pos (neg_pos.2 hc) (pos i0 d)]

end Short
