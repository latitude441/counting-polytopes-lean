/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 8 of "Projective uniqueness and the number of convex polytopes": property (S) in general

=== HAND PROOF
Let `p(t) = ∑ a_i t^i` with `a_i > 0` for `i < m`, `m ≥ 1`, and `a_i ≤ 0` for `i ≥ m`. Let `0 < a < b`. For `i < m` we have `b^i a^m = (ab)^i a^(m-i) < (ab)^i b^(m-i) = a^i b^m`. For `i ≥ m` we have
`b^i a^m = (ab)^m b^(i-m) ≥ (ab)^m a^(i-m) = a^i b^m`. So `a_i b^i a^m ≤ a_i a^i b^m` for each `i`, with `<` for `i = 0`. The sum is `p(b) a^m < p(a) b^m`, that is, `p(b)/b^m < p(a)/a^m`. If `p(z) = 0` with `z > 0`, then this
inequality for the pairs `t < z` and `z < t` gives `p(t) > 0` for `0 < t < z` and `p(t) < 0` for `t > z`.

=== FIDELITY
Printed text (proof of Lemma 8.3): "Say p(t) has property (S) if its coefficients in ascending order are first positive (m≥1 terms) and then nonpositive. Then p(t)/t^m decreases strictly on t>0. [...] Thus any positive zero separates positive
from negative values."
Lean: `HasS p m` is the printed property, with the number `m` of the positive terms. The coefficients after them are only `≤ 0`, so there can be more than one coefficient 0 between them. `strictAnti` is the second sentence with this same `m`, and
`separates` is the last sentence.
Reader verdicts:
- `CountingPolytopes.PropertySign.strictAnti`: SAME, Section 8.4, proof of Lemma 8.3: Property (S) as printed, and p(t)/t^m decreases strictly on t > 0.
- `CountingPolytopes.PropertySign.separates`: SAME, Section 8.4, proof of Lemma 8.3, "any positive zero separates positive from negative values": Positive before the zero and negative after it.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

open Polynomial

namespace CountingPolytopes.PropertySign

/-- **Property (S)** with `m` positive terms. -/
def HasS (p : ℝ[X]) (m : ℕ) : Prop := 1 ≤ m ∧ (∀ i < m, 0 < p.coeff i) ∧ ∀ i, m ≤ i → p.coeff i ≤ 0

theorem cross {p : ℝ[X]} {m : ℕ} (h : HasS p m) {a b : ℝ} (ha : 0 < a) (hab : a < b) : p.eval b * a ^ m < p.eval a * b ^ m := by
  obtain ⟨h1, h2, h3⟩ := h
  have hb := ha.trans hab
  have lt : ∀ i < m, p.coeff i * b ^ i * a ^ m < p.coeff i * a ^ i * b ^ m := fun i hi => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
    have e : a ^ (k + 1) < b ^ (k + 1) := pow_lt_pow_left₀ hab ha.le (by omega)
    have q : 0 < p.coeff i * (a ^ i * b ^ i) := mul_pos (h2 i hi) (by positivity)
    have := mul_lt_mul_of_pos_left e q
    calc _ = p.coeff i * (a ^ i * b ^ i) * a ^ (k + 1) := by ring
      _ < _ := this
      _ = _ := by ring
  have le : ∀ i, p.coeff i * b ^ i * a ^ m ≤ p.coeff i * a ^ i * b ^ m := fun i => by
    rcases lt_or_ge i m with hi | hi
    · exact (lt i hi).le
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
      have e : a ^ k ≤ b ^ k := pow_le_pow_left₀ ha.le hab.le k
      have q : p.coeff (m + k) * (a ^ m * b ^ m) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (h3 _ hi) (by positivity)
      have := mul_le_mul_of_nonpos_left e q
      calc _ = p.coeff (m + k) * (a ^ m * b ^ m) * b ^ k := by ring
        _ ≤ _ := this
        _ = _ := by ring
  rw [eval_eq_sum_range, eval_eq_sum_range, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_lt_sum (fun i _ => le i) ⟨0, by simp, lt 0 (by omega)⟩

/-- **`p(t)/t^m` decreases strictly on `t > 0`.** -/
theorem strictAnti {p : ℝ[X]} {m : ℕ} (h : HasS p m) : StrictAntiOn (fun t : ℝ => p.eval t / t ^ m) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) < a := ha
  have hb' : (0 : ℝ) < b := hb
  show p.eval b / b ^ m < p.eval a / a ^ m
  rw [div_lt_div_iff₀ (pow_pos hb' m) (pow_pos ha' m)]
  exact cross h ha' hab

/-- **A positive zero separates positive from negative values.** -/
theorem separates {p : ℝ[X]} {m : ℕ} (h : HasS p m) {z : ℝ} (hz : 0 < z) (h0 : p.eval z = 0) :
    (∀ t, 0 < t → t < z → 0 < p.eval t) ∧ ∀ t, z < t → p.eval t < 0 := by
  refine ⟨fun t ht htz => ?_, fun t htz => ?_⟩
  · have := cross h ht htz
    rw [h0, zero_mul] at this
    exact pos_of_mul_pos_left this (by positivity)
  · have := cross h hz htz
    rw [h0, zero_mul] at this
    by_contra hc
    exact absurd (mul_nonneg (not_lt.1 hc) (pow_pos hz m).le) (not_le.2 this)

end CountingPolytopes.PropertySign

#print axioms CountingPolytopes.PropertySign.strictAnti
#print axioms CountingPolytopes.PropertySign.separates
