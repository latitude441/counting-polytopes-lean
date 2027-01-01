/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.PropertySign

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Proof of Lemma 8.3: the reason, term by term

Printed words (Section 8.4, proof of Lemma 8.3): "Indeed, no term increases, and the term that comes from the
positive constant term of p decreases strictly".

The terms are those of `p(t)/t^m = ∑_i a_i t^(i-m)`, `t > 0`, where `p` has property (S) with `m` positive terms (`HasS p m`).

The hand proof and the fidelity statement of each theorem are in the comment before it.

Reader verdicts:
- `CountingPolytopes.PropertySign.term_antitoneOn`: SAME, Section 8.4, proof of Lemma 8.3, "no term increases".
- `CountingPolytopes.PropertySign.constant_term_strictAntiOn`: SAME, Section 8.4, proof of Lemma 8.3, "the term that comes from the positive constant term of p decreases strictly": also states that the constant term is positive.
- `CountingPolytopes.PropertySign.strictAnti_by_terms`: SAME, Section 8.4, proof of Lemma 8.3, "Then p(t)/t^m decreases strictly on t>0".
A separate reader read the Lean statements and their definitions alone, without the proofs, and then compared them with the printed text.
`div_pow_eq_sum_terms` is a step; it states no printed sentence.
-/

open Polynomial

namespace CountingPolytopes.PropertySign

/-- **`p(t)/t^m` is the sum of the terms `a_i t^(i-m)`.**

Hand proof: `p(t) = ∑_{i ≤ deg p} a_i t^i`; divide each summand by `t^m`, and `t^i / t^m = t^(i-m)` since `t ≠ 0`.

Fidelity: a step for the theorems below; it states no printed sentence by itself. The paper does not write this sum. It says
which quantities the printed word "term" means. No property of `p` is used. The
exponent `i - m` is an integer. -/
theorem div_pow_eq_sum_terms (p : ℝ[X]) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    p.eval t / t ^ m = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * t ^ ((i : ℤ) - (m : ℤ)) := by
  rw [eval_eq_sum_range, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zpow_sub₀ ht.ne', zpow_natCast, zpow_natCast, mul_div_assoc]

/-- **No term increases.**

Printed words: "Indeed, no term increases".

Hand proof: let `i < m`. Then `a_i > 0` and `a_i t^(i-m) = a_i / t^(m-i)`, which does not increase on `t > 0`. Let
`i ≥ m`. Then `a_i ≤ 0` and `t^(i-m)` is a power with exponent `≥ 0`, so it does not decrease; its product with
`a_i` does not increase.

Fidelity: "term" is `a_i t^(i-m)`, one for each natural number `i` (beyond the degree it is zero); "does not increase"
is `AntitoneOn` the set `t > 0`, the set of the printed sentence before. -/
theorem term_antitoneOn {p : ℝ[X]} {m : ℕ} (h : HasS p m) (i : ℕ) :
    AntitoneOn (fun t : ℝ => p.coeff i * t ^ ((i : ℤ) - (m : ℤ))) (Set.Ioi 0) := by
  intro a ha b _ hab
  have ha' : (0 : ℝ) < a := ha
  rcases lt_or_ge i m with hi | hi
  · have e : (i : ℤ) - (m : ℤ) = -((m - i : ℕ) : ℤ) := by omega
    simp only [e, zpow_neg, zpow_natCast]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos ha' _) (pow_le_pow_left₀ ha'.le hab _)) (h.2.1 i hi).le
  · have e : (i : ℤ) - (m : ℤ) = ((i - m : ℕ) : ℤ) := by omega
    simp only [e, zpow_natCast]
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ ha'.le hab _) (h.2.2 i hi)

/-- **The term of the positive constant term of `p` decreases strictly.**

Printed words: "and the term that comes from the positive constant term of p decreases strictly".

Hand proof: `m ≥ 1`, so `0 < m` and `a_0 > 0`. For `0 < a < b` we have `a^m < b^m`, so `b^(-m) < a^(-m)`, and
multiplication by `a_0 > 0` keeps the strict inequality.

Fidelity: the constant term of `p` is `p.coeff 0`; its term in `p(t)/t^m` is `a_0 t^(-m)`. The statement gives both
the positivity (the word "positive") and the strict decrease on `t > 0`. -/
theorem constant_term_strictAntiOn {p : ℝ[X]} {m : ℕ} (h : HasS p m) :
    0 < p.coeff 0 ∧ StrictAntiOn (fun t : ℝ => p.coeff 0 * t ^ (-(m : ℤ))) (Set.Ioi 0) := by
  have hm : 1 ≤ m := h.1
  have h0 : 0 < p.coeff 0 := h.2.1 0 (by omega)
  refine ⟨h0, fun a ha b _ hab => ?_⟩
  have ha' : (0 : ℝ) < a := ha
  simp only [zpow_neg, zpow_natCast]
  exact mul_lt_mul_of_pos_left (inv_strictAnti₀ (pow_pos ha' _) (pow_lt_pow_left₀ hab ha'.le (by omega))) h0

/-- **The printed deduction: `p(t)/t^m` decreases strictly, by the terms.**

Printed words: "Then p(t)/t^m decreases strictly on t>0. [...] Indeed, no term increases, and the term that comes from
the positive constant term of p decreases strictly".

Hand proof: for `0 < a < b` write both values as sums over `i ≤ deg p` (`div_pow_eq_sum_terms`). Each summand at `b` is
at most the summand at `a` (`term_antitoneOn`), and the summand `i = 0` is strictly smaller
(`constant_term_strictAntiOn`). So the sum at `b` is strictly smaller.

Fidelity: the statement is that of `strictAnti` of `PropertySign`; the proof here is the printed one, term by term
(`strictAnti` uses cross multiplication). -/
theorem strictAnti_by_terms {p : ℝ[X]} {m : ℕ} (h : HasS p m) :
    StrictAntiOn (fun t : ℝ => p.eval t / t ^ m) (Set.Ioi 0) := by
  intro a ha b hb hab
  show p.eval b / b ^ m < p.eval a / a ^ m
  rw [div_pow_eq_sum_terms p m hb, div_pow_eq_sum_terms p m ha]
  refine Finset.sum_lt_sum (fun i _ => term_antitoneOn h i ha hb hab.le) ⟨0, by simp, ?_⟩
  have := (constant_term_strictAntiOn h).2 ha hb hab
  simpa only [Nat.cast_zero, zero_sub] using this

end CountingPolytopes.PropertySign

#print axioms CountingPolytopes.PropertySign.div_pow_eq_sum_terms
#print axioms CountingPolytopes.PropertySign.term_antitoneOn
#print axioms CountingPolytopes.PropertySign.constant_term_strictAntiOn
#print axioms CountingPolytopes.PropertySign.strictAnti_by_terms
