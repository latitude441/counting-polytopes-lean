/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# The count of choices in the open questions of the short counting paper (sec:open)
-/

namespace CountingPolytopes.ShortPaper.ConstructionLimit

open Finset Filter

/-- HAND PROOF. For `a > 0` and `x ≥ 0` we have `x / a ≤ exp (x / a - 1)`. The product over the `m` numbers is at most `a^m exp (s / a - m)`, with `s` the sum. With `s ≤ a N`, `m ≤ N`, `a ≥ 1` this is at most `a^N exp N`.
FIDELITY. A help lemma: the inequality of arithmetic and geometric means in the form that the count needs. -/
theorem prod_le {m N : ℕ} (hm : m ≤ N) (x : Fin m → ℝ) (hx : ∀ i, 0 ≤ x i) {a : ℝ} (ha : 1 ≤ a) (hs : ∑ i, x i ≤ a * N) : ∏ i, x i ≤ (Real.exp 1 * a) ^ N := by
  have a0 : 0 < a := by linarith
  have h1 : ∀ i, x i ≤ a * Real.exp (x i / a - 1) := fun i => by
    have h := Real.add_one_le_exp (x i / a - 1)
    rw [sub_add_cancel, div_le_iff₀ a0] at h
    linarith
  have h2 : ∏ i, x i ≤ a ^ m * Real.exp ((∑ i, x i) / a - m) := by
    refine (Finset.prod_le_prod₀ (fun i _ => hx i) fun i _ => h1 i).trans (le_of_eq ?_)
    rw [prod_mul_distrib, ← Real.exp_sum, sum_sub_distrib, ← sum_div]
    simp
  have h3 : (∑ i, x i) / a ≤ N := by rw [div_le_iff₀ a0]; linarith
  have h4 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc ∏ i, x i ≤ a ^ m * Real.exp ((∑ i, x i) / a - m) := h2
    _ ≤ a ^ N * Real.exp N := mul_le_mul (pow_le_pow_right₀ ha hm) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)
    _ = (Real.exp 1 * a) ^ N := by rw [mul_pow, ← Real.exp_nat_mul, mul_one]; ring

/-- HAND PROOF. For large `N` the constant `K^d` is at most `N^ε`. FIDELITY. A help lemma. -/
theorem absorb (d j : ℕ) {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ((K * (N : ℝ) ^ j) ^ N) ^ d ≤ (N : ℝ) ^ (((d * j : ℕ) + ε) * N) := by
  have h := (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨N1, h1⟩ := (tendsto_atTop.1 h (K ^ d)).exists_forall_of_atTop
  refine ⟨max N1 1, fun N hN => ?_⟩
  have n0 : (0 : ℝ) < N := by have := le_of_max_le_right hN; exact_mod_cast this
  have h2 : K ^ d ≤ (N : ℝ) ^ ε := h1 N (le_of_max_le_left hN)
  rw [Real.rpow_mul n0.le, Real.rpow_natCast, Real.rpow_add n0, Real.rpow_natCast, ← pow_mul, mul_comm N d, pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ N
  rw [mul_pow, ← pow_mul, mul_comm j d, mul_comm]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **The count in the open questions (sec:open).** Let a polytope with `N` vertices have the set of facets `A`, with at most `C N^k` elements, and let there be `m ≤ N` new vertices.
(1) If the new vertex `i` is determined by `d` facets of a set `S i`, and the sets `S i` are disjoint, then the number `∏ |S i|^d` of choices is at most `N^((d (k - 1) + ε) N)` for large `N`.
(2) If each new vertex can use all facets, the number of choices is at most `N^((d k + ε) N)` for large `N`.
HAND PROOF. (1) The sum of the `|S i|` is at most `C N^k = (C N^(k-1)) N`. By the inequality of the means (`prod_le`) the product is at most `(e C N^(k-1))^N`, and `(e C)^d ≤ N^ε` for large `N`. (2) Each factor is at most `C N^k`, and `C^d ≤ N^ε` for large `N`.
FIDELITY. The printed text has `k = ⌊d/2⌋` and `o(1)`; here `k ≥ 1` is any number, and `o(1)` is "for each `ε > 0` and all large `N`", with one bound for all such polytopes and sets. The number of the facets is a hypothesis (`O(N^k)`, the upper bound theorem); the constant `C` is at least 1. The geometric part, that a construction of this kind gives at most one
polytope for each choice, is a description of the construction and is not stated. -/
theorem open_count (d k : ℕ) (hk : 1 ≤ k) {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ (A : Type) [Fintype A] [DecidableEq A], (Fintype.card A : ℝ) ≤ C * (N : ℝ) ^ k → ∀ m : ℕ, m ≤ N → ∀ S : Fin m → Finset A,
      ((∀ i j, i ≠ j → Disjoint (S i) (S j)) → ∏ i, ((S i).card : ℝ) ^ d ≤ (N : ℝ) ^ (((d * (k - 1) : ℕ) + ε) * N)) ∧
      ∏ i, ((S i).card : ℝ) ^ d ≤ (N : ℝ) ^ (((d * k : ℕ) + ε) * N) := by
  have hK : 1 ≤ Real.exp 1 * C := one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hC
  obtain ⟨N1, h1⟩ := absorb d (k - 1) hK hε
  obtain ⟨N2, h2⟩ := absorb d k hC hε
  refine ⟨max (max N1 N2) 1, fun N hN A _ _ hA m hm S => ⟨fun hS => ?_, ?_⟩⟩
  · have n1 : (1 : ℝ) ≤ N := by have := le_of_max_le_right hN; exact_mod_cast this
    refine le_trans ?_ (h1 N ((le_max_left _ _).trans (le_of_max_le_left hN)))
    rw [prod_pow]
    refine pow_le_pow_left₀ (prod_nonneg fun i _ => Nat.cast_nonneg _) ?_ d
    rw [mul_assoc]
    refine prod_le hm _ (fun i => Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ n1)) ?_
    have h3 : ∑ i, (S i).card ≤ Fintype.card A := by
      rw [← card_biUnion fun i _ j _ hij => hS i j hij]; exact card_le_univ _
    have h4 : (∑ i, ((S i).card : ℝ)) ≤ Fintype.card A := by exact_mod_cast h3
    refine (h4.trans hA).trans (le_of_eq ?_)
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
  · have n1 : (1 : ℝ) ≤ N := by have := le_of_max_le_right hN; exact_mod_cast this
    refine le_trans ?_ (h2 N ((le_max_right _ _).trans (le_of_max_le_left hN)))
    rw [prod_pow]
    refine pow_le_pow_left₀ (prod_nonneg fun i _ => Nat.cast_nonneg _) ?_ d
    have h5 : ∏ i, ((S i).card : ℝ) ≤ ∏ _i : Fin m, (C * (N : ℝ) ^ k) :=
      Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => le_trans (by exact_mod_cast card_le_univ (S i)) hA
    rw [prod_const, card_univ, Fintype.card_fin] at h5
    exact h5.trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ n1)) hm)

end CountingPolytopes.ShortPaper.ConstructionLimit
