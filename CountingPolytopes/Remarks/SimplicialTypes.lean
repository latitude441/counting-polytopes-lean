/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.SimplicialCore
public import CountingPolytopes.Remarks.SecondOrder

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

The number of simplicial polytopes

=== HAND PROOF
Use the finite form of SimplicialCore with the numbers of SecondOrder, with k in the place of B. The class bound is N^(kn+a), and (kn + a) log N ≤ (k + a) N by the choice of A = ⌈log N⌉. So this factor costs only the constant c. The count with ε follows, because log log N and a constant are at most ε log N for large N.

=== STATEMENTS AND FIDELITY
Reader verdicts:
- `CountingPolytopes.Simplicial.count_simplicial`: SAME, Theorem 5.11, the first bound: The same exponential bound, simplicial, inequivalent, exactly N vertices, c depends on d only.
- `CountingPolytopes.Simplicial.count_simplicial_eps`: SAME, Theorem 5.11, "In particular": The same epsilon bound for simplicial types; with `count_simplicial` it covers the whole theorem.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
Printed text (Theorem 5.11): "Let $d\ge4$ and $k=\lfloor d/2\rfloor$. There is a constant $c$ that depends only on $d$ such that for all sufficiently large $N$ there are at least $\exp\bigl(d(k-1)\,N\log N-dk\,N\log\log N-c\,N\bigr)$ combinatorial types of simplicial $d$-polytopes with exactly $N$ vertices. In particular, for each $\varepsilon>0$ there are at least $N^{(d(k-1)-\varepsilon)N}$ types for all large $N$."
* count_simplicial : for d ≥ 4 there are a real c and an N0 so that for all N ≥ N0 there are K ≥ exp(d(⌊d/2⌋-1) N log N - d⌊d/2⌋ N log log N - c N) simplicial d-polytopes with exactly N vertices, pairwise not combinatorially equivalent.
* count_simplicial_eps : for d ≥ 4 and ε > 0 there are for all large N at least N^((d(⌊d/2⌋-1)-ε)N) such polytopes.
No hypothesis. Projective uniqueness is not claimed; for d ≥ 4 these polytopes are not projectively unique for large N, by `CountingPolytopes.MovingVertices.not_unique` (file `Remarks/MovingVertices.lean`). `IsSimplicial` is in SimplicialBase.
-/

open Module

namespace CountingPolytopes.Simplicial
open PT4.Cap PT4.Dim PT4.Dim.DAr CountingPolytopes.SecondOrder

set_option maxHeartbeats 1600000 in
/-- **Simplicial polytopes.** For `d ≥ 4` there is a constant `c` so that for all large `N` there are at least
`exp (d (⌊d/2⌋ - 1) N log N - d ⌊d/2⌋ N log log N - c N)` simplicial `d`-polytopes with exactly `N` vertices, no two of them combinatorially equivalent. -/
theorem count_simplicial (d : ℕ) (hd : 4 ≤ d) : ∃ c : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
      Real.exp ((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) * N * Real.log N - (d : ℝ) * ((d / 2 : ℕ) : ℝ) * N * Real.log (Real.log N) - c * N) ≤ K ∧
      (∀ t, PU6.IsPolytope (v t) ∧ IsSimplicial (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) := by
  obtain ⟨a, C, hC, h⟩ := core_s d hd
  obtain ⟨k, hk⟩ : ∃ k, k = d / 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = k := ⟨_, rfl⟩
  rw [← hk] at h ⊢
  have hk2 : 2 ≤ k := by omega
  obtain ⟨E, hE⟩ : ∃ E, E = d * (k - 1) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have hEr : (d : ℝ) * ((k : ℝ) - 1) = E := by rw [hE, Nat.cast_mul, Nat.cast_sub (by omega)]; simp
  have hF : E + d = d * k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hE, Nat.add_sub_cancel]; ring
  rw [hEr]
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = 2 ^ E * ((9600 * k) ^ k * 3) ^ d * (2 * C) * (B + 2) ^ (d * k) := ⟨_, rfl⟩
  have hc2p : 1 ≤ c2 := by
    rw [hc2]
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)))) (by omega)) (Nat.pow_pos (by omega)))
  obtain ⟨c4, hc4⟩ : ∃ c4, c4 = 2 * (C * ((9600 * k) ^ k * 3) + 200 + (d + 1).factorial + a + 1) * (B + 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (E * B + Real.log c2 + a * E + (B + a)) + 1 := ⟨_, rfl⟩
  obtain ⟨N0, hN0⟩ := large (E : ℝ) ((d : ℝ) * k) c4 c (by exact_mod_cast (by omega : 0 < E))
  refine ⟨c, max N0 2, fun N hN => ?_⟩
  obtain ⟨l1, l2, l3⟩ := hN0 N (le_trans (le_max_left _ _) hN)
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log N := ⟨_, rfl⟩
  rw [← hL] at l1 l2 l3 ⊢
  have hLN : L ≤ N := by rw [hL]; exact (Real.log_le_sub_one_of_pos hNr).trans (by linarith)
  obtain ⟨A, hA⟩ : ∃ A, A = ⌈L⌉₊ := ⟨_, rfl⟩
  have hA1 : L ≤ A := by rw [hA]; exact Nat.le_ceil _
  have hA2 : (A : ℝ) < L + 1 := by rw [hA]; exact Nat.ceil_lt_add_one (by linarith)
  have hA0 : 1 ≤ A := by exact_mod_cast l1.trans hA1
  have hB1 : 1 ≤ B := by omega
  have hABr : ((A + B : ℕ) : ℝ) ≤ (B + 2 : ℕ) * L := by
    have : (0 : ℝ) ≤ B := by positivity
    push_cast; nlinarith
  have hAB1 : 1 ≤ A + B := by omega
  have g0 : 2 * (A + B) * (C * ((9600 * k) ^ k * (2 * (A + B) + 1)) + 200 + (d + 1).factorial + a + 1) ≤ N := by
    have s1 : 2 * (A + B) * (C * ((9600 * k) ^ k * (2 * (A + B) + 1)) + 200 + (d + 1).factorial + a + 1)
        ≤ 2 * (C * ((9600 * k) ^ k * 3) + 200 + (d + 1).factorial + a + 1) * (A + B) ^ 2 := by
      obtain ⟨X, hX⟩ : ∃ X, X = A + B := ⟨_, rfl⟩
      obtain ⟨Y, hY⟩ : ∃ Y, Y = (9600 * k) ^ k := ⟨_, rfl⟩
      obtain ⟨W, hW⟩ : ∃ W, W = 200 + (d + 1).factorial + a + 1 := ⟨_, rfl⟩
      rw [← hX] at hAB1 ⊢
      rw [← hY]
      have t1 : C * (Y * (2 * X + 1)) ≤ C * (Y * 3) * X := by
        rw [Nat.mul_assoc, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      have t2 : W ≤ W * X := Nat.le_mul_of_pos_right _ hAB1
      calc 2 * X * (C * (Y * (2 * X + 1)) + 200 + (d + 1).factorial + a + 1) = 2 * X * (C * (Y * (2 * X + 1)) + W) := by rw [hW]; ring
        _ ≤ 2 * X * (C * (Y * 3) * X + W * X) := Nat.mul_le_mul_left _ (Nat.add_le_add t1 t2)
        _ = _ := by rw [hW]; ring
    refine s1.trans ?_
    have s2 : ((2 * (C * ((9600 * k) ^ k * 3) + 200 + (d + 1).factorial + a + 1) * (A + B) ^ 2 : ℕ) : ℝ) ≤ c4 * L ^ 2 := by
      rw [hc4, Nat.cast_mul, Nat.cast_mul (_ * _) ((B + 2) ^ 2), Nat.cast_pow, Nat.cast_pow, mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hABr 2) (by positivity)
    exact_mod_cast s2.trans l2
  obtain ⟨n, q, M, S, hnP, hp, hn, hfa, hq, hqn, hS, hMp, hNM, hAM, hS1, hS4⟩ := params' k d B a C A N hk2 (by omega) hB1 hC hA0 g0
  rw [← hE] at hS4
  have hBn : 1 ≤ B * n := Nat.succ_le_of_lt (Nat.mul_pos hB1 (by omega))
  have : Fact n.Prime := ⟨hp⟩
  have hnN : n ≤ N := by have := Nat.le_mul_of_pos_left n hB1; omega
  -- logarithms
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS1
  have hc2r : (1 : ℝ) ≤ c2 := by exact_mod_cast hc2p
  have hL0 : (0 : ℝ) < L := by linarith
  have q1 : (E : ℝ) * L ≤ Real.log c2 + ((d * k : ℕ) : ℝ) * Real.log L + Real.log S := by
    have w1 : (2 * (A + B)) ^ E * ((9600 * k) ^ k * (2 * (A + B) + 1)) ^ d * (2 * C) ≤ 2 ^ E * ((9600 * k) ^ k * 3) ^ d * (2 * C) * (A + B) ^ (d * k) := by
      calc _ ≤ (2 * (A + B)) ^ E * ((9600 * k) ^ k * (3 * (A + B))) ^ d * (2 * C) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _))
        _ = _ := by rw [← hF, pow_add, mul_pow 2, ← Nat.mul_assoc _ 3, mul_pow _ (A + B)]; ring
    have w2 : (N : ℝ) ^ E ≤ c2 * L ^ (d * k) * S := by
      have e1 : ((N ^ E : ℕ) : ℝ) ≤ ((2 ^ E * ((9600 * k) ^ k * 3) ^ d * (2 * C) * (A + B) ^ (d * k) * S : ℕ) : ℝ) := by exact_mod_cast hS4.trans (Nat.mul_le_mul_right _ w1)
      rw [Nat.cast_pow] at e1
      refine e1.trans ?_
      rw [Nat.cast_mul]
      refine mul_le_mul_of_nonneg_right ?_ hSr.le
      rw [Nat.cast_mul, hc2, Nat.cast_mul (2 ^ E * ((9600 * k) ^ k * 3) ^ d * (2 * C)), Nat.cast_pow (A + B), Nat.cast_pow (B + 2), mul_assoc _ _ (L ^ (d * k)), ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hABr _) (by positivity)
    have w3 := Real.log_le_log (by positivity) w2
    rwa [Real.log_pow, ← hL, Real.log_mul (by positivity) hSr.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow] at w3
  have q2 : L * ((N : ℝ) - M - a) ≤ B * N := by
    have e1 : (A : ℝ) * N ≤ (A + B) * (M + a) := by exact_mod_cast hAM
    have e2 : (N : ℝ) = B * n + a + M := by exact_mod_cast hNM
    have e3 : (0 : ℝ) ≤ N - M - a := by rw [e2]; have : (0 : ℝ) ≤ B * n := by positivity
                                        linarith
    have e4 : (0 : ℝ) ≤ B := by positivity
    nlinarith
  have key := real_step E ((d * k : ℕ) : ℝ) a B N M (Real.log S) 0 0 L (Real.log c2) 0 (by positivity) (by positivity) (by positivity) le_rfl (by positivity)
    (by exact_mod_cast (by omega : M ≤ N)) (by positivity) le_rfl l1 hLN (Real.log_nonneg hc2r) q2 q1 (by simp)
  obtain ⟨f, hf⟩ : ∃ f, f = B * n + a := ⟨_, rfl⟩
  have q4 : (f : ℝ) * L ≤ (B + a) * N := by
    have e1 : (N : ℝ) = f + M := by rw [hf]; exact_mod_cast hNM
    have e2 : (a : ℝ) * L ≤ a * N := mul_le_mul_of_nonneg_left hLN (by positivity)
    rw [e1] at q2 e2 ⊢
    nlinarith
  obtain ⟨y, hy⟩ : ∃ y, y = (E : ℝ) * N * L - (d : ℝ) * k * N * Real.log L - c * N := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; nlinarith [mul_nonneg hNr.le l3]
  have hy1 : y + 1 ≤ M * Real.log S - f * L := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    rw [hy, hc]; push_cast at key ⊢; nlinarith
  have hx : Real.exp y + 1 ≤ (S : ℝ) ^ M / (N : ℝ) ^ f := by
    have e1 : Real.exp (M * Real.log S - f * L) = (S : ℝ) ^ M / (N : ℝ) ^ f := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hSr, hL, Real.exp_log hNr]
    have e2 : Real.exp y + 1 ≤ Real.exp (y + 1) := by
      rw [Real.exp_add]
      nlinarith [Real.one_le_exp hy0, Real.add_one_le_exp (1 : ℝ)]
    exact e2.trans ((Real.exp_le_exp.mpr hy1).trans_eq e1)
  have hK : Real.exp y ≤ ((S ^ M / N ^ f : ℕ) : ℝ) := by
    have e1 : S ^ M < N ^ f * (S ^ M / N ^ f + 1) := Nat.lt_mul_div_succ _ (Nat.pow_pos (by omega))
    have e2 : (S : ℝ) ^ M < (N : ℝ) ^ f * ((S ^ M / N ^ f : ℕ) + 1) := by exact_mod_cast e1
    rw [le_div_iff₀ (by positivity)] at hx
    have e3 : (0 : ℝ) < (N : ℝ) ^ f := by positivity
    have e4 : Real.exp y + 1 < ((S ^ M / N ^ f : ℕ) : ℝ) + 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_le_mul_of_nonneg_left hcon e3.le]
    linarith
  rw [hB] at hf hNM
  obtain ⟨v, hv, hv'⟩ := h hn hfa q M S (S ^ M / N ^ f) hq hqn hS hMp (by rw [← hNM, ← hf]; exact Nat.div_mul_le_self _ _)
  generalize S ^ M / N ^ f = K at hK v hv hv'
  subst hNM
  exact ⟨K, v, by rw [← hy]; exact hK, hv, hv'⟩

/-- **The same count with the exponent of the paper.** -/
theorem count_simplicial_eps (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ K ∧
      (∀ t, PU6.IsPolytope (v t) ∧ IsSimplicial (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) := by
  obtain ⟨c, N1, h⟩ := count_simplicial d hd
  obtain ⟨N2, h2⟩ := large ε ((d : ℝ) * ((d / 2 : ℕ) : ℝ)) 0 c hε
  refine ⟨max N1 N2, fun N hN => ?_⟩
  obtain ⟨l1, -, l3⟩ := h2 N (le_trans (le_max_right _ _) hN)
  obtain ⟨K, v, hK, hv⟩ := h N (le_trans (le_max_left _ _) hN)
  have hN0 : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0] at l1; norm_num at l1
    · exact_mod_cast h0
  refine ⟨K, v, le_trans ?_ hK, hv⟩
  rw [Real.rpow_def_of_pos hN0, Real.exp_le_exp]
  have := mul_nonneg hN0.le l3
  nlinarith

end CountingPolytopes.Simplicial

#print axioms CountingPolytopes.Simplicial.count_simplicial
#print axioms CountingPolytopes.Simplicial.count_simplicial_eps
