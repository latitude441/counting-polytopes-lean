/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.ForcedVectors

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

The count with its second term

=== HAND PROOF
In Section 5 take the number A of the decomposition of N as ⌈log N⌉ and not as a constant. Then N = B n + a + M with a prime n, and A N ≤ (A + B)(M + a), so (log N)(N - M - a) ≤ B N. The number S of choices in a box satisfies N^E ≤ c₂ (log N)^(dk) S with k = ⌊d/2⌋ and E = d(k - 1). So log S ≥ E log N - dk log log N - log c₂. The number of types is at least S^M / Q^f, where Q ≤ N^(dk+2) is the number of all vectors and f depends only on d. The logarithm of this is at least E N log N - dk N log log N - c N, because (N - M) log N ≤ (B + a) N and f log Q ≤ f (dk + 2) N (`real_step`). Rounding costs at most a factor that the constant c absorbs.

=== STATEMENTS AND FIDELITY
Reader verdicts:
- `CountingPolytopes.SecondOrder.count_second_order`: SAME, Theorem 5.9: K inequivalent projectively unique polytopes with K >= the exponential is the bound for log u(d,N); c depends on d only.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
Printed text (Theorem 5.9): "Let $d\ge4$ and $k=\lfloor d/2\rfloor$. There is a constant $c$ that depends only on $d$ such that for all sufficiently large $N$ $\log u(d,N)\ge d(k-1)\,N\log N-dk\,N\log\log N-c\,N$."
Difference from the text: the paper has the number `u(d,N)` of the types, and Lean gives a list of `K` polytopes, no two of them combinatorially equivalent, with `K` at least the bound.
* count_second_order : for d ≥ 4 there are a real c and an N0 so that for all N ≥ N0 there are K ≥ exp(d(⌊d/2⌋-1) N log N - d⌊d/2⌋ N log log N - c N) projectively unique d-polytopes with exactly N vertices, pairwise not combinatorially equivalent. The constant c depends only on d. No hypothesis.
In Lean `N * Real.log N` is the product, and `Real.log (Real.log N)` is log log N.
-/

open Module

namespace CountingPolytopes.SecondOrder
open PT4.Cap PT4.Dim PT4.Dim.DAr

/-- the real inequality: `S ^ M / Q ^ f` against the exponential -/
theorem real_step (E F a B N M S Q f L c3 g : ℝ) (hE : 0 ≤ E) (ha : 0 ≤ a) (_ : 0 ≤ B) (hf : 0 ≤ f) (hM : 0 ≤ M) (hMN : M ≤ N) (hF : 0 ≤ F) (hg : 0 ≤ g)
    (hL : 1 ≤ L) (hLN : L ≤ N) (hc : 0 ≤ c3) (h1 : L * (N - M - a) ≤ B * N) (h2 : E * L ≤ c3 + F * Real.log L + S) (h3 : Q ≤ g * L) :
    E * N * L - F * N * Real.log L - (E * B + c3 + a * E + f * g) * N ≤ M * S - f * Q := by
  have l0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have e1 : M * (E * L) ≤ M * (c3 + F * Real.log L) + M * S := by nlinarith [mul_le_mul_of_nonneg_left h2 hM]
  have e2 : M * (c3 + F * Real.log L) ≤ N * (c3 + F * Real.log L) := mul_le_mul_of_nonneg_right hMN (by positivity)
  have e3 : E * (L * (N - M - a)) ≤ E * (B * N) := mul_le_mul_of_nonneg_left h1 hE
  have e4 : a * E * L ≤ a * E * N := mul_le_mul_of_nonneg_left hLN (by positivity)
  have e5 : f * Q ≤ f * (g * N) := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left hLN hg)) hf
  nlinarith

/-- eventually `log N` is large, `c (log N) ^ 2 ≤ N`, and the exponent is positive -/
theorem large (E F c c' : ℝ) (hE : 0 < E) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → 1 ≤ Real.log N ∧ c * Real.log N ^ 2 ≤ N ∧ 0 ≤ E * Real.log N - F * Real.log (Real.log N) - c' := by
  have t1 : Filter.Tendsto (fun N : ℕ => Real.log N) Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have a1 := t1.eventually_ge_atTop 1
  have a2 : ∀ᶠ N : ℕ in Filter.atTop, c * Real.log N ^ 2 ≤ N := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (show (0 : ℝ) < 1 / (|c| + 1) by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hN
    simp only [id, Real.norm_eq_abs, abs_pow, sq_abs, Nat.abs_cast] at hN
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hN
    nlinarith [le_abs_self c, sq_nonneg (Real.log N)]
  have a3 : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ E * Real.log N - F * Real.log (Real.log N) - c' := by
    have h := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < E / (2 * (|F| + 1)) by positivity)
    filter_upwards [t1.eventually h, t1.eventually_ge_atTop (2 * |c'| / E), a1] with N h1 h2 h3
    simp only [id, Real.norm_eq_abs] at h1
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log N), div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ hE] at h2
    have h4 : F * Real.log (Real.log N) ≤ |F| * |Real.log (Real.log N)| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith [abs_nonneg (Real.log (Real.log N)), le_abs_self c']
  obtain ⟨N0, h⟩ := Filter.eventually_atTop.mp (a1.and (a2.and a3))
  exact ⟨N0, h⟩

set_option maxHeartbeats 1600000 in
/-- **The count with its second term.** For `d ≥ 4` there is a constant `c` so that for all large `N` there are at least
`exp (d (⌊d/2⌋ - 1) N log N - d ⌊d/2⌋ N log log N - c N)` projectively unique `d`-polytopes with exactly `N` vertices, no two of them combinatorially equivalent. -/
theorem count_second_order (d : ℕ) (hd : 4 ≤ d) : ∃ c : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
      Real.exp ((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) * N * Real.log N - (d : ℝ) * ((d / 2 : ℕ) : ℝ) * N * Real.log (Real.log N) - c * N) ≤ K ∧
      (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) := by
  obtain ⟨a, f, C, hC, h⟩ := core_dim d hd
  obtain ⟨m, hm⟩ : ∃ m, m = d / 2 - 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = d / 2 := ⟨_, rfl⟩
  have hkm : k = m + 1 := by omega
  obtain ⟨B, hB⟩ : ∃ B, B = 9 * m + 1 := ⟨_, rfl⟩
  rw [← hm, ← hB] at h
  rw [← hk]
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
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (E * B + Real.log c2 + a * E + f * ((d * k + 2 : ℕ) : ℝ)) + 1 := ⟨_, rfl⟩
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
  -- the bound of `S` from above
  have hSN : S ≤ N ^ (d * k) := by
    have h1 : 2 * q + 1 ≤ N := by
      have : 6300 * 1 * q ≤ 6300 * k ^ 2 * q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega)))
      omega
    exact (Nat.le_mul_of_pos_left _ hC).trans (hS.trans (Nat.pow_le_pow_left h1 _))
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = B * n + a + M * S := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by omega
  have hQN : Q ≤ N ^ (d * k + 2) := by
    have h1 : M * S ≤ M * N ^ (d * k) := Nat.mul_le_mul_left _ hSN
    have h2 : 1 ≤ N ^ (d * k) := Nat.one_le_pow _ _ (by omega)
    have h3 : B * n + a ≤ (B * n + a) * N ^ (d * k) := Nat.le_mul_of_pos_right _ h2
    calc Q ≤ (B * n + a) * N ^ (d * k) + M * N ^ (d * k) := by rw [hQ]; exact Nat.add_le_add h3 h1
      _ = N * N ^ (d * k) := by rw [← Nat.add_mul, ← hNM]
      _ ≤ N * (N ^ (d * k) * N) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
      _ = N ^ (d * k + 2) := by ring
  -- logarithms
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS1
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ1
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
  have q3 : Real.log Q ≤ ((d * k + 2 : ℕ) : ℝ) * L := by
    have := Real.log_le_log hQr (by exact_mod_cast hQN : (Q : ℝ) ≤ (N : ℝ) ^ (d * k + 2))
    rwa [Real.log_pow, ← hL] at this
  have key := real_step E ((d * k : ℕ) : ℝ) a B N M (Real.log S) (Real.log Q) f L (Real.log c2) ((d * k + 2 : ℕ) : ℝ) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast (by omega : M ≤ N)) (by positivity) (by positivity) l1 hLN (Real.log_nonneg hc2r) q2 q1 q3
  obtain ⟨y, hy⟩ : ∃ y, y = (E : ℝ) * N * L - (d : ℝ) * k * N * Real.log L - c * N := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; nlinarith [mul_nonneg hNr.le l3]
  have hy1 : y + 1 ≤ M * Real.log S - f * Real.log Q := by
    refine le_trans ?_ key
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    rw [hy, hc]; push_cast; nlinarith
  have hx : Real.exp y + 1 ≤ (S : ℝ) ^ M / (Q : ℝ) ^ f := by
    have e1 : Real.exp (M * Real.log S - f * Real.log Q) = (S : ℝ) ^ M / (Q : ℝ) ^ f := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hSr, Real.exp_log hQr]
    have e2 : Real.exp y + 1 ≤ Real.exp (y + 1) := by
      rw [Real.exp_add]
      nlinarith [Real.one_le_exp hy0, Real.add_one_le_exp (1 : ℝ)]
    exact e2.trans ((Real.exp_le_exp.mpr hy1).trans_eq e1)
  have hK : Real.exp y ≤ ((S ^ M / Q ^ f : ℕ) : ℝ) := by
    have e1 : S ^ M < Q ^ f * (S ^ M / Q ^ f + 1) := Nat.lt_mul_div_succ _ (Nat.pow_pos hQ1)
    have e2 : (S : ℝ) ^ M < (Q : ℝ) ^ f * ((S ^ M / Q ^ f : ℕ) + 1) := by exact_mod_cast e1
    rw [le_div_iff₀ (by positivity)] at hx
    have e3 : (0 : ℝ) < (Q : ℝ) ^ f := by positivity
    have e4 : Real.exp y + 1 < ((S ^ M / Q ^ f : ℕ) : ℝ) + 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_le_mul_of_nonneg_left hcon e3.le]
    linarith
  rw [hkm] at hqn hS hMp
  obtain ⟨v, hv, hv', -⟩ := h hn hfa q M S (S ^ M / Q ^ f) hq hqn hS hMp (by rw [hQ]; exact Nat.div_mul_le_self _ _)
  subst hNM
  exact ⟨_, v, by rw [← hy]; exact hK, hv, hv'⟩

end CountingPolytopes.SecondOrder

#print axioms CountingPolytopes.SecondOrder.count_second_order
