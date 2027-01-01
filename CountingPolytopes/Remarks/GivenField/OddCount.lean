/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.GivenField.SegSetup

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The count in odd dimensions

=== STATEMENTS
`odd_field_count`: the bound of Theorem 1.1 for `d = 2m + 3 ≥ 5` for the types with a given least field.

=== HAND PROOF
Let `ℓ = ⌊log_2 N⌋`, `2^κ` between `ℓ` and `2ℓ`, `R = ⌊N/ℓ⌋ + 1`, `q = ⌊N/ℓ³⌋` and `h = O(ℓ)`. There are `A = O(N/ℓ)` fixed vertices and more than `N` boxes. Use `M = N - A` boxes with `S` caps each, `log S ≥ e (log N - 3 log ℓ) - O(1)`, where `e = m(2m+3) = d(⌊d/2⌋-1)`. Then `M log S - O(log N) ≥ (e - ε) N log N` for large `N`, because `(N/ℓ) log N = O(N)` and `N log ℓ = o(N log N)`.

=== FIDELITY
A step of the proof of `odd_dimensions` in `OddFieldCount.lean`, which is Theorem 6.2 of the paper for odd `d`. The printed proof takes the same way; nobody has compared this module with it line by line. No published result is assumed.
-/

open Module

namespace UniquePolytopes.Seg

open PT4.Red PT4.Arith PT4.PapLay UniquePolytopes.Generic
open UniquePolytopes.Product (Fx Bx)

/-- the number of points for the genericity is at most a power of the number of vertices -/
theorem thr_le (m : ℕ) {N R K q : ℕ} (hN : 1 ≤ N) (h1 : R ≤ N) (h2 : K ≤ N) (h3 : q ≤ N) :
    (thr m R K q + 1) * (48 * (m + 1) ^ 2) * (K * 8) ≤ (8 * 3 ^ (m + 1) * (2 * m + 4) + 1) * (48 * (m + 1) ^ 2) * 8 * N ^ (m * (2 * m + 3) + 3 * m + 3) := by
  have e1 : thr m R K q = (R * K ^ m * (q ^ m) ^ (2 * m + 3) * ((K * 3 * q) ^ m * (R * 3 * 2) + 1)) * (2 * (2 * m + 3 + 1)) := by simp [thr]
  have p1 : ∀ k, 1 ≤ N ^ k := fun k => Nat.one_le_pow _ _ hN
  have e2 : (K * 3 * q) ^ m * (R * 3 * 2) + 1 ≤ 4 * 3 ^ (m + 1) * N ^ (2 * m + 1) := by
    have a1 : (K * 3 * q) ^ m * (R * 3 * 2) ≤ (N * 3 * N) ^ m * (N * 3 * 2) := by gcongr
    have a2 : (N * 3 * N) ^ m * (N * 3 * 2) = 2 * 3 ^ (m + 1) * N ^ (2 * m + 1) := by rw [mul_pow, mul_pow]; ring
    have a3 : 1 ≤ 2 * 3 ^ (m + 1) * N ^ (2 * m + 1) := Nat.mul_pos (by positivity) (p1 _)
    rw [a2] at a1
    calc _ ≤ 2 * 3 ^ (m + 1) * N ^ (2 * m + 1) + 2 * 3 ^ (m + 1) * N ^ (2 * m + 1) := Nat.add_le_add a1 a3
      _ = _ := by ring
  have e3 : thr m R K q ≤ 8 * 3 ^ (m + 1) * (2 * m + 4) * N ^ (m * (2 * m + 3) + 3 * m + 2) := by
    rw [e1]
    calc _ ≤ (N * N ^ m * (N ^ m) ^ (2 * m + 3) * (4 * 3 ^ (m + 1) * N ^ (2 * m + 1))) * (2 * (2 * m + 3 + 1)) := by gcongr
      _ = _ := by rw [← pow_mul]; ring
  calc _ ≤ (8 * 3 ^ (m + 1) * (2 * m + 4) * N ^ (m * (2 * m + 3) + 3 * m + 2) + N ^ (m * (2 * m + 3) + 3 * m + 2)) * (48 * (m + 1) ^ 2) * (N * 8) := by gcongr; exact p1 _
    _ = _ := by ring

/-- the polytopes for one number of vertices -/
theorem finite_odd (F : Subfield ℝ) (hF : FiniteDimensional ℚ F) (m : ℕ) (hm : 1 ≤ m) : ∃ a : ℕ, ∀ N ℓ : ℕ, 2 ≤ ℓ → 2 ^ ℓ ≤ N → N < 2 ^ (ℓ + 1) → ℓ ^ 3 ≤ N → a ≤ ℓ →
    ∃ A M : ℕ, A + M = N ∧ (A : ℝ) ≤ a * (N / ℓ) ∧ ∀ S Q : ℕ, S * (2 * m + 3) ^ (m * (2 * m + 3)) ≤ (N / ℓ ^ 3) ^ (m * (2 * m + 3)) → 0 < S → Q * (A + M * S) ^ (4 * (m + 1) + 2) ≤ S ^ M →
      ∃ v : Fin Q → Fin N → Fin (2 * m + 3) → ℝ, (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ F ≤ L) ∧
        ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t') := by
  obtain ⟨a, H⟩ := setup F hF m
  obtain ⟨E, hE⟩ : ∃ E, E = m * (2 * m + 3) + 3 * m + 3 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (8 * 3 ^ (m + 1) * (2 * m + 4) + 1) * (48 * (m + 1) ^ 2) * 8 := ⟨_, rfl⟩
  refine ⟨a * (3 + 4 * (C + 2 * E)), fun N ℓ l2 n1 n2 n3 al => ?_⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = Nat.log 2 ℓ + 1 := ⟨_, rfl⟩
  have k1 : ℓ < 2 ^ κ := by rw [hκ]; exact Nat.lt_pow_succ_log_self (by norm_num) ℓ
  have k2 : 2 ^ κ ≤ 2 * ℓ := by rw [hκ, pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
  have k3 : 2 * ℓ ≤ N := by
    refine le_trans ?_ n1
    have : ℓ ≤ 2 ^ (ℓ - 1) := by have := Nat.lt_two_pow_self (n := ℓ - 1); omega
    calc 2 * ℓ ≤ 2 * 2 ^ (ℓ - 1) := by gcongr
      _ = 2 ^ ℓ := by rw [← pow_succ']; congr 1; omega
  have r1 : N / ℓ + 1 ≤ N := by have : N / ℓ ≤ N / 2 := Nat.div_le_div_left l2 (by norm_num); omega
  have hh : (thr m (N / ℓ + 1) (2 ^ κ) (N / ℓ ^ 3) + 1) * (48 * (m + 1) ^ 2) * 2 ^ (κ + 3) ≤ 2 ^ (C + E * (ℓ + 1)) := by
    have := thr_le m (N := N) (by omega) r1 (k2.trans k3) (Nat.div_le_self N (ℓ ^ 3))
    rw [← hC, ← hE] at this
    refine (le_of_eq (by rw [pow_add 2 κ 3]; norm_num)).trans (this.trans ?_)
    rw [pow_add, mul_comm E, pow_mul]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left n2.le _)
  obtain ⟨N1, M1, Y, C₁, c, ρ, z0, t, T, zf, hs, D, cardA, fld, caps⟩ := H _ _ _ _ hh
  haveI : Fintype {c : Ix0 // c.Ok N1 M1 Y.card} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at cardA
  have ℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have ℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have Ab : ((Fintype.card (Fs N1 M1 Y C₁ m ⊕ Bool) : ℕ) : ℝ) ≤ ((a * (3 + 4 * (C + 2 * E)) : ℕ) : ℝ) * (N / ℓ) := by
    have h1 : ((Fintype.card (Fs N1 M1 Y C₁ m ⊕ Bool) : ℕ) : ℝ) ≤ a * (1 + ((N / ℓ : ℕ) + 1) + (C + E * (ℓ + 1)) * (2 ^ κ * ((N / ℓ ^ 3 : ℕ) + 1))) := by exact_mod_cast cardA
    have h2 : ((N / ℓ : ℕ) : ℝ) ≤ N / ℓ := Nat.cast_div_le
    have h3 : ((N / ℓ ^ 3 : ℕ) : ℝ) ≤ N / ℓ ^ 3 := by have := Nat.cast_div_le (α := ℝ) (m := N) (n := ℓ ^ 3); rwa [Nat.cast_pow] at this
    have h4 : (2 : ℝ) ^ κ ≤ 2 * ℓ := by exact_mod_cast k2
    have h5 : (1 : ℝ) ≤ N / ℓ := by rw [one_le_div ℓ0]; exact_mod_cast (by omega : ℓ ≤ N)
    have h6 : (C : ℝ) + E * (ℓ + 1) ≤ (C + 2 * E) * ℓ := by
      have : (0 : ℝ) ≤ C := Nat.cast_nonneg C
      have : (0 : ℝ) ≤ E := Nat.cast_nonneg E
      nlinarith
    have h7 : (1 : ℝ) ≤ N / ℓ ^ 3 := by rw [one_le_div (by positivity)]; exact_mod_cast n3
    refine h1.trans ?_
    calc (a : ℝ) * (1 + ((N / ℓ : ℕ) + 1) + (C + E * (ℓ + 1)) * (2 ^ κ * ((N / ℓ ^ 3 : ℕ) + 1))) ≤ a * (N / ℓ + (N / ℓ + N / ℓ) + ((C + 2 * E) * ℓ) * ((2 * ℓ) * (N / ℓ ^ 3 + N / ℓ ^ 3))) := by gcongr
      _ = _ := by push_cast; field_simp; ring
  have AN : Fintype.card (Fs N1 M1 Y C₁ m ⊕ Bool) ≤ N := by
    have : ((a * (3 + 4 * (C + 2 * E)) : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast al
    have : ((Fintype.card (Fs N1 M1 Y C₁ m ⊕ Bool) : ℕ) : ℝ) ≤ N := Ab.trans (by
      calc _ ≤ (ℓ : ℝ) * (N / ℓ) := by gcongr
        _ = N := by field_simp)
    exact_mod_cast this
  refine ⟨Fintype.card (Fs N1 M1 Y C₁ m ⊕ Bool), N - Fintype.card (Fs N1 M1 Y C₁ m ⊕ Bool), by omega, Ab, fun S Q hS S0 hQ => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, M = N - Fintype.card (Fs N1 M1 Y C₁ m ⊕ Bool) := ⟨_, rfl⟩
  have eN : N = Fintype.card (Fs N1 M1 Y C₁ m ⊕ Bool) + M := by omega
  rw [← hM] at hQ
  choose ζ i1 i2 using fun b => caps b S (by rw [← pow_mul]; exact hS)
  have cB : Fintype.card (Fin M) ≤ Fintype.card (Bx m (N / ℓ + 1) (2 ^ κ)) := by
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun]
    have b1 : N < (N / ℓ + 1) * ℓ := by rw [mul_comm]; exact Nat.lt_mul_div_succ N (by omega)
    have b2 : ℓ ≤ (2 ^ κ) ^ m := k1.le.trans (Nat.le_self_pow (by omega) _)
    have b3 := Nat.mul_le_mul_left (N / ℓ + 1) b2
    omega
  obtain ⟨β⟩ := Function.Embedding.nonempty_of_card_le cB
  obtain ⟨v, v1, v2⟩ := box_count hs (by omega) D rfl S0 ζ i1 i2 β β.injective hQ
  let e : Fin N ≃ Fin (Fintype.card (Fs N1 M1 Y C₁ m ⊕ Bool) + M) := finCongr eN
  have hv : ∀ (n : ℕ) (hn : N = n) (v : Fin Q → Fin n → Fin (2 * m + 3) → ℝ), (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ F ≤ L) →
      (∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t')) → ∃ v : Fin Q → Fin N → Fin (2 * m + 3) → ℝ, (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ F ≤ L) ∧
        ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t') := by
    rintro n rfl v h1 h2; exact ⟨v, h1, h2⟩
  exact hv _ eN v (fun t => ⟨(v1 t).1, (v1 t).2.1, fun L => ((v1 t).2.2 L).trans (fld L)⟩) v2

set_option maxHeartbeats 1600000 in
/-- the count in odd dimensions, for `ε ≤ 1` -/
theorem odd_core (F : Subfield ℝ) (hF : FiniteDimensional ℚ F) (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (Q : ℕ) (v : Fin Q → Fin N → Fin (2 * m + 3) → ℝ), (N : ℝ) ^ ((((2 * m + 3 : ℕ) : ℝ) * m - ε) * N) ≤ Q ∧
      (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ F ≤ L) ∧
      ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t') := by
  obtain ⟨a, H⟩ := finite_odd F hF m hm
  obtain ⟨e, he⟩ : ∃ e, e = m * (2 * m + 3) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (2 * m + 3) ^ (m * (2 * m + 3)) := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; positivity
  have e0 : e ≠ 0 := by rw [he]; positivity
  obtain ⟨G, hG⟩ : ∃ G, G = 4 * (m + 1) + 2 := ⟨_, rfl⟩
  -- the constant
  obtain ⟨c5, hc5⟩ : ∃ c5 : ℝ, c5 = 2 * a * e + (e * Real.log 2 + Real.log (2 * D)) + 1 + G * (1 + e) := ⟨_, rfl⟩
  have tL : Filter.Tendsto (fun N : ℕ => Real.log N) Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ev1 : ∀ᶠ x : ℝ in Filter.atTop, c5 + 3 * e * Real.log (2 * x) ≤ ε * x := by
    have o := (Real.isLittleO_log_id_atTop.comp_tendsto (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    have b := o.bound (show 0 < ε / (2 * (6 * e + 1)) by positivity)
    filter_upwards [b, Filter.eventually_ge_atTop (2 * |c5| / ε), Filter.eventually_ge_atTop 1] with x h1 h2 h3
    simp only [Function.comp, id, Real.norm_eq_abs] at h1
    rw [abs_of_pos (by linarith : 0 < 2 * x)] at h1
    have h4 := (le_abs_self _).trans h1
    have h5 : |c5| ≤ ε / 2 * x := by rw [div_le_iff₀ hε] at h2; linarith
    have h6 : 3 * e * Real.log (2 * x) ≤ 3 * e * (ε / (2 * (6 * e + 1)) * (2 * x)) := by gcongr
    have h7 : 3 * e * (ε / (2 * (6 * e + 1)) * (2 * x)) ≤ ε / 2 * x := by
      have : 3 * (e : ℝ) * (ε / (2 * (6 * e + 1)) * (2 * x)) = (6 * e / (6 * e + 1)) * (ε / 2 * x) := by field_simp; norm_num
      rw [this]
      have : 6 * (e : ℝ) / (6 * e + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have : 0 ≤ ε / 2 * x := by positivity
      nlinarith
    linarith [le_abs_self c5]
  have ev2 : ∀ᶠ N : ℕ in Filter.atTop, (D * 8) * Real.log N ^ 3 ≤ N := by
    have b := ((Real.isLittleO_pow_log_id_atTop (n := 3)).comp_tendsto tendsto_natCast_atTop_atTop).bound (show (0 : ℝ) < 1 / (D * 8) by positivity)
    filter_upwards [b] with N h
    simp only [Function.comp, id, Real.norm_eq_abs, Nat.abs_cast] at h
    have := (le_abs_self _).trans h
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 ((tL.eventually ev1).and (ev2.and ((tL.eventually_ge_atTop (a + 3 : ℝ)).and (Filter.eventually_ge_atTop 1))))
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hN0 N hN
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log N := ⟨_, rfl⟩
  rw [← hL] at h1 h2 h3
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast h4
  have Np : (0 : ℝ) < N := by linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Nat.log 2 N := ⟨_, rfl⟩
  have n1 : 2 ^ ℓ ≤ N := by rw [hℓ]; exact Nat.pow_log_le_self 2 (by omega)
  have n2 : N < 2 ^ (ℓ + 1) := by rw [hℓ]; exact Nat.lt_pow_succ_log_self (by norm_num) N
  have lg2 := Real.log_two_gt_d9
  have lg2' := Real.log_two_lt_d9
  have l1 : (ℓ : ℝ) ≤ 2 * L := by
    have : ((2 ^ ℓ : ℕ) : ℝ) ≤ N := by exact_mod_cast n1
    have := Real.log_le_log (by positivity) this
    rw [Nat.cast_pow, Real.log_pow, ← hL] at this
    push_cast at this
    have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    nlinarith
  have l2 : L ≤ ℓ + 1 := by
    have : (N : ℝ) ≤ ((2 ^ (ℓ + 1) : ℕ) : ℝ) := by exact_mod_cast n2.le
    have := Real.log_le_log Np this
    rw [Nat.cast_pow, Real.log_pow, ← hL] at this
    push_cast at this
    have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    nlinarith
  have l3 : a + 2 ≤ ℓ := by
    have : (a : ℝ) + 2 ≤ ℓ := by linarith
    exact_mod_cast this
  have ℓp : 0 < ℓ := by omega
  have Nn : 0 < N := h4
  have ℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have l4 : D * ℓ ^ 3 ≤ N := by
    have : (D : ℝ) * ℓ ^ 3 ≤ N := by
      calc (D : ℝ) * ℓ ^ 3 ≤ D * (2 * L) ^ 3 := by gcongr
        _ = D * 8 * L ^ 3 := by ring
        _ ≤ N := h2
    exact_mod_cast this
  have l5 : ℓ ^ 3 ≤ N := le_trans (Nat.le_mul_of_pos_left _ D0) l4
  obtain ⟨A, M, AM, hA, hv⟩ := H N ℓ (by omega) n1 n2 l5 (by omega)
  obtain ⟨q, hq⟩ : ∃ q, q = N / ℓ ^ 3 := ⟨_, rfl⟩
  rw [← hq, ← hD, ← he, ← hG] at hv
  have qD : D ≤ q := by rw [hq]; exact (Nat.le_div_iff_mul_le (by positivity)).2 l4
  have qp : 0 < q := by omega
  have qN : q ≤ N := by rw [hq]; exact Nat.div_le_self _ _
  obtain ⟨S, hS⟩ : ∃ S, S = q ^ e / D := ⟨_, rfl⟩
  have qe : D ≤ q ^ e := qD.trans (Nat.le_self_pow e0 q)
  have S1 : 1 ≤ S := by rw [hS]; exact (Nat.le_div_iff_mul_le D0).2 (by omega)
  have Sp1 : 0 < S := S1
  have S2 : S ≤ N ^ e := by rw [hS]; exact (Nat.div_le_self _ _).trans (Nat.pow_le_pow_left qN _)
  have half : ∀ x y : ℕ, 0 < y → y ≤ x → (x : ℝ) / (2 * y) ≤ ((x / y : ℕ) : ℝ) := by
    intro x y hy hxy
    have g1 : 1 ≤ x / y := (Nat.le_div_iff_mul_le hy).2 (by omega)
    have g2 : x < 2 * y * (x / y) := by
      have := Nat.lt_mul_div_succ x hy
      nlinarith
    have hy' : (0 : ℝ) < y := by exact_mod_cast hy
    rw [div_le_iff₀ (by positivity)]
    have : (x : ℝ) ≤ ((2 * y * (x / y) : ℕ) : ℝ) := by exact_mod_cast g2.le
    rw [Nat.cast_mul, Nat.cast_mul] at this; push_cast at this ⊢; linarith
  have lq : L - 3 * Real.log (2 * L) - Real.log 2 ≤ Real.log q := by
    have g := half N (ℓ ^ 3) (by positivity) l5
    rw [← hq] at g
    have g := Real.log_le_log (by positivity) g
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Nat.cast_pow, Real.log_pow, ← hL] at g
    have g' : Real.log ℓ ≤ Real.log (2 * L) := Real.log_le_log (by linarith) l1
    push_cast at g
    linarith
  have q0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have lS : e * (L - 3 * Real.log (2 * L) - Real.log 2) - Real.log (2 * D) ≤ Real.log S := by
    have g := half (q ^ e) D D0 qe
    rw [← hS] at g
    have D0' : (0 : ℝ) < D := by exact_mod_cast D0
    have g := Real.log_le_log (by positivity) g
    rw [Real.log_div (by positivity) (by positivity), Nat.cast_pow, Real.log_pow] at g
    have : (e : ℝ) * (L - 3 * Real.log (2 * L) - Real.log 2) ≤ e * Real.log q := by gcongr
    linarith
  have S0 : (0 : ℝ) < S := by exact_mod_cast S1
  have L0 : 0 < L := by have : (0 : ℝ) ≤ a := Nat.cast_nonneg a; linarith
  have l2L : 0 ≤ Real.log (2 * L) := Real.log_nonneg (by have : (0 : ℝ) ≤ a := Nat.cast_nonneg a; linarith)
  have D1 : 0 ≤ Real.log (2 * D) := Real.log_nonneg (by have : (1 : ℝ) ≤ D := by exact_mod_cast D0
                                                        linarith)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (N : ℝ) ^ ((((2 * m + 3 : ℕ) : ℝ) * m - ε) * N) := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; positivity
  have lX : Real.log X = (e - ε) * N * L := by
    rw [hX, Real.log_rpow Np, ← hL, he]; push_cast; ring
  -- the main estimate
  have MN : (M : ℝ) = N - A := by rw [← AM]; push_cast; ring
  have AL : (A : ℝ) * L ≤ 2 * a * N := by
    calc (A : ℝ) * L ≤ (a * (N / ℓ)) * (2 * ℓ) := by gcongr; linarith
      _ = _ := by field_simp
  have LN : L ≤ N := by rw [hL]; exact (Real.log_le_sub_one_of_pos Np).trans (by linarith)
  have main : Real.log 2 + Real.log X + G * ((1 + e) * L) ≤ M * Real.log S := by
    have t1 : (M : ℝ) * (e * (L - 3 * Real.log (2 * L) - Real.log 2) - Real.log (2 * D)) ≤ M * Real.log S := by gcongr
    refine le_trans ?_ t1
    have t2 : (M : ℝ) * (e * (3 * Real.log (2 * L) + Real.log 2) + Real.log (2 * D)) ≤ N * (e * (3 * Real.log (2 * L) + Real.log 2) + Real.log (2 * D)) := by
      have : (M : ℝ) ≤ N := by rw [MN]; linarith [Nat.cast_nonneg (α := ℝ) A]
      gcongr
    have t3 : (e : ℝ) * (A * L) ≤ e * (2 * a * N) := by gcongr
    have t4 := mul_le_mul_of_nonneg_left h1 Np.le
    have t5 : (G : ℝ) * ((1 + e) * L) ≤ G * ((1 + e) * N) := by gcongr
    have t6 : (M : ℝ) * (e * L) = N * (e * L) - e * (A * L) := by rw [MN]; ring
    rw [lX]
    rw [hc5] at t4
    have t7 : Real.log 2 ≤ N := by linarith
    have t8 : (M : ℝ) * (e * (L - 3 * Real.log (2 * L) - Real.log 2) - Real.log (2 * D)) = M * (e * L) - M * (e * (3 * Real.log (2 * L) + Real.log 2) + Real.log (2 * D)) := by ring
    rw [t8, t6]
    linarith
  have big : 2 * X * ((A : ℝ) + M * S) ^ G ≤ (S : ℝ) ^ M := by
    have g1 : (A : ℝ) + M * S ≤ N ^ (1 + e) := by
      have S1' : (1 : ℝ) ≤ S := by exact_mod_cast S1
      have S2' : (S : ℝ) ≤ N ^ e := by exact_mod_cast S2
      calc (A : ℝ) + M * S ≤ A * S + M * S := by nlinarith [Nat.cast_nonneg (α := ℝ) A]
        _ = N * S := by rw [MN]; ring
        _ ≤ N * N ^ e := by gcongr
        _ = _ := by rw [pow_add, pow_one]
    calc 2 * X * ((A : ℝ) + M * S) ^ G ≤ 2 * X * (N ^ (1 + e)) ^ G := by gcongr
      _ ≤ _ := by
        rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) X0.ne', Real.log_pow, Real.log_pow, Real.log_pow, ← hL]
        push_cast; exact main
  have AS : 0 < A + M * S := by
    rcases Nat.eq_zero_or_pos A with h | h
    · have : 0 < M := by omega
      have := Nat.mul_pos this S1; omega
    · omega
  have E1 : (0 : ℝ) < ((A : ℝ) + M * S) ^ G := by have : (0 : ℝ) < A + M * S := by exact_mod_cast AS
                                                  positivity
  have X1 : 1 ≤ X := by
    rw [hX]
    refine Real.one_le_rpow N1 (mul_nonneg ?_ (by linarith))
    have : (1 : ℝ) ≤ e := by exact_mod_cast Nat.one_le_iff_ne_zero.2 e0
    rw [he] at this
    push_cast at this ⊢
    linarith
  obtain ⟨v, v1, v2⟩ := hv S (S ^ M / (A + M * S) ^ G) (by rw [hS]; exact Nat.div_mul_le_self _ _) Sp1 (Nat.div_mul_le_self _ _)
  refine ⟨_, v, ?_, v1, v2⟩
  rw [← hX]
  have g1 : 2 * X ≤ (S : ℝ) ^ M / ((A : ℝ) + M * S) ^ G := by rw [le_div_iff₀ E1]; exact big
  have g2 : (S : ℝ) ^ M / ((A : ℝ) + M * S) ^ G < ((S ^ M / (A + M * S) ^ G : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ E1]
    have := Nat.lt_mul_div_succ (S ^ M) (pow_pos AS G)
    have : ((S ^ M : ℕ) : ℝ) < (((A + M * S) ^ G * (S ^ M / (A + M * S) ^ G + 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this ⊢
    linarith
  linarith

/-- **Odd dimensions.** Let `F` be a real number field, `d = 2m + 3 ≥ 5` and `ε > 0`. For all large `N` at least `N^((dm - ε)N)` types of projectively unique `d`-polytopes with exactly `N` vertices have the least field `F`. HAND PROOF and FIDELITY: see the head of the file and `odd_dimensions`. -/
theorem odd_field_count (F : Subfield ℝ) (hF : FiniteDimensional ℚ F) (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (Q : ℕ) (v : Fin Q → Fin N → Fin (2 * m + 3) → ℝ), (N : ℝ) ^ ((((2 * m + 3 : ℕ) : ℝ) * m - ε) * N) ≤ Q ∧
      (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ F ≤ L) ∧
      ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t') := by
  obtain ⟨N0, h⟩ := odd_core F hF m hm (min ε 1) (lt_min hε one_pos) (min_le_right _ _)
  refine ⟨max N0 1, fun N hN => ?_⟩
  obtain ⟨Q, v, h1, h2⟩ := h N (le_trans (le_max_left _ _) hN)
  refine ⟨Q, v, le_trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast le_trans (le_max_right _ _) hN) ?_) h1, h2⟩
  have : min ε 1 ≤ ε := min_le_left _ _
  gcongr

end UniquePolytopes.Seg

#print axioms UniquePolytopes.Seg.odd_field_count
