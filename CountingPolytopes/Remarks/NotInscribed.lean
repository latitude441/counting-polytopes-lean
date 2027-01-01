/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.LargeFields

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

The forced vectors are not on a sphere

=== HAND PROOF
1. Let the points w_i be on the sphere |y - z|² = R. Put Q(t, y) = |y - t z|² - R t². This is a quadratic form, and it is 0 at each (1, w_i). Pull it back by Θ to the five coordinates of one pair of polygons. The result is a quadratic form G that is 0 at the vertices of both polygons and at the pair caps.
2. The centre e_4 = (0,0,0,0,1) is a positive combination of the vertices of a polygon. A positive combination of points of a sphere that are not all equal is inside the sphere (`inside`). So G(e_4, e_4) < 0.
3. Sum G over the vertices of the first polygon. The terms with cos and sin of an angle and of twice the angle have the sum 0 (`turn`), so (G00 + G11)/2 + cos²(θ/2) G44 = 0 with θ = 2π/n. In the same way (G22 + G33)/2 + cos²(θ/2) G44 = 0.
4. The caps of one family of pair caps are p V(3j + 35) + q U(j), with p = 1 - cos θ and q = cos θ - cos 2θ, for all residues j. Sum G over j. The other terms are cos and sin of 2, 4 or 6 times the angle of j plus a constant, and their sum is 0. So p² (G00 + G11)/2 + q² (G22 + G33)/2 + ((p + q) cos θ)² G44 = 0.
5. With c = cos θ the three equations give (1 - c)² (1 + c) (2c + 1) (2c² - 1) G44 = 0. For n ≥ 55 we have 9/10 < c < 1, so G44 = 0. This is a contradiction.

=== STATEMENTS AND FIDELITY
An auxiliary module: the statements are steps of the proof of Theorem 5.7 (b). They were not read by an independent reader.
* Has.not_inscribed : if m ≥ 1, n ≥ 55 and the points w have the forced vectors, then no z in ℝ^d and no real R satisfy |w_i - z|² = R for all i. The statement is about all points w i, so it is about each polytope with these vertices.
-/

open Module

namespace CountingPolytopes.NotInscribed
open PT4.Cap PT4.Dim CountingPolytopes.LargeFields

theorem shift {n : ℕ} [NeZero n] (f : ZMod n → ℝ) : ∑ j, f (j + 1) = ∑ j, f j := Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl

/-- sums over a full turn -/
theorem turn {n : ℕ} [NeZero n] (k : ℕ) (hk0 : 0 < k) (hk : k < n) (A : ℝ) : ∑ j : ZMod n, Real.cos (k * ang j + A) = 0 ∧ ∑ j : ZMod n, Real.sin (k * ang j + A) = 0 := by
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ j : ZMod n, Real.cos (k * ang j + A) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = ∑ j : ZMod n, Real.sin (k * ang j + A) := ⟨_, rfl⟩
  have st : ∀ j : ZMod n, ∃ m : ℤ, (k : ℝ) * ang (j + 1) + A = (k * ang j + A) + k * th n + m * (2 * Real.pi) := fun j => by
    obtain ⟨m, hm⟩ := Level.ang_int ((j.val : ℤ) + 1) (j + 1) (by push_cast; rw [ZMod.natCast_zmod_val])
    refine ⟨k * m, ?_⟩
    rw [hm]; unfold ang; push_cast; ring
  have e1 : T = Real.cos (k * th n) * T - Real.sin (k * th n) * U := by
    rw [hU, Finset.mul_sum, hT, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [← shift (fun j : ZMod n => Real.cos (k * ang j + A))]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨m, hm⟩ := st j
    beta_reduce
    rw [hm, Real.cos_add_int_mul_two_pi, Real.cos_add]; ring
  have e2 : U = Real.sin (k * th n) * T + Real.cos (k * th n) * U := by
    rw [hT, hU, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [← shift (fun j : ZMod n => Real.sin (k * ang j + A))]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨m, hm⟩ := st j
    beta_reduce
    rw [hm, Real.sin_add_int_mul_two_pi, Real.sin_add]; ring
  have hc : Real.cos (k * th n) ≠ 1 := by
    intro h
    have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have k0 : (0 : ℝ) < k := by exact_mod_cast hk0
    have h1 : (k : ℝ) * th n = 2 * Real.pi * (k / n) := by unfold th; ring
    have h2 : (k : ℝ) / n < 1 := by rw [div_lt_one n0]; exact_mod_cast hk
    have h3 : (0 : ℝ) < k / n := div_pos k0 n0
    have hp := Real.pi_pos
    have := (Real.cos_eq_one_iff_of_lt_of_lt (x := k * th n) (by rw [h1]; nlinarith) (by rw [h1]; nlinarith)).1 h
    rw [h1] at this
    have : (0 : ℝ) < 2 * Real.pi * (k / n) := by positivity
    linarith
  have e := Real.sin_sq_add_cos_sq (k * th n)
  have f : (1 - Real.cos (k * th n)) ≠ 0 := fun h => hc (by linarith)
  have g1 : (1 - Real.cos (k * th n)) * T = 0 := by
    have : 2 * ((1 - Real.cos (k * th n)) * T) = 0 := by linear_combination (1 - Real.cos (k * th n)) * e1 - Real.sin (k * th n) * e2 - T * e
    linarith
  have g2 : (1 - Real.cos (k * th n)) * U = 0 := by
    have : 2 * ((1 - Real.cos (k * th n)) * U) = 0 := by linear_combination (1 - Real.cos (k * th n)) * e2 + Real.sin (k * th n) * e1 - U * e
    linarith
  exact ⟨hT ▸ (mul_eq_zero.1 g1).resolve_left f, hU ▸ (mul_eq_zero.1 g2).resolve_left f⟩

/-- the homogeneous equation of a sphere -/
def qs {d : ℕ} (z : Fin d → ℝ) (R : ℝ) (x : ℝ × (Fin d → ℝ)) : ℝ := ∑ j, (x.2 j - x.1 * z j) ^ 2 - R * x.1 ^ 2

theorem qs_smul {d : ℕ} (z : Fin d → ℝ) (R c : ℝ) (x : ℝ × (Fin d → ℝ)) : qs z R (c • x) = c ^ 2 * qs z R x := by
  simp only [qs, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · ring

/-- the equation of a sphere on a space of five coordinates is a quadratic form -/
theorem gram {d : ℕ} (z : Fin d → ℝ) (R : ℝ) (Φ : (Fin 5 → ℝ) →ₗ[ℝ] ℝ × (Fin d → ℝ)) : ∃ G : Fin 5 → Fin 5 → ℝ, ∀ x, qs z R (Φ x) = ∑ a, ∑ b, x a * x b * G a b := by
  let e : Fin 5 → Fin 5 → ℝ := fun i j => if i = j then 1 else 0
  have h1 : ∀ x, (Φ x).1 = ∑ a, x a * (Φ (e a)).1 := fun x => by
    have := LinearMap.pi_apply_eq_sum_univ ((LinearMap.fst ℝ ℝ (Fin d → ℝ)).comp Φ) x
    simpa using this
  have h2 : ∀ x j, (Φ x).2 j = ∑ a, x a * (Φ (e a)).2 j := fun x j => by
    have := LinearMap.pi_apply_eq_sum_univ ((LinearMap.proj j).comp ((LinearMap.snd ℝ ℝ (Fin d → ℝ)).comp Φ)) x
    simpa using this
  refine ⟨fun a b => ∑ j, ((Φ (e a)).2 j - (Φ (e a)).1 * z j) * ((Φ (e b)).2 j - (Φ (e b)).1 * z j) - R * ((Φ (e a)).1 * (Φ (e b)).1), fun x => ?_⟩
  have h3 : ∀ j, (Φ x).2 j - (Φ x).1 * z j = ∑ a, x a * ((Φ (e a)).2 j - (Φ (e a)).1 * z j) := fun j => by
    rw [h1, h2, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  refine Eq.trans ?_ (((Finset.sum_congr rfl fun a _ => (Finset.sum_congr rfl fun b _ => mul_sub _ _ _).trans (Finset.sum_sub_distrib _ _)).trans (Finset.sum_sub_distrib _ _)).symm)
  rw [qs]
  congr 1
  · have : ∀ j, ((Φ x).2 j - (Φ x).1 * z j) ^ 2 = ∑ a, ∑ b, x a * x b * (((Φ (e a)).2 j - (Φ (e a)).1 * z j) * ((Φ (e b)).2 j - (Φ (e b)).1 * z j)) := fun j => by
      rw [h3, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
  · rw [h1, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring

/-- a positive combination of points of a sphere that are not all equal is inside the sphere -/
theorem inside {ι : Type} [Fintype ι] {d : ℕ} (z : Fin d → ℝ) (R : ℝ) (w : ι → Fin d → ℝ) (hw : ∀ i, ∑ j, (w i j - z j) ^ 2 = R) (s : ι → ℝ) (hs : ∀ i, 0 < s i)
    (i0 i1 : ι) (h : w i0 ≠ w i1) : qs z R (∑ i, s i • ((1, w i) : ℝ × (Fin d → ℝ))) < 0 := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, s i := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; exact Finset.sum_pos (fun i _ => hs i) ⟨i0, Finset.mem_univ _⟩
  let Z : Fin d → ℝ := fun j => ∑ i, s i * (w i j - z j)
  have e0 : qs z R (∑ i, s i • ((1, w i) : ℝ × (Fin d → ℝ))) = ∑ j, Z j ^ 2 - R * S ^ 2 := by
    have a1 : (∑ i, s i • ((1, w i) : ℝ × (Fin d → ℝ))).1 = S := by rw [hS]; simp [Prod.fst_sum]
    have a2 : ∀ j, (∑ i, s i • ((1, w i) : ℝ × (Fin d → ℝ))).2 j = ∑ i, s i * w i j := fun j => by simp [Prod.snd_sum, Finset.sum_apply]
    rw [qs, a1]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [a2, hS, Finset.sum_mul, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have key : ∑ i, s i * ∑ j, (S * (w i j - z j) - Z j) ^ 2 = S * (R * S ^ 2 - ∑ j, Z j ^ 2) := by
    have a1 : ∀ i, ∑ j, (S * (w i j - z j) - Z j) ^ 2 = S ^ 2 * R - 2 * S * ∑ j, (w i j - z j) * Z j + ∑ j, Z j ^ 2 := fun i => by
      rw [← hw i, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have a2 : ∑ i, s i * ∑ j, (w i j - z j) * Z j = ∑ j, Z j ^ 2 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sq]
      show _ = (∑ i, s i * (w i j - z j)) * Z j
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    calc ∑ i, s i * ∑ j, (S * (w i j - z j) - Z j) ^ 2 = ∑ i, (s i * (S ^ 2 * R + ∑ j, Z j ^ 2) - 2 * S * (s i * ∑ j, (w i j - z j) * Z j)) :=
          Finset.sum_congr rfl fun i _ => by rw [a1]; ring
      _ = S * (S ^ 2 * R + ∑ j, Z j ^ 2) - 2 * S * ∑ j, Z j ^ 2 := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, a2, ← hS]
      _ = _ := by ring
  have pos : 0 < ∑ i, s i * ∑ j, (S * (w i j - z j) - Z j) ^ 2 := by
    have nn : ∀ i, 0 ≤ s i * ∑ j, (S * (w i j - z j) - Z j) ^ 2 := fun i => mul_nonneg (hs i).le (Finset.sum_nonneg fun j _ => sq_nonneg _)
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => nn i) fun h0 => h ?_
    have a := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => nn i).1 h0.symm
    have b : ∀ i j, S * (w i j - z j) = Z j := fun i j => by
      have h1 := (mul_eq_zero.1 (a i (Finset.mem_univ _))).resolve_left (hs i).ne'
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h1 j (Finset.mem_univ _)
      exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h2)
    funext j
    have := (b i0 j).trans (b i1 j).symm
    have := mul_left_cancel₀ hS0.ne' this
    linarith
  rw [key] at pos
  have := (mul_pos_iff_of_pos_left hS0).1 pos
  rw [e0]; linarith

variable {m n : ℕ}

/-- **No inscribed realization.** A configuration that contains the forced vectors does not lie on a sphere. -/
theorem Has.not_inscribed (hm : 1 ≤ m) (hn : 55 ≤ n) {κ : Type} {d : ℕ} {w : κ → Fin d → ℝ} (h : Has m n w) (z : Fin d → ℝ) (R : ℝ) : ¬ ∀ i, ∑ j, (w i j - z j) ^ 2 = R := by
  intro hw
  have : NeZero n := ⟨by omega⟩
  obtain ⟨y, Θ, s, inj, hs⟩ := h
  have hq : ∀ i, qs z R (1, w i) = 0 := fun i => by simp only [qs, one_mul, one_pow, mul_one]; rw [hw i, sub_self]
  have hb : ∀ a, qs z R (Θ (bs a)) = 0 := fun a => by rw [(hs a).2, qs_smul, hq, mul_zero]
  let l : Fin m := ⟨0, hm⟩
  obtain ⟨G, hG⟩ := gram z R (Θ.comp (emb l))
  obtain ⟨t1, t2⟩ := Cnt.th_bd (n := n) (by omega)
  have hp := Real.pi_gt_three
  have hh : 0 < Real.cos (th n / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  -- the centre is inside
  have cen : G 4 4 < 0 := by
    have e1 : qs z R (Θ (emb l ![0, 0, 0, 0, 1])) = G 4 4 := by
      have := hG ![0, 0, 0, 0, 1]
      simp [Fin.sum_univ_five] at this
      exact this
    have e2 : ∑ j : ZMod n, (VE j : E5) = ((n : ℝ) * Real.cos (th n / 2)) • ![0, 0, 0, 0, 1] := by
      obtain ⟨a1, a2⟩ := turn (n := n) 1 one_pos (by omega) (th n / 2)
      simp only [Nat.cast_one, one_mul] at a1 a2
      funext i
      rw [Finset.sum_apply]
      fin_cases i
      · simpa [VE] using a1
      · simpa [VE] using a2
      · simp [VE]
      · simp [VE]
      · simp [VE, ZMod.card]
    have e3 : Θ (emb l (∑ j : ZMod n, (VE j : E5))) = ∑ j : ZMod n, s (.inl (0, j)) • ((1, w (y (.inl (0, j)))) : ℝ × (Fin d → ℝ)) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [emb_VE]; exact (hs (.inl (0, j))).2
    have ne : w (y (.inl (0, ((0 : ℕ) : ZMod n)))) ≠ w (y (.inl (0, ((1 : ℕ) : ZMod n)))) := by
      intro e
      have h0 := hs (.inl (0, ((0 : ℕ) : ZMod n)))
      have h1 := hs (.inl (0, ((1 : ℕ) : ZMod n)))
      have : Θ (s (.inl (0, ((1 : ℕ) : ZMod n))) • pv 0 ((0 : ℕ) : ZMod n) + (-s (.inl (0, ((0 : ℕ) : ZMod n)))) • pv 0 ((0 + 1 : ℕ) : ZMod n) + (0 : ℝ) • pv 0 ((0 + 2 : ℕ) : ZMod n)) = Θ 0 := by
        rw [map_add, map_add, map_smul, map_smul, map_smul, map_zero, zero_smul, add_zero]
        have a0 : Θ (pv 0 ((0 : ℕ) : ZMod n)) = _ := h0.2
        have a1 : Θ (pv 0 ((0 + 1 : ℕ) : ZMod n)) = _ := h1.2
        rw [a0, a1, e, smul_smul, smul_smul, ← add_smul]
        rw [show s (.inl (0, ((1 : ℕ) : ZMod n))) * s (.inl (0, ((0 : ℕ) : ZMod n))) + -s (.inl (0, ((0 : ℕ) : ZMod n))) * s (.inl (0, ((1 : ℕ) : ZMod n))) = 0 by ring, zero_smul]
      exact h1.1.ne' (indep (m := m) (by omega) 0 0 (by omega) _ _ _ (inj this)).1
    have e4 := inside z R (fun j : ZMod n => w (y (.inl (0, j)))) (fun j => hw _) (fun j => s (.inl (0, j))) (fun j => (hs _).1) _ _ ne
    rw [← e3, e2, map_smul, map_smul, qs_smul, e1] at e4
    have : 0 < ((n : ℝ) * Real.cos (th n / 2)) ^ 2 := by positivity
    by_contra hc
    exact absurd (mul_nonneg this.le (not_lt.1 hc)) (not_le.2 e4)
  have avg : ∀ K : ℝ, ∑ _j : ZMod n, K = 0 → K = 0 := fun K h => by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left n0
  have T := fun k h0 h1 A => turn (n := n) k h0 h1 A
  -- the first polygon
  have E1 : (G 0 0 + G 1 1) / 2 + Real.cos (th n / 2) ^ 2 * G 4 4 = 0 := by
    apply avg
    have e : ∀ j : ZMod n, (G 0 0 + G 1 1) / 2 + Real.cos (th n / 2) ^ 2 * G 4 4 = - ((G 0 0 - G 1 1) / 2 * Real.cos ((2 : ℕ) * ang j + th n) + (G 0 1 + G 1 0) / 2 * Real.sin ((2 : ℕ) * ang j + th n)
        + (G 0 4 + G 4 0) * Real.cos (th n / 2) * Real.cos ((1 : ℕ) * ang j + th n / 2) + (G 1 4 + G 4 1) * Real.cos (th n / 2) * Real.sin ((1 : ℕ) * ang j + th n / 2)) := fun j => by
      have h1 := hG (VE j)
      rw [show (Θ.comp (emb l)) (VE j) = Θ (bs (.inl (0, j))) by rw [LinearMap.comp_apply, emb_VE]; rfl, hb] at h1
      simp only [Fin.sum_univ_five, VE, Matrix.cons_val] at h1
      rw [show ((2 : ℕ) : ℝ) * ang j + th n = 2 * (ang j + th n / 2) by push_cast; ring, show ((1 : ℕ) : ℝ) * ang j + th n / 2 = ang j + th n / 2 by push_cast; ring, Real.cos_two_mul, Real.sin_two_mul]
      have e := Real.sin_sq_add_cos_sq (ang j + th n / 2)
      linear_combination -h1 - G 1 1 * e
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      (T 2 (by norm_num) (by omega) _).1, (T 2 (by norm_num) (by omega) _).2, (T 1 (by norm_num) (by omega) _).1, (T 1 (by norm_num) (by omega) _).2]
    ring
  -- the second polygon
  have E2 : (G 2 2 + G 3 3) / 2 + Real.cos (th n / 2) ^ 2 * G 4 4 = 0 := by
    apply avg
    have e : ∀ j : ZMod n, (G 2 2 + G 3 3) / 2 + Real.cos (th n / 2) ^ 2 * G 4 4 = - ((G 2 2 - G 3 3) / 2 * Real.cos ((2 : ℕ) * ang j + th n) + (G 2 3 + G 3 2) / 2 * Real.sin ((2 : ℕ) * ang j + th n)
        + (G 2 4 + G 4 2) * Real.cos (th n / 2) * Real.cos ((1 : ℕ) * ang j + th n / 2) + (G 3 4 + G 4 3) * Real.cos (th n / 2) * Real.sin ((1 : ℕ) * ang j + th n / 2)) := fun j => by
      have h1 := hG (UE j)
      rw [show (Θ.comp (emb l)) (UE j) = Θ (bs (.inl (l.succ, j))) by rw [LinearMap.comp_apply, emb_UE]; rfl, hb] at h1
      simp only [Fin.sum_univ_five, UE, Matrix.cons_val] at h1
      rw [show ((2 : ℕ) : ℝ) * ang j + th n = 2 * (ang j + th n / 2) by push_cast; ring, show ((1 : ℕ) : ℝ) * ang j + th n / 2 = ang j + th n / 2 by push_cast; ring, Real.cos_two_mul, Real.sin_two_mul]
      have e := Real.sin_sq_add_cos_sq (ang j + th n / 2)
      linear_combination -h1 - G 3 3 * e
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      (T 2 (by norm_num) (by omega) _).1, (T 2 (by norm_num) (by omega) _).2, (T 1 (by norm_num) (by omega) _).1, (T 1 (by norm_num) (by omega) _).2]
    ring
  -- the caps of the family X
  have E3 : p n ^ 2 * (G 0 0 + G 1 1) / 2 + q n ^ 2 * (G 2 2 + G 3 3) / 2 + ((p n + q n) * Real.cos (th n)) ^ 2 * G 4 4 = 0 := by
    apply avg
    have e : ∀ j : ZMod n, p n ^ 2 * (G 0 0 + G 1 1) / 2 + q n ^ 2 * (G 2 2 + G 3 3) / 2 + ((p n + q n) * Real.cos (th n)) ^ 2 * G 4 4 =
        - (p n ^ 2 * (G 0 0 - G 1 1) / 2 * Real.cos ((6 : ℕ) * ang j + 70 * th n) + p n ^ 2 * (G 0 1 + G 1 0) / 2 * Real.sin ((6 : ℕ) * ang j + 70 * th n)
        + q n ^ 2 * (G 2 2 - G 3 3) / 2 * Real.cos ((2 : ℕ) * ang j + 0) + q n ^ 2 * (G 2 3 + G 3 2) / 2 * Real.sin ((2 : ℕ) * ang j + 0)
        + p n * q n * ((G 0 2 + G 2 0) - (G 1 3 + G 3 1)) / 2 * Real.cos ((4 : ℕ) * ang j + 35 * th n) + p n * q n * ((G 0 2 + G 2 0) + (G 1 3 + G 3 1)) / 2 * Real.cos ((2 : ℕ) * ang j + 35 * th n)
        + p n * q n * ((G 0 3 + G 3 0) + (G 1 2 + G 2 1)) / 2 * Real.sin ((4 : ℕ) * ang j + 35 * th n) + p n * q n * ((G 1 2 + G 2 1) - (G 0 3 + G 3 0)) / 2 * Real.sin ((2 : ℕ) * ang j + 35 * th n)
        + p n * ((p n + q n) * Real.cos (th n)) * (G 0 4 + G 4 0) * Real.cos ((3 : ℕ) * ang j + 35 * th n) + p n * ((p n + q n) * Real.cos (th n)) * (G 1 4 + G 4 1) * Real.sin ((3 : ℕ) * ang j + 35 * th n)
        + q n * ((p n + q n) * Real.cos (th n)) * (G 2 4 + G 4 2) * Real.cos ((1 : ℕ) * ang j + 0) + q n * ((p n + q n) * Real.cos (th n)) * (G 3 4 + G 4 3) * Real.sin ((1 : ℕ) * ang j + 0)) := fun j => by
      have h1 := hG (p n • VC (3 * j + 35) + q n • UC j)
      have h0 : (Θ.comp (emb l)) (p n • VC (3 * j + 35) + q n • UC j) = Θ (bs (.inr (l, (6, j)))) := by
        show Θ (emb l _) = Θ (emb l _)
        congr 2
      rw [h0, hb] at h1
      obtain ⟨r, hr⟩ := Level.ang_int (3 * (j.val : ℤ) + 35) (3 * j + 35) (by push_cast; rw [ZMod.natCast_zmod_val])
      have hr' : ang (3 * j + 35) = (3 * ang j + 35 * th n) + r * (2 * Real.pi) := by rw [hr]; unfold ang; push_cast; ring
      simp only [Fin.sum_univ_five, VC, UC, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, mul_zero, add_zero, zero_add] at h1
      rw [hr', Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi] at h1
      obtain ⟨α, hα⟩ : ∃ α, α = 3 * ang j + 35 * th n := ⟨_, rfl⟩
      obtain ⟨β, hβ⟩ : ∃ β, β = ang j := ⟨_, rfl⟩
      rw [show ((6 : ℕ) : ℝ) * ang j + 70 * th n = 2 * α by rw [hα]; push_cast; ring, show ((2 : ℕ) : ℝ) * ang j + 0 = 2 * β by rw [hβ]; push_cast; ring,
        show ((4 : ℕ) : ℝ) * ang j + 35 * th n = α + β by rw [hα, hβ]; push_cast; ring, show ((2 : ℕ) : ℝ) * ang j + 35 * th n = α - β by rw [hα, hβ]; push_cast; ring,
        show ((3 : ℕ) : ℝ) * ang j + 35 * th n = α by rw [hα]; push_cast; ring, show ((1 : ℕ) : ℝ) * ang j + 0 = β by rw [hβ]; push_cast; ring,
        Real.cos_two_mul, Real.sin_two_mul, Real.cos_two_mul, Real.sin_two_mul, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
      rw [← hα, ← hβ] at h1
      have ea := Real.sin_sq_add_cos_sq α
      have eb := Real.sin_sq_add_cos_sq β
      linear_combination -h1 - p n ^ 2 * G 1 1 * ea - q n ^ 2 * G 3 3 * eb
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_neg_distrib]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [(T 6 (by norm_num) (by omega) _).1, (T 6 (by norm_num) (by omega) _).2, (T 2 (by norm_num) (by omega) _).1, (T 2 (by norm_num) (by omega) _).2, (T 4 (by norm_num) (by omega) _).1,
      (T 4 (by norm_num) (by omega) _).2, (T 2 (by norm_num) (by omega) _).1, (T 2 (by norm_num) (by omega) _).2, (T 3 (by norm_num) (by omega) _).1, (T 3 (by norm_num) (by omega) _).2,
      (T 1 (by norm_num) (by omega) _).1, (T 1 (by norm_num) (by omega) _).2]
    ring
  -- the contradiction
  obtain ⟨c, hc⟩ : ∃ c, c = Real.cos (th n) := ⟨_, rfl⟩
  have H2 : Real.cos (th n / 2) ^ 2 = (1 + c) / 2 := by rw [Real.cos_sq, hc]; ring_nf
  have hpc : p n = 1 - c := by rw [p, hc]
  have hqc : q n = (1 - c) * (1 + 2 * c) := by rw [q, Real.cos_two_mul, hc]; ring
  have c1 : c < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith : th n ≤ Real.pi) t1
    rwa [Real.cos_zero, ← hc] at this
  have c2 : 9 / 10 < c := by
    have a := Real.one_sub_sq_div_two_le_cos (x := th n)
    have b : th n ≤ 1 / 5 := by
      unfold th
      have : (55 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_le_iff₀ (by linarith)]
      have := Real.pi_lt_d2
      linarith
    rw [← hc] at a
    nlinarith
  rw [H2] at E1 E2
  rw [hpc, hqc, ← hc] at E3
  have fin : ((1 - c) ^ 2 * (1 + c) * (2 * c + 1) * (2 * c ^ 2 - 1)) * G 4 4 = 0 := by
    linear_combination E3 - (1 - c) ^ 2 * E1 - ((1 - c) * (1 + 2 * c)) ^ 2 * E2
  have h1 : 0 < 1 - c := by linarith
  have h2 : 0 < 1 + c := by linarith
  have h3 : 0 < 2 * c + 1 := by linarith
  have h4 : 0 < 2 * c ^ 2 - 1 := by nlinarith
  exact cen.ne ((mul_eq_zero.1 fin).resolve_left (by positivity))

end CountingPolytopes.NotInscribed

#print axioms CountingPolytopes.NotInscribed.Has.not_inscribed
