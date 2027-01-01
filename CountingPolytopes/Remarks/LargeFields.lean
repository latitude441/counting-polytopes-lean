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

The field of a realization contains cos (2π/n)

=== HAND PROOF
1. Let v be projectively unique with the forced vectors, and let w be a combinatorially equivalent polytope. The projective map from v to w is a linear isomorphism of ℝ × ℝ^d with positive factors at the vertices. So w has the forced vectors too (`Has.transport`).
2. Let P_0, P_1, P_2, P_3 be consecutive vertices of a regular n-gon in homogeneous coordinates, and λ = 1 + 2 cos (2π/n). Then P_0 - λ P_1 + λ P_2 - P_3 = 0, and this is the only relation up to a factor (`four`, `indep`).
3. Let (1, w_i) = s_i⁻¹ Θ P_i be over the subfield L. The relation gives Σ c_i s_i (1, w_i) = 0 with c = (1, -λ, λ, -1). It is unique up to a factor, so the ratios of the coefficients c_i s_i are in L (`ratio_mem`). From P_0, ..., P_3 we get λ s_1/s_0 and λ s_2/s_0 in L, so s_2/s_1 is in L. From P_1, ..., P_4 we get λ s_2/s_1 in L. So λ is in L, and cos (2π/n) is in L (`Has.cos_mem`).
4. For a prime n the number exp (2πi/n) has degree n - 1 over ℚ, and it is a root of a quadratic polynomial over ℚ(cos (2π/n)). So a real number field with cos (2π/n) has degree at least (n - 1)/2 (`degree_ge`).

=== STATEMENTS AND FIDELITY
An auxiliary module: the statements are steps of the proof of Theorem 5.7 (a). They were not read by an independent reader.
* Has.transport : if v is projectively unique and has the forced vectors, then each polytope w that is combinatorially equivalent to v has them.
* Has.cos_mem : if n ≥ 7 and w has the forced vectors and all coordinates of the points w i are in the subfield L of ℝ, then cos (2π/n) is in L.
* degree_ge : for a prime n and a number field L ⊂ ℝ with cos (2π/n) in L, n ≤ 2 [L : ℚ] + 1.
-/

open Module

namespace CountingPolytopes.LargeFields
open PT4.Cap PT4.Dim

/-! ## 1. The forced vectors pass to every realization -/

/-- the forced vectors pass to every combinatorially equivalent polytope -/
theorem Has.transport {m n N d : ℕ} {v : Fin N → Fin d → ℝ} (h : Has m n v) (hu : PU6.ProjectivelyUnique v) {κ : Type} [Fintype κ] {w : κ → Fin d → ℝ}
    (hw : PU6.IsPolytope w) (e : PU6.CombEquiv v w) : Has m n w := by
  obtain ⟨σ, hσ⟩ := e
  obtain ⟨g, k, hg⟩ := hu κ w hw σ hσ
  obtain ⟨y, Θ, s, h1, h2⟩ := h
  refine ⟨fun a => σ (y a), g.toLinearMap.comp Θ, fun a => s a * k (y a), g.injective.comp h1, fun a => ⟨mul_pos (h2 a).1 (hg _).1, ?_⟩⟩
  show g (Θ (bs a)) = _
  rw [(h2 a).2, map_smul, (hg _).2, smul_smul]

/-! ## 2. The field -/

/-- the coefficients of a relation that is unique up to a factor lie in the field of the coordinates -/
theorem ratio_mem (L : Subfield ℝ) {κ : Type} (y : Fin 4 → κ → ℝ) (hy : ∀ i j, y i j ∈ L) (a : Fin 4 → ℝ) (h : ∀ j, ∑ i, a i * y i j = 0) (a0 : a 0 ≠ 0)
    (uniq : ∀ b : Fin 4 → ℝ, (∀ j, ∑ i, b i * y i j = 0) → b 0 = 0 → ∀ i, b i = 0) (i : Fin 4) : a i / a 0 ∈ L := by
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap L ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap L ℝ).injective)
  have φ1 : φ 1 = 1 := by have := LinearMap.congr_fun hφ 1; simpa using this
  have key := uniq (fun i => (φ (a i / a 0) : ℝ) - a i / a 0) (fun j => by
    have e : ∑ i, (φ (a i / a 0) : ℝ) * y i j = 0 := by
      have e1 : ∀ i, φ (a i / a 0) * ⟨y i j, hy i j⟩ = φ (a i / a 0 * y i j) := fun i => by
        have := φ.map_smul ⟨y i j, hy i j⟩ (a i / a 0)
        rw [smul_eq_mul, mul_comm] at this
        rw [← this]; congr 1; exact mul_comm _ _
      have e2 : ∑ i, φ (a i / a 0) * ⟨y i j, hy i j⟩ = 0 := by
        rw [Finset.sum_congr rfl fun i _ => e1 i, ← map_sum]
        have : ∑ i, a i / a 0 * y i j = 0 := by
          rw [← zero_div (a 0), ← h j, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [this, map_zero]
      have := congrArg (Subtype.val) e2
      simpa using this
    have e' : ∑ i, a i / a 0 * y i j = 0 := by
      rw [← zero_div (a 0), ← h j, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [sub_mul, Finset.sum_sub_distrib, e, e', sub_zero]) (by simp [div_self a0, φ1]) i
  have : a i / a 0 = φ (a i / a 0) := by linarith
  rw [this]; exact (φ _).2

section
variable {m n : ℕ}

/-- three consecutive vertices of a polygon are independent -/
theorem indep (hn : 7 ≤ n) (l : Fin (m + 1)) (k : ℕ) (hk : k + 2 < n) (a b c : ℝ)
    (h : a • (pv l ((k : ℕ) : ZMod n) : Sp (m + 1)) + b • pv l ((k + 1 : ℕ) : ZMod n) + c • pv l ((k + 2 : ℕ) : ZMod n) = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨t1, t2⟩ := Cnt.th_bd hn
  have hp := Real.pi_gt_three
  have hh : 0 < Real.cos (th n / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 < Real.sin (th n) := Real.sin_pos_of_pos_of_lt_pi t1 (by linarith)
  have hc : Real.cos (th n) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith : th n ≤ Real.pi) t1
    rwa [Real.cos_zero] at this
  have h0 := congrFun (congrFun (congrArg Prod.fst h) l) 0
  have h1 := congrFun (congrFun (congrArg Prod.fst h) l) 1
  have h2 := congrArg Prod.snd h
  simp only [pv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at h0 h1 h2
  rw [Cnt.ang_small k (by omega), Cnt.ang_small (k + 1) (by omega), Cnt.ang_small (k + 2) hk] at h0 h1
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = ((k : ℝ) + 1) * th n + th n / 2 := ⟨_, rfl⟩
  have a0 : (k : ℝ) * th n + th n / 2 = φ - th n := by rw [hφ]; ring
  have a1 : ((k + 1 : ℕ) : ℝ) * th n + th n / 2 = φ := by rw [hφ]; push_cast; ring
  have a2 : ((k + 2 : ℕ) : ℝ) * th n + th n / 2 = φ + th n := by rw [hφ]; push_cast; ring
  rw [a0, a1, a2] at h0 h1
  rw [Real.cos_sub, Real.cos_add] at h0
  rw [Real.sin_sub, Real.sin_add] at h1
  have e := Real.sin_sq_add_cos_sq φ
  have g2 : a + b + c = 0 := by
    have : (a + b + c) * Real.cos (th n / 2) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hh.ne'
  have g0 : (a + c) * Real.cos (th n) + b = 0 := by linear_combination Real.cos φ * h0 + Real.sin φ * h1 - ((a + c) * Real.cos (th n) + b) * e
  have g1 : a - c = 0 := by
    have : (a - c) * Real.sin (th n) = 0 := by linear_combination Real.sin φ * h0 - Real.cos φ * h1 - (a - c) * Real.sin (th n) * e
    exact (mul_eq_zero.1 this).resolve_right hs.ne'
  have g3 : a + c = 0 := by
    have : (a + c) * (1 - Real.cos (th n)) = 0 := by linear_combination g2 - g0
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- the relation of four consecutive vertices of a polygon -/
theorem four (l : Fin (m + 1)) (k : ℕ) (hk : k + 3 < n) :
    (pv l ((k : ℕ) : ZMod n) : Sp (m + 1)) - pv l ((k + 3 : ℕ) : ZMod n) = (1 + 2 * Real.cos (th n)) • (pv l ((k + 1 : ℕ) : ZMod n) - pv l ((k + 2 : ℕ) : ZMod n)) := by
  simp only [pv]
  rw [Cnt.ang_small k (by omega), Cnt.ang_small (k + 1) (by omega), Cnt.ang_small (k + 2) (by omega), Cnt.ang_small (k + 3) hk]
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = ((k : ℝ) + 1) * th n + th n := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = th n / 2 := ⟨_, rfl⟩
  have a0 : (k : ℝ) * th n + th n / 2 = φ - 3 * x := by rw [hφ, hx]; ring
  have a1 : ((k + 1 : ℕ) : ℝ) * th n + th n / 2 = φ - x := by rw [hφ, hx]; push_cast; ring
  have a2 : ((k + 2 : ℕ) : ℝ) * th n + th n / 2 = φ + x := by rw [hφ, hx]; push_cast; ring
  have a3 : ((k + 3 : ℕ) : ℝ) * th n + th n / 2 = φ + 3 * x := by rw [hφ, hx]; push_cast; ring
  have ht : th n = 2 * x := by rw [hx]; ring
  rw [a0, a1, a2, a3, ht]
  have e := Real.sin_sq_add_cos_sq x
  refine Prod.ext (funext fun i => ?_) (by simp)
  by_cases hi : i = l
  · subst hi
    funext j
    fin_cases j
    · simp only [Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero]
      rw [Real.cos_sub, Real.cos_add, Real.cos_sub, Real.cos_add, Real.sin_three_mul, Real.cos_two_mul]
      linear_combination (-8 * Real.sin φ * Real.sin x) * e
    · simp only [Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [Real.sin_sub, Real.sin_add, Real.sin_sub, Real.sin_add, Real.sin_three_mul, Real.cos_two_mul]
      linear_combination (8 * Real.cos φ * Real.sin x) * e
  · simp [Pi.single_eq_of_ne hi]

/-- **The field of a realization.** If all coordinates of the configuration lie in the subfield `L` of `ℝ`, then `cos (2 π / n)` lies in `L`. -/
theorem Has.cos_mem (hn : 7 ≤ n) {κ : Type} {d : ℕ} {w : κ → Fin d → ℝ} (h : Has m n w) (L : Subfield ℝ) (hw : ∀ i j, w i j ∈ L) : Real.cos (2 * Real.pi / n) ∈ L := by
  obtain ⟨y, Θ, s, inj, hs⟩ := h
  obtain ⟨t1, t2⟩ := Cnt.th_bd hn
  have hp := Real.pi_gt_three
  have hc : 0 < Real.cos (th n) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  obtain ⟨lam, hl⟩ : ∃ lam, lam = 1 + 2 * Real.cos (th n) := ⟨_, rfl⟩
  have l0 : 0 < lam := by rw [hl]; linarith
  -- the vertices of the first polygon
  let P : ℕ → Sp (m + 1) := fun k => pv 0 ((k : ℕ) : ZMod n)
  let S : ℕ → ℝ := fun k => s (.inl (0, ((k : ℕ) : ZMod n)))
  let Y : ℕ → Option (Fin d) → ℝ := fun k j => j.elim 1 (w (y (.inl (0, ((k : ℕ) : ZMod n)))))
  have hS : ∀ k, 0 < S k := fun k => (hs _).1
  have hY : ∀ k j, Y k j ∈ L := by
    rintro k (_ | j)
    · exact L.one_mem
    · exact hw _ _
  -- relations between the points and between the vectors
  have tr : ∀ (k : ℕ) (b : Fin 4 → ℝ), (∀ j, ∑ i : Fin 4, b i * Y (k + i) j = 0) ↔ ∑ i : Fin 4, (b i / S (k + i)) • P (k + i) = 0 := by
    intro k b
    have e : Θ (∑ i : Fin 4, (b i / S (k + i)) • P (k + i)) = (∑ i : Fin 4, b i * Y (k + i) none, fun j => ∑ i : Fin 4, b i * Y (k + i) (some j)) := by
      rw [map_sum]
      have e1 : ∀ i : Fin 4, Θ ((b i / S (k + i)) • P (k + i)) = b i • ((1, w (y (.inl (0, ((k + i : ℕ) : ZMod n))))) : ℝ × (Fin d → ℝ)) := fun i => by
        rw [map_smul, show Θ (P (k + i)) = S (k + i) • ((1, w (y (.inl (0, ((k + i : ℕ) : ZMod n))))) : ℝ × (Fin d → ℝ)) from (hs (.inl (0, ((k + i : ℕ) : ZMod n)))).2, smul_smul,
          div_mul_cancel₀ _ (hS _).ne']
      rw [Finset.sum_congr rfl fun i _ => e1 i]
      refine Prod.ext ?_ (funext fun j => ?_)
      · simp [Prod.fst_sum, Y]
      · simp [Prod.snd_sum, Finset.sum_apply, Y]
    constructor
    · intro h
      apply inj
      rw [e, map_zero, h none]
      exact Prod.ext rfl (funext fun j => h (some j))
    · intro h
      rw [h, map_zero] at e
      rintro (_ | j)
      · exact (congrArg Prod.fst e).symm
      · exact (congrFun (congrArg Prod.snd e) j).symm
  have rel : ∀ k, k + 3 < n → ∀ i : Fin 4, ![S k, -(lam * S (k + 1)), lam * S (k + 2), -S (k + 3)] i / S k ∈ L := by
    intro k hk
    refine ratio_mem L (fun i => Y (k + i)) (fun i => hY _) ![S k, -(lam * S (k + 1)), lam * S (k + 2), -S (k + 3)] ((tr k _).2 ?_) (hS k).ne' fun b hb b0 => ?_
    · have h4 := four (m := m) 0 k hk
      rw [← hl] at h4
      have c0 := (hS k).ne'; have c1 := (hS (k + 1)).ne'; have c2 := (hS (k + 2)).ne'; have c3 := (hS (k + 3)).ne'
      simp only [Fin.sum_univ_four, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero, show ((3 : Fin 4) : ℕ) = 3 from rfl]
      rw [div_self c0, neg_div, mul_div_assoc, div_self c1, mul_div_assoc, div_self c2, neg_div, div_self c3]
      have h5 : P k - P (k + 3) = lam • (P (k + 1) - P (k + 2)) := h4
      have : (1 : ℝ) • P k + (-(lam * 1)) • P (k + 1) + (lam * 1) • P (k + 2) + (-1 : ℝ) • P (k + 3) = (P k - P (k + 3)) - lam • (P (k + 1) - P (k + 2)) := by module
      rw [this, h5, sub_self]
    · have h4 := (tr k b).1 hb
      simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero, show ((3 : Fin 4) : ℕ) = 3 from rfl, b0, zero_div, zero_smul, zero_add] at h4
      obtain ⟨g1, g2, g3⟩ := indep (m := m) hn 0 (k + 1) (by omega) _ _ _ h4
      have z : ∀ {x : ℝ} {k : ℕ}, x / S k = 0 → x = 0 := fun h => (div_eq_zero_iff.1 h).resolve_right (hS _).ne'
      intro i
      fin_cases i
      exacts [b0, z g1, z g2, z g3]
  have r0 := rel 0 (by omega)
  have r1 := rel 1 (by omega)
  have q1 : -(lam * S 1) / S 0 ∈ L := r0 1
  have q2 : lam * S 2 / S 0 ∈ L := r0 2
  have q3 : -(lam * S 2) / S 1 ∈ L := r1 1
  have e : lam = (-(lam * S 1) / S 0) * (-(lam * S 2) / S 1) / (lam * S 2 / S 0) := by
    have c0 := (hS 0).ne'; have c1 := (hS 1).ne'; have c2 := (hS 2).ne'
    field_simp
  have hlam : lam ∈ L := by rw [e]; exact L.div_mem (L.mul_mem q1 q3) q2
  have h2 : (2 : ℝ) ∈ L := ofNat_mem L 2
  have e' : Real.cos (2 * Real.pi / n) = (lam - 1) / 2 := by rw [hl]; show Real.cos (th n) = _; ring
  rw [e']; exact L.div_mem (L.sub_mem hlam L.one_mem) h2

end

/-- the degree of the field: for a prime `n` a number field `L ⊂ ℝ` with `cos (2 π / n) ∈ L` has degree at least `(n - 1) / 2` -/
theorem degree_ge {n : ℕ} (hn : n.Prime) (L : IntermediateField ℚ ℝ) [FiniteDimensional ℚ L] (h : Real.cos (2 * Real.pi / n) ∈ L) : n ≤ 2 * finrank ℚ L + 1 := by
  have n0 : n ≠ 0 := hn.ne_zero
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = Complex.exp (2 * Real.pi * Complex.I / n) := ⟨_, rfl⟩
  have prim : IsPrimitiveRoot ζ n := hζ ▸ Complex.isPrimitiveRoot_exp n n0
  -- the field in ℂ
  let ι : ℝ →ₐ[ℚ] ℂ := (Complex.ofRealAm).restrictScalars ℚ
  let L' : IntermediateField ℚ ℂ := L.map ι
  have fd : FiniteDimensional ℚ L' := (IntermediateField.equivMap L ι).toLinearEquiv.finiteDimensional
  have fr : finrank ℚ L' = finrank ℚ L := ((IntermediateField.equivMap L ι).toLinearEquiv.finrank_eq).symm
  have hc : ((Real.cos (2 * Real.pi / n) : ℝ) : ℂ) ∈ L' := ⟨_, h, rfl⟩
  let c : L' := ⟨_, hc⟩
  have rt : ζ ^ 2 - 2 * ((Real.cos (2 * Real.pi / n) : ℝ) : ℂ) * ζ + 1 = 0 := by
    have e1 : ζ = Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) := by rw [hζ]; congr 1; push_cast; ring
    rw [e1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have e := Real.sin_sq_add_cos_sq (2 * Real.pi / n)
    have e' : ((Real.sin (2 * Real.pi / n) : ℝ) : ℂ) ^ 2 + ((Real.cos (2 * Real.pi / n) : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast e
    linear_combination (((Real.sin (2 * Real.pi / n) : ℝ) : ℂ) ^ 2) * Complex.I_sq - e'
  let p : Polynomial L' := Polynomial.X ^ 2 - Polynomial.C (2 * c) * Polynomial.X + 1
  have pm : p.Monic := by simp only [p]; monicity!
  have pd : p.natDegree = 2 := by simp only [p]; compute_degree!
  have pr : Polynomial.aeval ζ p = 0 := by
    simp only [p, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one]
    rw [map_ofNat]; exact rt
  have int : IsIntegral L' ζ := ⟨p, pm, by rw [← Polynomial.aeval_def]; exact pr⟩
  have d2 : (minpoly L' ζ).natDegree ≤ 2 := pd ▸ Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ pr) pm.ne_zero
  let E := IntermediateField.adjoin L' {ζ}
  have fE : FiniteDimensional L' E := IntermediateField.adjoin.finiteDimensional int
  have rE : finrank L' E ≤ 2 := by rw [IntermediateField.adjoin.finrank int]; exact d2
  have fQ : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ L' E
  have tw : finrank ℚ L' * finrank L' E = finrank ℚ E := Module.finrank_mul_finrank ℚ L' E
  let z : E := ⟨ζ, IntermediateField.mem_adjoin_simple_self L' ζ⟩
  have dz : (minpoly ℚ z).natDegree ≤ finrank ℚ E := minpoly.natDegree_le z
  have ez : minpoly ℚ z = minpoly ℚ ζ := by
    have : ζ = algebraMap E ℂ z := rfl
    rw [this, minpoly.algebraMap_eq (algebraMap E ℂ).injective]
  have cy : (minpoly ℚ ζ).natDegree = n - 1 := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat prim hn.pos, Polynomial.natDegree_cyclotomic, Nat.totient_prime hn]
  rw [ez, cy, ← tw, fr] at dz
  have := Nat.mul_le_mul_left (finrank ℚ L) rE
  omega

end CountingPolytopes.LargeFields

#print axioms CountingPolytopes.LargeFields.Has.cos_mem
#print axioms CountingPolytopes.LargeFields.degree_ge
