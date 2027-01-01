/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.LeastField
public import Library.CompanionPaper.SlackMatrix
public import Library.ComplexSolutions.NotToric

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 5 of "Projective uniqueness and the number of convex polytopes": a projectively unique polytope with a toric slack ideal has rational coordinates

=== HAND PROOF
Let `v` be a projectively unique `d`-polytope with a toric slack ideal. By the library theorem `graph_of_toric` the slack ideal contains the kernel of the map `X_(F,i) ↦ c_i r_F`. Let `s_(F,i) > 0` be the values of the facet forms at the
vectors `x_i = (1, v_i)`, for `i ∉ F`. They are a zero of the slack ideal.
(1) There are positive numbers `C_i, R_F` with `s_(F,i) = C_i R_F`. Let `z` be integers for the pairs `(F,i)` with all row sums and column sums `0`. The binomial `∏ X^(z⁺) - ∏ X^(z⁻)` is in the kernel, so `∑ z log s = 0`. Then this is also true for
rational `z`. So the `ℚ`-linear map `ℚ^pairs → ℝ`, `z ↦ ∑ z log s`, factors through the map to the row sums and column sums, and `ℚ`-linear maps extend from subspaces. The values of the extension at the unit vectors are the numbers `log C_i` and `log R_F`.
(2) The vectors `x'_i = x_i / C_i` and the forms `h'_F = h_F / R_F` have the values `0` (for `i ∈ F`) and `1` (for `i ∉ F`). Select a basis from the `x'_i`. The facet forms separate the points of the space, so there are `d+1` facets for which the 0/1 matrix
of their values at the basis has a determinant that is not `0`. By this matrix, the coordinates of each `x'_i` in the basis are the solution of a linear system with rational coefficients. So they are rational.
(3) In these coordinates take a rational form that is positive at all `x_i`; it is near to the first coordinate. The affine chart of this form gives a polytope with rational coordinates that is a projective image of `v`.

=== FIDELITY
Printed text (after Theorem 5.7): "If N>1/c, then no polytope of these types has rational coordinates, by (a) for L=ℚ. So the slack ideals of these types are not toric, by [GMTW, Corollary 5.1]."
(Section 9): "neither of the two types has a realization with rational coordinates. So the slack ideals of these two types are not toric, by [GMTW, Corollary 5.1]."
Lean: `rational_of_toric` is the implication that both sentences use, for each projectively unique polytope and each dimension: if the slack ideal is toric, then there is a combinatorially equivalent polytope with rational coordinates. `not_toric_of_degree` is the
printed deduction: if each combinatorially equivalent polytope with coordinates in a number field `L` has `c N ≤ [L:ℚ]`, which is part (a) of Theorem 5.7 in its Lean form `count_large_fields`, and `N > 1/c`, then the slack ideal is not toric.
The cited corollary is not a hypothesis. We did not compare the text of [GMTW].
Reader verdicts:
- `CountingPolytopes.ToricRational.not_toric_of_degree`: SAME, after Theorem 5.7, the slack ideals are not toric: Its hypotheses are projective uniqueness, part (a) with the same c, and N > 1/c. The printed sentence on rational coordinates is not a conclusion.
- `CountingPolytopes.ToricRational.rational_of_toric`: WEAKER, Sections 9 and 5, the cited step from a toric slack ideal to rational coordinates: Missing: polytopes that are not projectively unique. It is enough for both uses in the paper. `CountingPolytopes.SlackIdealsNotToric.slack_not_toric` and `CountingPolytopes.LargeFieldTypes.large_field_types` are the two uses.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

open Module MvPolynomial PL.F2 PT4Fin PT4FlagP
open PU6 (IsPolytope IsFace ProjectivelyUnique CombEquiv IsProjIso)

namespace CountingPolytopes.ToricRational

/-! ### 1. Positive factors -/

/-- a function on the pairs that is orthogonal to all integer vectors with row sums and column sums 0 is a sum -/
theorem additive_split {N I J : Type} [Fintype N] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (i : N → I) (j : N → J) (l : N → ℝ)
    (h : ∀ z : N → ℤ, (∀ k, ∑ n, (if i n = k then z n else 0) = 0) → (∀ k, ∑ n, (if j n = k then z n else 0) = 0) → ∑ n, (z n : ℝ) * l n = 0) :
    ∃ (c : I → ℝ) (r : J → ℝ), ∀ n, l n = c (i n) + r (j n) := by
  classical
  let B : (N → ℚ) →ₗ[ℚ] (I ⊕ J → ℚ) := Fintype.linearCombination ℚ fun n => Pi.single (Sum.inl (i n)) 1 + Pi.single (Sum.inr (j n)) 1
  let ψ : (N → ℚ) →ₗ[ℚ] ℝ := Fintype.linearCombination ℚ l
  have Bl : ∀ u k, B u (Sum.inl k) = ∑ n, if i n = k then u n else 0 := fun u k => by
    simp [B, Fintype.linearCombination_apply, Finset.sum_apply, Pi.single_apply, eq_comm]
  have Br : ∀ u k, B u (Sum.inr k) = ∑ n, if j n = k then u n else 0 := fun u k => by
    simp [B, Fintype.linearCombination_apply, Finset.sum_apply, Pi.single_apply, eq_comm]
  have ψv : ∀ u, ψ u = ∑ n, (u n : ℝ) * l n := fun u => by
    simp [ψ, Fintype.linearCombination_apply, Rat.smul_def]
  have ker : ∀ u, B u = 0 → ψ u = 0 := fun u hu => by
    obtain ⟨⟨b, hb⟩, hz⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) u
    choose z hz using hz
    have b0 : (b : ℝ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
    have hz' : ∀ n, (z n : ℚ) = b * u n := fun n => by
      have := hz n
      simpa [Submonoid.smul_def] using this
    have hzR : ∀ n, (z n : ℝ) = b * (u n : ℝ) := fun n => by exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) (hz' n)
    have s := h z (fun k => by
      have e := Bl u k
      rw [hu, Pi.zero_apply] at e
      have : ((∑ n, (if i n = k then z n else 0) : ℤ) : ℚ) = b * ∑ n, if i n = k then u n else 0 := by
        rw [Int.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs
        · exact hz' n
        · simp
      rw [← e, mul_zero] at this
      exact_mod_cast this) (fun k => by
      have e := Br u k
      rw [hu, Pi.zero_apply] at e
      have : ((∑ n, (if j n = k then z n else 0) : ℤ) : ℚ) = b * ∑ n, if j n = k then u n else 0 := by
        rw [Int.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs
        · exact hz' n
        · simp
      rw [← e, mul_zero] at this
      exact_mod_cast this)
    rw [ψv]
    simp only [hzR, mul_assoc] at s
    rw [← Finset.mul_sum] at s
    exact (mul_eq_zero.1 s).resolve_left b0
  obtain ⟨σ, hσ⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  obtain ⟨χ, hχ⟩ := (ψ.comp σ).exists_extend
  have main : ∀ u, χ (B u) = ψ u := fun u => by
    have h1 : χ (B u) = ψ (σ (B.rangeRestrict u)) := LinearMap.congr_fun hχ (B.rangeRestrict u)
    have h2 : B.rangeRestrict (σ (B.rangeRestrict u)) = B.rangeRestrict u := LinearMap.congr_fun hσ _
    have h3 : B (σ (B.rangeRestrict u) - u) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h2
    have h4 := ker _ h3
    rw [map_sub, sub_eq_zero] at h4
    rw [h1, h4]
  refine ⟨fun k => χ (Pi.single (Sum.inl k) 1), fun k => χ (Pi.single (Sum.inr k) 1), fun n => ?_⟩
  have h1 := main (Pi.single n 1)
  rw [show B (Pi.single n 1) = Pi.single (Sum.inl (i n)) 1 + Pi.single (Sum.inr (j n)) 1 by simp [B, Fintype.linearCombination_apply_single],
    show ψ (Pi.single n 1) = l n by simp [ψ, Fintype.linearCombination_apply_single], map_add] at h1
  exact h1.symm

variable {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ}

/-- a product over the pairs, sorted by one of the two labels -/
theorem prod_sort {N K R : Type} [Fintype N] [Fintype K] [DecidableEq K] [CommRing R] (i : N → K) (g : K → R) (e : N → ℕ) :
    ∏ n, g (i n) ^ e n = ∏ k, g k ^ ∑ n, if i n = k then e n else 0 := by
  rw [← Finset.prod_fiberwise Finset.univ i]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Finset.sum_filter, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun n hn => by rw [(Finset.mem_filter.1 hn).2]

theorem sum_split {N : Type} [Fintype N] (p : N → Prop) [DecidablePred p] (z : N → ℤ) (h : ∑ n, (if p n then z n else 0) = 0) :
    (∑ n, if p n then (z n).toNat else 0) = ∑ n, if p n then (-z n).toNat else 0 := by
  have : ((∑ n, if p n then (z n).toNat else 0 : ℕ) : ℤ) - ((∑ n, if p n then (-z n).toNat else 0 : ℕ) : ℤ) = 0 := by
    rw [← h, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs
    · exact Int.toNat_sub_toNat_neg (z n)
    · simp
  exact_mod_cast sub_eq_zero.1 this

/-- **Positive factors of the slack values.** -/
theorem slack_factors (hv : IsPolytope v) (hu : ProjectivelyUnique v) (hT : IsToric (slackIdeal v)) {b : Fct v → ℝ} {a : Fct v → Fin d → ℝ} (hf : FacetForms v b a) :
    ∃ (C : ι → ℝ) (R : Fct v → ℝ), (∀ i, 0 < C i) ∧ (∀ F, 0 < R F) ∧ ∀ F i, i ∉ F.1 → b F + ∑ k, a F k * v i k = R F * C i := by
  classical
  let : Fintype (Fct v) := Fintype.ofFinite _
  have hI := graph_of_toric hv hu hT
  let s : NI v → ℝ := fun p => b p.1.1 + ∑ k, a p.1.1 k * v p.1.2 k
  have sp : ∀ p, 0 < s p := fun p => lt_of_le_of_ne (hf p.1.1 p.1.2).1 fun e => p.2 ((hf p.1.1 p.1.2).2.1 e.symm)
  have hv0 : ∀ F i, cf (b F) (a F) ⬝ᵥ cx v i = 0 ↔ i ∈ F.1 := fun F i => by
    rw [cf_cx, ← (hf F i).2]; exact_mod_cast Iff.rfl
  have zero : ∀ f ∈ graphIdeal v, eval (fun p => (s p : ℂ)) f = 0 := fun f hf' => by
    have := eval_slackIdeal _ _ hv0 f (hI hf')
    simp only [cf_cx] at this
    exact this
  obtain ⟨c, r, hcr⟩ := additive_split (fun p : NI v => p.1.2) (fun p : NI v => p.1.1) (fun p => Real.log (s p)) fun z z1 z2 => by
    have mem : (∏ p, (X p : MvPolynomial (NI v) ℂ) ^ (z p).toNat) - ∏ p, X p ^ (-z p).toNat ∈ graphIdeal v := by
      show graphMap v _ = 0
      have img : ∀ e : NI v → ℕ, graphMap v (∏ p, (X p : MvPolynomial (NI v) ℂ) ^ e p) =
          (∏ k, (X (Sum.inl k) : MvPolynomial (ι ⊕ Fct v) ℂ) ^ ∑ p : NI v, if p.1.2 = k then e p else 0) * ∏ k, X (Sum.inr k) ^ ∑ p : NI v, if p.1.1 = k then e p else 0 := fun e => by
        rw [map_prod, ← prod_sort (fun p : NI v => p.1.2) (fun k => X (Sum.inl k)) e, ← prod_sort (fun p : NI v => p.1.1) (fun k => X (Sum.inr k)) e, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [map_pow, graphMap, aeval_X, mul_pow]
      rw [map_sub, img, img, sub_eq_zero]
      congr 1
      · exact Finset.prod_congr rfl fun k _ => by rw [sum_split (fun p : NI v => p.1.2 = k) z (z1 k)]
      · exact Finset.prod_congr rfl fun k _ => by rw [sum_split (fun p : NI v => p.1.1 = k) z (z2 k)]
    have e := zero _ mem
    simp only [map_sub, map_prod, map_pow, eval_X, sub_eq_zero] at e
    have e' : ∏ p, s p ^ (z p).toNat = ∏ p, s p ^ (-z p).toNat := by exact_mod_cast e
    have l := congrArg Real.log e'
    rw [Real.log_prod fun p _ => (pow_pos (sp p) _).ne', Real.log_prod fun p _ => (pow_pos (sp p) _).ne'] at l
    simp only [Real.log_pow] at l
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at l
    rw [← l]
    refine Finset.sum_congr rfl fun p _ => ?_
    have : (z p : ℝ) = ((z p).toNat : ℝ) - ((-z p).toNat : ℝ) := by exact_mod_cast (Int.toNat_sub_toNat_neg (z p)).symm
    rw [this]; ring
  refine ⟨fun i => Real.exp (c i), fun F => Real.exp (r F), fun i => Real.exp_pos _, fun F => Real.exp_pos _, fun F i hi => ?_⟩
  have h1 : Real.log (s ⟨(F, i), hi⟩) = c i + r F := hcr ⟨(F, i), hi⟩
  have h2 : s ⟨(F, i), hi⟩ = Real.exp (r F) * Real.exp (c i) := by rw [← Real.exp_add, add_comm (r F), ← h1, Real.exp_log (sp ⟨(F, i), hi⟩)]
  exact h2

/-! ### 2. Rational coordinates -/

/-- the facet forms separate the points of the space -/
theorem separate (hv : IsPolytope v) {b : Fct v → ℝ} {a : Fct v → Fin d → ℝ} (hf : FacetForms v b a) (y : Eh d) (hy : ∀ F, lin (b F, a F) y = 0) : y = 0 := by
  have := cx_separate hv hf (Fin.cons (y.1 : ℂ) fun k => (y.2 k : ℂ)) fun F => by
    have h := hy F
    rw [lin_apply] at h
    have : cf (b F) (a F) ⬝ᵥ (Fin.cons (y.1 : ℂ) fun k => (y.2 k : ℂ)) = ((b F * y.1 + ∑ k, a F k * y.2 k : ℝ) : ℂ) := by
      simp [cf, dotProduct, Fin.sum_univ_succ]
    rw [this]
    exact_mod_cast h
  refine Prod.ext ?_ (funext fun k => ?_)
  · have h := congrFun this 0
    simpa using h
  · have h := congrFun this k.succ
    simpa using h

/-- **A linear isomorphism that maps each vertex vector to a positive multiple of a rational vector.** -/
theorem rational_frame (hv : IsPolytope v) (hu : ProjectivelyUnique v) (hT : IsToric (slackIdeal v)) :
    ∃ (T : Eh d ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (C : ι → ℝ) (q : ι → Fin (d + 1) → ℚ), ∀ i, 0 < C i ∧ T (1, v i) = C i • fun k => (q i k : ℝ) := by
  classical
  obtain ⟨b, a, hf⟩ := exists_forms v
  obtain ⟨C, R, hC, hR, hs⟩ := slack_factors hv hu hT hf
  let x' : ι → Eh d := fun i => (C i)⁻¹ • (1, v i)
  have xx : ∀ i, ((1, v i) : Eh d) = C i • x' i := fun i => by rw [smul_smul, mul_inv_cancel₀ (hC i).ne', one_smul]
  have val : ∀ F i, lin (b F, a F) (x' i) = R F * if i ∈ F.1 then 0 else 1 := fun F i => by
    have e : lin (b F, a F) (x' i) = (C i)⁻¹ * (b F + ∑ k, a F k * v i k) := by
      rw [map_smul, smul_eq_mul, lin_apply, mul_one]
    rw [e]
    split_ifs with hi
    · rw [(hf F i).2.2 hi, mul_zero, mul_zero]
    · rw [hs F i hi]
      have := (hC i).ne'
      field_simp
  have sx : Submodule.span ℝ (Set.range x') = ⊤ := by
    rw [eq_top_iff, ← span_of_affine v hv.1, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    show ((1, v i) : Eh d) ∈ _
    rw [xx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨κ, β, hβ, hsp, hli⟩ := exists_linearIndependent' ℝ x'
  have : Finite κ := hli.finite
  let : Fintype κ := Fintype.ofFinite κ
  have card : Fintype.card κ = d + 1 := by rw [← finrank_span_eq_card hli, hsp, sx, finrank_top, finrank_Eh]
  let e : κ ≃ Fin (d + 1) := Fintype.equivFinOfCardEq card
  let B : Basis (Fin (d + 1)) ℝ (Eh d) := (Basis.mk hli (by rw [hsp, sx])).reindex e
  let g : Fin (d + 1) → ι := fun k => β (e.symm k)
  have Bg : ∀ k, B k = x' (g k) := fun k => by simp [B, g]
  -- the 0/1 matrix has independent columns
  have ind : LinearIndependent ℝ fun (k : Fin (d + 1)) (F : Fct v) => (if g k ∈ F.1 then 0 else 1 : ℝ) := by
    rw [Fintype.linearIndependent_iff]
    intro t ht
    have y0 : ∑ k, t k • B k = 0 := separate hv hf _ fun F => by
      have := congrFun ht F
      rw [Finset.sum_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, Bg, val]
      rw [show ∑ k, t k * (R F * if g k ∈ F.1 then 0 else 1) = R F * ∑ k, t k * (if g k ∈ F.1 then 0 else 1) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring, this, mul_zero]
    exact Fintype.linearIndependent_iff.1 B.linearIndependent t y0
  obtain ⟨ρ, hρ⟩ := UniquePolytopes.Text.select_minor _ ind
  let D : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := Matrix.of fun j k => if g k ∈ (ρ j).1 then 0 else 1
  let m : ι → Fin (d + 1) → ℚ := fun i j => if i ∈ (ρ j).1 then 0 else 1
  have DR : D.map (fun q : ℚ => (q : ℝ)) = Matrix.of fun j k => (if g k ∈ (ρ j).1 then 0 else 1 : ℝ) := by
    ext j k; simp only [D, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
  have dR : (D.map (fun q : ℚ => (q : ℝ))).det ≠ 0 := by rw [DR]; exact hρ
  have dQ : D.det ≠ 0 := fun h0 => dR (by
    have : (D.map (fun q : ℚ => (q : ℝ))).det = ((D.det : ℚ) : ℝ) := (RingHom.map_det (algebraMap ℚ ℝ) D).symm
    rw [this, h0, Rat.cast_zero])
  refine ⟨B.equivFun, C, fun i => D⁻¹.mulVec (m i), fun i => ⟨hC i, ?_⟩⟩
  rw [xx, map_smul]
  congr 1
  -- both sides solve the same linear system
  have s1 : (D.map (fun q : ℚ => (q : ℝ))).mulVec (B.equivFun (x' i)) = fun j => (m i j : ℝ) := by
    funext j
    have h1 : lin (b (ρ j), a (ρ j)) (∑ k, B.equivFun (x' i) k • B k) = lin (b (ρ j), a (ρ j)) (x' i) := by rw [B.sum_equivFun]
    rw [map_sum, val] at h1
    simp only [map_smul, smul_eq_mul, Bg, val] at h1
    rw [DR, Matrix.mulVec, dotProduct]
    refine mul_left_cancel₀ (hR (ρ j)).ne' ?_
    rw [Finset.mul_sum]
    have h2 : ((m i j : ℚ) : ℝ) = if i ∈ (ρ j).1 then 0 else 1 := by simp only [m]; split_ifs <;> simp
    rw [h2, ← h1]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.of_apply]; ring
  have s2 : (D.map (fun q : ℚ => (q : ℝ))).mulVec (fun k => ((D⁻¹.mulVec (m i) k : ℚ) : ℝ)) = fun j => (m i j : ℝ) := by
    have h1 : D.mulVec (D⁻¹.mulVec (m i)) = m i := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 dQ), Matrix.one_mulVec]
    funext j
    have h2 := congrArg (fun q : ℚ => (q : ℝ)) (congrFun h1 j)
    simp only [Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul] at h2
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.cast_sum, Rat.cast_mul] using h2
  have s3 := Matrix.eq_zero_of_mulVec_eq_zero dR (v := B.equivFun (x' i) - fun k => ((D⁻¹.mulVec (m i) k : ℚ) : ℝ)) (by rw [Matrix.mulVec_sub, s1, s2, sub_self])
  exact sub_eq_zero.1 s3

/-! ### 3. The affine chart -/

/-- a rational affine chart -/
theorem chart (hv : IsPolytope v) (T : Eh d ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) {C : ι → ℝ} {q : ι → Fin (d + 1) → ℚ} (h : ∀ i, 0 < C i ∧ T (1, v i) = C i • fun k => (q i k : ℝ)) :
    ∃ w : ι → Fin d → ℚ, IsProjIso v (fun i k => (w i k : ℝ)) (Equiv.refl ι) := by
  let E : ι → Fin (d + 1) → ℝ := fun i k => (q i k : ℝ)
  obtain ⟨a, ha⟩ : ∃ a : Fin (d + 1) → ℚ, ∀ i, 0 < (fun j => (a j : ℝ)) ⬝ᵥ E i := by
    have dn : DenseRange (Pi.map (fun (_ : Fin (d + 1)) (q : ℚ) => (q : ℝ))) := DenseRange.piMap fun _ => Rat.denseRange_cast
    have op : IsOpen {b : Fin (d + 1) → ℝ | ∀ i, 0 < b ⬝ᵥ E i} := by
      have : {b : Fin (d + 1) → ℝ | ∀ i, 0 < b ⬝ᵥ E i} = ⋂ i, {b | 0 < b ⬝ᵥ E i} := by ext; simp
      rw [this]
      refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_
      simp only [dotProduct]; fun_prop
    have ne : {b : Fin (d + 1) → ℝ | ∀ i, 0 < b ⬝ᵥ E i}.Nonempty := by
      refine ⟨fun j => (T.symm (Pi.single j 1)).1, fun i => ?_⟩
      have k : ∀ y : Fin (d + 1) → ℝ, (fun j => (T.symm (Pi.single j 1)).1) ⬝ᵥ y = (T.symm y).1 := by
        intro y
        have := LinearMap.pi_apply_eq_sum_univ ((LinearMap.fst ℝ ℝ (Fin d → ℝ)).comp T.symm.toLinearMap) y
        rw [show (T.symm y).1 = ((LinearMap.fst ℝ ℝ (Fin d → ℝ)).comp T.symm.toLinearMap) y from rfl, this]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_eq_mul, mul_comm]
        congr 1
        show (T.symm _).1 = (T.symm _).1
        congr 2
        funext k; simp [Pi.single_apply, eq_comm]
      show 0 < _
      rw [k]
      have := congrArg (fun z => (T.symm z).1) (h i).2
      simp only [LinearEquiv.symm_apply_apply, map_smul, Prod.smul_fst, smul_eq_mul] at this
      have h1 : 0 < C i * (T.symm (E i)).1 := by rw [← this]; exact one_pos
      exact pos_of_mul_pos_right h1 (h i).1.le
    obtain ⟨a, ha⟩ := dn.exists_mem_open op ne
    exact ⟨a, ha⟩
  set A : Fin (d + 1) → ℝ := fun j => (a j : ℝ) with hA
  obtain ⟨i0⟩ : Nonempty ι := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have := hv.1
    rw [Set.range_eq_empty, AffineSubspace.span_empty] at this
    exact bot_ne_top this
  obtain ⟨j, hj⟩ : ∃ j, A j ≠ 0 := by
    by_contra hn
    push Not at hn
    have := ha i0
    rw [show A = 0 from funext hn, zero_dotProduct] at this
    exact lt_irrefl _ this
  let M0 : (Fin (d + 1) → ℝ) →ₗ[ℝ] Eh d :=
    { toFun := fun y => (A ⬝ᵥ y, fun k => y (j.succAbove k))
      map_add' := fun y z => by ext <;> simp [dotProduct_add]
      map_smul' := fun c y => by ext <;> simp [dotProduct_smul] }
  have inj : Function.Injective M0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h1 : A ⬝ᵥ y = 0 := congrArg Prod.fst hy
    have h2 : ∀ k, y (j.succAbove k) = 0 := fun k => congrFun (congrArg Prod.snd hy) k
    rw [dotProduct, Fin.sum_univ_succAbove _ j] at h1
    simp only [h2, mul_zero, Finset.sum_const_zero, add_zero] at h1
    have h3 := (mul_eq_zero.1 h1).resolve_left hj
    funext k
    rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨k, rfl⟩
    · exact h3
    · exact h2 k
  let M := LinearMap.linearEquivOfInjective M0 inj (by rw [finrank_Eh, finrank_fin_fun])
  have cast : ∀ i, ((∑ k, a k * q i k : ℚ) : ℝ) = A ⬝ᵥ E i := fun i => by simp [A, E, dotProduct]
  refine ⟨fun i k => q i (j.succAbove k) / ∑ k, a k * q i k, T.trans M, fun i => (A ⬝ᵥ E i) * C i, fun i => ⟨mul_pos (ha i) (h i).1, ?_⟩⟩
  have nz : A ⬝ᵥ E i ≠ 0 := (ha i).ne'
  rw [LinearEquiv.trans_apply, (h i).2, map_smul]
  show C i • M0 (E i) = _
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp [M0, mul_comm]
  · show C i * E i (j.succAbove k) = (A ⬝ᵥ E i) * C i * ((q i (j.succAbove k) / ∑ k, a k * q i k : ℚ) : ℝ)
    rw [Rat.cast_div, cast]
    field_simp
    rfl

/-- **A projectively unique polytope with a toric slack ideal has a projective image with rational coordinates.** -/
theorem rational_of_toric (hv : IsPolytope v) (hu : ProjectivelyUnique v) (hT : IsToric (slackIdeal v)) :
    ∃ w : ι → Fin d → ℚ, IsPolytope (fun i k => (w i k : ℝ)) ∧ CombEquiv v (fun i k => (w i k : ℝ)) ∧ IsProjIso v (fun i k => (w i k : ℝ)) (Equiv.refl ι) := by
  obtain ⟨T, C, q, h⟩ := rational_frame hv hu hT
  obtain ⟨w, hw⟩ := chart hv T h
  exact ⟨w, PT4.Face.proj_polytope hv hw, ⟨Equiv.refl _, PL.U3.proj_combIso hw⟩, hw⟩

/-- **The deduction after Theorem 5.7**: large number fields give that the slack ideal is not toric. -/
theorem not_toric_of_degree {N : ℕ} {v : Fin N → Fin d → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v) {c : ℝ} (hc : 0 < c) (hN : 1 / c < N)
    (h : ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ), IsPolytope w → CombEquiv v w → ∀ (L : IntermediateField ℚ ℝ) [FiniteDimensional ℚ L], (∀ i j, w i j ∈ L) → c * N ≤ finrank ℚ L) :
    ¬ IsToric (slackIdeal v) := by
  intro hT
  obtain ⟨w, h1, h2, -⟩ := rational_of_toric hv hu hT
  have := h _ _ h1 h2 ⊥ fun i j => IntermediateField.algebraMap_mem _ (w i j)
  rw [IntermediateField.finrank_bot, Nat.cast_one] at this
  rw [div_lt_iff₀ hc] at hN
  linarith

end CountingPolytopes.ToricRational

#print axioms CountingPolytopes.ToricRational.rational_of_toric
#print axioms CountingPolytopes.ToricRational.not_toric_of_degree
