/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Tools for the count of simplicial polytopes

=== HAND PROOF
1. `affine_of` and `face_iff`: a family of vectors in a (d+1)-space that spans, that has a form positive on it, and in which each vector is exposed, gives a d-polytope with the same faces. `affine_indep`: linearly independent vectors give affinely independent points.
2. `avoid`: a nonempty open set is not covered by finitely many proper subspaces, by the theorem of Baire.
3. `gen_points`: let fixed vectors x0 and nonempty open sets U_p be given, for p in a finite set. Choose the vectors w_p in U_p one after the other, each time outside all proper subspaces that are spanned by vectors that are already there. Then each subfamily that does not span the space, and whose fixed vectors are independent, is independent.
4. `near`: if finitely many forms are each positive at w, or 0 at w and positive at z, then they are all positive at w + εz for small ε > 0.

=== STATEMENTS AND FIDELITY
An auxiliary module: the statements are steps of the proof of Theorem 5.11. The reader of Theorem 5.11 read the definition `IsSimplicial`.
* IsSimplicial v : for each proper face Z of the family v the points v i, i in Z, are affinely independent. For a d-polytope with the vertices v i this says that each proper face is a simplex. The statement of the other results on simplicial polytopes uses it.
-/

open Module

namespace CountingPolytopes.Simplicial
open PU6 (HPoly IsPolytope CombEquiv IsFace IsCombIso dual_coord)

/-- a polytope with the vertices `v i` is simplicial: the vertices of each proper face are affinely independent -/
def IsSimplicial {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  ∀ Z : Set ι, IsFace v Z → Z ≠ Set.univ → AffineIndependent ℝ fun i : Z => v i

/-! ## 1. From vectors to points -/

/-- from the homogeneous form to the affine form (the text of `affine_of_homog'` without the projective part) -/
theorem affine_of {ι : Type} [Fintype ι] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
    (hd : finrank ℝ E = d + 1) (x : ι → E) (hx : HPoly x) :
    ∃ (v : ι → Fin d → ℝ) (Θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] E) (t : ι → ℝ), (∀ i, 0 < t i ∧ x i = t i • Θ (1, v i)) ∧ IsPolytope v := by
  obtain ⟨hspan, ⟨l, hl⟩, hvert⟩ := hx
  -- some vector with l e0 = 1
  have hne : ∃ e0 : E, l e0 = 1 := by
    by_cases h : ∃ i : ι, True
    · obtain ⟨i, _⟩ := h
      exact ⟨(1 / l (x i)) • x i, by rw [map_smul, smul_eq_mul]; have := (hl i).ne'; field_simp⟩
    · exfalso
      have hr : Set.range x = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]; rintro _ ⟨i, _⟩; exact h ⟨i, trivial⟩
      rw [hr, Submodule.span_empty] at hspan
      have h0 : finrank ℝ (⊤ : Submodule ℝ E) = 0 := by rw [← hspan]; exact finrank_bot ℝ E
      rw [finrank_top, hd] at h0; omega
  obtain ⟨e0, he0⟩ := hne
  have hs : Function.Surjective l := fun t => ⟨t • e0, by rw [map_smul, he0, smul_eq_mul, mul_one]⟩
  have hk := LinearMap.finrank_range_add_finrank_ker l
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self, hd] at hk
  let φ : LinearMap.ker l ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; omega)
  let Ψ : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] E := (LinearMap.toSpanSingleton ℝ E e0).coprod ((LinearMap.ker l).subtype.comp φ.symm.toLinearMap)
  have hΨ : ∀ t u, Ψ (t, u) = t • e0 + (φ.symm u : E) := fun t u => by simp [Ψ]
  have hlΨ : ∀ t u, l (Ψ (t, u)) = t := fun t u => by
    rw [hΨ, map_add, map_smul, he0, LinearMap.mem_ker.1 (φ.symm u).2]; simp
  have injΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨t, u⟩ h
    have ht : t = 0 := by rw [← hlΨ t u, h, map_zero]
    rw [hΨ, ht, zero_smul, zero_add] at h
    have h2 : φ.symm u = 0 := Subtype.ext h
    rw [LinearEquiv.map_eq_zero_iff] at h2
    rw [ht, h2]; rfl
  have hfr : finrank ℝ (ℝ × (Fin d → ℝ)) = finrank ℝ E := by
    rw [hd, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]; omega
  have surΨ : Function.Surjective Ψ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 injΨ
  let Θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] E := LinearEquiv.ofBijective Ψ ⟨injΨ, surΨ⟩
  have hΘ : ∀ p, l (Θ p) = p.1 := fun p => hlΨ p.1 p.2
  let v : ι → Fin d → ℝ := fun i => (1 / l (x i)) • (Θ.symm (x i)).2
  have hv : ∀ i, ((1, v i) : ℝ × (Fin d → ℝ)) = (1 / l (x i)) • Θ.symm (x i) := by
    intro i
    apply Prod.ext
    · show (1 : ℝ) = 1 / l (x i) * (Θ.symm (x i)).1
      rw [← hΘ, LinearEquiv.apply_symm_apply]; have := (hl i).ne'; field_simp
    · rfl
  have hxv : ∀ i, x i = l (x i) • Θ (1, v i) := by
    intro i
    rw [hv, map_smul, LinearEquiv.apply_symm_apply, smul_smul]
    have := (hl i).ne'
    rw [show l (x i) * (1 / l (x i)) = 1 by field_simp, one_smul]
  refine ⟨v, Θ, fun i => l (x i), fun i => ⟨hl i, hxv i⟩, ?_, ?_⟩
  · -- affine span
    rw [eq_top_iff]
    intro p _
    have hp : Θ (1, p) ∈ Submodule.span ℝ (Set.range x) := by rw [hspan]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hp
    obtain ⟨m, hm⟩ := hp
    have h1 : ((1, p) : ℝ × (Fin d → ℝ)) = ∑ i, (m i * l (x i)) • ((1, v i) : ℝ × (Fin d → ℝ)) := by
      apply Θ.injective
      rw [← hm, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      nth_rewrite 1 [hxv i]
      rw [map_smul, smul_smul]
    have h2 : ∑ i, m i * l (x i) = 1 := by
      have := congrArg Prod.fst h1
      rw [Prod.fst_sum] at this
      simpa using this.symm
    have h3 : p = ∑ i, (m i * l (x i)) • v i := by
      have := congrArg Prod.snd h1
      rw [Prod.snd_sum] at this
      simpa using this
    rw [h3, ← Finset.affineCombination_eq_linear_combination _ _ _ h2]
    exact affineCombination_mem_affineSpan h2 v
  · -- convex position
    intro s i hi
    by_contra his
    obtain ⟨H, h1, h2⟩ := hvert i
    have hconv : Convex ℝ {p : Fin d → ℝ | 0 < H (Θ (1, p))} := by
      intro p hp q hq a b ha hb hab
      show 0 < H (Θ (1, a • p + b • q))
      have e : ((1, a • p + b • q) : ℝ × (Fin d → ℝ)) = a • (1, p) + b • (1, q) := by
        apply Prod.ext
        · simp [hab]
        · rfl
      rw [e, map_add, map_add, map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hp' : 0 < H (Θ (1, p)) := hp
      have hq' : 0 < H (Θ (1, q)) := hq
      rcases ha.lt_or_eq with h | h
      · have := mul_pos h hp'; have := mul_nonneg hb hq'.le; linarith
      · have hb1 : b = 1 := by linarith
        rw [← h, hb1]; linarith
    have hval : ∀ j, H (x j) = l (x j) * H (Θ (1, v j)) := fun j => by
      nth_rewrite 1 [hxv j]; rw [map_smul, smul_eq_mul]
    have hsub : v '' s ⊆ {p : Fin d → ℝ | 0 < H (Θ (1, p))} := by
      rintro _ ⟨j, hj, rfl⟩
      have hji : j ≠ i := fun h => his (h ▸ hj)
      have := h2 j hji
      rw [hval j] at this
      exact (pos_iff_pos_of_mul_pos this).1 (hl j)
    have h3 : 0 < H (Θ (1, v i)) := convexHull_min hsub hconv hi
    have h4 := mul_pos (hl i) h3
    rw [← hval i, h1] at h4
    exact lt_irrefl _ h4

section faces
variable {ι : Type} {E : Type} [AddCommGroup E] [Module ℝ E] {d : ℕ} {x : ι → E} {v : ι → Fin d → ℝ} {Θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] E} {t : ι → ℝ}

theorem face_iff (h : ∀ i, 0 < t i ∧ x i = t i • Θ (1, v i)) (Z : Set ι) : IsFace v Z ↔ ∃ H : Dual ℝ E, (∀ i, 0 ≤ H (x i)) ∧ Z = {i | H (x i) = 0} := by
  constructor
  · rintro ⟨b, a, h1, rfl⟩
    let G : Dual ℝ (ℝ × (Fin d → ℝ)) := b • LinearMap.fst ℝ ℝ (Fin d → ℝ) + ∑ k, a k • ((LinearMap.proj k : (Fin d → ℝ) →ₗ[ℝ] ℝ).comp (LinearMap.snd ℝ ℝ (Fin d → ℝ)))
    have hG : ∀ p, G (1, p) = b + ∑ k, a k * p k := fun p => by simp [G]
    have e : ∀ i, (G.comp Θ.symm.toLinearMap) (x i) = t i * (b + ∑ k, a k * v i k) := fun i => by
      rw [(h i).2, map_smul, smul_eq_mul, ← hG]; simp
    refine ⟨G.comp Θ.symm.toLinearMap, fun i => by rw [e]; exact mul_nonneg (h i).1.le (h1 i), ?_⟩
    ext i
    simp only [Set.mem_ofPred_eq, e, mul_eq_zero, (h i).1.ne', false_or]
  · rintro ⟨H, h1, rfl⟩
    have e : ∀ i, H (x i) = t i * (H (Θ (1, 0)) + ∑ k, H (Θ (0, Pi.single k 1)) * v i k) := fun i => by
      nth_rewrite 1 [(h i).2]
      rw [map_smul, smul_eq_mul]
      have := dual_coord (H.comp Θ.toLinearMap) 1 (v i)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, one_mul] at this
      rw [this]
    refine ⟨H (Θ (1, 0)), fun k => H (Θ (0, Pi.single k 1)), fun i => ?_, ?_⟩
    · have := h1 i; rw [e] at this; exact (mul_nonneg_iff_of_pos_left (h i).1).1 this
    · ext i
      simp only [Set.mem_ofPred_eq, e, mul_eq_zero, (h i).1.ne', false_or]

theorem affine_indep (h : ∀ i, 0 < t i ∧ x i = t i • Θ (1, v i)) (Z : Set ι) (hZ : LinearIndependent ℝ fun i : Z => x i) : AffineIndependent ℝ fun i : Z => v i := by
  rw [affineIndependent_iff]
  intro s w w0 w1 i hi
  have key : ∑ i ∈ s, (w i / t i) • x i = 0 := by
    have e : ∀ i ∈ s, (w i / t i) • x (i : ι) = Θ (w i • (1, v i)) := fun i _ => by
      nth_rewrite 1 [(h i).2]
      rw [smul_smul, div_mul_cancel₀ _ (h i).1.ne', map_smul]
    rw [Finset.sum_congr rfl e, ← map_sum]
    have : ∑ i ∈ s, w i • ((1, v i) : ℝ × (Fin d → ℝ)) = 0 := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]; simpa using w0
      · rw [Prod.snd_sum]; simpa using w1
    rw [this, map_zero]
  have := linearIndependent_iff'.1 hZ s _ key i hi
  exact (div_eq_zero_iff.1 this).resolve_right (h i).1.ne'
end faces

/-! ## 2. Generic points -/

section generic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- an open set that is not empty has a point outside finitely many proper subspaces -/
theorem avoid {K : Type} [Finite K] (U : Set E) (hU : IsOpen U) (hne : U.Nonempty) (W : K → Submodule ℝ E) (hW : ∀ k, W k ≠ ⊤) : ∃ y ∈ U, ∀ k, y ∉ W k := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd : Dense (⋂ k, ((W k : Set E)ᶜ)) := by
    refine dense_iInter_of_isOpen (fun k => (Submodule.closed_of_finiteDimensional (W k)).isOpen_compl) fun k => ?_
    rw [← interior_eq_empty_iff_dense_compl]
    by_contra h
    exact hW k (Submodule.eq_top_of_nonempty_interior' _ (Set.nonempty_iff_ne_empty.2 h))
  obtain ⟨y, h1, h2⟩ := hd.inter_open_nonempty U hU hne
  exact ⟨y, h1, fun k => Set.mem_iInter.1 h2 k⟩

/-- points in given open sets, as independent as possible -/
theorem gen_points {I P : Type} [Finite I] [Finite P] (x0 : I → E) (U : P → Set E) (ho : ∀ p, IsOpen (U p)) (hne : ∀ p, (U p).Nonempty) :
    ∃ w : P → E, (∀ p, w p ∈ U p) ∧ ∀ Z : Set (I ⊕ P), LinearIndepOn ℝ x0 (Sum.inl ⁻¹' Z) → Submodule.span ℝ (Sum.elim x0 w '' Z) ≠ ⊤ → LinearIndepOn ℝ (Sum.elim x0 w) Z := by
  classical
  have := Fintype.ofFinite P
  have main : ∀ F : Finset P, ∃ w : P → E, (∀ p ∈ F, w p ∈ U p) ∧ ∀ Z : Set (I ⊕ P), (∀ p, Sum.inr p ∈ Z → p ∈ F) → LinearIndepOn ℝ x0 (Sum.inl ⁻¹' Z) →
      Submodule.span ℝ (Sum.elim x0 w '' Z) ≠ ⊤ → LinearIndepOn ℝ (Sum.elim x0 w) Z := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 0, by simp, fun Z hZ h1 _ => ?_⟩
      have e : Z = Sum.inl '' (Sum.inl ⁻¹' Z : Set I) := by
        ext (i | p)
        · simp
        · simpa using fun h => absurd (hZ p h) (by simp)
      rw [e]
      exact LinearIndepOn.image_of_comp _ _ (by simpa [Function.comp_def] using h1)
    | insert p0 F hp0 ih =>
      obtain ⟨w, w1, w2⟩ := ih
      let W : {Z : Set (I ⊕ P) // Submodule.span ℝ (Sum.elim x0 w '' Z) ≠ ⊤} → Submodule ℝ E := fun Z => Submodule.span ℝ (Sum.elim x0 w '' Z.1)
      obtain ⟨y, y1, y2⟩ := avoid (U p0) (ho p0) (hne p0) W fun Z => Z.2
      have same : ∀ Z : Set (I ⊕ P), Sum.inr p0 ∉ Z → Set.EqOn (Sum.elim x0 (Function.update w p0 y)) (Sum.elim x0 w) Z := by
        rintro Z hZ (i | p) hp
        · rfl
        · have : p ≠ p0 := fun h => hZ (h ▸ hp)
          simp [this]
      refine ⟨Function.update w p0 y, fun p hp => ?_, fun Z hZ h1 h2 => ?_⟩
      · by_cases h : p = p0
        · subst h; simpa using y1
        · rw [Function.update_of_ne h]; exact w1 p ((Finset.mem_insert.1 hp).resolve_left h)
      · by_cases hp : Sum.inr p0 ∈ Z
        · let Z0 : Set (I ⊕ P) := Z \ {Sum.inr p0}
          have n0 : Sum.inr p0 ∉ Z0 := fun h => h.2 rfl
          have eZ : Z = insert (Sum.inr p0) Z0 := by
            ext r
            simp only [Z0, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
            by_cases hr : r = Sum.inr p0
            · simp [hr, hp]
            · simp [hr]
          have hs0 : Submodule.span ℝ (Sum.elim x0 w '' Z0) ≠ ⊤ := by
            intro h
            apply h2
            rw [eq_top_iff, ← h, ← (same Z0 n0).image_eq]
            exact Submodule.span_mono (Set.image_mono Set.sdiff_subset)
          have ind0 : LinearIndepOn ℝ (Sum.elim x0 w) Z0 := by
            refine w2 Z0 (fun p hp' => ?_) (h1.mono fun i hi => hi.1) hs0
            refine (Finset.mem_insert.1 (hZ p hp'.1)).resolve_left fun h => hp'.2 ?_
            rw [h]; rfl
          rw [eZ, linearIndepOn_insert n0]
          refine ⟨(linearIndepOn_congr (same Z0 n0)).2 ind0, ?_⟩
          rw [(same Z0 n0).image_eq]
          simpa using y2 ⟨Z0, hs0⟩
        · rw [(same Z hp).image_eq] at h2
          refine (linearIndepOn_congr (same Z hp)).2 (w2 Z (fun p hp' => ?_) h1 h2)
          exact (Finset.mem_insert.1 (hZ p hp')).resolve_left fun h => hp (h ▸ hp')
  obtain ⟨w, w1, w2⟩ := main Finset.univ
  exact ⟨w, fun p => w1 p (Finset.mem_univ _), fun Z => w2 Z fun _ _ => Finset.mem_univ _⟩

/-- the open cone of a finite list of forms next to a vector -/
theorem near {J : Type} [Finite J] (L : J → Dual ℝ E) (w z : E) (h : ∀ j, 0 < L j w ∨ (L j w = 0 ∧ 0 < L j z)) :
    IsOpen {x | ∀ j, 0 < L j x} ∧ {x | ∀ j, 0 < L j x}.Nonempty := by
  constructor
  · rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (LinearMap.continuous_of_finiteDimensional (L j))
  · have key : ∀ j, ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < L j (w + ε • z) := by
      intro j
      rcases h j with h | ⟨h, h'⟩
      · have c : Continuous fun ε : ℝ => L j (w + ε • z) := by
          simp only [map_add, map_smul, smul_eq_mul]; fun_prop
        have := c.tendsto 0
        simp only [zero_smul, add_zero] at this
        exact (this.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [map_add, map_smul, h, zero_add, smul_eq_mul]
        exact mul_pos hε h'
    obtain ⟨ε, hε⟩ := (Filter.eventually_all.2 key).exists
    exact ⟨_, hε⟩
end generic

end CountingPolytopes.Simplicial
