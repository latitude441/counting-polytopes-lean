/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The facets of a polytope with one more vertex (the end of Example 2.1 of the short counting paper)
-/

namespace CountingPolytopes.ShortPaper.NewVertex

open Module

variable {E I Cl : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- `G` is a form of a facet of the cone of the vectors `x i`: it is not 0, it is nonnegative at all `x i`, and its zeros among them span its kernel.
FIDELITY. For `x i = (1, p i)` these are the facets of the polytope with the vertices `p i`. -/
def FacetForm {I : Type} (x : I → E) (G : Dual ℝ E) : Prop := G ≠ 0 ∧ (∀ i, 0 ≤ G (x i)) ∧ Submodule.span ℝ (x '' {i | G (x i) = 0}) = LinearMap.ker G

/-- HAND PROOF. A vector at which a form is not 0 is not in a subspace on which the form is 0. FIDELITY. A help lemma. -/
theorem up (U : Submodule ℝ E) (v : E) (f : Dual ℝ E) (h : U ≤ LinearMap.ker f) (hv : f v ≠ 0) : finrank ℝ (U ⊔ Submodule.span ℝ {v} : Submodule ℝ E) = finrank ℝ U + 1 := by
  have h0 : v ≠ 0 := fun e => hv (by rw [e, map_zero])
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span ℝ {v})
  have h2 : U ⊓ Submodule.span ℝ {v} = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨y1, y2⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 y2
    have h3 : r * f v = 0 := by have := h y1; rwa [LinearMap.mem_ker, map_smul, smul_eq_mul] at this
    rw [(mul_eq_zero.1 h3).resolve_right hv, zero_smul]; exact Submodule.zero_mem _
  rw [h2, finrank_bot, finrank_span_singleton h0] at h1
  simpa using h1

/-- the vectors with one more vector `w` -/
def ext (x : I → E) (w : E) : Option I → E := fun i => i.elim w x

/-- **The facets after one new vertex.** Let `T c` be the forms of the facets of the vectors `x i` in a space of dimension `D + 2`, and let `Adj c c'` say that the facets `c` and `c'` have a common ridge (a side of the grid). Let `w` be on no hyperplane `T c = 0`. Then the forms of the facets of the vectors `x i` and `w` are, up to positive factors, the forms `T c` with `T c w > 0`
and one form for each pair of neighbours `c`, `c'` with `T c w < 0 < T c' w`, namely `T c' w T c - T c w T c'`, which is 0 at `w` and at the common ridge.
HAND PROOF. Let `G` be the form of a facet of the new system. If `G w > 0`, all zeros of `G` are old vectors, so `G` is a multiple of some `T c`. If `G w = 0`, the old zeros of `G` span a space of dimension `D` or `D + 1`. In the second case `G` is a multiple of some `T c`, and `T c w = 0`, a contradiction. In the first case the old zeros are on a common ridge of two facets `c`, `c'`.
A form that is 0 on the ridge is `α T c + β T c'`; the values at a vector of `c'` not in `c` and at a vector of `c` not in `c'` give `α ≥ 0` and `β ≥ 0`. As `α T c w + β T c' w = 0`, the two values have different signs and `G` is a multiple of the stated form. The converse is a count of dimensions.
FIDELITY. The printed sentence: "The facets of the new polytope are the old facets outside `H` and one new tetrahedron for each side between a cell in `H` and a cell outside `H`; the apex of the new tetrahedra is `w'`", with `H` the set of the `c` with `T c w' < 0`. It is stated for each polytope with a given list of facets (`h1`, `h2`) and of ridges (`hs`, `h3`, `h4`). -/
theorem new_facets {D : ℕ} (hd : finrank ℝ E = D + 2) (x : I → E) (T : Cl → Dual ℝ E) (Adj : Cl → Cl → Prop) (hs : ∀ c c', Adj c c' → Adj c' c)
    (h1 : ∀ c, FacetForm x (T c)) (h2 : ∀ G, FacetForm x G → ∃ c, ∃ r : ℝ, 0 < r ∧ G = r • T c)
    (h3 : ∀ H : Dual ℝ E, (∀ i, 0 ≤ H (x i)) → finrank ℝ (Submodule.span ℝ (x '' {i | H (x i) = 0})) = D → ∃ c c', Adj c c' ∧ ∀ i, H (x i) = 0 → T c (x i) = 0 ∧ T c' (x i) = 0)
    (h4 : ∀ c c', Adj c c' → finrank ℝ (Submodule.span ℝ (x '' {i | T c (x i) = 0 ∧ T c' (x i) = 0})) = D ∧ ∃ i, T c (x i) = 0 ∧ 0 < T c' (x i))
    (w : E) (hw : ∀ c, T c w ≠ 0) (G : Dual ℝ E) :
    FacetForm (ext x w) G ↔ (∃ c, 0 < T c w ∧ ∃ r : ℝ, 0 < r ∧ G = r • T c) ∨
      ∃ c c', Adj c c' ∧ T c w < 0 ∧ 0 < T c' w ∧ ∃ r : ℝ, 0 < r ∧ G = r • (T c' w • T c - T c w • T c') := by
  have kd : ∀ G : Dual ℝ E, G ≠ 0 → finrank ℝ (LinearMap.ker G) = D + 1 := fun G hG => by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero hG; omega
  have im : ∀ G : Dual ℝ E, G w ≠ 0 → ext x w '' {i | G (ext x w i) = 0} = x '' {i | G (x i) = 0} := by
    intro G hG; ext y; constructor
    · rintro ⟨i, hi, rfl⟩
      rcases i with _ | i
      · exact absurd hi hG
      · exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨some i, hi, rfl⟩
  have im0 : ∀ G : Dual ℝ E, G w = 0 → Submodule.span ℝ (ext x w '' {i | G (ext x w i) = 0}) = Submodule.span ℝ (x '' {i | G (x i) = 0}) ⊔ Submodule.span ℝ {w} := by
    intro G hG
    rw [← Submodule.span_union]; congr 1; ext y; constructor
    · rintro ⟨i, hi, rfl⟩
      rcases i with _ | i
      · exact Or.inr rfl
      · exact Or.inl ⟨i, hi, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | hy)
      · exact ⟨some i, hi, rfl⟩
      · exact ⟨none, hG, hy.symm⟩
  have sk : ∀ G : Dual ℝ E, Submodule.span ℝ (x '' {i | G (x i) = 0}) ≤ LinearMap.ker G := fun G => Submodule.span_le.2 (by rintro _ ⟨i, hi, rfl⟩; exact hi)
  constructor
  · rintro ⟨g0, g1, g2⟩
    have gw : 0 ≤ G w := g1 none
    have gx : ∀ i, 0 ≤ G (x i) := fun i => g1 (some i)
    by_cases e : G w = 0
    · right
      rw [im0 G e] at g2
      have hk := kd G g0
      have hU : finrank ℝ (Submodule.span ℝ (x '' {i | G (x i) = 0})) = D := by
        have a1 := Submodule.finrank_mono (sk G)
        have a2 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span ℝ (x '' {i | G (x i) = 0})) (Submodule.span ℝ {w})
        have a3 := finrank_span_le_card (R := ℝ) ({w} : Set E)
        rw [g2] at a2
        simp only [Set.toFinset_singleton, Finset.card_singleton] at a3
        by_contra hne
        have a4 : finrank ℝ (Submodule.span ℝ (x '' {i | G (x i) = 0})) = finrank ℝ (LinearMap.ker G) := by omega
        obtain ⟨c, r, r0, hr⟩ := h2 G ⟨g0, gx, Submodule.eq_of_le_of_finrank_eq (sk G) a4⟩
        rw [hr, LinearMap.smul_apply, smul_eq_mul] at e
        exact hw c ((mul_eq_zero.1 e).resolve_left r0.ne')
      obtain ⟨c, c', ha, hz⟩ := h3 G gx hU
      obtain ⟨q1, i, i1, i2⟩ := h4 c c' ha
      obtain ⟨-, i', j1, j2⟩ := h4 c' c (hs c c' ha)
      set α := G (x i') / T c (x i') with hα
      set β := G (x i) / T c' (x i) with hβ
      have α0 : 0 ≤ α := div_nonneg (gx _) j2.le
      have β0 : 0 ≤ β := div_nonneg (gx _) i2.le
      let U := Submodule.span ℝ (x '' {i | G (x i) = 0})
      have u1 : U ≤ LinearMap.ker (T c) := Submodule.span_le.2 (by rintro _ ⟨i, hi, rfl⟩; exact (hz i hi).1)
      have u2 : U ≤ LinearMap.ker (T c') := Submodule.span_le.2 (by rintro _ ⟨i, hi, rfl⟩; exact (hz i hi).2)
      have v1 := up U (x i) (T c') u2 i2.ne'
      have v2 := up (U ⊔ Submodule.span ℝ {x i}) (x i') (T c) (sup_le u1 (by rw [Submodule.span_singleton_le_iff_mem]; exact i1)) j2.ne'
      have top : (U ⊔ Submodule.span ℝ {x i}) ⊔ Submodule.span ℝ {x i'} = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [v2, v1, hd]; have : finrank ℝ U = D := hU; omega)
      have hG : G - (α • T c + β • T c') = 0 := by
        have : LinearMap.ker (G - (α • T c + β • T c')) = ⊤ := by
          rw [eq_top_iff, ← top]
          refine sup_le (sup_le (fun y hy => ?_) ?_) ?_
          · have b1 : G y = 0 := sk G hy
            have b2 : T c y = 0 := u1 hy
            have b3 : T c' y = 0 := u2 hy
            simp [b1, b2, b3]
          · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
            simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, i1, hβ]
            field_simp; ring
          · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
            simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, j1, hα]
            field_simp; ring
        exact LinearMap.ker_eq_top.1 this
      have hG' : G = α • T c + β • T c' := sub_eq_zero.1 hG
      have e2 : α * T c w + β * T c' w = 0 := by
        have := e; rw [hG'] at this; simpa using this
      have αp : 0 < α := lt_of_le_of_ne α0 fun z => g0 (by
        rw [← z, zero_mul, zero_add] at e2
        rw [hG', ← z, (mul_eq_zero.1 e2).resolve_right (hw c')]; simp)
      have βp : 0 < β := lt_of_le_of_ne β0 fun z => g0 (by
        rw [← z, zero_mul, add_zero] at e2
        rw [hG', ← z, (mul_eq_zero.1 e2).resolve_right (hw c)]; simp)
      rcases lt_or_gt_of_ne (hw c) with n | n
      · have p' : 0 < T c' w := by
          by_contra q
          have := mul_neg_of_pos_of_neg αp n
          have := mul_nonpos_of_nonneg_of_nonpos β0 (not_lt.1 q)
          linarith
        refine ⟨c, c', ha, n, p', α / T c' w, by positivity, ?_⟩
        rw [hG', smul_sub, smul_smul, smul_smul, div_mul_cancel₀ _ p'.ne', sub_eq_add_neg, ← neg_smul]
        congr 2
        field_simp
        linarith
      · have p' : T c' w < 0 := by
          by_contra q
          have := mul_pos αp n
          have := mul_nonneg β0 (not_lt.1 q)
          linarith
        refine ⟨c', c, hs c c' ha, p', n, β / T c w, by positivity, ?_⟩
        rw [hG', smul_sub, smul_smul, smul_smul, div_mul_cancel₀ _ n.ne', sub_eq_add_neg, ← neg_smul, add_comm]
        congr 2
        field_simp
        linarith
    · left
      rw [im G e] at g2
      obtain ⟨c, r, r0, hr⟩ := h2 G ⟨g0, gx, g2⟩
      refine ⟨c, ?_, r, r0, hr⟩
      have : 0 < r * T c w := by have := lt_of_le_of_ne gw (Ne.symm e); rwa [hr] at this
      exact (mul_pos_iff_of_pos_left r0).1 this
  · rintro (⟨c, cw, r, r0, rfl⟩ | ⟨c, c', ha, n, p', r, r0, rfl⟩)
    · obtain ⟨t0, t1, t2⟩ := h1 c
      have hne : (r • T c) w ≠ 0 := by simpa using ⟨r0.ne', cw.ne'⟩
      refine ⟨smul_ne_zero r0.ne' t0, ?_, ?_⟩
      · rintro (_ | i)
        · exact mul_nonneg r0.le cw.le
        · exact mul_nonneg r0.le (t1 i)
      · rw [im _ hne, LinearMap.ker_smul _ _ r0.ne', ← t2]
        congr 2; ext i; simp [r0.ne']
    · obtain ⟨q1, i, i1, i2⟩ := h4 c c' ha
      have val : ∀ y, (r • (T c' w • T c - T c w • T c')) y = r * (T c' w * T c y - T c w * T c' y) := fun y => by simp
      have z0 : (r • (T c' w • T c - T c w • T c')) w = 0 := by rw [val]; ring
      have ne0 : r • (T c' w • T c - T c w • T c') ≠ 0 := fun h => by
        have := congrArg (fun f : Dual ℝ E => f (x i)) h
        simp only [val, i1, LinearMap.zero_apply] at this
        have := mul_pos r0 (mul_pos (neg_pos.2 n) i2)
        nlinarith
      refine ⟨ne0, ?_, ?_⟩
      · rintro (_ | i)
        · exact z0.ge
        · show 0 ≤ (r • (T c' w • T c - T c w • T c')) (x i)
          rw [val]
          have := mul_nonneg p'.le ((h1 c).2.1 i)
          have := mul_nonneg (neg_pos.2 n).le ((h1 c').2.1 i)
          exact mul_nonneg r0.le (by linarith)
      · rw [im0 _ z0]
        refine Submodule.eq_of_le_of_finrank_le (sup_le (sk _) (by rw [Submodule.span_singleton_le_iff_mem]; exact z0)) ?_
        rw [kd _ ne0]
        have b1 : Submodule.span ℝ (x '' {i | T c (x i) = 0 ∧ T c' (x i) = 0}) ≤ LinearMap.ker (T c) := Submodule.span_le.2 (by rintro _ ⟨i, hi, rfl⟩; exact hi.1)
        have b2 := up _ w (T c) b1 n.ne
        rw [q1] at b2
        rw [← b2]
        refine Submodule.finrank_mono (sup_le_sup_right (Submodule.span_mono (Set.image_mono fun i hi => ?_)) _)
        show (r • (T c' w • T c - T c w • T c')) (x i) = 0
        rw [val, hi.1, hi.2]; ring

end CountingPolytopes.ShortPaper.NewVertex

#print axioms CountingPolytopes.ShortPaper.NewVertex.new_facets
