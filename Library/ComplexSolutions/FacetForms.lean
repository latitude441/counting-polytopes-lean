/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FinitelyManyFacets.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The forms of the facets separate the vectors

HAND PROOF. A d-polytope is given by the list v of its vertices in R^d. Put x_i = (1, v_i) in R^(d+1). A facet F is a face whose vectors x_i span a space of dimension d (Fct).

forms_separate. Let the vectors x_i span R^(d+1), let h_F be a linear form for each facet F that is 0 at x_i exactly for i in F, and let all h_F be 0 at y. Each h_F is not 0. Every form f that is >= 0 at all x_i and whose zeros among the x_i span a hyperplane is a form of a facet, so it is a multiple of h_F (form_unique) and f(y) = 0. By the theorem that valid inequalities follow from the facet inequalities (gen), applied to y and to -y, every form g that is >= 0 at all x_i has g(y) = 0. The first coordinate is such a form, so the first coordinate of y is 0. For any form g, g plus a large multiple of the first coordinate is >= 0 at all x_i. So g(y) = 0 for all g, and y = 0.

cf_cx. The product of (b, a) and (1, v_i), as complex vectors, is the number b + sum_k a_k v_(i,k).

exists_forms. A facet is a face, and by definition a face is the zero set of an affine inequality that is valid for all points. Choose one for each facet.

=== STATEMENTS
* forms_separate : Let v be a finite family of points of R^d such that the vectors (1, v_i) span R x R^d. For each facet F (a face, given as a vertex set, whose vectors (1, v_i) span a space of dimension d) let h_F be a linear form whose zeros among the vectors (1, v_i) are exactly those with i in F. If y satisfies h_F(y) = 0 for every F, then y = 0.
  Reader verdict: FAITHFUL
* exists_forms : For every family v of points in R^d (no further hypothesis) there are b and a that are facet forms of v.
  Reader verdict: FAITHFUL
* cf_cx : For points v_i of R^d, a real number b, a in R^d and an index i: the dot product of the complex vectors (b, a) and (1, v_i) is the real number b + sum_k a_k v_(i,k), read as a complex number.
  Reader verdict: FAITHFUL
-/

open Module MvPolynomial

namespace PT4FlagP

open PT4Fin

open PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique dual_coord)

/-! ## 1. The facet forms separate the vectors -/
theorem forms_separate {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hs : Submodule.span ℝ (Set.range (hom v)) = ⊤)
    (h : Fct v → Dual ℝ (Eh d)) (h2 : ∀ F, F.1 = {i | h F (1, v i) = 0}) (y : Eh d) (hy : ∀ F, h F y = 0) : y = 0 := by
  classical
  have hf0 : ∀ F : Fct v, h F ≠ 0 := by
    intro F h0
    apply F.ne_univ v hs
    rw [h2 F, h0]; ext i; simp
  have hz : ∀ f : Dual ℝ (Eh d), (∀ i, 0 ≤ f (hom v i)) →
      finrank ℝ (Submodule.span ℝ (hom v '' {i | f (hom v i) = 0})) + 1 = finrank ℝ (Eh d) → f y = 0 := by
    intro f hf hr
    have hr' : finrank ℝ (Submodule.span ℝ (hom v '' {i | f (hom v i) = 0})) = d := by
      rw [finrank_Eh] at hr; omega
    let F : Fct v := ⟨{i | f (hom v i) = 0}, (face_iff v _).2 ⟨f, hf, rfl⟩, hr'⟩
    have hmem : ∀ i, f (1, v i) = 0 ↔ h F (1, v i) = 0 := fun i => by
      have : i ∈ F.1 ↔ i ∈ {i | h F (1, v i) = 0} := by rw [← h2 F]
      exact this
    obtain ⟨c, hc⟩ := form_unique _ F.2.2 (h F) f (hf0 F)
      (zero_on_span v F.1 (h F) fun i hi => (hmem i).1 hi) (zero_on_span v F.1 f fun i hi => hi)
    rw [hc, LinearMap.smul_apply, hy F, smul_zero]
  have hg : ∀ g : Dual ℝ (Eh d), (∀ i, 0 ≤ g (hom v i)) → g y = 0 := fun g hg => by
    have a1 := gen (hom v) hs y (fun f hf hr => (hz f hf hr).ge) g hg
    have a2 := gen (hom v) hs (-y) (fun f hf hr => by rw [map_neg, hz f hf hr, neg_zero]) g hg
    rw [map_neg] at a2
    linarith
  have h0 : y.1 = 0 := hg (LinearMap.fst ℝ ℝ (Fin d → ℝ)) fun i => zero_le_one
  refine (Module.forall_dual_apply_eq_zero_iff ℝ y).1 fun g => ?_
  have h3 := hg (g + (∑ i, |g (hom v i)|) • LinearMap.fst ℝ ℝ (Fin d → ℝ)) fun i => by
    have a1 := Finset.single_le_sum (f := fun i => |g (hom v i)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have a2 := neg_abs_le (g (hom v i))
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply, smul_eq_mul, mul_one]
    have a3 : |g (hom v i)| ≤ ∑ i, |g (hom v i)| := a1
    linarith
  simpa [h0] using h3

/-! ## 2. The table of a polytope over the complex numbers -/
/-- the homogeneous coordinates `(1, v i)` of the vertices, as complex vectors -/
def cx {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (i : ι) : Fin (d + 1) → ℂ := Fin.cons 1 fun k => (v i k : ℂ)

/-- the coefficients `(b, a)` of the affine form `b + ∑ a_k y_k`, as a complex vector -/
def cf {d : ℕ} (b : ℝ) (a : Fin d → ℝ) : Fin (d + 1) → ℂ := Fin.cons (b : ℂ) fun k => (a k : ℂ)

theorem cf_cx {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (b : ℝ) (a : Fin d → ℝ) (i : ι) :
    cf b a ⬝ᵥ cx v i = ((b + ∑ k, a k * v i k : ℝ) : ℂ) := by
  simp [cf, cx, dotProduct, Fin.sum_univ_succ]

/-- `b F + ∑ a_F y >= 0` are the inequalities of the facets of `v` -/
def FacetForms {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (b : Fct v → ℝ) (a : Fct v → Fin d → ℝ) : Prop :=
  ∀ F i, 0 ≤ b F + ∑ k, a F k * v i k ∧ (b F + ∑ k, a F k * v i k = 0 ↔ i ∈ F.1)

/-- each facet has such an inequality -/
theorem exists_forms {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : ∃ b a, FacetForms v b a := by
  choose b a h1 h2 using fun F : Fct v => F.2.1
  exact ⟨b, a, fun F i => ⟨h1 F i, by conv_rhs => rw [h2 F]
                                      rfl⟩⟩

end PT4FlagP
