/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Restriction.Defs
public import Library.AlgebraicReal.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Projective images have the same faces, and they are projectively unique too

HAND PROOF. Let a linear bijection of R x R^d carry each (1, v_i) to a positive multiple of (1, w_(sigma i)). A linear form that is >= 0 at the vectors (1, w_j) and 0 exactly on Z gives by composition a form for v that is >= 0 at the vectors (1, v_i) and 0 exactly on the preimage of Z (`proj_face_image`). The inverse map gives the other direction, so sigma is an isomorphism of the face lattices (`proj_combIso`). Let v be projectively unique, and let tau be an isomorphism of the face lattices from w to a polytope w'. Then sigma and tau together are one from v to w', and a projective map induces it. Composed with the inverse of the first map it induces tau (`proj_unique`).

STATEMENTS.
* proj_face_image : if a projective map along sigma carries v to w, the preimage of a face of w is a face of v.
* proj_combIso : a projective isomorphism is an isomorphism of the face lattices.
* proj_unique : a projective image of a projectively unique polytope is projectively unique.
-/

open Module

namespace PL.U3

section general
variable {ι κ : Type} {d : ℕ} {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ} {σ : ι ≃ κ}

theorem proj_face_image (h : PU6.IsProjIso v w σ) {Z : Set κ} (hZ : PU6.IsFace w Z) : PU6.IsFace v (σ ⁻¹' Z) := by
  obtain ⟨g, k, hg⟩ := h
  obtain ⟨f, h1, h2⟩ := (PT4Fin.face_iff w Z).1 hZ
  have e : ∀ i, f (g (1, v i)) = k i * f (1, w (σ i)) := fun i => by rw [(hg i).2, map_smul, smul_eq_mul]
  refine (PT4Fin.face_iff v _).2 ⟨f.comp g.toLinearMap, fun i => ?_, ?_⟩
  · show 0 ≤ f (g (1, v i))
    rw [e]; exact mul_nonneg (hg i).1.le (h1 _)
  · ext i
    show σ i ∈ Z ↔ f (g (1, v i)) = 0
    rw [e, mul_eq_zero, or_iff_right (hg i).1.ne', h2]; rfl

/-- A projective isomorphism is an isomorphism of the face lattices.
HAND PROOF. A linear form that is >= 0 at the vectors (1, w j) and 0 exactly on Z gives by composition a form for v, because the linear map sends (1, v i) to a positive multiple of (1, w (σ i)); the inverse map gives the other direction. -/
theorem proj_combIso (h : PU6.IsProjIso v w σ) : PU6.IsCombIso v w σ := fun Z => by
  constructor
  · intro hZ
    have := proj_face_image (PT4.G.proj_symm h) hZ
    rwa [← Equiv.image_eq_preimage_symm] at this
  · intro hZ
    have := proj_face_image h hZ
    rwa [Set.preimage_image_eq _ σ.injective] at this

/-- a projective image of a projectively unique polytope is projectively unique -/
theorem proj_unique (h : PU6.IsProjIso v w σ) (hv : PU6.ProjectivelyUnique v) : PU6.ProjectivelyUnique w := fun κ' _ w' hw' τ hτ => by
  have := PT4.G.proj_trans (PT4.G.proj_symm h) (hv κ' w' hw' (σ.trans τ) (PT4.G.comb_trans (proj_combIso h) hτ))
  convert this using 1
  ext j; simp

end general

end PL.U3
