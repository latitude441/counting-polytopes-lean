/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# The definitions of the main theorems

They are the same, word for word, as in `Challenge.lean`. They are made from Mathlib only.
-/

namespace PolytopeCounts

/-! ## Polytopes, faces and combinatorial types -/

/-- `v` lists the vertices of a `d`-polytope in `ℝ^d`, each vertex once: the points are in convex position, and their affine hull is `ℝ^d`.
The polytope is the convex hull of the points. A `d`-polytope with exactly `N` vertices is a family with the index type `Fin N`. -/
def IsPolytope {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v

/-- `Z` is the set of (the indices of) the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set
of the vertices where it is `0`. The empty face and the whole polytope are faces. -/
def IsFace {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) : Prop :=
  ∃ (b : ℝ) (a : Fin d → ℝ), (∀ i, 0 ≤ b + ∑ k, a k * v i k) ∧ Z = {i | b + ∑ k, a k * v i k = 0}

/-- The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions. -/
def IsCombIso {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) : Prop :=
  ∀ Z : Set ι, IsFace v Z ↔ IsFace w (σ '' Z)

/-- Combinatorial equivalence: the face lattices are isomorphic. The classes are the combinatorial types (without labels). -/
def CombEquiv {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) : Prop :=
  ∃ σ : ι ≃ κ, IsCombIso v w σ

/-- A polytope is simplicial if each proper face is a simplex, that is, if the vertices of each face other than the whole polytope are
affinely independent. -/
def IsSimplicial {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  ∀ Z : Set ι, IsFace v Z → Z ≠ Set.univ → AffineIndependent ℝ fun i : Z => v i

/-! ## Projective uniqueness -/

/-- The bijection `σ` of the vertices is induced by a projective transformation: a linear bijection of `ℝ × ℝ^d` carries each vector
`(1, v i)` to a positive multiple of `(1, w (σ i))`. So no vertex goes to infinity. -/
def IsProjIso {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) : Prop :=
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : ι → ℝ),
    ∀ i, 0 < k i ∧ g (1, v i) = k i • ((1, w (σ i)) : ℝ × (Fin d → ℝ))

/-- `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a `d`-polytope is induced by a projective
transformation. -/
def ProjectivelyUnique {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ), IsPolytope w → ∀ σ : ι ≃ κ, IsCombIso v w σ → IsProjIso v w σ

end PolytopeCounts
