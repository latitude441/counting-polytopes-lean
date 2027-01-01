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
# Polytopes, faces, projective uniqueness and realizations over a field

This file comes from the Lean proofs of the companion paper "Projectively unique polytopes in every dimension at least four: their number and their fields of realization" [CI]; the numbers of theorems and sections are those of that paper. Its names keep the prefix `UniquePolytopes`. This file has the part that this repository uses.

HAND PROOF. This file holds definitions only, so there is no argument to check, only the agreement of the definitions with the paper.

FIDELITY. The definitions up to `ProjectivelyUnique` are those of `CountingPolytopes/Challenge.lean`, word for word. `HasRealizationOver v L`: some polytope with the same face lattice has all vertex coordinates in the subfield `L` of `ℝ`.
The face lattice is compared by a bijection of the vertices, so the polytope can have other names of its vertices.

A `d`-polytope is given by the family `v : ι → Fin d → ℝ` of its vertices. Its faces are given by their sets of vertices, as subsets
of `ι`. So a face lattice isomorphism is a bijection of the vertices that carries faces to faces in both directions.
-/

namespace UniquePolytopes.Challenge

/-! ## Polytopes, faces, projective uniqueness -/

/-- `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely. -/
def IsPolytope {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v

/-- `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
The empty face and the whole polytope are faces. -/
def IsFace {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) : Prop :=
  ∃ (b : ℝ) (a : Fin d → ℝ), (∀ i, 0 ≤ b + ∑ k, a k * v i k) ∧ Z = {i | b + ∑ k, a k * v i k = 0}

/-- The bijection `σ` of the vertices is an isomorphism of the face lattices. -/
def IsCombIso {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) : Prop :=
  ∀ Z : Set ι, IsFace v Z ↔ IsFace w (σ '' Z)

/-- Combinatorial equivalence: the face lattices are isomorphic. -/
def CombEquiv {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) : Prop :=
  ∃ σ : ι ≃ κ, IsCombIso v w σ

/-- `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of
`(1, w (σ i))`. -/
def IsProjIso {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) : Prop :=
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : ι → ℝ),
    ∀ i, 0 < k i ∧ g (1, v i) = k i • ((1, w (σ i)) : ℝ × (Fin d → ℝ))

/-- `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a polytope is induced by a projective map. -/
def ProjectivelyUnique {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ), IsPolytope w → ∀ σ : ι ≃ κ, IsCombIso v w σ → IsProjIso v w σ

/-- `v` has a realization over the subfield `L` of `ℝ`: a polytope with the same face lattice whose vertices have all coordinates in `L`. -/
def HasRealizationOver {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (L : Subfield ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin d → ℝ), IsPolytope w ∧ CombEquiv v w ∧ ∀ i j, w i j ∈ L

end UniquePolytopes.Challenge
