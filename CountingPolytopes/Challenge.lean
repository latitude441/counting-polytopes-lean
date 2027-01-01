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
# The main theorems, stated from Mathlib definitions only

This file is all that a reader has to trust about the statements of Theorems 1.1 and 1.2 of "Projective uniqueness and the number of convex polytopes": it imports Mathlib and nothing else, every
further notion is defined here, and it contains no proof. Each theorem is a definition of type `Prop`. `Solution.lean` proves both of them.

A `d`-polytope is given by the family `v : ι → Fin d → ℝ` of its vertices. Its faces are given by their sets of vertices, as subsets of `ι`. So a face lattice isomorphism is a
bijection of the vertices that carries faces to faces in both directions.

HAND PROOF. There is no argument in this file. It has definitions only: a polytope, a face, a combinatorial isomorphism, an isomorphism that a projective map induces, projective uniqueness, and the two theorems as propositions with a name. What a reader has to check is that the definitions
agree with the paper. The proofs are in the files that `Solution.lean` uses, and the hand proofs are in the comments of those files.

FIDELITY. `Theorem_1_1` and `Theorem_1_2` state Theorems 1.1 and 1.2 of the paper. The differences are in the form only. A polytope is the list of its vertices, with the index type `Fin N` for `N` vertices. A face is the set of the indices of its vertices, and it is given by an affine function that
is `≥ 0` at the vertices and `0` exactly on the face; the empty face and the whole polytope are included. A projective map is a linear bijection of `ℝ × ℝ^d` that carries each `(1, v_i)` to a positive multiple of `(1, w_(σ i))`, so no vertex goes to infinity. Projective uniqueness asks for this for each
isomorphism of the face lattices, not only for one of them. In Theorem 1.1 the power is a real power, `d / 2` is the integer part of the half, "for all sufficiently large `N`" is "there is `N₀` such that for all `N ≥ N₀`", and the polytopes are a list of length `K` in which two different
members are not combinatorially equivalent.
-/

namespace CountingPolytopes.Challenge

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

/-! ## The theorems -/

/-- **Theorem 1.1.** Let `d ≥ 4` and `ε > 0`. For all sufficiently large `N` there are at least `N ^ ((d (⌊d/2⌋ - 1) - ε) N)` projectively
unique `d`-polytopes with exactly `N` vertices, no two of them combinatorially equivalent. -/
def Theorem_1_1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t)

/-- **Theorem 1.2.** Let `d ≥ 4`. For each `N ≥ d + 15` there is a projectively unique `d`-polytope with exactly `N` vertices. -/
def Theorem_1_2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ N : ℕ, d + 15 ≤ N → ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v

end CountingPolytopes.Challenge
