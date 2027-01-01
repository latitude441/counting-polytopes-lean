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
# Theorems 1.1 and 1.2 of "Projective uniqueness and the number of convex polytopes", stated a second time

An AI system wrote the two statements from the printed text alone (Section 1 and Section 2 of the paper), before it opened the statements in
`CountingPolytopes/`, their proofs and the pages about them. It had seen `README.md` and the table `CLAIMS.tsv`, which describe both theorems in words.
The file imports only Mathlib and has no proof. `AuditExtra/Solution.lean` proves both statements.

* A `d`-polytope is the convex hull of a finite set of points of `ℝ^d`, and it has an interior point.
* A face is an exposed face in the sense of Mathlib. The empty set and the polytope itself are faces.
* The face lattice is the set of the faces with the order by inclusion. An isomorphism is an order isomorphism.
* A vertex is an extreme point. The vertex vector of the point `p` is `(1, p)` in `ℝ × ℝ^d`.
-/

namespace AuditExtra.Challenge

/-- `P` is a `d`-polytope in `ℝ^d`: the convex hull of finitely many points, with an interior point. -/
def IsDPolytope (d : ℕ) (P : Set (Fin d → ℝ)) : Prop :=
  (∃ S : Set (Fin d → ℝ), S.Finite ∧ P = convexHull ℝ S) ∧ (interior P).Nonempty

/-- The faces of `P`, ordered by inclusion. -/
abbrev Faces {d : ℕ} (P : Set (Fin d → ℝ)) : Type := {F : Set (Fin d → ℝ) // IsExposed ℝ P F}

/-- Combinatorial equivalence: the face lattices are isomorphic. -/
def SameType {d : ℕ} (P Q : Set (Fin d → ℝ)) : Prop := Nonempty (Faces P ≃o Faces Q)

/-- The definition of Section 2: for each `d`-polytope `Q` and each isomorphism `φ` from the face lattice of `P` to the face lattice
of `Q` there are a linear bijection `g` of `ℝ^(d+1)` and numbers `c_v > 0` such that `c_v g(1, v)` is the vertex vector `(1, w)` of
the vertex `w` of `Q` that corresponds to `v` under `φ`. -/
def ProjectivelyUnique (d : ℕ) (P : Set (Fin d → ℝ)) : Prop :=
  ∀ Q : Set (Fin d → ℝ), IsDPolytope d Q → ∀ φ : Faces P ≃o Faces Q,
    ∃ g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ)),
      ∀ v ∈ Set.extremePoints ℝ P, ∃ F : Faces P, F.1 = {v} ∧
        ∃ w : Fin d → ℝ, (φ F).1 = {w} ∧ ∃ c : ℝ, 0 < c ∧ c • g (1, v) = (1, w)

/-- A projectively unique `d`-polytope with exactly `N` vertices. -/
def IsUniqueWith (d N : ℕ) (P : Set (Fin d → ℝ)) : Prop :=
  IsDPolytope d P ∧ ProjectivelyUnique d P ∧ (Set.extremePoints ℝ P).encard = N

/-- **Theorem 1.1.** Let `d ≥ 4` and `ε > 0`. For all sufficiently large `N` there are at least `N^((d(⌊d/2⌋ - 1) - ε)N)` projectively
unique `d`-polytopes with exactly `N` vertices, no two of them combinatorially equivalent. The quotient `d / 2` is the one of the
natural numbers, that is, `⌊d/2⌋`; the subtraction and the power are those of the real numbers. -/
def Theorem_1_1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ C : Finset (Set (Fin d → ℝ)),
      (∀ P ∈ C, IsUniqueWith d N P) ∧
      (∀ P ∈ C, ∀ Q ∈ C, P ≠ Q → ¬ SameType P Q) ∧
      (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * (N : ℝ)) ≤ (C.card : ℝ)

/-- **Theorem 1.2.** Let `d ≥ 4`. For each `N ≥ d + 15` there is a projectively unique `d`-polytope with exactly `N` vertices. For
`d = 4` this is each `N ≥ 19`. The two printed sentences are the two parts. -/
def Theorem_1_2 : Prop :=
  (∀ d : ℕ, 4 ≤ d → ∀ N : ℕ, d + 15 ≤ N → ∃ P : Set (Fin d → ℝ), IsUniqueWith d N P) ∧
  (∀ N : ℕ, 19 ≤ N → ∃ P : Set (Fin 4 → ℝ), IsUniqueWith 4 N P)

end AuditExtra.Challenge
