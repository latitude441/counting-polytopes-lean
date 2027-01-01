/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Lower bounds for the numbers of simplicial and of projectively unique polytopes: the main theorems

This file has the statements of Theorems 1.1, 1.2 and 7.3 of the paper of this title by W. J. Cahill, from Mathlib definitions only. A
theorem of the paper that gives two bounds is given as two theorems here. Each proof is left as `sorry`; `Solution.lean` has the proofs.

The question is how many combinatorial types of `d`-polytopes with `N` vertices there are, for a fixed `d ≥ 4` and large `N`. A theorem of
Alon (1986) gives at most `N ^ (c N)` types for each `c > d² - 1`. The best earlier lower bound by other authors that the paper knows, from a
theorem of Padrol, Philippe and Santos (2024), gives at least `N ^ (c N)` types for each `c < d - 3`, so its constant is linear in `d`. The
theorems below give at least `N ^ (c N)` types for each `c < d (⌊d/2⌋ - 1)`, a quadratic constant, first for simplicial polytopes and then for
projectively unique ones. The two classes are opposite: a simplicial polytope keeps its type when its vertices move a little, and a
projectively unique polytope has no realizations other than its projective images.

How to read the statements. A `d`-polytope is given by the family `v : ι → Fin d → ℝ` of its vertices, and a face by the set of the indices of its
vertices. "There are at least `x` types" is written as: there are `K ≥ x` polytopes `v 0, ..., v (K-1)`, no two of them combinatorially
equivalent. "For all sufficiently large `N`" is: there is `N₀` such that for all `N ≥ N₀`. The power is a real power, `d / 2` in `ℕ` is the
integer part of the half, and `Real.log` is the natural logarithm. Only large `N` matter, so `N = 0` and the logarithm of a number below `1`
play no part.
-/

namespace PolytopeCounts

/-! ## Polytopes, faces and combinatorial types -/

/-- `v` lists the vertices of a `d`-polytope in `ℝ^d`, each vertex once: the points are in convex position (`ConvexIndependent`: no point is
in the convex hull of the others, so the points are distinct), and their affine hull is `ℝ^d`. The polytope is the convex hull of the points. A `d`-polytope with exactly `N` vertices is a family with the index type `Fin N`. -/
def IsPolytope {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v

/-- `Z` is the set of (the indices of) the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set
of the vertices where it is `0`. The empty face (`a = 0`, `b = 1`) and the whole polytope (`a = 0`, `b = 0`) are faces. -/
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

/-- `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a `d`-polytope `w` is induced by a projective
transformation. So every realization of the combinatorial type of `v`, with any names of its vertices, is a projective image of `v`. -/
def ProjectivelyUnique {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ), IsPolytope w → ∀ σ : ι ≃ κ, IsCombIso v w σ → IsProjIso v w σ

end PolytopeCounts

/-! ## The theorems -/

namespace PolytopeCounts

/-- **Theorem 1.1, first bound.** Let `d ≥ 4` and `k = ⌊d/2⌋`. For each `ε > 0` and all sufficiently large `N` there are at least
`N ^ ((d (k - 1) - ε) N)` combinatorial types of simplicial `d`-polytopes with exactly `N` vertices. In Lean: there is a list of `K` such
polytopes, no two of them combinatorially equivalent, and `K` is at least this number. -/
theorem theorem_1_1 (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
      (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ IsSimplicial (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t) := by
  sorry

/-- **Theorem 1.1, second bound.** Let `d ≥ 4` and `k = ⌊d/2⌋`. There is a constant `c` that depends only on `d` such that for all sufficiently
large `N` there are at least `exp (d (k - 1) N log N - d k N log log N - c N)` combinatorial types of simplicial `d`-polytopes with exactly
`N` vertices. In Lean: there is a list of `K` such polytopes, no two of them combinatorially equivalent, and `K` is at least this number. -/
theorem theorem_1_1_precise (d : ℕ) (hd : 4 ≤ d) :
    ∃ c : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
      Real.exp ((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) * N * Real.log N - (d : ℝ) * ((d / 2 : ℕ) : ℝ) * N * Real.log (Real.log N) - c * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ IsSimplicial (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t) := by
  sorry

/-- **Theorem 1.2.** Let `d ≥ 4` and `ε > 0`. For all sufficiently large `N` there are at least `N ^ ((d (⌊d/2⌋ - 1) - ε) N)` projectively
unique `d`-polytopes with exactly `N` vertices, no two of them combinatorially equivalent. In Lean: there is a list of `K` such polytopes, and
`K` is at least this number. -/
theorem theorem_1_2 (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
      (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t) := by
  sorry

/-- **Theorem 7.3.** Let `d ≥ 4`, `k = ⌊d/2⌋`, and let `u(d,N)` be the number of combinatorial types of projectively unique `d`-polytopes with
`N` vertices. There is a constant `c` that depends only on `d` such that for all sufficiently large `N`
`log u(d,N) ≥ d (k - 1) N log N - d k N log log N - c N`. In Lean: there is a list of `K` such polytopes, no two of them combinatorially
equivalent, and `K` is at least the exponential of the right side. This contains Theorem 1.2. -/
theorem theorem_7_3 (d : ℕ) (hd : 4 ≤ d) :
    ∃ c : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
      Real.exp ((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) * N * Real.log N - (d : ℝ) * ((d / 2 : ℕ) : ℝ) * N * Real.log (Real.log N) - c * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t) := by
  sorry

end PolytopeCounts
