/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Challenge
public import Library.Nineteen.Facets
public import Library.Twenty.EveryNumber

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The 19- and 20-vertex polytopes and Theorem 1.2

The definitions in `Challenge` unfold to those of `PU6`. In dimension four a facet
is a face whose vertices span an affine space of dimension three.

The two incidence tables give the cases of 19 and 20 vertices. Each pyramid adds
one vertex and one dimension and preserves projective uniqueness. Thus the first
table gives `N = d + 15`. For larger `N`, the theorem in `Library.Twenty.EveryNumber`
combines the second table with the constructions starting at 21 vertices.
-/

namespace CountingPolytopes.VertexNumbers

open CountingPolytopes.Challenge

/-- There is a projectively unique 4-polytope with exactly 19 vertices. -/
theorem nineteen : ∃ v : Fin 19 → Fin 4 → ℝ, IsPolytope v ∧ ProjectivelyUnique v :=
  PT4.R19.projectively_unique_19

/-- The facets of one such polytope are exactly the 26 rows of the printed table. -/
theorem nineteen_facets :
    ∃ v : Fin 19 → Fin 4 → ℝ, IsPolytope v ∧ ProjectivelyUnique v ∧
      ∀ Z : Set (Fin 19), (IsFace v Z ∧ Module.finrank ℝ (vectorSpan ℝ (v '' Z)) = 3) ↔
        ∃ f < 26, ∀ i : Fin 19, i ∈ Z ↔ (i : ℕ) ∈ PT4.R19.Tab19.getD f [] :=
  PT4.R19.r19

/-- There is a projectively unique 4-polytope with exactly 20 vertices. -/
theorem twenty : ∃ v : Fin 20 → Fin 4 → ℝ, IsPolytope v ∧ ProjectivelyUnique v :=
  PT4.R20.projectively_unique_20

/-- **Theorem 1.2.** Every vertex count from `d + 15` on occurs in dimension `d ≥ 4`. -/
theorem every_number (d : ℕ) (hd : 4 ≤ d) (N : ℕ) (hN : d + 15 ≤ N) :
    ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v := by
  rcases Nat.eq_or_lt_of_le hN with h | h
  · subst N
    exact PT4.R19.projectively_unique_all_dim d hd
  · exact PT4.R20.every_vertex_number_all_dim d hd N h

end CountingPolytopes.VertexNumbers
