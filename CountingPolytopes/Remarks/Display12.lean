/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CountingPolytopes.Remarks.TableBounds

/-!
# Section 1 of "Projective uniqueness and the number of convex polytopes": display (1.2) with both halves in one theorem

The hand proof and the fidelity statement are in the comment before the theorem.

Reader verdict:
- `CountingPolytopes.TypeBounds.display_1_2_printed`: SAME, Section 1, display (1.2): Both inequalities with the printed constants. The theorem of Alon is a named hypothesis of the whole statement, so here the first inequality is also conditional on it; the paper uses it only for the second one.
A separate reader read the Lean statements and their definitions alone, without the proofs, and then compared them with the printed text.
-/

namespace CountingPolytopes.TypeBounds

open UniquePolytopes.Remark13

/-- **Display (1.2), both halves, with the printed constants.**

Printed words: "Let u(d,N) be the number of types of projectively unique d-polytopes with N vertices. [...] For each d≥4, each ε>0 and all large N we have
N^{(d(⌊d/2⌋-1)-ε)N} ≤ u(d,N) ≤ N^{(d²-1+ε)N}, (1.2)
where the second inequality uses [Alon, Theorem 5.1]."

Hand proof. Left half: by Theorem 1.1 there are, for all large N, at least N^{(d(⌊d/2⌋-1)-ε)N} projectively unique d-polytopes with N vertices of pairwise
different types, and u(d,N) counts these types (`lower`). Right half: let t(d,N) be the number of all types without labels; u(d,N) ≤ t(d,N), since it counts
some of them (`unique_le`). By the theorem of Alon there are at most N^{(d²+η)N} labelled types for large N. A type has N! labellings divided by the number of
its automorphisms, and an automorphism of the face lattice of a d-polytope is fixed by the images of the vertices of a flag, so there are at most N^d of them.
Hence t(d,N) · N! ≤ N^d · (number of labelled types), and N! ≥ N^{(1-η)N} for large N. So t(d,N) ≤ N^{(d²-1+ε)N} (`TableBounds.bounds`, third part).
Take the larger of the two thresholds for N.

Fidelity.
* u(d,N) is `uniqueNumber N d`: the number of the classes, under isomorphism of face lattices, of the families of N points of ℝ^d that are the vertices of a
  d-polytope (affine span ℝ^d, convex position), where the class has a projectively unique member.
* "For all large N" is `∃ N0, ∀ N ≥ N0`; N0 depends on d and ε. The powers are real powers of the real number N, and d² - 1 is computed in ℝ.
* The right half uses the published bound of Alon (N. Alon, The number of polytopes, configurations and real matroids, Mathematika 33 (1986), Theorem 5.1) as the
  named hypothesis `Alon_Theorem_5_1` (at most N^{(d²+ε)N} labelled types for d ≥ 4, ε > 0 and large N). The print cites the same theorem. The left half does not
  use it, but in this theorem the hypothesis stands before both halves; the left half without it is `lower`.
* There is no other difference from the printed display. -/
theorem display_1_2_printed (alon : Alon_Theorem_5_1) (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ uniqueNumber N d ∧
      (uniqueNumber N d : ℝ) ≤ (N : ℝ) ^ (((d : ℝ) ^ 2 - 1 + ε) * N) := by
  obtain ⟨-, ⟨N1, h1⟩, h3⟩ := CountingPolytopes.TableBounds.bounds d hd ε hε
  obtain ⟨N2, h2⟩ := h3 alon
  exact ⟨max N1 N2, fun N hN => ⟨h1 N ((le_max_left _ _).trans hN),
    le_trans (by exact_mod_cast unique_le N d) (h2 N ((le_max_right _ _).trans hN))⟩⟩

end CountingPolytopes.TypeBounds

#print axioms CountingPolytopes.TypeBounds.display_1_2_printed
