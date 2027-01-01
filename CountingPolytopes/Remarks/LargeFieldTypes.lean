/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.SlackLargeFields
public import Library.PaperForms.ProjectiveImages

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 5.7 of "Projective uniqueness and the number of convex polytopes": one family of types with parts (a), (b) and the two consequences

SOURCE. Theorem 5.7 and the first two sentences of the text after its proof.

=== HAND PROOF
Theorem 5.7 in its Lean form `count_large_fields` gives `c > 0`, `N₀` and, for each `N ≥ N₀`, the polytopes `v_t`, with (a) and (b) for each polytope `w` that is combinatorially equivalent to some `v_t`. Let `N > 1/c`.
(1) Suppose that all coordinates of `w` are rational. Then they are in the number field `ℚ ⊂ ℝ`, which has degree 1. So (a) gives `cN ≤ 1`, a contradiction.
(2) `v_t` is projectively unique, so `w` is a projective image of `v_t`, and a projective image of a projectively unique polytope is projectively unique. Suppose that the slack ideal of `w` is toric. By `ToricRational.rational_of_toric` there is a polytope
with rational coordinates that is combinatorially equivalent to `w`, and so to `v_t`. This contradicts (1).

=== FIDELITY
Text of an earlier version of the paper (Theorem 5.7; the present part (a) is in `OneLeastField.lean`): "Let d ≥ 4 and ε > 0. There is a number c > 0 with the following property. For all sufficiently large N there are at least N^((d(⌊d/2⌋-1)-ε)N) combinatorial types of projectively unique d-polytopes with exactly N vertices such that for
each polytope Q of one of these types (a) each number field L ⊂ ℝ that contains all vertex coordinates of Q has degree at least cN over ℚ; (b) the vertices of Q do not lie on a sphere."
Printed text (after the proof): "The slack ideals of these types are not toric, by [GMTW, Corollary 5.1]." A consequence, which is not printed: "If N > 1/c, then no polytope of these types has rational coordinates, by (a) for L = ℚ."
Lean: `large_field_types` has one constant `c` and one family `v` for all four statements. The types are given by `K` polytopes, no two of them combinatorially equivalent, with `K` at least the printed number. The clauses (a), (b), "not all coordinates are rational" and
"the slack ideal is not toric" are for each polytope `w` that is combinatorially equivalent to one of them, with any finite set `κ` of names of the vertices. The cited corollary is not a hypothesis: `rational_of_toric` proves the implication that is used.
Reader verdicts:
- `CountingPolytopes.LargeFieldTypes.large_field_types`: SAME, Theorem 5.7 and the two sentences after its proof: c depends on d and epsilon only and comes before N; the count, exactly N vertices, uniqueness, inequivalence, (a), (b), and for N > 1/c no rational coordinates and a slack ideal that is not toric. "Toric" is the definition of the cited paper.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

open Module PL.F2

namespace CountingPolytopes.LargeFieldTypes

/-- **Theorem 5.7 with its two consequences, for one family of types.** For `d ≥ 4` and `ε > 0` there is `c > 0` such that for all large `N` there are at least `N ^ ((d (⌊d/2⌋ - 1) - ε) N)` projectively unique `d`-polytopes with exactly `N` vertices, no two of
them combinatorially equivalent, such that for each polytope `w` that is combinatorially equivalent to one of them: (a) each number field that contains all vertex coordinates of `w` has degree at least `c N`; (b) the vertices of `w` are not on a sphere; and if
`N > 1/c`, then `w` does not have rational coordinates and its slack ideal is not toric. -/
theorem large_field_types (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ K ∧
      (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧
      ∀ t, ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ), PU6.IsPolytope w → PU6.CombEquiv (v t) w →
        (∀ (L : IntermediateField ℚ ℝ) [FiniteDimensional ℚ L], (∀ i j, w i j ∈ L) → c * N ≤ finrank ℚ L) ∧
        (∀ (z : Fin d → ℝ) (R : ℝ), ¬ ∀ i, ∑ j, (w i j - z j) ^ 2 = R) ∧
        (1 / c < N → (¬ ∀ i j, ∃ q : ℚ, w i j = q) ∧ ¬ IsToric (slackIdeal w)) := by
  obtain ⟨c, hc, N0, h⟩ := CountingPolytopes.CountLaws.count_large_fields d hd ε hε
  refine ⟨c, hc, N0, fun N hN => ?_⟩
  obtain ⟨K, v, h1, h2, h3, h4⟩ := h N hN
  refine ⟨K, v, h1, h2, h3, fun t κ _ w hw e => ⟨(h4 t κ w hw e).2, (h4 t κ w hw e).1, fun hc' => ?_⟩⟩
  -- (1): no equivalent polytope has rational coordinates
  have no : ∀ (μ : Type) [Fintype μ] (u : μ → Fin d → ℝ), PU6.IsPolytope u → PU6.CombEquiv (v t) u → ¬ ∀ i j, ∃ q : ℚ, u i j = q := by
    intro μ _ u hu eu hq
    have := (h4 t μ u hu eu).2 ⊥ fun i j => by
      obtain ⟨q, hq⟩ := hq i j
      rw [hq]; exact IntermediateField.algebraMap_mem _ q
    rw [IntermediateField.finrank_bot, Nat.cast_one] at this
    rw [div_lt_iff₀ hc] at hc'
    linarith
  refine ⟨no κ w hw e, fun hT => ?_⟩
  -- (2): the slack ideal
  obtain ⟨σ, hσ⟩ := e
  have pu : PU6.ProjectivelyUnique w := PL.U3.proj_unique ((h2 t).2 κ w hw σ hσ) (h2 t).2
  obtain ⟨q, q1, ⟨τ, hτ⟩, -⟩ := ToricRational.rational_of_toric hw pu hT
  exact no κ _ q1 ⟨σ.trans τ, PT4.G.comb_trans hσ hτ⟩ fun i j => ⟨q i j, rfl⟩

end CountingPolytopes.LargeFieldTypes

#print axioms CountingPolytopes.LargeFieldTypes.large_field_types
