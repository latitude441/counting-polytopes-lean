/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.CountLaws
public import CountingPolytopes.Remarks.ToricRational

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 5 of "Projective uniqueness and the number of convex polytopes": the slack ideals of the types of Theorem 5.7 are not toric

=== HAND PROOF
Theorem 5.7 in its Lean form `count_large_fields` gives `c > 0` and, for all large `N`, the types. For each of them and each number field `L` with the coordinates of an equivalent polytope, `c N ≤ [L:ℚ]`. For `N > 1/c` this excludes `L = ℚ`. So the slack ideal
is not toric, by `ToricRational.not_toric_of_degree`.

=== FIDELITY
Printed text (after Theorem 5.7): "The slack ideals of these types are not toric, by [GMTW, Corollary 5.1]." A consequence, which is not printed: "If N>1/c, then no polytope of these types has rational coordinates, by (a) for L=ℚ."
Lean: `large_types_not_toric`: for `d ≥ 4` and `ε > 0` there is `c > 0` such that for all large `N` there are at least `N^((d(⌊d/2⌋-1)-ε)N)` projectively unique `d`-polytopes with `N` vertices, no two of them equivalent, and for `N > 1/c` none of them has an equivalent
polytope with rational coordinates and none of their slack ideals is toric. These are the types of `count_large_fields`. The cited corollary is not a hypothesis.
Reader verdicts:
- `CountingPolytopes.SlackLargeFields.large_types_not_toric`: WEAKER, after Theorem 5.7: Missing: that its types are those of Theorem 5.7. It gives a family of the same size with both conclusions, but without part (a) and part (b), so its c is not tied to the printed one. `LargeFieldTypes.large_field_types` has all of this for one family.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

open Module PL.F2

namespace CountingPolytopes.SlackLargeFields

/-- **The types of Theorem 5.7 have no rational coordinates and their slack ideals are not toric.** -/
theorem large_types_not_toric (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ K ∧
      (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧
      (1 / c < N → ∀ t, (∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℚ), PU6.IsPolytope (fun i k => (w i k : ℝ)) → ¬ PU6.CombEquiv (v t) (fun i k => (w i k : ℝ))) ∧
        ¬ IsToric (slackIdeal (v t))) := by
  obtain ⟨c, hc, N0, h⟩ := CountingPolytopes.CountLaws.count_large_fields d hd ε hε
  refine ⟨c, hc, N0, fun N hN => ?_⟩
  obtain ⟨K, v, h1, h2, h3, h4⟩ := h N hN
  refine ⟨K, v, h1, h2, h3, fun hc' t => ⟨fun κ _ w hw e => ?_, ToricRational.not_toric_of_degree (h2 t).1 (h2 t).2 hc hc' fun κ _ w hw e L _ hL => (h4 t κ w hw e).2 L hL⟩⟩
  have := (h4 t κ _ hw e).2 ⊥ fun i j => IntermediateField.algebraMap_mem _ (w i j)
  rw [IntermediateField.finrank_bot, Nat.cast_one] at this
  rw [div_lt_iff₀ hc] at hc'
  linarith

end CountingPolytopes.SlackLargeFields

#print axioms CountingPolytopes.SlackLargeFields.large_types_not_toric
