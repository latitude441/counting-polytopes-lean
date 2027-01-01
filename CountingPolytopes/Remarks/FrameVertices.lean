/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.CoreOddGen

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Introduction of "Projective uniqueness and the number of convex polytopes": the images of at most 3k+2 vertices determine the map

=== HAND PROOF
Let `γ, γ'` be linear maps with `γ'(x) = r_x γ(x)` for the `3k` vectors `v^l_0, v^l_1, v^l_2` and, for odd `d`, the two apexes, and let `γ` be injective. For each `l ≥ 2` the relation
`v^l_0 - 2cosθ v^l_1 + v^l_2 = v^1_0 - 2cosθ v^1_1 + v^1_2` has six coefficients that are not 0, and it is the only one between the six vectors. So the six numbers `r_x` are equal. For odd `d`, `a_+ + a_- = 2o` is a multiple of
the same vector. So all `r_x` are equal, and the vectors span the space. These are the library theorems `frame_even` and `frame_odd`.

=== FIDELITY
Printed text (Introduction): "It holds because, by the first fact, an equivalence between two of the polytopes is induced by a linear map, and the images of at most 3k+2 vertices determine this map up to a positive factor." (Section 4): "We claim that γ is
determined, up to a positive factor, by the images of the 3k+2δ rays of v^l_0, v^l_1, v^l_2 (1 ≤ l ≤ k), a_+, a_- (if δ=1)."
Lean: `determined_even` (d = 2k, 3k vertices) and `determined_odd` (d = 2k+1, 3k+2 vertices), with the count. `pv l j` is the vector of the vertex `v^l_j`, `ap k b` the two apexes, `Sp k` is `R^{2k+1}`. The hypothesis is that the rays of the
images are equal (positive factors); the conclusion is one positive factor for the whole space. `n ≥ 7` is weaker than the condition of the paper.
Reader verdicts:
- `CountingPolytopes.FrameVertices.determined_even`: STRONGER, Section 1, 3k+2 vertices, even d: Even d, 3k rays: n >= 7 (paper: n >= 55), any injective linear map, any target.
- `CountingPolytopes.FrameVertices.determined_odd`: STRONGER, Section 1, 3k+2 vertices, odd d: Odd d, 3k+2 rays: n >= 7 (paper: n >= 55), any injective linear map, any target. The two end points are the printed a_+, a_- after a linear change of coordinates and factors 2.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/

open Module PT4.Cap PT4.Dim

namespace CountingPolytopes.FrameVertices

/-- **Even dimension `d = 2k`**: the images of the rays of `3k ≤ 3k + 2` vertices determine the map up to a positive factor. -/
theorem determined_even {k n : ℕ} (hk : 2 ≤ k) (hn : 7 ≤ n) {W : Type} [AddCommGroup W] [Module ℝ W] (γ γ' : Sp k →ₗ[ℝ] W) (hγ : Function.Injective γ)
    (h : ∀ q : Fin k × Fin 3, ∃ r : ℝ, 0 < r ∧ γ' (pv q.1 ((q.2 : ℕ) : ZMod n)) = r • γ (pv q.1 ((q.2 : ℕ) : ZMod n))) :
    Fintype.card (Fin k × Fin 3) = 3 * k ∧ ∃ r : ℝ, 0 < r ∧ ∀ x, γ' x = r • γ x := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  choose r h0 h1 using h
  exact ⟨by simp; ring, r (0, 0), h0 _, CoreG.frame_even hn (by omega) γ' γ hγ r h1⟩

/-- **Odd dimension `d = 2k + 1`**: the images of the rays of `3k + 2` vertices determine the map up to a positive factor. -/
theorem determined_odd {k n : ℕ} (hk : 2 ≤ k) (hn : 7 ≤ n) {W : Type} [AddCommGroup W] [Module ℝ W] (γ γ' : (Sp k × ℝ) →ₗ[ℝ] W) (hγ : Function.Injective γ)
    (h : ∀ q : Fin k × Fin 3, ∃ r : ℝ, 0 < r ∧ γ' (pv q.1 ((q.2 : ℕ) : ZMod n), 0) = r • γ (pv q.1 ((q.2 : ℕ) : ZMod n), 0))
    (h' : ∀ b : Bool, ∃ r : ℝ, 0 < r ∧ γ' (ap k b) = r • γ (ap k b)) :
    Fintype.card (Fin k × Fin 3 ⊕ Bool) = 3 * k + 2 ∧ ∃ r : ℝ, 0 < r ∧ ∀ x, γ' x = r • γ x := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  choose r h0 h1 using h
  choose r' _ h1' using h'
  exact ⟨by simp; ring, r (0, 0), h0 _, CoreG.frame_odd hn (by omega) γ' γ hγ r r' h1 h1'⟩

end CountingPolytopes.FrameVertices

#print axioms CountingPolytopes.FrameVertices.determined_even
#print axioms CountingPolytopes.FrameVertices.determined_odd
