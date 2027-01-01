/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.SmallRemarks

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

"Projective uniqueness and the number of convex polytopes", Section 10, "Other forced configurations": positivity selects the eigenvector of the path.

=== HAND PROOF
Let the path have the vertices 0, …, m-1, let A be its matrix, λ = 2cos(π/(m+1)), and h the vector (h(1), …, h(m)) with Ah = λh and h > 0.
1. Let Ay = λy and y_0 = 0. Then y = 0. By induction let y_i = 0 for all i ≤ p, and let p + 1 < m. The equation at the vertex p says that the sum of y over the neighbours of p is λy_p = 0. The neighbours are p + 1 and, for p > 0, p - 1. So y_{p+1} = 0.
2. Let x > 0 and Ax = κx. Then κ = λ (`path_eigenvector`). Let c = x_0/h_0 > 0. The vector y = x - ch has Ay = λy and y_0 = 0. By 1, x = ch.
3. Conversely, each vector ch with c > 0 is positive, and A(ch) = λ(ch).

=== STATEMENTS AND FIDELITY
Reader verdicts:
- `CountingPolytopes.PathVector.positive_eigenvector_iff`: SAME, Section 10, "positivity selects this eigenvector": The positive eigenvectors are exactly the positive multiples of h, with the eigenvalue 2cos(pi/n).
- `CountingPolytopes.PathVector.positive_eigenvector_iff`: WEAKER, Section 4.3, the proof of Lemma 4.4: Missing: 2cos(pi/n) is the largest eigenvalue. `CountingPolytopes.SmallRemarks.path_eigenvector` has it.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
Printed: "In the proof of Lemma 4.4 the numbers h(1),…,h(n-1) are a positive eigenvector of the adjacency matrix of a path with n-1 vertices. The incidences give the recursion, and positivity selects this eigenvector."
* positive_eigenvector_iff : for the path with m = n - 1 ≥ 1 vertices, a vector x and a number κ: x is a positive eigenvector with the eigenvalue κ if and only if κ = 2cos(π/n) and x is a positive multiple of h. So the positive eigenvector is unique up to a positive factor.
* `SmallRemarks.heights m` is (h(1), …, h(n-1)) with h(j) = sin(jπ/n)/sin(π/n), and `SmallRemarks.pathMatrix m` is the adjacency matrix of the path.
Difference: the sentence "the incidences give the recursion" is about the proof of Lemma 4.4 and is not stated here.
-/

namespace CountingPolytopes.PathVector

open SmallRemarks

/-- a solution of the equations of the path that is 0 at the first vertex is 0 -/
theorem zero_of_first {m : ℕ} (hm : 1 ≤ m) (κ : ℝ) (y : Fin m → ℝ) (h : (pathMatrix m).mulVec y = κ • y) (h0 : y ⟨0, hm⟩ = 0) : y = 0 := by
  have key : ∀ (p : ℕ) (hp : p < m), y ⟨p, hp⟩ = 0 := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro hp
      rcases p with _ | p
      · exact h0
      have hp' : p < m := by omega
      have e : ∑ j, pathMatrix m ⟨p, hp'⟩ j * y j = κ * y ⟨p, hp'⟩ := congrFun h ⟨p, hp'⟩
      rw [ih p (by omega) hp', mul_zero, Finset.sum_eq_single (⟨p + 1, hp⟩ : Fin m)] at e
      · rwa [pathMatrix_apply, ite_eq_left rfl, ite_eq_right (by show ¬ p = p + 1 + 1; omega), add_zero, one_mul] at e
      · intro j _ hj
        by_cases hlt : (j : ℕ) < p + 1
        · rw [show y j = 0 from ih j hlt j.2, mul_zero]
        · have a1 : ¬ (j : ℕ) = p + 1 := fun e => hj (Fin.ext e)
          rw [pathMatrix_apply, ite_eq_right a1, ite_eq_right (by show ¬ p = (j : ℕ) + 1; omega), add_zero, zero_mul]
      · simp
  funext i
  exact key i i.2

/-- **Positivity selects the eigenvector.** For the path with `m = n - 1 ≥ 1` vertices, `x` is a positive eigenvector with the eigenvalue `κ` if and only if `κ = 2cos(π/n)` and `x`
is a positive multiple of `(h(1), …, h(n-1))`. -/
theorem positive_eigenvector_iff (m : ℕ) (hm : 1 ≤ m) (κ : ℝ) (x : Fin m → ℝ) :
    ((∀ i, 0 < x i) ∧ (pathMatrix m).mulVec x = κ • x) ↔ κ = 2 * Real.cos (Real.pi / (m + 1)) ∧ ∃ c : ℝ, 0 < c ∧ x = c • heights m := by
  constructor
  · rintro ⟨hx, h⟩
    have hκ := (path_eigenvector m hm).2.2.2 κ x hx h
    refine ⟨hκ, x ⟨0, hm⟩ / heights m ⟨0, hm⟩, div_pos (hx _) (heights_pos _), ?_⟩
    refine sub_eq_zero.1 (zero_of_first hm κ _ ?_ ?_)
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, h, heights_eigen, ← hκ, smul_sub, smul_comm]
    · show x ⟨0, hm⟩ - x ⟨0, hm⟩ / heights m ⟨0, hm⟩ * heights m ⟨0, hm⟩ = 0
      rw [div_mul_cancel₀ _ (heights_pos _).ne', sub_self]
  · rintro ⟨rfl, c, hc, rfl⟩
    exact ⟨fun i => mul_pos hc (heights_pos i), by rw [Matrix.mulVec_smul, heights_eigen, smul_comm]⟩

end CountingPolytopes.PathVector
