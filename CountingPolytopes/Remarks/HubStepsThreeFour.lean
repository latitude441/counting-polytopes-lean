/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.HubSix.Closure

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 8.3 of "Projective uniqueness and the number of convex polytopes": the form Z in Step 3 and the vector y₄ in Step 4 as it is printed

=== HAND PROOF
Step 3. The row `Z` contains `Z₀ = (1;1,0;0,0)`, `Z₁ = (1;1,1;1,0)`, `Z₂ = (1;1-D,1+T;1,1)` and `h₂ = (0;0,0;-E,1)`; these four vectors are independent. The vector `(T-E; E-T,-D; D,DE)` is 0 at them: the values are
`T-E+E-T`, `T-E+E-T-D+D`, `(T-E)+(E-T)(1-D)-D(1+T)+D+DE` and `-DE+DE`. At `h₁ = (0;0,0;-H,1)` it has the value `D(E-H) > 0`, and the row is positive there. So the row is a positive multiple of this vector. Its values at `A₀` and `k₁` are `T-E` and
`K(T-E)-D`, and `A₀` and `k₁` are not on the row; so the two numbers are positive.
Step 4. The library has that `y₄` is a positive multiple of `((H-1)(T²-D); -G,0; -(G+HD²),D²)`. The sum of the printed multiples of `Z₂, Z₃, y₃` is this vector, coordinate by coordinate.

=== FIDELITY
Printed text (Section 8.3, Step 3): "The form Z is 0 at all Z_k and at h_2 and is positive at h_1. So Z=(T-E; E-T,-D; D,DE). It is positive at A_0 and k_1, so T-E>0, K(T-E)-D>0."
(Step 4): "With G=T²(t-T)+T²-D(t-T)-D+D³ this gives y_4=(HT²-2HD-D²) Z_2-(H²+HD-D) Z_3+(T²-D) y_3 = ((H-1)(T²-D); -G,0; -(G+HD²),D²)."
Lean: `form_Z_and_y4`: in each realization of `H_n` (`n ≥ 6`) with the coordinates of the paper (`Fr x`) there are such numbers. `Pm u P` means `u = r P` with `r > 0`. The library names are `f 2 = Z`, `s 0 = h₁`, `s 1 = h₂`, `s 2 = k₁`,
`s 5 = y₃`, `s 6 = y₄`; the coordinates `0, …, 4` are `α, p₀, p₁, q₀, q₁`. The coordinates of `Z₂` and `Z₃` are part of the statement.
Reader verdicts:
- `CountingPolytopes.HubStepsThreeFour.form_Z_and_y4`: SAME, Section 8.3, the form Z of Step 3 and y_4 of Step 4: The form Z, its two inequalities, G and both printed expressions of y_4 agree, up to positive factors. The frame is a hypothesis. E > H > K and the equation of Step 3 for t are not stated.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

open Module PT4 PT4.HubN PT4.HubS

namespace CountingPolytopes.HubStepsThreeFour

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {n : ℕ} {x : V → E5} {h : F → E5}

/-- **The form Z of Step 3 and the printed combination of Step 4.** -/
theorem form_Z_and_y4 (R : HubS.Real n x h) (hn : 6 ≤ n) (B : Fr x) : ∃ H D E K t T G : ℝ,
    T = H + D ∧ G = T ^ 2 * (t - T) + T ^ 2 - D * (t - T) - D + D ^ 3 ∧ 0 < D ∧
    Pm (x (.s 0)) ![0, 0, 0, -H, 1] ∧ Pm (x (.s 1)) ![0, 0, 0, -E, 1] ∧ Pm (x (.s 2)) ![0, -K, 1, 0, 0] ∧
    (∀ k, 2 * k ≤ n → h (.f 2) ⬝ᵥ x (.Z k) = 0) ∧ h (.f 2) ⬝ᵥ x (.s 1) = 0 ∧ 0 < h (.f 2) ⬝ᵥ x (.s 0) ∧
    Pm (h (.f 2)) ![T - E, E - T, -D, D, D * E] ∧ 0 < T - E ∧ 0 < K * (T - E) - D ∧
    ∃ Z2 Z3 y3 y4 : E5, Z2 = ![1, 1 - D, 1 + T, 1, 1] ∧ Z3 = ![1, 1 - D * (1 + T), 1 - D + T * (1 + T), 1 - D, 1 + T] ∧ y3 = ![0, -t, 1, -t, 1] ∧
      Pm (x (.Z 2)) Z2 ∧ Pm (x (.Z 3)) Z3 ∧ Pm (x (.s 5)) y3 ∧ Pm (x (.s 6)) y4 ∧
      y4 = (H * T ^ 2 - 2 * H * D - D ^ 2) • Z2 - (H ^ 2 + H * D - D) • Z3 + (T ^ 2 - D) • y3 ∧
      y4 = ![(H - 1) * (T ^ 2 - D), -G, 0, -(G + H * D ^ 2), D ^ 2] := by
  obtain ⟨T, D, C⟩ := R.chain hn B
  obtain ⟨H, k0⟩ := R.hubh hn B 0 (Or.inl rfl)
  obtain ⟨E, k1⟩ := R.hubh hn B 1 (Or.inr rfl)
  obtain ⟨K, k2⟩ := R.hubk hn B 2 (Or.inl rfl)
  obtain ⟨k4, hT, hD⟩ := R.step1 hn B (C.2 2 (by omega)) k0
  obtain ⟨t, k5⟩ := R.step2 hn B
  subst hT
  obtain ⟨q1, q2, q3, q4', r1⟩ := R.step3 hn B rfl hD (C.2 2 (by omega)) k0 k1 k2 k4 k5
  have c2 := C.2 2 (by omega)
  have c3 := C.2 3 (by omega)
  have k6 := R.step4 hn B hD c2 c3 k0 k5
  rw [PZ2] at c2
  rw [PZ3] at c3
  have f2 : Pm (h (.f 2)) ![H + D - E, E - (H + D), -D, D, D * E] := by
    refine R.fstep (R.iv4 (.Z 0) (.Z 1) (.Z 2) (.s 1) (.L 1) (.L 2) (.f 4) (.f 0) (by ok) (by ok) rfl) (by ok) (by ok) (v0 := .s 0) (by ok) rfl
      B.Z0 B.Z1 c2 k1 k0 (by simp) (by simp) (by simp; try ring) (by simp; try ring) ?_
    have : 0 < D * (E - H) := mul_pos hD q1
    simp; linarith
  refine ⟨H, D, E, K, t, H + D, HubN.Wt H D t, rfl, by rw [HubN.Wt]; ring, hD, k0, k1, k2, fun k hk => R.z (.f 2) (.Z k) (by ok) hk (by simp [HubS.Inc]),
    R.z (.f 2) (.s 1) (by ok) (by ok) rfl, R.p (.f 2) (.s 0) (by ok) (by ok) rfl, f2, q3, q4', _, _, _, _, rfl, rfl, rfl, c2, c3, k5, k6, ?_, rfl⟩
  funext i
  fin_cases i <;> simp [HubN.q4, HubN.Wt] <;> ring

end CountingPolytopes.HubStepsThreeFour

#print axioms CountingPolytopes.HubStepsThreeFour.form_Z_and_y4
