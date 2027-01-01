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
# Section 8.3 of "Projective uniqueness and the number of convex polytopes": Steps 3 to 6 in each realization

=== HAND PROOF
Step 3. The form `C = (c; T-E, K(T-E); -D, -DE)` is 0 at `h₂ = (0;0,0;-E,1)`, `k₁ = (0;-K,1;0,0)` and `y₂ = (0;-D,0;-T,1)`, for each number `c`. The rows `f₁` and `J` contain these three vertices and `y₃, y₇, y₈`, and
the three are independent. So `C` is 0 at `y₃, y₇, y₈`. At `y₃ = (0;-t,1;-t,1)` this is the equation (8.5).
Step 4. `y₄` is in the span of `Z₂, Z₃, y₃` and on `f₂` and `A`.
Step 5. `G₂` is 0 at `k₁, k₂, A₀, y₄` and positive at `A₁`. The vertex `y₅` is on the independent rows `A, A', G₁, G₂` and off `f₄`; the printed vector is 0 on these rows and positive on `f₄`.
Step 6. `y₆` is in the span of `Z₁, y₄, y₅`, and `α = q₀ = q₁` there. The printed combination has these properties, and its coordinate `q₁` is `D⁴(H-K) > 0`.

=== FIDELITY
Printed text (Section 8.3, Step 3): "The rows f_1 and J contain h_2,k_1,y_2,y_3,y_7,y_8. So y_3,y_7,y_8 are in the span of h_2,k_1,y_2. The form (0; T-E,K(T-E); -D,-DE) is 0 at these three vertices. So it is 0 at y_3:
(T-E)(K-t)+D(t-E)=0." (Step 7): "Let c be the number such that C=(c; T-E,K(T-E); -D,-DE) is 0 at Z_3. By Step 3, C is 0 at y_7 and y_8".
(Step 4): "With G=T^2(t-T)+T^2-D(t-T)-D+D^3 this gives y_4 = ((H-1)(T^2-D); -G, 0; -(G+HD^2), D^2)."
(Step 5): "G_2=(0;0,0;D^2,G+HD^2). [...] y_5=((H-1)(T^2-D)-D^2(H-K); -(G+HD^2), D^2; -(G+HD^2), D^2)."
(Step 6): "With V=G+HD^2+(H-1)(T^2-D)-D^2(H-K) we get D^2 y_6=(H-K)D^2(D^2+G+HD^2) Z_1 - V y_4 + (V+D^2(H-K)) y_5. The coordinate q_1 of the right side is D^4(H-K)>0, so the sign is correct."
Lean: `steps_3_to_6`: in each realization of `H_n` (`n ≥ 6`) with the coordinates of the paper (`Fr x`: the chain vertices `A₀, Z₀, A₁, Z₁, A₂` are positive multiples of the printed vectors) there are such numbers, and the
vertices and the form are positive multiples of the printed vectors (`Pm u P`: `u = r P` with `r > 0`). The library names are `s 0 = h₁`, `s 1 = h₂`, `s 2 = k₁`, `s 3 = k₂`, `s j = y_{j-2}` for `4 ≤ j ≤ 14`, `f 12 = G₂`.
The coordinates `0, …, 4` are `α, p₀, p₁, q₀, q₁`. The number `c` is arbitrary, so the statement on `C` contains the one of Step 7.
Reader verdicts:
- `CountingPolytopes.HubStepsThreeToSix.steps_3_to_6`: WEAKER, Section 8.3, Steps 3 to 6; the form C at y_7 and y_8: Missing: the form Z of Step 3 (`HubSteps.normal_form` gives it) and in Step 4 the expression of y_4 by Z_2, Z_3 and y_3 (`HubSteps.steps_4_to_6` gives it). All other results of Steps 3 to 6 and the form C at y_7, y_8 are there, in the basis of Section 8.2.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/

open Module PT4 PT4.HubN PT4.HubS

namespace CountingPolytopes.HubStepsThreeToSix

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {n : ℕ} {x : V → E5} {h : F → E5}

/-- **Steps 3 to 6 in each realization.** -/
theorem steps_3_to_6 (R : HubS.Real n x h) (hn : 6 ≤ n) (B : Fr x) : ∃ H D E K K' t T G V : ℝ,
    T = H + D ∧ G = T ^ 2 * (t - T) + T ^ 2 - D * (t - T) - D + D ^ 3 ∧ V = G + H * D ^ 2 + (H - 1) * (T ^ 2 - D) - D ^ 2 * (H - K) ∧
    0 < D ∧ H < E ∧ K < H ∧ 0 < T - E ∧ 0 < K * (T - E) - D ∧
    Pm (x (.s 0)) ![0, 0, 0, -H, 1] ∧ Pm (x (.s 1)) ![0, 0, 0, -E, 1] ∧ Pm (x (.s 2)) ![0, -K, 1, 0, 0] ∧ Pm (x (.s 3)) ![0, -K', 1, 0, 0] ∧
    Pm (x (.s 4)) ![0, -D, 0, -T, 1] ∧ Pm (x (.s 5)) ![0, -t, 1, -t, 1] ∧
    (∀ c : ℝ, ![c, T - E, K * (T - E), -D, -(D * E)] ⬝ᵥ x (.s 5) = 0 ∧ ![c, T - E, K * (T - E), -D, -(D * E)] ⬝ᵥ x (.s 9) = 0 ∧
      ![c, T - E, K * (T - E), -D, -(D * E)] ⬝ᵥ x (.s 10) = 0) ∧
    (T - E) * (K - t) + D * (t - E) = 0 ∧
    Pm (x (.s 6)) ![(H - 1) * (T ^ 2 - D), -G, 0, -(G + H * D ^ 2), D ^ 2] ∧
    Pm (h (.f 12)) ![0, 0, 0, D ^ 2, G + H * D ^ 2] ∧
    Pm (x (.s 7)) ![(H - 1) * (T ^ 2 - D) - D ^ 2 * (H - K), -(G + H * D ^ 2), D ^ 2, -(G + H * D ^ 2), D ^ 2] ∧
    ∃ r : E5, r = ((H - K) * D ^ 2 * (D ^ 2 + G + H * D ^ 2)) • ![1, 1, 1, 1, 0] - V • ![(H - 1) * (T ^ 2 - D), -G, 0, -(G + H * D ^ 2), D ^ 2]
        + (V + D ^ 2 * (H - K)) • ![(H - 1) * (T ^ 2 - D) - D ^ 2 * (H - K), -(G + H * D ^ 2), D ^ 2, -(G + H * D ^ 2), D ^ 2] ∧
      Pm (x (.s 8)) r ∧ r 4 = D ^ 4 * (H - K) ∧ 0 < r 4 := by
  obtain ⟨T, D, C⟩ := R.chain hn B
  obtain ⟨H, k0⟩ := R.hubh hn B 0 (Or.inl rfl)
  obtain ⟨E, k1⟩ := R.hubh hn B 1 (Or.inr rfl)
  obtain ⟨K, k2⟩ := R.hubk hn B 2 (Or.inl rfl)
  obtain ⟨K', k3⟩ := R.hubk hn B 3 (Or.inr rfl)
  obtain ⟨k4, hT, hD⟩ := R.step1 hn B (C.2 2 (by omega)) k0
  obtain ⟨t, k5⟩ := R.step2 hn B
  subst hT
  obtain ⟨q1, q2, q3, q4', r1⟩ := R.step3 hn B rfl hD (C.2 2 (by omega)) k0 k1 k2 k4 k5
  have k6 := R.step4 hn B hD (C.2 2 (by omega)) (C.2 3 (by omega)) k0 k5
  have g2 := R.stepG2 hn B hD k2 k3 k6
  have k7 := R.step5 hn B hD k0 k2 k3 k6
  have k8 := R.step6 hn B hD q2 k6 k7
  have w : HubN.Wt H D t = (H + D) ^ 2 * (t - (H + D)) + (H + D) ^ 2 - D * (t - (H + D)) - D + D ^ 3 := by rw [HubN.Wt]; ring
  refine ⟨H, D, E, K, K', t, H + D, HubN.Wt H D t, _, rfl, w, rfl, hD, by linarith, by linarith, q3, q4', k0, k1, k2, k3, k4, k5, fun c => ?_, r1, k6, g2, k7, _, rfl, ?_, ?_, ?_⟩
  · exact R.hexa _ (k1.zero' (by simp <;> ring)) (k2.zero' (by simp <;> ring)) (k4.zero' (by simp <;> ring))
  · refine k8.scale (a := D ^ 2) (by positivity) ?_
    funext i
    fin_cases i <;> simp [HubN.q6, HubN.Wt] <;> ring
  · simp; ring
  · have e : (0 : ℝ) < D ^ 4 * (H - K) := by positivity
    refine e.trans_eq ?_
    simp; ring

end CountingPolytopes.HubStepsThreeToSix

#print axioms CountingPolytopes.HubStepsThreeToSix.steps_3_to_6
