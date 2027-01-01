/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.HubSteps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 8.3 of "Projective uniqueness and the number of convex polytopes": Steps 1 to 14 in one theorem, with the same numbers

SOURCE. Section 8.3, Steps 1 to 14.

=== HAND PROOF
All steps are for one realization in the coordinates of Section 8.2, and each step uses the numbers of the earlier steps.
Spans. If a vertex `v` and three independent vertices `a, b, c` are on two rows `f, g` that are independent, then `v` is in the span of `a, b, c`, because the common zero space of `f, g` has dimension 3. The independence of `a, b, c` is a triangular pattern of the table. The pairs of rows are: `f₁, J` for `y₃, y₇, y₈`;
`Z', E₁` for `y₄`; `f₆, f₇` and `G₁, G₃` for `y₆`; `E₂, E₃` for `y₆` in Step 7; `E₁, E₂` for `y₉`; `P, Q` for `y₉` in Step 11; `A', P` and `A', O` for `y₁₁`; `f₅, f₆` and `f₆, X` for `y₁₂`.
Steps 1 to 6 are the lemmas `step1` to `step6` of the library: a vertex on four independent rows is determined up to a factor, and one more row gives the sign. The form `Z` is 0 at `Z₀, Z₁, Z₂, h₂`.
Step 7. `C` is 0 at `h₂, k₁, y₂` for each `c`, so at `y₇, y₈`; with the printed `c` it is 0 at `Z₃`, so at `y₆`. With (8.5) this gives (8.6) (`Real.cond2`). `A > 0` at `Z₁, Z₂, Z₃` gives `H > 0`, `HT - D > 0`, `Θ > 0`. If `t = K + D`, (8.5) is `D(K - H) = 0`, which is false. (8.5) times `-K` gives
`(K(T-E)-D)(t-K-D) = -D(HK+DK-tK-D+t-K)`, and the left side is not 0. So `t = D² + T`. With `s = (E-H)/(T-E)` we have `(T-E)(1+s) = D`, and (8.5) becomes `D(K - H + D²s) = 0`. Then `K(T-E) - D = (T-E)Λ`, so `Λ > 0`.
Steps 8 to 14. The forms and vertices are found in the printed order (`g13, step8, g15, g16, step9, g1, g19, step10, eq1, eq2, step11, step12, eq3, step13, g12, step14` of the library). The values are polynomial identities (`HubSteps.steps_8_to_10`, `steps_11_12`), and their factors are positive by (8.9).
Step 11: `G₁ - α` is 0 at `A₀` because `G₁(A₀) = α(A₀)`, and at `y₇, y₁₀` because they are on `G₁` and `f₁ = α`. So it is 0 at `y₉`. Step 13: `P(k₂) = -κ₂P_{p₀} + P_{p₁} = 0`, and `P_{p₀} = P(Z₀) > 0`.

=== FIDELITY
Printed text: the paragraphs "Step 1: y_2." to "Step 14: y_{10}." of Section 8.3 with the displays (8.4) to (8.12). The doc comment of each field of `Steps` says which step it is.
Lean: `steps_1_to_14`: for each realization of `H_n`, `n ≥ 6`, in the coordinates of Section 8.2 (`Fr x`: `A₀, Z₀, A₁, Z₁, A₂` are positive multiples of the printed vectors, and the lines of `h₁, h₂` and of `k₁, k₂` have the printed place) there is ONE list of numbers `H, D, s, E, K, K', t, T, G, V, c, Λ, Θ` with the statements
of all steps. In Lean `V` is `W`, `Λ` is `L` and `Θ` is `Th`. `Pm u P` means `u = r P` with `r > 0`; the vertices and the rows are given up to a positive factor, as in the paper. `In3 v a b c` means that `v` is in the span of `a, b, c`.
`PA T D k`, `PZ T D k` are the chain vectors of Section 8.2, and `z2, z3` are `Z₂, Z₃`. `pt i`, `fm i` are the polynomial vectors of Appendix A (`HubSteps.printed_points`, `printed_forms`), and `E1, E2, E3` are the printed `e₁, e₂, e₃` (`HubSteps.printed_equations`). That a row contains a vertex is a part of the hypothesis
`HubS.Real n x h` (the table). The row `J` is `Om` in Lean. The form of Step 3 is written as `(0; T-E, K(T-E); -D, -DE)`; Step 7 has the same form with the first coordinate `c`.
Reader verdicts:
- `CountingPolytopes.HubStepsTogether.steps_1_to_14`: SAME, Section 8.3, Steps 1 to 14 with the same numbers: All displayed vectors, forms, identities, signs and e_1 = e_2 = e_3 = 0 of the fourteen steps, with one list of numbers. The coordinates of Section 8.2 are a hypothesis, as in the text. The sentence after Step 14 ("in each realization ... there are a basis ... and numbers ...") is not covered by this theorem alone; `HubSteps.normal_form` states it.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

open Module PT4 PT4.HubN PT4.HubS

namespace CountingPolytopes.HubStepsTogether

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- the vector `v` is in the span of `a, b, c` -/
def In3 (v a b c : E5) : Prop := v ∈ Submodule.span ℝ {a, b, c}

theorem in3 {v a b c : E5} (H : ∀ C : E5, C ⬝ᵥ a = 0 → C ⬝ᵥ b = 0 → C ⬝ᵥ c = 0 → C ⬝ᵥ v = 0) : In3 v a b c := by
  by_contra hv
  obtain ⟨φ, h1, h2⟩ := Submodule.exists_le_ker_of_notMem hv
  refine h1 ?_
  have hφ : ∀ u ∈ Submodule.span ℝ {a, b, c}, φ u = 0 := fun u hu => h2 hu
  have e : ∀ u : E5, φ u = (fun i => φ (Pi.single i 1)) ⬝ᵥ u := fun u => by
    conv_lhs => rw [← Finset.univ_sum_single u]
    rw [map_sum, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Pi.single i (u i) : E5) = u i • Pi.single i 1 by rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul, mul_comm]
  have z : ∀ u ∈ ({a, b, c} : Set E5), φ u = 0 := fun u hu => hφ u (Submodule.subset_span hu)
  rw [e]
  exact H _ (by rw [← e]; exact z a (by simp)) (by rw [← e]; exact z b (by simp)) (by rw [← e]; exact z c (by simp))

theorem in2 {v a b : E5} (p q : ℝ) (e : v = p • a + q • b) : v ∈ Submodule.span ℝ {a, b} := Submodule.mem_span_pair.2 ⟨p, q, e.symm⟩

/-- **The statements of the fourteen steps** for a realization `x, h` of the table `H_n` and the numbers of the text: `H = η₁`, `E = η₂`, `K = κ₁`, `K' = κ₂`, and `D, T, t, G, V, c, s, Λ, Θ`. The names of the vertices are `s 0 = h₁`, `s 1 = h₂`, `s 2 = k₁`,
`s 3 = k₂`, `s j = y_{j-2}` for `4 ≤ j ≤ 14`. The names of the rows are `f 0 = A`, `f 1 = A'`, `f 2 = Z`, `f 6 = f₃`, `f 11 = G₁`, `f 12 = G₂`, `f 13 = G₃`, `f 15 = E₁`, `f 16 = E₂`, `f 19 = P`. The coordinates `0, …, 4` are `α, p₀, p₁, q₀, q₁`. -/
structure Steps (x : V → E5) (h : F → E5) (H D s E K K' t T G W c L Th : ℝ) : Prop where
  /-- Step 1: `h₁`, `y₂`, the form `A`, `T = H + D` and `D > 0` -/
  step1 : Pm (x (.s 0)) ![0, 0, 0, -H, 1] ∧ Pm (x (.s 4)) ![0, -D, 0, -T, 1] ∧ Pm (h (.f 0)) ![0, 1, H, -1, -H] ∧ T = H + D ∧ 0 < D
  /-- Step 2: `y₃` -/
  step2 : Pm (x (.s 5)) ![0, -t, 1, -t, 1]
  /-- Step 3: `h₂`, `k₁`, `E > H > K`, the form `Z`, (8.4), the spans and the form that is 0 on them, (8.5) -/
  step3 : (Pm (x (.s 1)) ![0, 0, 0, -E, 1] ∧ Pm (x (.s 2)) ![0, -K, 1, 0, 0] ∧ H < E ∧ K < H) ∧
    (Pm (h (.f 2)) ![T - E, E - T, -D, D, D * E] ∧ 0 < T - E ∧ 0 < K * (T - E) - D) ∧
    (In3 (x (.s 5)) (x (.s 1)) (x (.s 2)) (x (.s 4)) ∧ In3 (x (.s 9)) (x (.s 1)) (x (.s 2)) (x (.s 4)) ∧ In3 (x (.s 10)) (x (.s 1)) (x (.s 2)) (x (.s 4))) ∧
    (∀ v ∈ [V.s 1, .s 2, .s 4, .s 5, .s 9, .s 10], ![0, T - E, K * (T - E), -D, -(D * E)] ⬝ᵥ x v = 0) ∧
    (T - E) * (K - t) + D * (t - E) = 0
  /-- Step 4: `y₄` is in the span of `Z₂, Z₃, y₃`; the two printed expressions -/
  step4 : G = T ^ 2 * (t - T) + T ^ 2 - D * (t - T) - D + D ^ 3 ∧ In3 (x (.s 6)) (x (.Z 2)) (x (.Z 3)) (x (.s 5)) ∧ Pm (x (.Z 2)) (z2 H D) ∧ Pm (x (.Z 3)) (z3 H D) ∧
    (H * T ^ 2 - 2 * H * D - D ^ 2) • z2 H D - (H ^ 2 + H * D - D) • z3 H D + (T ^ 2 - D) • ![0, -t, 1, -t, 1] = ![(H - 1) * (T ^ 2 - D), -G, 0, -(G + H * D ^ 2), D ^ 2] ∧
    Pm (x (.s 6)) ![(H - 1) * (T ^ 2 - D), -G, 0, -(G + H * D ^ 2), D ^ 2]
  /-- Step 5: the form `G₂` and `y₅` -/
  step5 : Pm (h (.f 12)) ![0, 0, 0, D ^ 2, G + H * D ^ 2] ∧
    Pm (x (.s 7)) ![(H - 1) * (T ^ 2 - D) - D ^ 2 * (H - K), -(G + H * D ^ 2), D ^ 2, -(G + H * D ^ 2), D ^ 2]
  /-- Step 6: the two spans, `α = q₀ = q₁` at `y₆`, the printed expression of `D² y₆` and its coordinate `q₁` -/
  step6 : W = G + H * D ^ 2 + (H - 1) * (T ^ 2 - D) - D ^ 2 * (H - K) ∧
    (In3 (x (.s 8)) (x (.s 2)) (x (.s 3)) (x (.A 2)) ∧ x (.s 8) 0 = x (.s 8) 3 ∧ x (.s 8) 3 = x (.s 8) 4 ∧ In3 (x (.s 8)) (x (.Z 1)) (x (.s 6)) (x (.s 7))) ∧
    ∃ r : E5, r = ((H - K) * D ^ 2 * (D ^ 2 + G + H * D ^ 2)) • ![1, 1, 1, 1, 0] - W • ![(H - 1) * (T ^ 2 - D), -G, 0, -(G + H * D ^ 2), D ^ 2]
        + (W + D ^ 2 * (H - K)) • ![(H - 1) * (T ^ 2 - D) - D ^ 2 * (H - K), -(G + H * D ^ 2), D ^ 2, -(G + H * D ^ 2), D ^ 2] ∧
      Pm (x (.s 8)) r ∧ r 4 = D ^ 4 * (H - K) ∧ 0 < r 4
  /-- Step 7: the span, the form `C`, (8.6), (8.7), the other factors of (8.6), `t = D² + T`, `s`, `E`, (8.8) and (8.9) -/
  step7 : In3 (x (.s 8)) (x (.Z 3)) (x (.s 9)) (x (.s 10)) ∧
    (∀ v ∈ [V.Z 3, .s 9, .s 10, .s 8], ![c, T - E, K * (T - E), -D, -(D * E)] ⬝ᵥ x v = 0) ∧
    D * (D ^ 2 + T - t) * (H - K) * (H * K + D * K - t * K - D + t - K) * (T ^ 2 - D) = 0 ∧
    (0 < H ∧ 0 < H * T - D ∧ Th = H * T ^ 2 - 2 * H * D - D ^ 2 ∧ 0 < Th ∧ 0 < T ^ 2 - D) ∧
    (t ≠ K + D ∧ (t - K - D) * E = (t - K) * T - D * t ∧ (K * (T - E) - D) * (t - K - D) = -(D * (H * K + D * K - t * K - D + t - K)) ∧
      H * K + D * K - t * K - D + t - K ≠ 0) ∧
    t = D ^ 2 + T ∧ s = (E - H) / (T - E) ∧ 0 < s ∧ E = H + s * D / (1 + s) ∧ K = H - D ^ 2 * s ∧ L = H - 1 - s * (D ^ 2 + 1) ∧ 0 < L ∧ 1 < H
  /-- Step 8: the form `G₃`, its value at `k₁`, and `y₇` -/
  step8 : Pm (h (.f 13)) (fm13 H D s) ∧ Pm (x (.s 2)) (pt2 H D s) ∧ fm13 H D s ⬝ᵥ pt2 H D s = s * L * (T ^ 2 - D) * D ^ 4 ∧ 0 < s * L * (T ^ 2 - D) * D ^ 4 ∧ Pm (x (.s 9)) (pt9 H D s)
  /-- Step 9: the forms `E₁`, `E₂`, their values at `Z₁`, `y₈`, and the value of `G₃` at `y₈` -/
  step9 : Pm (h (.f 15)) (fm15 H D s) ∧ fm15 H D s ⬝ᵥ ![1, 1, 1, 1, 0] = L * D ^ 3 ∧ 0 < L * D ^ 3 ∧
    Pm (h (.f 16)) (fm16 H D s) ∧ fm16 H D s ⬝ᵥ ![1, 1, 1, 1, 0] = L * (T ^ 2 + H) * D ^ 3 ∧ 0 < L * (T ^ 2 + H) * D ^ 3 ∧
    Pm (x (.s 10)) (pt10 H D s) ∧ fm13 H D s ⬝ᵥ pt10 H D s = s * L * (T ^ 2 - D) ^ 2 * D ^ 5 ∧ 0 < s * L * (T ^ 2 - D) ^ 2 * D ^ 5
  /-- Step 10: the forms `A'`, `P`, their values at `k₁`, `y₉` in the span of `Z₂, Z₃, y₈` with the printed expression, and the first equation -/
  step10 : (Pm (h (.f 1)) (fm1 H D s) ∧ fm1 H D s ⬝ᵥ pt2 H D s = (H + 2 * D) * s ^ 2 * D ^ 4 ∧ 0 < (H + 2 * D) * s ^ 2 * D ^ 4) ∧
    (Pm (h (.f 19)) (fm19 H D s) ∧ fm19 H D s ⬝ᵥ pt2 H D s = (T + 1) * (T ^ 2 - D) * s ^ 2 * D ^ 4 ∧ 0 < (T + 1) * (T ^ 2 - D) * s ^ 2 * D ^ 4) ∧
    In3 (x (.s 11)) (x (.Z 2)) (x (.Z 3)) (x (.s 10)) ∧
    Pm (x (.s 11)) (((fm13 H D s ⬝ᵥ pt10 H D s) * (fm1 H D s ⬝ᵥ z3 H D)) • z2 H D - ((fm13 H D s ⬝ᵥ pt10 H D s) * (fm1 H D s ⬝ᵥ z2 H D)) • z3 H D
      + ((fm1 H D s ⬝ᵥ z2 H D) * (fm13 H D s ⬝ᵥ z3 H D)) • pt10 H D s) ∧
    fm19 H D s ⬝ᵥ pt10 H D s = 0 ∧ (fm1 H D s ⬝ᵥ z3 H D) * (fm19 H D s ⬝ᵥ z2 H D) = (fm1 H D s ⬝ᵥ z2 H D) * (fm19 H D s ⬝ᵥ z3 H D) ∧
    (fm1 H D s ⬝ᵥ z2 H D) * (fm19 H D s ⬝ᵥ z3 H D) - (fm1 H D s ⬝ᵥ z3 H D) * (fm19 H D s ⬝ᵥ z2 H D) = -(s * (T ^ 2 - D) * D ^ 3 * E1 H D s) ∧ E1 H D s = 0
  /-- Step 11: the span, the form `G₁ - α`, its value at `y₉`, and the second equation -/
  step11 : In3 (x (.s 11)) (x (.A 0)) (x (.s 9)) (x (.s 12)) ∧ Pm (h (.f 11)) (fm11 H D s) ∧ fm11 H D s ⬝ᵥ ![1, 0, 0, 0, 0] = 1 ∧
    (∀ v ∈ [V.A 0, .s 9, .s 12, .s 11], (fm11 H D s - ![1, 0, 0, 0, 0]) ⬝ᵥ x v = 0) ∧ Pm (x (.s 11)) (pt11 H D s) ∧
    (fm11 H D s - ![1, 0, 0, 0, 0]) ⬝ᵥ pt11 H D s = -(s * L * (T ^ 2 - D) ^ 3 * D ^ 5 * (L * E1 H D s + E2 H D s)) ∧ E2 H D s = 0
  /-- Step 12: the vector `r`, `y₁₁`, `y₁₂` with the printed expressions and signs, and the third equation -/
  step12 : (∃ r : E5, r = ![T, T + D, 0, T + D, 0] ∧ r = -D • PA T D 0 + (T + D) • PA T D 1 ∧ r = (T + 1) • PA T D 2 - PA T D 3 ∧
      In3 (x (.s 13)) (x (.A 0)) (x (.A 1)) (x (.s 10)) ∧ In3 (x (.s 13)) (x (.A 2)) (x (.A 3)) (x (.s 10)) ∧ x (.s 13) ∈ Submodule.span ℝ {r, x (.s 10)} ∧
      Pm (x (.s 13)) (-(pt10 H D s 1) • r + D • pt10 H D s) ∧ Pm (x (.s 13)) (pt13 H D s)) ∧
    (∃ q : E5, q = ![0, -D, T, 0, 0] ∧ q = PZ T D 2 - PA T D 2 ∧
      In3 (x (.s 14)) (x (.s 2)) (x (.s 3)) (x (.s 13)) ∧ In3 (x (.s 14)) (x (.A 2)) (x (.Z 2)) (x (.s 13)) ∧ x (.s 14) ∈ Submodule.span ℝ {q, x (.s 13)} ∧
      Pm (h (.f 6)) fm6 ∧ fm6 ⬝ᵥ pt13 H D s = 0 ∧ fm6 ⬝ᵥ q = D ∧ 0 < fm13 H D s ⬝ᵥ pt13 H D s ∧
      Pm (x (.s 14)) ((fm13 H D s ⬝ᵥ pt13 H D s) • q - (fm13 H D s ⬝ᵥ q) • pt13 H D s) ∧ Pm (x (.s 14)) (pt14 H D s)) ∧
    fm11 H D s ⬝ᵥ pt14 H D s = -(L * (T ^ 2 - D) * D ^ 3 * E3 H D s) ∧ E3 H D s = 0
  /-- Step 13: `k₂` -/
  step13 : Pm (x (.s 3)) ![0, -K', 1, 0, 0] ∧ fm19 H D s ⬝ᵥ ![0, -K', 1, 0, 0] = 0 ∧ fm19 H D s ⬝ᵥ ![1, 1, 0, 0, 0] = fm19 H D s 1 ∧ 0 < fm19 H D s 1 ∧ K' = fm19 H D s 2 / fm19 H D s 1
  /-- Step 14: `y₁₀` -/
  step14 : Pm (x (.s 12)) (pt12 H D s) ∧ fm11 H D s ⬝ᵥ pt12 H D s = 0 ∧ pt12 H D s 0 = 0 ∧ fm12 H D s ⬝ᵥ pt12 H D s = 0 ∧ fm19 H D s ⬝ᵥ pt12 H D s = 0 ∧ 0 < pt12 H D s 4

variable {n : ℕ} {x : V → E5} {h : F → E5}

/-- **Steps 1 to 14 of Section 8.3, with the same numbers.** In each realization of `H_n`, `n ≥ 6`, in the coordinates of Section 8.2 there are numbers for which all statements of the fourteen steps hold. -/
theorem steps_1_to_14 (R : HubS.Real n x h) (hn : 6 ≤ n) (B : Fr x) : ∃ H D s E K K' t T G W c L Th : ℝ, Steps x h H D s E K K' t T G W c L Th := by
  obtain ⟨T, D, C⟩ := R.chain hn B
  obtain ⟨H, k0⟩ := R.hubh hn B 0 (Or.inl rfl)
  obtain ⟨E, k1⟩ := R.hubh hn B 1 (Or.inr rfl)
  obtain ⟨K, k2⟩ := R.hubk hn B 2 (Or.inl rfl)
  obtain ⟨K', k3⟩ := R.hubk hn B 3 (Or.inr rfl)
  have c2 := C.2 2 (by omega)
  have c3 := C.2 3 (by omega)
  obtain ⟨k4, hT, hD⟩ := R.step1 hn B c2 k0
  obtain ⟨t, k5⟩ := R.step2 hn B
  subst hT
  obtain ⟨q1, q2, q3, q4', r1⟩ := R.step3 hn B rfl hD c2 k0 k1 k2 k4 k5
  have p0 := R.f0 hn B k0
  have val0 : ∀ v P, Ok n v → Inc n (.f 0) v = false → Pm (x v) P → 0 < (![0, 1, H, -1, -H] : E5) ⬝ᵥ P := by
    intro v P hv i k
    have p := k.pos (R.p (.f 0) v (by ok) hv i)
    rw [dotProduct_comm] at p; have := p0.pos p; rwa [dotProduct_comm] at this
  have hH : 0 < H := by
    have := val0 (.Z 1) _ (by ok) rfl B.Z1; simp at this; linarith
  have hG : 0 < H * (H + D) - D := by
    have := val0 (.Z 2) _ (by ok) rfl c2; rw [PZ2] at this; simp at this; linarith
  have hJ : 0 < H * (H + D) ^ 2 - 2 * H * D - D ^ 2 := by
    have := val0 (.Z 3) _ (by ok) rfl c3; rw [PZ3] at this; simp at this; linarith
  have hR : 0 < (H + D) ^ 2 - D := by
    have : 0 < D * (H + D) := by positivity
    linarith [show (H + D) ^ 2 - D = (H * (H + D) - D) + D * (H + D) by ring]
  have k6 := R.step4 hn B hD c2 c3 k0 k5
  have g2 := R.stepG2 hn B hD k2 k3 k6
  have k7 := R.step5 hn B hD k0 k2 k3 k6
  have k8 := R.step6 hn B hD q2 k6 k7
  have ht := R.cond2 hn B hD hH hR q2 q3 q4' r1 c3 k1 k2 k4 k8
  -- the ratio s
  obtain ⟨s, hs⟩ : ∃ s, s = (E - H) / (H + D - E) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; exact div_pos q1 q3
  have e1 : s * (H + D - E) = E - H := by rw [hs]; field_simp
  have s1 : 0 < 1 + s := by linarith
  have e2 : (1 + s) * E = (1 + s) * H + s * D := by linear_combination -e1
  have h1 : (H + D - E) * (1 + s) = D := by linear_combination e1
  have e3 : K = H - D ^ 2 * s := by
    have h2 : D * (K - (H - D ^ 2 * s)) = 0 := by
      rw [ht] at r1
      linear_combination (1 + s) * r1 - (K - (D ^ 2 + H + D)) * h1 + D * e2
    have := (mul_eq_zero.mp h2).resolve_left hD.ne'
    linarith
  have hX : 0 < H - 1 - s * (D ^ 2 + 1) := by
    have h2 : (H - D ^ 2 * s) * (H + D - E) - D = (H + D - E) * (H - 1 - s * (D ^ 2 + 1)) := by linear_combination h1
    have q := q4'
    rw [e3, h2] at q
    exact Z.pr q q3
  have S : St1 n x H D s := by
    refine ⟨B, ⟨hD, s0, hH, hX, hR, hG, hJ⟩, C.1, C.2, k0, ?_, ?_, ⟨K', k3⟩, ?_, ?_, ?_, ?_, ?_⟩
    · refine k1.scale s1 ?_
      rw [pt1]
      exact ext5 (by simp) (by simp) (by simp) (by simp; linarith) (by simp)
    · exact k2.of_eq (by rw [pt2, e3]; exact ext5 (by simp) (by simp; ring) (by simp) (by simp) (by simp))
    · exact k4.of_eq (by rw [pt4]; exact ext5 (by simp) (by simp) (by simp) (by simp; ring) (by simp))
    · exact k5.of_eq (by rw [pt5, ht]; exact ext5 (by simp) (by simp; ring) (by simp) (by simp; ring) (by simp))
    · exact k6.of_eq (by rw [pt6, q4, ht]; exact ext5 (by simp; ring) (by simp [Wt]; ring) (by simp) (by simp [Wt]; ring) (by simp))
    · exact k7.of_eq (by rw [pt7, q5, ht, e3]; exact ext5 (by simp; ring) (by simp [Wt]; ring) (by simp) (by simp [Wt]; ring) (by simp))
    · refine k8.of_eq (by rw [pt8, q6, ht, e3]; exact ext5 (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring))
  have w1 : 1 < H := by have := S.sg.w0; linarith
  -- the values of Steps 8 to 12
  obtain ⟨l, hl⟩ : ∃ l, l = H - 1 - s * (D ^ 2 + 1) := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; exact hX
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := HubSteps.steps_8_to_10 H D s (H + D) l rfl hl
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := HubSteps.steps_11_12 H D s (H + D) l rfl hl
  have k9 := R.step8 hn S
  have k10 := R.step9 hn S
  have k11 := R.step10 hn S
  have k12 := R.step14 hn S
  have k13 := R.step11 hn S
  have k14 := R.step12 hn S
  have g19 := R.g19 hn S
  have g13 := R.g13 hn S
  have g11 := R.g11 hn S
  have o1 := R.eq1 hn S
  have o2 := R.eq2 hn S
  have o3 := R.eq3 hn S
  have c2' : Pm (x (.Z 2)) (z2 H D) := c2.of_eq (PZ2' H D)
  have c3' : Pm (x (.Z 3)) (z3 H D) := c3.of_eq (PZ3' H D)
  have w : HubN.Wt H D t = (H + D) ^ 2 * (t - (H + D)) + (H + D) ^ 2 - D * (t - (H + D)) - D + D ^ 3 := by rw [HubN.Wt]; ring
  have li7 := R.iv3 (.Z 3) (.s 9) (.s 10) (.f 4) (.f 1) (.f 0) (by ok) (by ok) rfl
  have pl7 : ∀ C : E5, C ⬝ᵥ x (.Z 3) = 0 → C ⬝ᵥ x (.s 9) = 0 → C ⬝ᵥ x (.s 10) = 0 → C ⬝ᵥ x (.s 8) = 0 := fun C a b c =>
    R.plane (v := .s 8) (w := .s 11) (w' := .s 0) (f := .f 16) (g := .f 17) li7 (by ok) (by ok) (by ok) rfl rfl a b c
  have pl11 : ∀ C : E5, C ⬝ᵥ x (.A 0) = 0 → C ⬝ᵥ x (.s 9) = 0 → C ⬝ᵥ x (.s 12) = 0 → C ⬝ᵥ x (.s 11) = 0 := fun C a b c =>
    R.plane (v := .s 11) (w := .s 10) (w' := .s 0) (f := .f 19) (g := .f 20) (R.iv3 (.A 0) (.s 9) (.s 12) (.f 4) (.f 12) (.f 0) (by ok) (by ok) rfl) (by ok) (by ok) (by ok) rfl rfl a b c
  have hx : ∀ c' : ℝ, ![c', H + D - E, K * (H + D - E), -D, -(D * E)] ⬝ᵥ x (.s 1) = 0 ∧ ![c', H + D - E, K * (H + D - E), -D, -(D * E)] ⬝ᵥ x (.s 2) = 0 ∧
      ![c', H + D - E, K * (H + D - E), -D, -(D * E)] ⬝ᵥ x (.s 4) = 0 := fun c' =>
    ⟨k1.zero' (by simp; try ring), k2.zero' (by simp; try ring), k4.zero' (by simp; try ring)⟩
  have hxa := fun c' => R.hexa _ (hx c').1 (hx c').2.1 (hx c').2.2
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = -((H + D - E) * (1 - D * (1 + (H + D))) + K * (H + D - E) * (1 - D + (H + D) * (1 + (H + D))) - D * (1 - D) - D * E * (1 + (H + D))) := ⟨_, rfl⟩
  have cZ : ![c, H + D - E, K * (H + D - E), -D, -(D * E)] ⬝ᵥ x (.Z 3) = 0 := c3'.zero' (by rw [z3, dotv, hc]; ring)
  have hq : t ≠ K + D := by
    intro h0
    have : D * (K - H) = 0 := by rw [h0] at r1; linear_combination r1
    have := (mul_eq_zero.1 this).resolve_left hD.ne'
    linarith
  have m1 : (K * (H + D - E) - D) * (t - K - D) = -(D * (H * K + D * K - t * K - D + t - K)) := by linear_combination (-K) * r1
  have m2 : H * K + D * K - t * K - D + t - K ≠ 0 := by
    intro h0
    rw [h0, mul_zero, neg_zero] at m1
    rcases mul_eq_zero.mp m1 with h1 | h1
    · linarith
    · exact hq (by linarith)
  have hq6 : ∀ C : E5, C ⬝ᵥ x (.s 2) = 0 → C ⬝ᵥ x (.s 3) = 0 → C ⬝ᵥ x (.A 2) = 0 → C ⬝ᵥ x (.s 8) = 0 := fun C a b c =>
    R.plane (v := .s 8) (w := .s 13) (w' := .s 0) (f := .f 9) (g := .f 10) (R.iv3 (.s 2) (.s 3) (.A 2) (.f 18) (.f 0) (.f 2) (by ok) (by ok) rfl) (by ok) (by ok) (by ok) rfl rfl a b c
  have p19 := R.vp (f := .f 19) (v := .Z 0) (by ok) (by ok) rfl g19 B.Z0
  have y19 : fm19 H D s ⬝ᵥ ![1, 1, 0, 0, 0] = fm19 H D s 1 := by rw [dot5c', show fm19 H D s 0 = 0 from rfl]; ring
  rw [y19] at p19
  have z19 := R.vz (f := .f 19) (v := .s 3) (by ok) (by ok) rfl g19 k3
  have p1310 : 0 < fm13 H D s ⬝ᵥ pt13 H D s := R.vp (f := .f 13) (v := .s 13) (by ok) (by ok) rfl g13 k13
  have z1910 := R.vz (f := .f 19) (v := .s 10) (by ok) (by ok) rfl g19 k10
  have D0 := hD
  refine ⟨H, D, s, E, K, K', t, H + D, HubN.Wt H D t, HubN.Wt H D t + H * D ^ 2 + (H - 1) * ((H + D) ^ 2 - D) - D ^ 2 * (H - K), c, l, H * (H + D) ^ 2 - 2 * H * D - D ^ 2, ⟨?_, k5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ⟨k0, k4, p0, rfl, hD⟩
  · -- Step 3
    have f2 : Pm (h (.f 2)) ![H + D - E, E - (H + D), -D, D, D * E] := by
      have c2 := c2
      rw [PZ2] at c2
      refine R.fstep (R.iv4 (.Z 0) (.Z 1) (.Z 2) (.s 1) (.L 1) (.L 2) (.f 4) (.f 0) (by ok) (by ok) rfl) (by ok) (by ok) (v0 := .s 0) (by ok) rfl
        B.Z0 B.Z1 c2 k1 k0 (by simp) (by simp) (by simp; try ring) (by simp; try ring) ?_
      have : 0 < D * (E - H) := mul_pos hD q1
      simp; linarith
    refine ⟨⟨k1, k2, by linarith, by linarith⟩, ⟨f2, q3, q4'⟩, ⟨in3 fun C a b c => (R.hexa C a b c).1, in3 fun C a b c => (R.hexa C a b c).2.1, in3 fun C a b c => (R.hexa C a b c).2.2⟩, ?_, r1⟩
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(hx 0).1, (hx 0).2.1, (hx 0).2.2, (hxa 0).1, (hxa 0).2.1, (hxa 0).2.2]
  · -- Step 4
    refine ⟨w, in3 fun C a b c => ?_, c2', c3', ?_, k6⟩
    · exact R.plane (v := .s 6) (w := .s 4) (w' := .s 0) (f := .f 3) (g := .f 15) (R.iv3 (.s 5) (.Z 2) (.Z 3) (.f 2) (.f 17) (.f 0) (by ok) (by ok) rfl) (by ok) (by ok) (by ok) rfl rfl c a b
    · funext i
      fin_cases i <;> simp [z2, z3, HubN.Wt] <;> ring
  · exact ⟨g2, k7⟩
  · -- Step 6
    have hd : 0 < D ^ 4 * (H - K) := by positivity
    refine ⟨rfl, ⟨in3 hq6, ?_, ?_, in3 fun C a b c => ?_⟩, _, rfl, ?_, ?_, ?_⟩
    · have := hq6 ![1, 0, 0, -1, 0] (k2.zero' (by simp)) (k3.zero' (by simp)) (B.A2.zero' (by simp))
      rw [dot5c] at this; linarith
    · have := hq6 ![0, 0, 0, 1, -1] (k2.zero' (by simp)) (k3.zero' (by simp)) (B.A2.zero' (by simp))
      rw [dot5c] at this; linarith
    · exact R.plane (v := .s 8) (w := .s 2) (w' := .s 0) (f := .f 11) (g := .f 13) (R.iv3 (.Z 1) (.s 6) (.s 7) (.f 0) (.f 1) (.f 2) (by ok) (by ok) rfl) (by ok) (by ok) (by ok) rfl rfl a b c
    · refine k8.scale (a := D ^ 2) (by positivity) ?_
      funext i
      fin_cases i <;> simp [HubN.q6, HubN.Wt] <;> ring
    · simp; ring
    · refine hd.trans_eq ?_
      simp; ring
  · -- Step 7
    refine ⟨in3 pl7, ?_, by rw [ht]; ring, ⟨hH, hG, rfl, hJ, hR⟩, ⟨hq, by linear_combination r1, m1, m2⟩, by linarith, hs, s0, ?_, e3, hl, l0, w1⟩
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      exacts [cZ, (hxa c).2.1, (hxa c).2.2, pl7 _ cZ (hxa c).2.1 (hxa c).2.2]
    · field_simp
      linear_combination e2
  · exact ⟨g13, S.p2, v1, by positivity, k9⟩
  · exact ⟨R.g15 hn S, v2, by positivity, R.g16 hn S, v3, by positivity, k10, v4, by positivity⟩
  · -- Step 10
    refine ⟨⟨R.g1 hn S, v5, by positivity⟩, ⟨g19, v6, by positivity⟩, in3 fun C a b c => ?_, k11.of_eq ?_, z1910, ?_, v8, o1⟩
    · exact R.plane (v := .s 11) (w := .s 5) (w' := .s 0) (f := .f 15) (g := .f 16) (R.iv3 (.Z 2) (.Z 3) (.s 10) (.f 17) (.f 1) (.f 0) (by ok) (by ok) rfl) (by ok) (by ok) (by ok) rfl rfl a b c
    · funext i
      rw [v7 i]; simp [smul_eq_mul]
    · rw [o1, mul_zero, neg_zero] at v8
      linarith
  · -- Step 11
    have al : ∀ P : E5, (fm11 H D s - ![1, 0, 0, 0, 0]) ⬝ᵥ P = fm11 H D s ⬝ᵥ P - P 0 := fun P => by rw [sub_dotProduct, dot5c]; ring
    have a0 : (fm11 H D s - ![1, 0, 0, 0, 0]) ⬝ᵥ x (.A 0) = 0 := B.A0.zero' (by rw [al, dot5c', show fm11 H D s 0 = 1 from rfl]; simp)
    have a1 : (fm11 H D s - ![1, 0, 0, 0, 0]) ⬝ᵥ x (.s 9) = 0 := k9.zero' (by rw [al, R.vz (f := .f 11) (v := .s 9) (by ok) (by ok) rfl g11 k9, show pt9 H D s 0 = 0 from rfl]; ring)
    have a2 : (fm11 H D s - ![1, 0, 0, 0, 0]) ⬝ᵥ x (.s 12) = 0 := k12.zero' (by rw [al, R.vz (f := .f 11) (v := .s 12) (by ok) (by ok) rfl g11 k12, show pt12 H D s 0 = 0 from rfl]; ring)
    refine ⟨in3 pl11, g11, by rw [dot5c', show fm11 H D s 0 = 1 from rfl]; ring, ?_, k11, by rw [al]; exact u1, o2⟩
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    exacts [a0, a1, a2, pl11 _ a0 a1 a2]
  · -- Step 12
    have e13 : pt13 H D s = -(pt10 H D s 1) • vv H D + D • pt10 H D s := by funext i; rw [u3 i]; simp [smul_eq_mul]
    have e14 : pt14 H D s = (fm13 H D s ⬝ᵥ pt13 H D s) • p2 H D - (fm13 H D s ⬝ᵥ p2 H D) • pt13 H D s := by funext i; rw [u5 i]; simp [smul_eq_mul]
    refine ⟨⟨vv H D, rfl, ?_, ?_, in3 fun C a b c => ?_, in3 fun C a b c => ?_, ?_, e13 ▸ k13, k13⟩, ⟨p2 H D, rfl, ?_, in3 fun C a b c => ?_, in3 fun C a b c => ?_, ?_, R.f6 hn B, u6, u7, p1310, e14 ▸ k14, k14⟩, u8, o3⟩
    · funext i; rw [(u2 i).1]; simp [smul_eq_mul]
    · funext i; rw [(u2 i).2]; simp [smul_eq_mul]
    · exact R.plane (v := .s 13) (w := .s 5) (w' := .s 0) (f := .f 1) (g := .f 19) (R.iv3 (.s 10) (.A 0) (.A 1) (.f 0) (.f 6) (.f 2) (by ok) (by ok) rfl) (by ok) (by ok) (by ok) rfl rfl c a b
    · exact R.plane (v := .s 13) (w := .s 5) (w' := .s 0) (f := .f 1) (g := .f 18) (R.iv3 (.s 10) (.A 3) (.A 2) (.f 0) (.f 6) (.f 2) (by ok) (by ok) rfl) (by ok) (by ok) (by ok) rfl rfl c b a
    · obtain ⟨a, ha, ea⟩ := k13
      obtain ⟨b, hb, eb⟩ := k10
      refine in2 (a * -(pt10 H D s 1)) (a * D * b⁻¹) ?_
      rw [ea, e13, eb, smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel_right₀ hb.ne']
    · funext i; rw [u4 i]; simp
    · exact R.plane (v := .s 14) (w := .s 8) (w' := .s 0) (f := .f 9) (g := .f 8) (R.iv3 (.s 2) (.s 3) (.s 13) (.f 18) (.f 1) (.f 0) (by ok) (by ok) rfl) (by ok) (by ok) (by ok) rfl rfl a b c
    · exact R.plane (v := .s 14) (w := .s 2) (w' := .s 0) (f := .f 9) (g := .f 14) (R.iv3 (.Z 2) (.A 2) (.s 13) (.f 1) (.f 8) (.f 0) (by ok) (by ok) rfl) (by ok) (by ok) (by ok) rfl rfl b a c
    · obtain ⟨a, ha, ea⟩ := k14
      obtain ⟨b, hb, eb⟩ := k13
      refine in2 (a * (fm13 H D s ⬝ᵥ pt13 H D s)) (-(a * (fm13 H D s ⬝ᵥ p2 H D) * b⁻¹)) ?_
      rw [ea, e14, eb, smul_sub, smul_smul, smul_smul, neg_smul, smul_smul, inv_mul_cancel_right₀ hb.ne', sub_eq_add_neg]
  · -- Step 13
    refine ⟨k3, z19, y19, p19, ?_⟩
    rw [dot5c'] at z19
    rw [eq_div_iff p19.ne']
    linarith
  · -- Step 14
    refine ⟨k12, R.vz (f := .f 11) (v := .s 12) (by ok) (by ok) rfl g11 k12, rfl, R.vz (f := .f 12) (v := .s 12) (by ok) (by ok) rfl (R.g12 hn S) k12,
      R.vz (f := .f 19) (v := .s 12) (by ok) (by ok) rfl g19 k12, ?_⟩
    have := R.vp (f := .f 7) (v := .s 12) (by ok) (by ok) rfl (R.f7 hn B) k12
    rw [dot5c] at this
    linarith

end CountingPolytopes.HubStepsTogether

#print axioms CountingPolytopes.HubStepsTogether.steps_1_to_14
