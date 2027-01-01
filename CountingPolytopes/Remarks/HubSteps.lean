/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.HubSix.Closure
public import Library.HubSix.Model
public import Library.Hub.Solution
public import Library.Hub.State

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

"Projective uniqueness and the number of convex polytopes", Section 8.3 (Steps 1 to 14) and Appendix A: the printed vectors, forms, equations, values and independent sets for the tables H_n.

=== HAND PROOF
The definitions of the library give the points pt0, ..., pt14 (h1, h2, k1, k2, y2, ..., y12) and the forms fm0, ..., fm20 (A, A', Z, Z', f1, ..., f7, G1, G2, G3, X, E1, E2, E3, O, P, Q) as polynomial vectors in H, D, s.

1. `patterns_hold`, `patterns_chain`. A pattern is a concrete list of pairs a/b. The check reads the incidences of the table. For the pairs of these lists they do not depend on n, so the check has the value "true" for a variable n. For a chain vertex z the row f1 contains no chain vertex, for each index.
2. `printed_points`, `printed_forms`, `printed_equations`. The coordinates are compared as polynomials in H, D, s.
3. `steps_4_to_6`. Both sides of the formula for y4 are expanded in t, H, D. The coordinate q1 is 0 at Z1 and D^2 at y4 and at y5, so the coordinate of the sum is D^2(-V + V + D^2(H-K)).
4. `step_7`. The number c is given by C(Z3) = 0, and it is put into C(D^2 y6). The result is linear in E. The difference of the two sides of the claim is D^2(H-K)(T^2-D)(HK + D^2K + DK - D - tK + t - K) times the left side of (8.5), so it is 0. The second identity: the difference of the sides is -K times the left side of (8.5).
   `step_7_end`. With E = H + sD/(1+s) one has T - E = D/(1+s), and the left side of (8.5) is D/(1+s) times K - (H - D^2 s). The factor is positive.
5. `steps_8_to_10`, `steps_11_12`. Expansion of the scalar products. For the value at y9 the formula of y9 is linear in Z2, Z3, y8, and it gives three products; for y12 the value is linear in p2 and y11.
6. `normal_form`. The library proves Steps 1 to 14 for each realization: a basis and numbers H, D, s with (8.9), e1 = e2 = e3 = 0 and the vertices as positive multiples (theorem normal). The three equations have only one solution with H > 1, D > 0, Theta > 0 (theorem one_state), and they have a solution in the box of Lemma 8.4 (theorem sol). So (H, D, s) is that solution, and the printed forms realize H_n with the printed vectors (theorem real). For each fixed row four vertices on it have a triangular pattern, so they are independent. The form of the row in the given realization and the printed form are both 0 at these four vertices, so they are proportional; both are positive at one vertex off the row, so the factor is positive.
   For E3 the vertex Z4 is necessary in the pattern, because y6 is in the span of Z3, y7, y8 (Step 7). So this row has the condition n >= 8.

=== STATEMENTS
Printed (Appendix A): "The following triangular patterns, in the notation of Section 7, are listed by the place where Section 8.2 or Section 8.3 uses them. In the first two patterns z is any chain vertex [...] So all patterns hold for all n>=6."
* patterns : the 42 patterns without z, with the same text as in the source of the paper. patterns_hold : they are triangular patterns in H_n for each n. patterns_chain : the two patterns with z, for each vertex A_k and Z_k.
Printed (Appendix A): the vectors k2, y4, ..., y8, y10 and the forms A', G1, G2, G3, E1, E2, P; display (8.13): e1, e2, e3.
* printed_points, printed_forms, printed_equations : these are the vectors, forms and polynomials of the library, with the same text as in the source of the paper.
Printed (Step 4): "y4=(HT^2-2HD-D^2)Z2-(H^2+HD-D)Z3+(T^2-D)y3=((H-1)(T^2-D);-G,0;-(G+HD^2),D^2)." (Step 6): "The coordinate q1 of the right side is D^4(H-K)>0"
* steps_4_to_6.
Printed (Step 7): "We multiply χ(y6) by t-K-D and eliminate E with (8.5). The result is D(D^2+T-t)(H-K)(HK+DK-tK-D+t-K)(T^2-D)=0." "This gives (K(T-E)-D)(t-K-D)=-D(HK+DK-tK-D+t-K)." "Then E=H+sD/(1+s), and (8.5) becomes K=H-D^2s. The second inequality of (8.4) becomes Lambda:=H-1-s(D^2+1)>0."
* step_7 : the value of C at the printed right side for D^2 y6, times t-K-D, is D^2 times the printed product; and the second identity. step_7_end : the last two sentences, for D > 0 and s > 0.
Printed (Steps 8 to 10): the values G3(k1)=s Lambda (T^2-D)D^4, E1(Z1)=Lambda D^3, E2(Z1)=Lambda(T^2+H)D^3, G3(y8)=s Lambda (T^2-D)^2D^5, A'(k1)=(H+2D)s^2D^4, P(k1)=(T+1)(T^2-D)s^2D^4, the formula (8.10) for y9, and "A'(Z2)P(Z3)-A'(Z3)P(Z2)=-s(T^2-D)D^3 e1(H,D,s)".
* steps_8_to_10 : these eight formulas.
Printed (Steps 11, 12): "Its value there is -s Lambda (T^2-D)^3D^5(Lambda e1+e2)."; "r=(T;T+D,0;T+D,0)=-DA0+(T+D)A1=(T+1)A2-A3"; the formulas for y11, p2 and y12; "f3(y11)=0, f3(p2)=D>0"; "G1(y12)=-Lambda(T^2-D)D^3 e3(H,D,s)".
* steps_11_12 : these formulas.
Printed (Section 8.3): "in each realization of H_n there are a basis of R^5 and numbers H,D,s with (8.9) and e1=e2=e3=0 such that each vertex is a positive multiple of a vector that depends only on (H,D,s)."
* normal_form : this sentence, for n >= 6, and also: each fixed row different from E3, and E3 if n >= 8, is a positive multiple of the form of Appendix A. The forms Z, Z', f5, f6, f7, X, O, E3, Q are the library forms fm2, fm3, fm8, fm9, fm10, fm14, fm18, fm17, fm20.
Differences: (1) The labels of the displays can differ by one from those of the text. (2) The sentences of the steps that say why a vertex is determined are proof steps of the library theorem normal; here only their result is stated. (3) The printed text does not say that E3 is not determined by its own vertices for n = 6, 7; it does not claim the contrary.
Reader verdicts:
- `CountingPolytopes.HubSteps.step_7`: WEAKER, Section 8.3, Step 7, display (8.6): It gives the elimination behind the display of Step 7 and the identity for K(T-E)-D exactly. Missing: C(y6) = 0, hence "= 0", and the claim t = D^2+T; `normal_form` gives both results.
- `CountingPolytopes.HubSteps.printed_points`: SAME, Appendix A, 7 printed vectors: The 7 printed vectors k2, y4 to y8, y10 agree with the theorem and with the definitions.
- `CountingPolytopes.HubSteps.patterns_chain`: SAME, Appendix A, independent sets, chain vertices: The two printed patterns with an arbitrary chain vertex z.
- `CountingPolytopes.HubSteps.normal_form`: STRONGER, Section 8.3, conclusion: All seven inequalities of (8.9), e1=e2=e3=0 and all vertices as printed; also the fixed forms, and no span condition is assumed.
- `CountingPolytopes.HubSteps.patterns_hold`: SAME, Appendix A, independent sets: The other 42 printed patterns, in the printed order of entries, for every n.
- `CountingPolytopes.HubSteps.printed_equations`: SAME, Section 8.3, polynomials e1, e2, e3: e1, e2, e3 with c0, c1, c2 as printed.
- `CountingPolytopes.HubSteps.steps_4_to_6`: WEAKER, Section 8.3, Steps 4 to 6: The y4 display and the q1 coordinate of D^2 y6; missing: that the vertices are these vectors, the displays for y5 and G2, and the formula for D^2 y6. `CountingPolytopes.HubStepsThreeToSix.steps_3_to_6` has these.
- `CountingPolytopes.HubSteps.steps_8_to_10`: WEAKER, Section 8.3, Steps 8 to 10: All 8 printed values and formulas; missing: the zeros of the forms, the positions of y7, y8, y9, the signs, and e1=0. `HubSteps.normal_form` gives these.
- `CountingPolytopes.HubSteps.steps_11_12`: WEAKER, Section 8.3, Steps 11 and 12: All printed values and formulas for y9, r, y11, p2, y12; missing: the positions of the vertices, G3(y11)>0, e2=0 and e3=0. `HubSteps.normal_form` gives these.
- `CountingPolytopes.HubSteps.step_7_end`: SAME, Section 8.3, Step 7, last part: (8.5) is equivalent to K=H-D^2 s, and the second inequality of (8.4) becomes Lambda>0.
- `CountingPolytopes.HubSteps.printed_forms`: SAME, Appendix A, 7 printed forms: The 7 printed forms A', G1, G2, G3, E1, E2, P agree with the theorem and with the definitions.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/

open Module PT4 PT4.HubN PT4.HubS

namespace CountingPolytopes.HubSteps

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## The triangular patterns of Appendix A -/

/-- A vertex or a row of the table `H_n`. -/
inductive Ob | v (a : V) | r (a : F)

/-- `a` is on `b` in the table `H_n`. -/
def on (n : ℕ) : Ob → Ob → Bool
  | .v a, .r b => Inc n b a | .r b, .v a => Inc n b a | _, _ => false
/-- `a` is off `b` in the table `H_n`. -/
def off (n : ℕ) : Ob → Ob → Bool
  | .v a, .r b => !Inc n b a | .r b, .v a => !Inc n b a | _, _ => false
/-- A triangular pattern: in each pair the first object is off the second one, and the first objects of all later pairs are on it. -/
def tri (n : ℕ) : List (Ob × Ob) → Bool
  | [] => true
  | p :: l => off n p.1 p.2 && (l.all fun q => on n q.1 p.2) && tri n l

/-- The independent sets of Appendix A, in the printed order, without the two that contain any chain vertex `z`. The pair `(a, b)` is the printed `a/b`. -/
def patterns : List (List (Ob × Ob)) := [
  [(.r (.f 7), .v (.s 6)), (.r (.f 12), .v (.s 0))],
  [(.r (.f 7), .v (.s 13)), (.r (.f 8), .v (.s 0))],
  [(.r (.f 5), .v (.s 13)), (.r (.f 6), .v (.s 2))],
  [(.r (.f 9), .v (.A 3)), (.r (.f 10), .v (.s 0))],
  [(.r (.f 0), .v (.s 10)), (.r (.f 1), .v (.s 0))],
  [(.r (.f 2), .v (.s 5)), (.r (.f 3), .v (.s 0))],
  [(.v (.Z 0), .r (.f 13)), (.v (.Z 1), .r (.f 9)), (.v (.Z 2), .r (.f 0))],
  [(.r .Om, .v (.s 0)), (.r (.f 4), .v (.s 6))],
  [(.v (.s 2), .r (.f 2)), (.v (.s 1), .r (.f 0)), (.v (.s 4), .r (.f 1))],
  [(.r (.f 3), .v (.s 7)), (.r (.f 15), .v (.s 0))],
  [(.v (.s 5), .r (.f 2)), (.v (.Z 2), .r (.f 17)), (.v (.Z 3), .r (.f 0))],
  [(.r (.f 5), .v (.s 5)), (.r (.f 0), .v (.Z 2)), (.r (.f 3), .v (.s 7)), (.r (.f 15), .v (.s 0))],
  [(.v (.s 2), .r (.f 3)), (.v (.Z 0), .r (.f 13)), (.v (.Z 1), .r (.f 0)), (.v (.s 6), .r (.f 1))],
  [(.r (.f 1), .v (.s 6)), (.r (.f 0), .v (.s 2)), (.r (.f 11), .v (.s 3)), (.r (.f 12), .v (.s 0))],
  [(.v (.s 2), .r (.f 18)), (.v (.s 3), .r (.f 0)), (.v (.A 2), .r (.f 2))],
  [(.r (.f 11), .v (.s 11)), (.r (.f 13), .v (.s 0))],
  [(.v (.Z 1), .r (.f 0)), (.v (.s 6), .r (.f 1)), (.v (.s 7), .r (.f 2))],
  [(.r (.f 10), .v (.s 14)), (.r (.f 9), .v (.s 6)), (.r (.f 11), .v (.s 11)), (.r (.f 13), .v (.s 0))],
  [(.r (.f 17), .v (.s 11)), (.r (.f 16), .v (.s 0))],
  [(.v (.Z 3), .r (.f 4)), (.v (.s 9), .r (.f 1)), (.v (.s 10), .r (.f 0))],
  [(.v (.Z 1), .r (.f 15)), (.v (.Z 2), .r (.f 0)), (.v (.s 6), .r (.f 1)), (.v (.s 7), .r (.f 2))],
  [(.r (.f 13), .v (.s 2)), (.r .Om, .v (.s 12)), (.r (.f 4), .v (.s 6)), (.r (.f 11), .v (.s 0))],
  [(.v (.s 7), .r (.f 3)), (.v (.s 5), .r (.f 2)), (.v (.Z 2), .r (.f 17)), (.v (.Z 3), .r (.f 0))],
  [(.v (.Z 2), .r (.f 17)), (.v (.Z 3), .r (.f 11)), (.v (.s 8), .r (.f 4)), (.v (.s 9), .r (.f 0))],
  [(.r (.f 15), .v (.s 9)), (.r (.f 16), .v (.s 1)), (.r .Om, .v (.s 0)), (.r (.f 4), .v (.s 6))],
  [(.v (.A 2), .r (.f 19)), (.v (.s 10), .r (.f 0)), (.v (.A 0), .r (.f 6)), (.v (.A 1), .r (.f 2))],
  [(.v (.s 9), .r (.f 1)), (.v (.s 10), .r (.f 0)), (.v (.A 0), .r (.f 6)), (.v (.A 1), .r (.f 2))],
  [(.r (.f 15), .v (.s 8)), (.r (.f 16), .v (.s 0))],
  [(.v (.Z 2), .r (.f 17)), (.v (.Z 3), .r (.f 1)), (.v (.s 10), .r (.f 0))],
  [(.r (.f 1), .v (.Z 2)), (.r (.f 15), .v (.s 8)), (.r (.f 13), .v (.s 10)), (.r (.f 16), .v (.s 0))],
  [(.r (.f 19), .v (.s 7)), (.r (.f 20), .v (.s 0))],
  [(.v (.A 0), .r (.f 4)), (.v (.s 9), .r (.f 12)), (.v (.s 12), .r (.f 0))],
  [(.r (.f 1), .v (.s 3)), (.r (.f 19), .v (.s 0))],
  [(.r (.f 1), .v (.s 3)), (.r (.f 18), .v (.s 0))],
  [(.v (.s 10), .r (.f 0)), (.v (.A 3), .r (.f 6)), (.v (.A 2), .r (.f 2))],
  [(.r (.f 19), .v (.A 2)), (.r (.f 6), .v (.s 10)), (.r (.f 1), .v (.s 3)), (.r (.f 18), .v (.s 0))],
  [(.r (.f 8), .v (.s 8)), (.r (.f 9), .v (.s 0))],
  [(.v (.s 2), .r (.f 18)), (.v (.s 3), .r (.f 1)), (.v (.s 13), .r (.f 0))],
  [(.v (.Z 2), .r (.f 1)), (.v (.A 2), .r (.f 8)), (.v (.s 13), .r (.f 0))],
  [(.v (.s 2), .r (.f 18)), (.v (.s 3), .r (.f 1)), (.v (.A 2), .r (.f 8)), (.v (.s 13), .r (.f 0))],
  [(.r (.f 8), .v (.Z 2)), (.r (.f 9), .v (.Z 1)), (.r (.f 14), .v (.s 6)), (.r (.f 13), .v (.s 0))],
  [(.r (.f 11), .v (.s 3)), (.r (.f 4), .v (.A 0)), (.r (.f 12), .v (.s 9)), (.r (.f 19), .v (.s 0))]]

/-- **The independent sets of Appendix A** are triangular patterns in the table `H_n` for all `n`. -/
theorem patterns_hold (n : ℕ) : patterns.all (tri n) = true := rfl

/-- The two patterns with a chain vertex `z`: they hold for each chain vertex. -/
theorem patterns_chain (n : ℕ) (z : V) (hz : (∃ k, z = .A k) ∨ ∃ k, z = .Z k) :
    tri n [(.v z, .r (.f 4)), (.v (.s 0), .r (.f 2)), (.v (.s 1), .r (.f 0))] = true ∧
    tri n [(.v z, .r (.f 4)), (.v (.s 2), .r (.f 18)), (.v (.s 3), .r (.f 0))] = true := by
  rcases hz with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-! ## The printed vectors, forms and equations -/

theorem v5 {a b c d e a' b' c' d' e' : ℝ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') (h5 : e = e') : (![a, b, c, d, e] : E5) = ![a', b', c', d', e'] := by
  rw [h1, h2, h3, h4, h5]

/-- The printed vectors of `k₂`, `y₄`, …, `y₈`, `y₁₀` in Appendix A. -/
theorem printed_points (H D s : ℝ) :
    pt3 H D s = ![0, - H^5 - 3*H^4*D - 4*H^3*D^2 - 3*H^2*D^3 - H*D^4 - H^4 - H^3*D - H^2*D^2 + H^2*D + (H^2*D^4 + 2*H*D^5 + D^6 + H*D^4)*s, H^4 + 3*H^3*D + 4*H^2*D^2 + 3*H*D^3 + D^4 + H^3 + H^2*D + H*D^2 - H*D + (H^3*D^2 + 3*H^2*D^3 + 3*H*D^4 + D^5 + H^2*D^2 + H*D^3 - D^3)*s, 0, 0] ∧
    pt6 H D s = ![H^3 + 2*H^2*D + H*D^2 - H^2 - 3*H*D - D^2 + D, - H^2*D^2 - 2*H*D^3 - D^4 - H^2 - 2*H*D - D^2 + D, 0, - H^2*D^2 - 2*H*D^3 - D^4 - H*D^2 - H^2 - 2*H*D - D^2 + D, D^2] ∧
    pt7 H D s = ![H^3 + 2*H^2*D + H*D^2 - H^2 - 3*H*D - D^2 + D - D^4*s, - H^2*D^2 - 2*H*D^3 - D^4 - H*D^2 - H^2 - 2*H*D - D^2 + D, D^2, - H^2*D^2 - 2*H*D^3 - D^4 - H*D^2 - H^2 - 2*H*D - D^2 + D, D^2] ∧
    pt8 H D s = ![D^4*s, - H^3*D^2 - 2*H^2*D^3 - H*D^4 - H^4 - 2*H^3*D - 2*H^2*D^2 + H^2*D + (H*D^4 + D^4)*s, H^2*D^2 + 2*H*D^3 + D^4 + H^3 + 2*H^2*D + 2*H*D^2 - H*D + (H^2*D^4 + 2*H*D^5 + D^6 + H*D^4 + H^2*D^2 + 2*H*D^3 + 2*D^4 - D^3)*s, D^4*s, D^4*s] ∧
    pt9 H D s = ![0, - H^4 - 2*H^3*D - H^2*D^2 + H^2*D + (-H^2*D^4 - 2*H*D^5 - D^6)*s, H^3 + 2*H^2*D + H*D^2 - H*D + (H^2*D^2 + 2*H*D^3 + D^4 - D^3)*s, (-H^2*D^4 - 2*H*D^5 - D^6 - H*D^4)*s, D^4*s] ∧
    pt10 H D s = ![0, - H^6 - 4*H^5*D - 6*H^4*D^2 - 4*H^3*D^3 - H^2*D^4 + 3*H^4*D + 7*H^3*D^2 + 5*H^2*D^3 + H*D^4 - 2*H^2*D^2 - H*D^3 + (-H^4*D^4 - 4*H^3*D^5 - 6*H^2*D^6 - 4*H*D^7 - D^8 - H^3*D^4 - 2*H^2*D^5 - H*D^6 - H^4*D^2 - 5*H^3*D^3 - 10*H^2*D^4 - 9*H*D^5 - 3*D^6 - H^3*D^2 - 2*H^2*D^3 + D^5 + H*D^3 + D^4)*s, H^5 + 4*H^4*D + 6*H^3*D^2 + 4*H^2*D^3 + H*D^4 - 3*H^3*D - 7*H^2*D^2 - 5*H*D^3 - D^4 + 2*H*D^2 + D^3 + (H^4*D^2 + 4*H^3*D^3 + 6*H^2*D^4 + 4*H*D^5 + D^6 + H^3*D^2 + H^2*D^3 - H*D^4 - D^5 + H^2*D^2 + H*D^3 + D^4 - D^3)*s, (-H^4*D^4 - 4*H^3*D^5 - 6*H^2*D^6 - 4*H*D^7 - D^8 - 2*H^3*D^4 - 4*H^2*D^5 - 2*H*D^6 - H^4*D^2 - 4*H^3*D^3 - 8*H^2*D^4 - 6*H*D^5 - 2*D^6 - H^3*D^2 - 2*H^2*D^3 - 2*H*D^4 + H*D^3 + D^4)*s, (H^2*D^4 + 2*H*D^5 + D^6 + H^3*D^2 + 3*H^2*D^3 + 4*H*D^4 + D^5 + H^2*D^2 + H*D^3 + D^4 - D^3)*s] ∧
    pt12 H D s = ![0, - H^6 - 3*H^5*D - 4*H^4*D^2 - 3*H^3*D^3 - H^2*D^4 + 2*H^4*D + 3*H^3*D^2 + 3*H^2*D^3 + H*D^4 + H^4 + 2*H^3*D + H^2*D^2 - H^2*D + (2*H^3*D^4 + 4*H^2*D^5 + 2*H*D^6 + H^2*D^4 - 2*H*D^5 - D^6 - H*D^4)*s + (-H^3*D^6 - 3*H^2*D^7 - 3*H*D^8 - D^9 - 2*H^2*D^6 - 4*H*D^7 - 2*D^8 - H^3*D^4 - 3*H^2*D^5 - 4*H*D^6 - D^7 - H^2*D^4 - H*D^5 + D^5)*s^2, H^5 + 3*H^4*D + 4*H^3*D^2 + 3*H^2*D^3 + H*D^4 - 2*H^3*D - 3*H^2*D^2 - 3*H*D^3 - D^4 - H^3 - 2*H^2*D - H*D^2 + H*D + (H^4*D^2 + 3*H^3*D^3 + 2*H^2*D^4 - H*D^5 - D^6 - 2*H^2*D^3 - 4*H*D^4 - D^5 - H^2*D^2 - 2*H*D^3 + D^3)*s, (-H^3*D^6 - 3*H^2*D^7 - 3*H*D^8 - D^9 - 2*H^2*D^6 - 3*H*D^7 - D^8 - H^3*D^4 - 3*H^2*D^5 - 4*H*D^6 - D^7 - H^2*D^4 - H*D^5 + D^5)*s^2, (H*D^6 + D^7 + D^6)*s^2] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pt3]; first | done | exact v5 (by ring) (by ring) (by ring) (by ring) (by ring)
  · rw [pt6]; first | done | exact v5 (by ring) (by ring) (by ring) (by ring) (by ring)
  · rw [pt7]; first | done | exact v5 (by ring) (by ring) (by ring) (by ring) (by ring)
  · rw [pt8]; first | done | exact v5 (by ring) (by ring) (by ring) (by ring) (by ring)
  · rw [pt9]; first | done | exact v5 (by ring) (by ring) (by ring) (by ring) (by ring)
  · rw [pt10]; first | done | exact v5 (by ring) (by ring) (by ring) (by ring) (by ring)
  · rw [pt12]; first | done | exact v5 (by ring) (by ring) (by ring) (by ring) (by ring)

/-- The printed forms `A'`, `G₁`, `G₂`, `G₃`, `E₁`, `E₂`, `P` in Appendix A. -/
theorem printed_forms (H D s : ℝ) :
    fm1 H D s = ![0, H^2 + 2*H*D + D^2 - D + (H*D^2 + 2*D^3)*s, H^3 + 2*H^2*D + H*D^2 - H*D + (-D^4 + D^3)*s, - H^2 - 2*H*D - D^2 + D + (-H*D^2 - 2*D^3)*s, - H^3 - 2*H^2*D - H*D^2 + H*D + (D^4 - D^3)*s] ∧
    fm11 H D s = ![1, - 1, - H + D^2*s, H - D^2*s, H^3 + 2*H^2*D + H*D^2 - 2*H*D - D^2 + (-H^2*D^2 - 2*H*D^3 - D^4 - H*D^2 - H^2 - 2*H*D - D^2 + D)*s] ∧
    fm12 H D s = ![0, 0, 0, D^2, H^2*D^2 + 2*H*D^3 + D^4 + H*D^2 + H^2 + 2*H*D + D^2 - D] ∧
    fm13 H D s = ![H^3*D^2 + 2*H^2*D^3 + H*D^4 - H*D^3 + H^3 + 2*H^2*D + 2*H*D^2 + D^3 - H*D, - H^2*D^2 - 2*H*D^3 - D^4 - H^3 - 2*H^2*D - 2*H*D^2 + H*D + (-H^2*D^4 - 2*H*D^5 - D^6 + D^5 - H^2*D^2 - 2*H*D^3 - D^4 + D^3)*s, - H^3*D^2 - 2*H^2*D^3 - H*D^4 - H^4 - 2*H^3*D - 2*H^2*D^2 + H^2*D + (H*D^4 + D^5)*s, H^4 + 2*H^3*D + 3*H^2*D^2 + 3*H*D^3 + D^4 - H^2*D - D^3 + (H^2*D^4 + 2*H*D^5 + D^6 - H*D^4 - 2*D^5 + H^2*D^2 + 2*H*D^3 + D^4 - D^3)*s, H^4*D^2 + 3*H^3*D^3 + 3*H^2*D^4 + H*D^5 + H^5 + 3*H^4*D + 4*H^3*D^2 + H^2*D^3 - 2*H*D^4 - D^5 - 2*H^3*D - 3*H^2*D^2 - 2*H*D^3 + H*D^2 + (-H^2*D^5 - 2*H*D^6 - D^7 - H^2*D^4 - 2*H*D^5 - H^2*D^3 - 2*H*D^4 - D^5 + D^4)*s] ∧
    fm15 H D s = ![H^2*D^2 + 2*H*D^3 - D^3 + H^2 + 2*H*D + D^2 - D, - H*D^2 - D^3 - H^2 - 2*H*D - D^2 + D + (-H*D^4 - 2*D^5 - H*D^2 - 2*D^3)*s, - H^2*D^2 - H*D^3 - H^3 - 2*H^2*D - H*D^2 + H*D + (-D^5 + D^4 - D^3)*s, H^3 + 2*H^2*D + 2*H*D^2 + D^3 - H*D + (H*D^4 + 2*D^5 - D^4 + H*D^2 + 2*D^3)*s, H^3*D^2 + 2*H^2*D^3 + H*D^4 + H^4 + 3*H^3*D + 3*H^2*D^2 - H*D^3 - D^4 - 2*H^2*D - 3*H*D^2 + D^2 + (-D^6 - H*D^4 - D^4 + D^3)*s] ∧
    fm16 H D s = ![H^4*D^2 + 4*H^3*D^3 + 5*H^2*D^4 + 2*H*D^5 + H^3*D^2 + H^2*D^3 - 2*H*D^4 - D^5 + H^4 + 3*H^3*D + 4*H^2*D^2 + 2*H*D^3 + D^4 + H^3 + H^2*D + H*D^2 - H*D + (-H^2*D^5 - 2*H*D^6 - D^7 - H*D^5 - H^2*D^3 - 2*H*D^4 - 2*D^5 - H*D^3 - D^3)*s, - H^3*D^2 - 3*H^2*D^3 - 3*H*D^4 - D^5 - H^4 - 3*H^3*D - 5*H^2*D^2 - 4*H*D^3 - D^4 - H^3 - H^2*D - H*D^2 + H*D + (-H^3*D^4 - 3*H^2*D^5 - 3*H*D^6 - D^7 - H^2*D^4 - H*D^5 - H^3*D^2 - 3*H^2*D^3 - 3*H*D^4 - H^2*D^2 - H*D^3 + D^3)*s, - H^4*D^2 - 3*H^3*D^3 - 3*H^2*D^4 - H*D^5 - H^5 - 3*H^4*D - 5*H^3*D^2 - 4*H^2*D^3 - H*D^4 - H^4 - H^3*D - H^2*D^2 + H^2*D + (H^2*D^4 + 2*H*D^5 + D^6 + H*D^4 + D^5)*s, H^5 + 3*H^4*D + 5*H^3*D^2 + 6*H^2*D^3 + 4*H*D^4 + D^5 + H^4 + H^3*D + 2*H^2*D^2 + H*D^3 - H^2*D + (H^3*D^4 + 3*H^2*D^5 + 3*H*D^6 + D^7 - H*D^5 - D^6 + H^3*D^2 + 3*H^2*D^3 + 2*H*D^4 + H^2*D^2 + H*D^3)*s, H^5*D^2 + 4*H^4*D^3 + 6*H^3*D^4 + 4*H^2*D^5 + H*D^6 + H^6 + 4*H^5*D + 8*H^4*D^2 + 7*H^3*D^3 - 3*H*D^5 - D^6 + H^5 + H^4*D - H^3*D^2 - 4*H^2*D^3 - 2*H*D^4 - 2*H^3*D - 2*H^2*D^2 + H*D^2 + (-H^3*D^5 - 3*H^2*D^6 - 3*H*D^7 - D^8 - H^3*D^4 - 3*H^2*D^5 - 2*H*D^6 - H^3*D^3 - 4*H^2*D^4 - 4*H*D^5 - D^6 + H*D^4 + D^5 + H*D^3 + D^4)*s] ∧
    fm19 H D s = ![0, H^4 + 3*H^3*D + 4*H^2*D^2 + 3*H*D^3 + D^4 + H^3 + H^2*D + H*D^2 - H*D + (H^3*D^2 + 3*H^2*D^3 + 3*H*D^4 + D^5 + H^2*D^2 + H*D^3 - D^3)*s, H^5 + 3*H^4*D + 4*H^3*D^2 + 3*H^2*D^3 + H*D^4 + H^4 + H^3*D + H^2*D^2 - H^2*D + (-H^2*D^4 - 2*H*D^5 - D^6 - H*D^4)*s, - H^4 - 3*H^3*D - 4*H^2*D^2 - 3*H*D^3 - D^4 - H^3 - H^2*D - H*D^2 + H*D + (-H^3*D^2 - 3*H^2*D^3 - 3*H*D^4 - D^5 - H^2*D^2 - H*D^3 + D^3)*s, - H^5 - 3*H^4*D - 4*H^3*D^2 - 3*H^2*D^3 - H*D^4 - H^4 - H^3*D - H^2*D^2 + H^2*D + (H^3*D^3 + 3*H^2*D^4 + 3*H*D^5 + D^6 - H*D^4 - D^5)*s] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fm1]; first | done | exact v5 (by ring) (by ring) (by ring) (by ring) (by ring)
  · rw [fm11]; first | done | exact v5 (by ring) (by ring) (by ring) (by ring) (by ring)
  · rw [fm12]; first | done | exact v5 (by ring) (by ring) (by ring) (by ring) (by ring)
  · rw [fm13]; first | done | exact v5 (by ring) (by ring) (by ring) (by ring) (by ring)
  · rw [fm15]; first | done | exact v5 (by ring) (by ring) (by ring) (by ring) (by ring)
  · rw [fm16]; first | done | exact v5 (by ring) (by ring) (by ring) (by ring) (by ring)
  · rw [fm19]; first | done | exact v5 (by ring) (by ring) (by ring) (by ring) (by ring)

/-- The three equations as they are printed in display (8.13). -/
theorem printed_equations (H D s : ℝ) :
    E1 H D s = - H^5 - 4*H^4*D - 5*H^3*D^2 - 2*H^2*D^3 + 3*H^3*D + 7*H^2*D^2 + 3*H*D^3 - 2*H*D^2 - D^3 + (H^2*D^4 + 2*H*D^5 + D^6 + H*D^4 + D^4)*s ∧
    E2 H D s = - H^4*D^2 - 2*H^3*D^3 - H^2*D^4 + H^3*D^2 + 4*H^2*D^3 + 2*H*D^4 - 2*H*D^3 - D^4 + H^3 + 2*H^2*D + H*D^2 - H^2 - 3*H*D - D^2 + D + (H^3*D^4 + 2*H^2*D^5 + H*D^6 - 2*H*D^5 - D^6 + H^3*D^2 + 2*H^2*D^3 + H*D^4 - 2*H*D^3 - 2*D^4)*s ∧
    E3 H D s = (D^3*((D^3 + D^2 + 2*D + 1)*H^5 + (6*D^4 + 6*D^3 + 13*D^2 + 7*D + 1)*H^4 + (14*D^5 + 14*D^4 + 32*D^3 + 16*D^2 + 2*D)*H^3 + (16*D^6 + 15*D^5 + 39*D^4 + 12*D^3 - 2*D^2 - 2*D)*H^2 + (9*D^7 + 7*D^6 + 24*D^5 - D^4 - 6*D^3 - 3*D^2)*H + (2*D^8 + D^7 + 6*D^6 - 3*D^5 - 2*D^4 - D^3 + D^2))) * s ^ 2 - (H^8 + (6*D + 1)*H^7 + (D^4 + 18*D^2 + 2*D)*H^6 + (5*D^5 + 2*D^4 + 36*D^3 - D^2 - 3*D)*H^5 + (10*D^6 + 6*D^5 + 50*D^4 - 12*D^3 - 7*D^2)*H^4 + (10*D^7 + 5*D^6 + 41*D^5 - 29*D^4 - 8*D^3 + 3*D^2)*H^3 + (5*D^8 - D^7 + 14*D^6 - 34*D^5 - 2*D^4 + 4*D^3)*H^2 + (D^9 - 3*D^8 - D^7 - 17*D^6 + 5*D^5 + 3*D^4 - D^3)*H + (-D^9 - D^8 - 3*D^7 + 3*D^6)) * s - H*(H*(H + D) - D)*((H + D)^2 - D)*(H*(H + D)^2 - 2*H*D - D^2) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold E1; ring
  · unfold E2; ring
  · rw [E3, c2, c1, c0]; ring

/-! ## The identities of the steps -/

/-- Steps 4, 5 and 6: the two expressions for `y₄`, and the last coordinate of the expression for `D²y₆`. -/
theorem steps_4_to_6 (H D K t T G V : ℝ) (hT : T = H + D) (hG : G = T ^ 2 * (t - T) + T ^ 2 - D * (t - T) - D + D ^ 3)
    (hV : V = G + H * D ^ 2 + (H - 1) * (T ^ 2 - D) - D ^ 2 * (H - K)) :
    (∀ i, (H * T ^ 2 - 2 * H * D - D ^ 2) * z2 H D i - (H ^ 2 + H * D - D) * z3 H D i + (T ^ 2 - D) * (![0, -t, 1, -t, 1] : E5) i =
      (![(H - 1) * (T ^ 2 - D), -G, 0, -(G + H * D ^ 2), D ^ 2] : E5) i) ∧
    (H - K) * D ^ 2 * (D ^ 2 + G + H * D ^ 2) * 0 - V * D ^ 2 + (V + D ^ 2 * (H - K)) * D ^ 2 = D ^ 4 * (H - K) := by
  subst hV hG hT
  refine ⟨fun i => ?_, by ring⟩
  fin_cases i <;> simp [z2, z3] <;> ring

/-- Step 7, display (8.6): with (8.5), the value of `C` at `D²y₆` times `t - K - D` is `D²` times the printed product; and the last factor of the product is not 0. -/
theorem step_7 (H D K E t T G V c : ℝ) (hT : T = H + D) (hG : G = T ^ 2 * (t - T) + T ^ 2 - D * (t - T) - D + D ^ 3)
    (hV : V = G + H * D ^ 2 + (H - 1) * (T ^ 2 - D) - D ^ 2 * (H - K)) (h3a : (T - E) * (K - t) + D * (t - E) = 0)
    (hc : (![c, T - E, K * (T - E), -D, -(D * E)] : E5) ⬝ᵥ z3 H D = 0) :
    ((![c, T - E, K * (T - E), -D, -(D * E)] : E5) ⬝ᵥ fun i => (H - K) * D ^ 2 * (D ^ 2 + G + H * D ^ 2) * (![1, 1, 1, 1, 0] : E5) i
        - V * (![(H - 1) * (T ^ 2 - D), -G, 0, -(G + H * D ^ 2), D ^ 2] : E5) i
        + (V + D ^ 2 * (H - K)) * (![(H - 1) * (T ^ 2 - D) - D ^ 2 * (H - K), -(G + H * D ^ 2), D ^ 2, -(G + H * D ^ 2), D ^ 2] : E5) i) * (t - K - D) =
      D ^ 2 * (D * (D ^ 2 + T - t) * (H - K) * (H * K + D * K - t * K - D + t - K) * (T ^ 2 - D)) ∧
    (K * (T - E) - D) * (t - K - D) = -(D * (H * K + D * K - t * K - D + t - K)) := by
  subst hV hG hT
  constructor
  · rw [z3, dotv] at hc
    obtain rfl : c = -((H + D - E) * (1 - D * (1 + (H + D))) + K * (H + D - E) * (1 - D + (H + D) * (1 + (H + D))) + -D * (1 - D) + -(D * E) * (1 + (H + D))) := by linarith
    rw [Z.dot5]
    simp only [Matrix.cons_val]
    linear_combination (D ^ 2 * (H - K) * ((H + D) ^ 2 - D) * (H * K + D ^ 2 * K + D * K - D - t * K + t - K)) * h3a
  · linear_combination (-K) * h3a

/-- The end of Step 7: with `t = D² + T` and `E = H + sD/(1+s)`, equation (8.5) is `K = H - D²s`, and then `K(T - E) - D = DΛ/(1+s)`. -/
theorem step_7_end (H D K s : ℝ) (hD : 0 < D) (hs : 0 < s) :
    ((H + D - (H + s * D / (1 + s))) * (K - (D ^ 2 + (H + D))) + D * (D ^ 2 + (H + D) - (H + s * D / (1 + s))) = 0 ↔ K = H - D ^ 2 * s) ∧
    (H - D ^ 2 * s) * (H + D - (H + s * D / (1 + s))) - D = D * (H - 1 - s * (D ^ 2 + 1)) / (1 + s) := by
  have h1 : (1 + s) ≠ 0 := by positivity
  have e : (H + D - (H + s * D / (1 + s))) * (K - (D ^ 2 + (H + D))) + D * (D ^ 2 + (H + D) - (H + s * D / (1 + s))) = D / (1 + s) * (K - (H - D ^ 2 * s)) := by
    field_simp; ring
  refine ⟨?_, by field_simp; ring⟩
  rw [e, mul_eq_zero, sub_eq_zero]
  exact ⟨fun h => h.resolve_left (by positivity), .inr⟩

/-- Steps 8, 9 and 10: the printed values. The library names are `fm13 = G₃`, `fm15 = E₁`, `fm16 = E₂`, `fm1 = A'`, `fm19 = P`, `pt2 = k₁`, `pt10 = y₈`, `pt11 = y₉`; here `T = H + D` and `Λ = H - 1 - s(D² + 1)`. -/
theorem steps_8_to_10 (H D s T L : ℝ) (hT : T = H + D) (hL : L = H - 1 - s * (D ^ 2 + 1)) :
    fm13 H D s ⬝ᵥ pt2 H D s = s * L * (T ^ 2 - D) * D ^ 4 ∧
    fm15 H D s ⬝ᵥ ![1, 1, 1, 1, 0] = L * D ^ 3 ∧
    fm16 H D s ⬝ᵥ ![1, 1, 1, 1, 0] = L * (T ^ 2 + H) * D ^ 3 ∧
    fm13 H D s ⬝ᵥ pt10 H D s = s * L * (T ^ 2 - D) ^ 2 * D ^ 5 ∧
    fm1 H D s ⬝ᵥ pt2 H D s = (H + 2 * D) * s ^ 2 * D ^ 4 ∧
    fm19 H D s ⬝ᵥ pt2 H D s = (T + 1) * (T ^ 2 - D) * s ^ 2 * D ^ 4 ∧
    (∀ i, pt11 H D s i = (fm13 H D s ⬝ᵥ pt10 H D s) * (fm1 H D s ⬝ᵥ z3 H D) * z2 H D i - (fm13 H D s ⬝ᵥ pt10 H D s) * (fm1 H D s ⬝ᵥ z2 H D) * z3 H D i
      + (fm1 H D s ⬝ᵥ z2 H D) * (fm13 H D s ⬝ᵥ z3 H D) * pt10 H D s i) ∧
    (fm1 H D s ⬝ᵥ z2 H D) * (fm19 H D s ⬝ᵥ z3 H D) - (fm1 H D s ⬝ᵥ z3 H D) * (fm19 H D s ⬝ᵥ z2 H D) = -(s * (T ^ 2 - D) * D ^ 3 * E1 H D s) := by
  subst hT hL
  refine ⟨?_, ?_, ?_, v13_10 H D s, ?_, ?_, fun i => rfl, ?_⟩
  · rw [fm13, pt2, dotv]; ring
  · rw [fm15, dotv]; ring
  · rw [fm16, dotv]; ring
  · rw [fm1, pt2, dotv]; ring
  · rw [fm19, pt2, dotv]; ring
  · rw [fm1, fm19, z2, z3, dotv, dotv, dotv, dotv, E1]; ring

/-- Steps 11 and 12: the value of `G₁ - α` at `y₉`, the vector `r`, the formulas for `y₁₁` and `y₁₂`, and the value of `G₁` at `y₁₂`. -/
theorem steps_11_12 (H D s T L : ℝ) (hT : T = H + D) (hL : L = H - 1 - s * (D ^ 2 + 1)) :
    fm11 H D s ⬝ᵥ pt11 H D s - pt11 H D s 0 = -(s * L * (T ^ 2 - D) ^ 3 * D ^ 5 * (L * E1 H D s + E2 H D s)) ∧
    (∀ i, vv H D i = -D * PA T D 0 i + (T + D) * PA T D 1 i ∧ vv H D i = (T + 1) * PA T D 2 i - PA T D 3 i) ∧
    (∀ i, pt13 H D s i = -(pt10 H D s 1) * vv H D i + D * pt10 H D s i) ∧
    (∀ i, p2 H D i = PZ T D 2 i - PA T D 2 i) ∧
    (∀ i, pt14 H D s i = (fm13 H D s ⬝ᵥ pt13 H D s) * p2 H D i - (fm13 H D s ⬝ᵥ p2 H D) * pt13 H D s i) ∧
    fm6 ⬝ᵥ pt13 H D s = 0 ∧ fm6 ⬝ᵥ p2 H D = D ∧
    fm11 H D s ⬝ᵥ pt14 H D s = -(L * (T ^ 2 - D) * D ^ 3 * E3 H D s) := by
  subst hT hL
  refine ⟨?_, fun i => ⟨?_, ?_⟩, fun i => rfl, fun i => ?_, fun i => rfl, ?_, ?_, ?_⟩
  · have h := raw2 H D s
    have h0 : pt10 H D s 0 = 0 := rfl
    have h2 : z2 H D 0 = 1 := rfl
    have h3 : z3 H D 0 = 1 := rfl
    rw [at11, pt11, h0, h2, h3]
    linear_combination h
  · fin_cases i <;> simp [vv, PA, sg]
  · fin_cases i <;> simp [vv, PA, sg] <;> ring
  · fin_cases i <;> simp [p2, PA, PZ, sg]
  · rw [at13]; simp [fm6, vv, pt10]; ring
  · rw [fm6, p2, dotv]; ring
  · rw [raw3]; ring

/-! ## The normal form with all fixed rows -/

section
variable {n : ℕ} {x : V → E5} {h : F → E5} {H D s : ℝ}

theorem frm (R : Real n x h) (M : Real n (Pt H D s) (Fo H D s n)) (k : ∀ v, Ok n v → Pm (x v) (Pt H D s v)) {f : F} (v1 v2 v3 v4 v0 : V) (g1 g2 g3 g4 : F)
    (hv : Ok n v1 ∧ Ok n v2 ∧ Ok n v3 ∧ Ok n v4) (hg : OkF n g1 ∧ OkF n g2 ∧ OkF n g3 ∧ OkF n g4)
    (i : (Inc n g1 v1, Inc n g1 v2, Inc n g1 v3, Inc n g1 v4, Inc n g2 v2, Inc n g2 v3, Inc n g2 v4, Inc n g3 v3, Inc n g3 v4, Inc n g4 v4)
      = (false, true, true, true, false, true, true, false, true, false)) (hf : OkF n f) (h0 : Ok n v0)
    (j : (Inc n f v1, Inc n f v2, Inc n f v3, Inc n f v4, Inc n f v0) = (true, true, true, true, false)) : Pm (h f) (Fo H D s n f) := by
  have j' := j
  simp only [Prod.mk.injEq] at j'
  obtain ⟨a, b, c, d, e⟩ := j'
  exact R.fstep (R.iv4 v1 v2 v3 v4 g1 g2 g3 g4 hv hg i) hf hv h0 j (k _ hv.1) (k _ hv.2.1) (k _ hv.2.2.1) (k _ hv.2.2.2) (k _ h0)
    (M.z _ _ hf hv.1 a) (M.z _ _ hf hv.2.1 b) (M.z _ _ hf hv.2.2.1 c) (M.z _ _ hf hv.2.2.2 d) (M.p _ _ hf h0 e)

theorem rows_fixed (R : Real n x h) (hn : 6 ≤ n) (M : Real n (Pt H D s) (Fo H D s n)) (k : ∀ v, Ok n v → Pm (x v) (Pt H D s v)) (i : ℕ) (hi : i < 21) (h17 : i = 17 → 8 ≤ n) :
    Pm (h (.f i)) (fo H D s i) := by
  show Pm (h (.f i)) (Fo H D s n (.f i))
  interval_cases i
  · exact frm R M k (.s 0) (.s 4) (.s 5) (.s 6) (.s 1) (.f 3) (.f 15) (.f 5) (.f 1) (by ok) (by ok) rfl (by ok) (by ok) rfl
  · exact frm R M k (.s 5) (.s 7) (.s 11) (.A 0) (.s 0) (.f 20) (.f 19) (.f 0) (.f 2) (by ok) (by ok) rfl (by ok) (by ok) rfl
  · exact frm R M k (.s 1) (.s 4) (.Z 0) (.Z 1) (.s 0) (.f 3) (.f 6) (.f 8) (.f 0) (by ok) (by ok) rfl (by ok) (by ok) rfl
  · exact frm R M k (.s 4) (.s 5) (.s 6) (.Z 2) (.s 0) (.f 15) (.f 13) (.f 2) (.f 0) (by ok) (by ok) rfl (by ok) (by ok) rfl
  · exact frm R M k (.s 0) (.s 1) (.s 2) (.s 9) (.s 6) .Om (.f 11) (.f 13) (.f 0) (by ok) (by ok) rfl (by ok) (by ok) rfl
  · exact frm R M k (.s 0) (.s 1) (.s 4) (.Z 0) (.s 2) (.f 2) (.f 3) (.f 6) (.f 0) (by ok) (by ok) rfl (by ok) (by ok) rfl
  · exact frm R M k (.s 0) (.s 1) (.Z 0) (.Z 1) (.s 2) (.f 2) (.f 3) (.f 8) (.f 0) (by ok) (by ok) rfl (by ok) (by ok) rfl
  · exact frm R M k (.s 2) (.s 3) (.A 0) (.A 1) (.s 0) (.f 19) (.f 0) (.f 6) (.f 2) (by ok) (by ok) rfl (by ok) (by ok) rfl
  · exact frm R M k (.s 2) (.s 3) (.s 13) (.A 1) (.s 0) (.f 19) (.f 1) (.f 0) (.f 2) (by ok) (by ok) rfl (by ok) (by ok) rfl
  · exact frm R M k (.s 2) (.s 3) (.s 13) (.A 2) (.s 0) (.f 18) (.f 1) (.f 0) (.f 2) (by ok) (by ok) rfl (by ok) (by ok) rfl
  · exact frm R M k (.s 2) (.s 3) (.A 3) (.A 2) (.s 0) (.f 18) (.f 0) (.f 6) (.f 2) (by ok) (by ok) rfl (by ok) (by ok) rfl
  · exact frm R M k (.s 2) (.s 6) (.s 7) (.s 9) (.s 0) (.f 13) (.f 20) (.f 4) (.f 0) (by ok) (by ok) rfl (by ok) (by ok) rfl
  · exact frm R M k (.s 2) (.s 3) (.s 12) (.A 0) (.s 0) (.f 19) (.f 20) (.f 0) (.f 2) (by ok) (by ok) rfl (by ok) (by ok) rfl
  · exact frm R M k (.s 6) (.s 7) (.s 9) (.s 11) (.s 0) (.f 20) (.f 16) (.f 1) (.f 0) (by ok) (by ok) rfl (by ok) (by ok) rfl
  · exact frm R M k (.s 13) (.s 14) (.Z 1) (.Z 2) (.s 0) (.f 13) (.f 2) (.f 9) (.f 0) (by ok) (by ok) rfl (by ok) (by ok) rfl
  · exact frm R M k (.s 5) (.s 6) (.s 7) (.s 11) (.s 0) (.f 13) (.f 1) (.f 16) (.f 0) (by ok) (by ok) rfl (by ok) (by ok) rfl
  · exact frm R M k (.s 8) (.s 9) (.s 10) (.s 11) (.s 0) (.f 19) (.f 1) (.f 13) (.f 0) (by ok) (by ok) rfl (by ok) (by ok) rfl
  · exact frm R M k (.Z 4) (.s 8) (.s 9) (.s 10) (.s 0) (.f 16) (.f 4) (.f 1) (.f 0) (by ok) (by ok) rfl (by ok) (by ok) rfl
  · exact frm R M k (.s 3) (.s 10) (.s 13) (.A 2) (.s 0) (.f 1) (.f 6) (.f 0) (.f 2) (by ok) (by ok) rfl (by ok) (by ok) rfl
  · exact frm R M k (.s 3) (.s 9) (.s 10) (.s 11) (.s 0) (.f 16) (.f 1) (.f 13) (.f 0) (by ok) (by ok) rfl (by ok) (by ok) rfl
  · exact frm R M k (.s 7) (.s 9) (.s 11) (.A 0) (.s 0) (.f 19) (.f 1) (.f 0) (.f 2) (by ok) (by ok) rfl (by ok) (by ok) rfl

/-- **The normal form of Section 8.3.** In each realization of `H_n`, `n ≥ 6`, there are a basis and the numbers `H`, `D`, `s` with (8.9) and `e₁ = e₂ = e₃ = 0` such that all vertices are positive multiples of the vectors
that depend only on `(H, D, s)`, and all fixed rows are positive multiples of the printed forms (the row `E₃` for `n ≥ 8`). -/
theorem normal_form (R : Real n x h) (hn : 6 ≤ n) : ∃ (g : E5 ≃ₗ[ℝ] E5) (H D s : ℝ),
    (0 < D ∧ 0 < s ∧ 1 < H ∧ 0 < H - 1 - s * (D ^ 2 + 1) ∧ 0 < (H + D) ^ 2 - D ∧ 0 < H * (H + D) - D ∧ 0 < H * (H + D) ^ 2 - 2 * H * D - D ^ 2) ∧
    (E1 H D s = 0 ∧ E2 H D s = 0 ∧ E3 H D s = 0) ∧ (∀ v, Ok n v → ∃ c : ℝ, 0 < c ∧ x v = c • g (Pt H D s v)) ∧
    ∀ i < 21, (i = 17 → 8 ≤ n) → ∃ c : ℝ, 0 < c ∧ ∀ y, h (.f i) ⬝ᵥ g y = c * (fo H D s i ⬝ᵥ y) := by
  obtain ⟨g, H, D, s, S, e1, e2, e3, k⟩ := normal R hn
  obtain ⟨H', D', s', b1, b2, b3, e1', e2', e3'⟩ := sol
  have B : Bx H' D' s' := ⟨b1, b2, b3⟩
  have M := real B e1' e2' e3' n hn
  have w := S.w0
  have hw : 0 < H' + D' - D' - 1 := (mWT B).pos (by decide +kernel)
  have hJ : 0 < H' * (H' + D') ^ 2 - 2 * H' * D' - D' ^ 2 := by
    have p := M.p (.f 0) (.Z 3) (by ok) (by ok) rfl
    have e : Fo H' D' s' n (.f 0) ⬝ᵥ Pt H' D' s' (.Z 3) = H' * (H' + D') ^ 2 - 2 * H' * D' - D' ^ 2 := by
      show fm0 H' D' s' ⬝ᵥ PZ (H' + D') D' 3 = _
      rw [fm0, PZ, dotv]; simp only [sg]; ring
    rwa [e] at p
  obtain ⟨rfl, rfl, rfl⟩ := one_state (by linarith) S.D0 S.J0 (by linarith) B.D0 hJ e1 e2 e3 e1' e2' e3'
  refine ⟨g, H, D, s, ⟨S.D0, S.s0, by linarith, S.X0, S.R0, S.G0, S.J0⟩, ⟨e1, e2, e3⟩, fun v hv => ?_, fun i hi h17 => ?_⟩
  · obtain ⟨c, hc, e⟩ := k v hv
    exact ⟨c, hc, by rw [← map_smul, ← e, LinearEquiv.apply_symm_apply]⟩
  · obtain ⟨c, hc, e⟩ := rows_fixed (R.pull g) hn M k i hi h17
    exact ⟨c, hc, fun y => by rw [Z.pull_dot, e, smul_dotProduct, smul_eq_mul]⟩
end

end CountingPolytopes.HubSteps
