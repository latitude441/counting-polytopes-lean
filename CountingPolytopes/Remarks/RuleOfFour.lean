/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.RuleOfFourA
public import CountingPolytopes.Remarks.RuleOfFourB

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 9.3: Table 9.2 and its conclusions

=== HAND PROOF
Each line of Table 9.2: the product of the four values is A times the number of the conclusion (or its negative), and A > 0 by the lines above it.

=== FIDELITY
Printed text (Section 9.3): Table 9.2 with its twelve lines. Lean: `table92` (the 48 printed values, in the printed order), `lines` (the twelve lines v, F, w, F'), `table92_conclusions` (all conclusions, from the
twelve products alone). That the products are positive in a realization is `rule_of_four` in the module ObjectsTwentyOne.
Reader verdicts:
- `CountingPolytopes.SixPrinted.table92`: SAME, Section 9.3, Table 9.2, the 48 values: All 48 printed values, line by line.
- `CountingPolytopes.SixPrinted.table92_conclusions`: SAME, Section 9.3, Table 9.2, the conclusions: The 12 printed quadruples and all 12 conclusions; the lines are used together, not one by one.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/

open Module PT4 PT4.T21 PT4.T21.H Short.Table Short.Six

namespace CountingPolytopes.SixPrinted

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- **Table 9.2**, the 48 printed values, in the order `F(v), F(w), F'(w), F'(v)` of the lines. -/
theorem table92 (x u P Y : ℝ) :
    val 4 1 x u P Y = 1 ∧
    val 4 7 x u P Y = -1 ∧
    val 7 7 x u P Y = -x ∧
    val 7 1 x u P Y = 1 ∧
    val 2 1 x u P Y = -x ^ 2 ∧
    val 2 7 x u P Y = -(x * mm x u) ∧
    val 7 7 x u P Y = -x ∧
    val 7 1 x u P Y = 1 ∧
    val 3 0 x u P Y = 1 ∧
    val 3 14 x u P Y = -1 ∧
    val 14 14 x u P Y = mm x u + P ∧
    val 14 0 x u P Y = -mm x u ∧
    val 11 0 x u P Y = -(x + u) ∧
    val 11 3 x u P Y = x * u + P ∧
    val 14 3 x u P Y = -(x * u + P) ∧
    val 14 0 x u P Y = -mm x u ∧
    val 4 1 x u P Y = 1 ∧
    val 4 10 x u P Y = u * (x - 1) ∧
    val 14 10 x u P Y = x ^ 2 * u ^ 2 ∧
    val 14 1 x u P Y = x * u ∧
    val 7 0 x u P Y = x - 1 ∧
    val 7 1 x u P Y = 1 ∧
    val 13 1 x u P Y = -(mm x u + P) ∧
    val 13 0 x u P Y = (u - 1) * (x + u) ∧
    val 5 1 x u P Y = -x ∧
    val 5 14 x u P Y = x * (u - x) ∧
    val 14 14 x u P Y = mm x u + P ∧
    val 14 1 x u P Y = x * u ∧
    val 10 3 x u P Y = -(x * u + P) ∧
    val 10 10 x u P Y = -(P * mm x u) ∧
    val 14 10 x u P Y = x ^ 2 * u ^ 2 ∧
    val 14 3 x u P Y = -(x * u + P) ∧
    val 10 3 x u P Y = -(x * u + P) ∧
    val 10 8 x u P Y = x * u * (x * u + P) ∧
    val 17 8 x u P Y = x ^ 2 * u * (x * u + P) * SS x u P Y ∧
    val 17 3 x u P Y = -((x - P) * (x * u + P) * SS x u P Y) ∧
    val 0 14 x u P Y = 1 ∧
    val 0 16 x u P Y = -(Y * (x * u + P)) ∧
    val 3 16 x u P Y = (u - 1) * (x * u + P) ∧
    val 3 14 x u P Y = -1 ∧
    val 3 0 x u P Y = 1 ∧
    val 3 16 x u P Y = (u - 1) * (x * u + P) ∧
    val 10 16 x u P Y = (x * u + P) * LL x u P Y ∧
    val 10 0 x u P Y = x * u ∧
    val 10 0 x u P Y = x * u ∧
    val 10 3 x u P Y = -(x * u + P) ∧
    val 20 3 x u P Y = (x - 1) * (x * u + P) * (Y - u + 1) ∧
    val 20 0 x u P Y = -((x - 1) * LL x u P Y) :=
  ⟨t_4_1 x u P Y, t_4_7 x u P Y, t_7_7 x u P Y, t_7_1 x u P Y, t_2_1 x u P Y, t_2_7 x u P Y, t_7_7 x u P Y, t_7_1 x u P Y, t_3_0 x u P Y, t_3_14 x u P Y, t_14_14 x u P Y, t_14_0 x u P Y, t_11_0 x u P Y, t_11_3 x u P Y, t_14_3 x u P Y, t_14_0 x u P Y, t_4_1 x u P Y, t_4_10 x u P Y, t_14_10 x u P Y, t_14_1 x u P Y, t_7_0 x u P Y, t_7_1 x u P Y, t_13_1 x u P Y, t_13_0 x u P Y, t_5_1 x u P Y, t_5_14 x u P Y, t_14_14 x u P Y, t_14_1 x u P Y, t_10_3 x u P Y, t_10_10 x u P Y, t_14_10 x u P Y, t_14_3 x u P Y, t_10_3 x u P Y, t_10_8 x u P Y, t_17_8 x u P Y, t_17_3 x u P Y, t_0_14 x u P Y, t_0_16 x u P Y, t_3_16 x u P Y, t_3_14 x u P Y, t_3_0 x u P Y, t_3_16 x u P Y, t_10_16 x u P Y, t_10_0 x u P Y, t_10_0 x u P Y, t_10_3 x u P Y, t_20_3 x u P Y, t_20_0 x u P Y⟩

/-- a number whose product with a positive number is positive -/
theorem pos_right {a b c : ℝ} (h : 0 < c) (ha : 0 < a) (e : c = a * b) : 0 < b := by rw [e] at h; exact (pos_iff_pos_of_mul_pos h).1 ha

/-- the product of the rule of four -/
noncomputable def prod4 (v f w f' : Nat) (x u P Y : ℝ) : ℝ := val f v x u P Y * val f w x u P Y * val f' w x u P Y * val f' v x u P Y

/-- the twelve lines `v, F, w, F'` of Table 9.2 -/
def lines : List (Nat × Nat × Nat × Nat) :=
  [(1, 4, 7, 7), (1, 2, 7, 7), (0, 3, 14, 14), (0, 11, 3, 14), (1, 4, 10, 14), (0, 7, 1, 13), (1, 5, 14, 14), (3, 10, 10, 14), (3, 10, 8, 17), (14, 0, 16, 3), (0, 3, 16, 10), (0, 10, 3, 20)]

/-- **Table 9.2**, the conclusions: they follow from the twelve products alone. -/
theorem table92_conclusions {x u P Y : ℝ} (h : ∀ l ∈ lines, 0 < prod4 l.1 l.2.1 l.2.2.1 l.2.2.2 x u P Y) :
    0 < x ∧ mm x u < 0 ∧ mm x u + P < 0 ∧ 0 < x + u ∧ 1 < x ∧ 1 < u ∧ x < u ∧ 0 < P ∧ P < x ∧ 0 < Y ∧ 0 < LL x u P Y ∧ u - 1 < Y := by
  obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4, d1, d2, d3, d4, e1, e2, e3, e4, f1, f2, f3, f4, g1, g2, g3, g4, h1, h2, h3, h4, i1, i2, i3, i4, j1, j2, j3, j4,
    k1, k2, k3, k4, l1, l2, l3, l4⟩ := table92 x u P Y
  have q1 : 0 < prod4 1 4 7 7 x u P Y := h (1, 4, 7, 7) (by simp [lines])
  have q2 : 0 < prod4 1 2 7 7 x u P Y := h (1, 2, 7, 7) (by simp [lines])
  have q3 : 0 < prod4 0 3 14 14 x u P Y := h (0, 3, 14, 14) (by simp [lines])
  have q4 : 0 < prod4 0 11 3 14 x u P Y := h (0, 11, 3, 14) (by simp [lines])
  have q5 : 0 < prod4 1 4 10 14 x u P Y := h (1, 4, 10, 14) (by simp [lines])
  have q6 : 0 < prod4 0 7 1 13 x u P Y := h (0, 7, 1, 13) (by simp [lines])
  have q7 : 0 < prod4 1 5 14 14 x u P Y := h (1, 5, 14, 14) (by simp [lines])
  have q8 : 0 < prod4 3 10 10 14 x u P Y := h (3, 10, 10, 14) (by simp [lines])
  have q9 : 0 < prod4 3 10 8 17 x u P Y := h (3, 10, 8, 17) (by simp [lines])
  have q10 : 0 < prod4 14 0 16 3 x u P Y := h (14, 0, 16, 3) (by simp [lines])
  have q11 : 0 < prod4 0 3 16 10 x u P Y := h (0, 3, 16, 10) (by simp [lines])
  have q12 : 0 < prod4 0 10 3 20 x u P Y := h (0, 10, 3, 20) (by simp [lines])
  rw [prod4, a1, a2, a3, a4] at q1
  rw [prod4, b1, b2, b3, b4] at q2
  rw [prod4, c1, c2, c3, c4] at q3
  rw [prod4, d1, d2, d3, d4] at q4
  rw [prod4, e1, e2, e3, e4] at q5
  rw [prod4, f1, f2, f3, f4] at q6
  rw [prod4, g1, g2, g3, g4] at q7
  rw [prod4, h1, h2, h3, h4] at q8
  rw [prod4, i1, i2, i3, i4] at q9
  rw [prod4, j1, j2, j3, j4] at q10
  rw [prod4, k1, k2, k3, k4] at q11
  rw [prod4, l1, l2, l3, l4] at q12
  have x0 : 0 < x := by linarith
  have m0 : 0 < -mm x u := pos_right (a := x ^ 4) q2 (by positivity) (by ring)
  have mP : 0 < -(mm x u + P) := pos_right (a := -mm x u) q3 m0 (by ring)
  have n4 : x * u + P ≠ 0 := by intro z; rw [z] at q4; simp at q4
  have xu : 0 < x + u := pos_right (a := (x * u + P) ^ 2 * -mm x u) q4 (mul_pos (by positivity) m0) (by ring)
  have n5 : u ≠ 0 := by rintro rfl; simp at q5
  have x1 : 0 < x - 1 := pos_right (a := x ^ 3 * (u ^ 2) ^ 2) q5 (by positivity) (by ring)
  have u1 : 0 < u - 1 := pos_right (a := (x - 1) * -(mm x u + P) * (x + u)) q6 (mul_pos (mul_pos x1 mP) xu) (by ring)
  have u0 : 0 < u := by linarith
  have ux : 0 < u - x := pos_right (a := x ^ 3 * u * -(mm x u + P)) q7 (mul_pos (by positivity) mP) (by ring)
  have P0 : 0 < P := pos_right (a := (x * u + P) ^ 2 * (x ^ 2 * u ^ 2) * -mm x u) q8 (mul_pos (by positivity) m0) (by ring)
  have w0 : 0 < x * u + P := by positivity
  have n9 : SS x u P Y ≠ 0 := by intro z; rw [z] at q9; simp at q9
  have xP : 0 < x - P := pos_right (a := (x * u + P) ^ 4 * (x ^ 3 * u ^ 2) * SS x u P Y ^ 2) q9 (by positivity) (by ring)
  have Y0 : 0 < Y := pos_right (a := (x * u + P) ^ 2 * (u - 1)) q10 (by positivity) (by ring)
  have L0 : 0 < LL x u P Y := pos_right (a := (u - 1) * (x * u + P) ^ 2 * (x * u)) q11 (by positivity) (by ring)
  have Yu : 0 < Y - u + 1 := pos_right (a := x * u * (x * u + P) ^ 2 * (x - 1) ^ 2 * LL x u P Y) q12 (by positivity) (by ring)
  exact ⟨x0, by linarith, by linarith, xu, by linarith, by linarith, by linarith, P0, by linarith, Y0, L0, by linarith⟩

end CountingPolytopes.SixPrinted

#print axioms CountingPolytopes.SixPrinted.table92
#print axioms CountingPolytopes.SixPrinted.table92_conclusions
