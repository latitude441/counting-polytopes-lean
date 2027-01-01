/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.TableObjects

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 9.3: the values of Table 9.2, part 1

=== HAND PROOF
Expansion of each value.

=== FIDELITY
Printed text: the entries of Table 9.2. Lean: `t_f_v` is the value of the form F_f at the vertex v, for all real x, u, P, Y. The module RuleOfFour puts them in the printed order.
An auxiliary module: the theorem that it is a part of has the reader verdict.
-/

open Module PT4 PT4.T21 PT4.T21.H Short.Table Short.Six

namespace CountingPolytopes.SixPrinted

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem t_4_1 (x u P Y : ℝ) : val 4 1 x u P Y = 1 :=
  (by rw [value (q := H% "1") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_4_7 (x u P Y : ℝ) : val 4 7 x u P Y = -1 :=
  (by rw [value (q := H% "-1") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_7_7 (x u P Y : ℝ) : val 7 7 x u P Y = -x :=
  (by rw [value (q := H% ". 0 -1") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_7_1 (x u P Y : ℝ) : val 7 1 x u P Y = 1 :=
  (by rw [value (q := H% "1") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_2_1 (x u P Y : ℝ) : val 2 1 x u P Y = -x ^ 2 :=
  (by rw [value (q := H% ". 0 . 0 -1") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_2_7 (x u P Y : ℝ) : val 2 7 x u P Y = -(x * mm x u) :=
  (by rw [value (q := H% ". 0 . . . . 0 1 0 0 . . . . 1 -1 0 0 0") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_3_0 (x u P Y : ℝ) : val 3 0 x u P Y = 1 :=
  (by rw [value (q := H% "1") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_3_14 (x u P Y : ℝ) : val 3 14 x u P Y = -1 :=
  (by rw [value (q := H% "-1") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_14_14 (x u P Y : ℝ) : val 14 14 x u P Y = mm x u + P :=
  (by rw [value (q := H% ". . . . 0 -1 0 1 . . . . -1 1 0 0 0") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_14_0 (x u P Y : ℝ) : val 14 0 x u P Y = -mm x u :=
  (by rw [value (q := H% ". . . . 0 1 0 0 . . . . 1 -1 0 0 0") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_11_0 (x u P Y : ℝ) : val 11 0 x u P Y = -(x + u) :=
  (by rw [value (q := H% ". . . . 0 -1 0 0 -1") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_11_3 (x u P Y : ℝ) : val 11 3 x u P Y = x * u + P :=
  (by rw [value (q := H% ". . 0 1 . . . . 0 1 0 0 0") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_14_3 (x u P Y : ℝ) : val 14 3 x u P Y = -(x * u + P) :=
  (by rw [value (q := H% ". . 0 -1 . . . . 0 -1 0 0 0") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_4_10 (x u P Y : ℝ) : val 4 10 x u P Y = u * (x - 1) :=
  (by rw [value (q := H% ". . . . 0 -1 0 0 . . . . 0 1 0 0 0") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_14_10 (x u P Y : ℝ) : val 14 10 x u P Y = x ^ 2 * u ^ 2 :=
  (by rw [value (q := H% ". 0 . 0 . . . . 0 . 0 1 0 0 0") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_14_1 (x u P Y : ℝ) : val 14 1 x u P Y = x * u :=
  (by rw [value (q := H% ". 0 . . . . 0 1 0 0 0") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_7_0 (x u P Y : ℝ) : val 7 0 x u P Y = x - 1 :=
  (by rw [value (q := H% ". -1 1") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))

end CountingPolytopes.SixPrinted

