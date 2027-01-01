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
# Section 9.3: the values of Table 9.2, part 2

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

theorem t_13_1 (x u P Y : ℝ) : val 13 1 x u P Y = -(mm x u + P) :=
  (by rw [value (q := H% ". . . . 0 1 0 -1 . . . . 1 -1 0 0 0") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_13_0 (x u P Y : ℝ) : val 13 0 x u P Y = (u - 1) * (x + u) :=
  (by rw [value (q := H% ". . . . 0 . -1 1 0 0 . . . . -1 1 0 0 0") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_5_1 (x u P Y : ℝ) : val 5 1 x u P Y = -x :=
  (by rw [value (q := H% ". 0 -1") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_5_14 (x u P Y : ℝ) : val 5 14 x u P Y = x * (u - x) :=
  (by rw [value (q := H% ". 0 . . . . 0 1 0 0 -1") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_10_3 (x u P Y : ℝ) : val 10 3 x u P Y = -(x * u + P) :=
  (by rw [value (q := H% ". . 0 -1 . . . . 0 -1 0 0 0") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_10_10 (x u P Y : ℝ) : val 10 10 x u P Y = -(P * mm x u) :=
  (by rw [value (q := H% ". . 0 . . . 0 1 0 0 . . 0 . . . 1 -1 0 0 0") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_10_8 (x u P Y : ℝ) : val 10 8 x u P Y = x * u * (x * u + P) :=
  (by rw [value (q := H% ". 0 . . 0 . . . 0 1 0 0 . . . . 0 . 0 1 0 0 0") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_17_8 (x u P Y : ℝ) : val 17 8 x u P Y = x ^ 2 * u * (x * u + P) * SS x u P Y :=
  (by rw [value (q := H% ". 0 . 0 . . 0 . . . 0 . 0 . 0 . 0 . 0 . 0 -1 0 . . . 0 . 0 . 0 . 0 2 . . 0 . 0 . 0 . 0 2 0 . . . 0 . 0 -1 . . 0 . 0 -2 . . 0 . 0 -1 0 0 . . . . 0 . 0 . 0 . 0 . 0 . 0 . 0 -1 0 . . . 0 . 0 . 0 . 0 . -1 . 2 3 . . 0 . 0 . 0 . 0 . -1 2 0 . . . 0 . 0 . 1 . 0 -6 . . 0 . 0 . 2 . -1 -4 . . 0 . 0 . 1 -1 0 . . . 0 . -1 3 . . 0 . -2 4 . . 0 . -1 1 0 0 . . . . 0 . 0 . 0 . 0 . 0 . -1 . 0 3 . . 0 . 0 . 0 . 0 . 0 -1 0 . . . 0 . 0 . 0 . 0 . 6 . -8 -3 . . 0 . 0 . 0 . 1 . 3 -4 . . 0 . 0 . 0 1 0 . . . 0 . 1 . -6 . 3 6 . . 0 . 2 . -8 . 5 2 . . 0 . 1 . -2 1 0 . . . 0 . 2 -3 . . 0 . 2 -2 0 0 . . . . 0 . 0 . 0 . 0 . -1 . 5 . -2 -3 . . 0 . 0 . 0 . 0 . -1 2 0 . . . 0 . 0 . 2 . -4 . -7 . 10 1 . . 0 . 0 . 3 . -6 . 0 2 . . 0 . 0 . 1 -1 0 . . . 0 . -3 . 10 . -6 -2 . . 0 . -3 . 7 -4 0 . . . 0 . -1 1 0 0 . . . . 0 . 0 . 0 . 1 . 1 . -7 . 4 1 . . 0 . 0 . 0 . 1 . 0 -1 0 . . . 0 . 1 . -7 . 11 . -1 -4 . . 0 . 1 . -5 . 6 -2 0 . . . 0 . 2 . -5 3 0 0 . . . . 0 . 0 . 1 . -4 . 3 . 2 -2 . . 0 . 0 . 1 . -2 1 0 . . . 0 . -1 . 5 . -7 3 0 0 . . . . 0 . 0 . -1 . 3 . -3 1 0 0 0") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_17_3 (x u P Y : ℝ) : val 17 3 x u P Y = -((x - P) * (x * u + P) * SS x u P Y) :=
  (by rw [value (q := H% ". . 0 . 0 . . . 0 . 0 . 0 . 0 . 0 -1 0 . . . 0 . 0 . 0 2 . . 0 . 0 . 0 2 0 . . . 0 -1 . . 0 -2 . . 0 -1 0 0 . . 0 . . . 0 . 0 . 0 . 0 . 0 . 1 -1 0 . . . 0 . 0 . 0 . -3 . 2 3 . . 0 . 0 . 0 . -3 2 0 . . . 0 . 2 . 0 -6 . . 0 . 4 . -1 -4 . . 0 . 2 -1 0 . . . -1 3 . . -2 4 . . -1 1 0 0 . . . . 0 . 0 . 0 . 0 . 0 . 0 1 0 . . . 0 . 0 . 0 . 1 . -3 . -3 3 . . 0 . 0 . 0 . 1 -3 0 . . . 0 . -1 . 0 . 12 . -8 -3 . . 0 . -2 . 2 . 7 -4 . . 0 . -1 2 0 . . . 2 . -9 . 3 6 . . 4 . -12 . 5 2 . . 2 . -3 1 0 . . . 2 -3 . . 2 -2 0 0 . . . . 0 . 0 . 0 . 0 . 1 . 0 -3 . . 0 . 0 . 0 . 0 1 0 . . . 0 . 0 . 0 . -7 . 13 . 1 -3 . . 0 . 0 . -1 . -4 6 . . 0 . 0 -1 0 . . . -1 . 8 . -7 . -13 . 10 1 . . -2 . 11 . -11 . -2 2 . . -1 . 3 -2 0 . . . -5 . 13 . -6 -2 . . -5 . 9 -4 0 . . . -1 1 0 0 . . . . 0 . 0 . 0 . 1 . -5 . 2 3 . . 0 . 0 . 0 . 1 -2 0 . . . 0 . -2 . 5 . 8 . -17 . 3 1 . . 0 . -3 . 7 . 0 -3 . . 0 . -1 1 0 . . . 4 . -17 . 17 . 1 -4 . . 4 . -12 . 10 -2 0 . . . 3 . -6 3 0 0 . . . . 0 . 0 . -1 . -1 . 7 . -4 -1 . . 0 . 0 . -1 . 0 1 0 . . . -1 . 8 . -15 . 4 . 6 -2 . . -1 . 6 . -8 3 0 . . . -3 . 10 . -10 3 0 0 . . . . 0 . -1 . 4 . -3 . -2 2 . . 0 . -1 . 2 -1 0 . . . 1 . -6 . 10 . -6 1 0 0 . . . . 0 . 1 . -3 . 3 -1 0 0 0") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_0_14 (x u P Y : ℝ) : val 0 14 x u P Y = 1 :=
  (by rw [value (q := H% "1") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_0_16 (x u P Y : ℝ) : val 0 16 x u P Y = -(Y * (x * u + P)) :=
  (by rw [value (q := H% ". . 0 . . 0 -1 0 . . . 0 . . 0 -1 0 0 0") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_3_16 (x u P Y : ℝ) : val 3 16 x u P Y = (u - 1) * (x * u + P) :=
  (by rw [value (q := H% ". . 0 . . . -1 1 0 0 . . . . 0 . -1 1 0 0 0") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_10_16 (x u P Y : ℝ) : val 10 16 x u P Y = (x * u + P) * LL x u P Y :=
  (by rw [value (q := H% ". . 0 . . . 0 . 0 -1 0 . . 1 1 0 . . . . 0 . 0 . 0 -1 0 . . . 0 . 1 1 . . 0 1 0 -1 . . . . 0 . 0 . 0 1 0 . . . 1 -2 0 0 . . . . 0 . 1 -1 0 0 0") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_10_0 (x u P Y : ℝ) : val 10 0 x u P Y = x * u :=
  (by rw [value (q := H% ". 0 . . . . 0 1 0 0 0") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_20_3 (x u P Y : ℝ) : val 20 3 x u P Y = (x - 1) * (x * u + P) * (Y - u + 1) :=
  (by rw [value (q := H% ". . 0 . . . -1 1 -1 0 . . . . 0 . -1 1 . . 0 -1 0 . . . 1 -1 1 0 . . . . 0 . 1 -1 . . 0 1 0 0 0") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))
theorem t_20_0 (x u P Y : ℝ) : val 20 0 x u P Y = -((x - 1) * LL x u P Y) :=
  (by rw [value (q := H% ". . . . 0 . 0 -1 0 . . 1 1 0 . . . . 0 . 0 2 0 . . -2 -1 0 . . . . 1 . -1 -1 0 1 . . . . -1 1 0 0 0") (by decide +kernel)]; simp [ev, at4, rr, mm, LL, SS]; try first | ring1 | (left; ring1))

end CountingPolytopes.SixPrinted

