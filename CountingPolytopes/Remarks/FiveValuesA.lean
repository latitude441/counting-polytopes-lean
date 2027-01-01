/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.PolynomialsR

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 9.2: the five values that are not identically 0

=== HAND PROOF
Expansion of the five values and of the five products.

=== FIDELITY
Printed text: "The other five values are products of polynomials that divide values off the table, times one of four polynomials R_0,R_1,R_2,R_3 [...] F_19(v_2) and F_23(v_2) give R_0=0, F_19(v_5) gives R_1=0,
F_19(v_4) gives R_2=0, F_17(v_20) gives R_3=0. (9.1)" Lean: `five`, assembled in FiveValues (this file is one of its five parts), the products in factored form, for all real x, u, P, Y.
An auxiliary module: the theorem that it is a part of has the reader verdict.
-/

open Module PT4 PT4.T21 PT4.T21.H Short.Table Short.Six

namespace CountingPolytopes.SixPrinted

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- part 1 of the theorem `five` -/
theorem five1 (x u P Y : ℝ) :
    val 19 2 x u P Y = -(u * (Y - u + 1) * x * (x - 1) * (x - u) * (x * u + P) * ((mm x u) + P) * (x + u - P) ^ 2 * (mm x u) ^ 3) * R0 x u P Y :=
  fv (q := H% ". 0 . . 0 . . . 0 . 0 . 0 . 0 . 0 . 0 . 0 . 0 . -1 1 . . 0 . 0 . 0 . 0 . 0 . 0 . 0 . 0 -1 0 . . . 0 . 0 . 0 . 0 . 0 . 0 . 0 . 3 -3 . . 0 . 0 . 0 . 0 . 0 . 0 . 0 3 0 . . . 0 . 0 . 0 . 0 . 0 . 0 . -3 3 . . 0 . 0 . 0 . 0 . 0 . 0 -3 0 . . . 0 . 0 . 0 . 0 . 0 . 1 -1 . . 0 . 0 . 0 . 0 . 0 1 0 0 . . . . 0 . 0 . 0 . 0 . 0 . 0 . 0 . 0 . 0 . -1 1 . . 0 . 0 . 0 . 0 . 0 . 0 . 0 . 0 . 0 -1 0 . . . 0 . 0 . 0 . 0 . 0 . 0 . 0 . -5 . 13 -8 . . 0 . 0 . 0 . 0 . 0 . 0 . 0 . -5 8 0 . . . 0 . 0 . 0 . 0 . 0 . 0 . 12 . -29 17 . . 0 . 0 . 0 . 0 . 0 . 0 . 12 -17 0 . . . 0 . 0 . 0 . 0 . 0 . -9 . 23 -14 . . 0 . 0 . 0 . 0 . 0 . -9 14 0 . . . 0 . 0 . 0 . 0 . 2 . -6 4 . . 0 . 0 . 0 . 0 . 2 -4 0 0 . . . . 0 . 0 . 0 . 0 . 0 . 0 . 0 . 0 . -5 . 10 -5 . . 0 . 0 . 0 . 0 . 0 . 0 . 0 . 0 . -5 5 0 . . . 0 . 0 . 0 . 0 . 0 . 0 . -9 . 42 . -57 24 . . 0 . 0 . 0 . 0 . 0 . 0 . -9 . 33 -24 0 . . . 0 . 0 . 0 . 0 . 0 . 15 . -69 . 93 -39 . . 0 . 0 . 0 . 0 . 0 . 15 . -54 39 0 . . . 0 . 0 . 0 . 0 . -6 . 37 . -57 26 . . 0 . 0 . 0 . 0 . -6 . 31 -26 0 . . . 0 . 0 . 0 . 0 . -5 . 11 -6 . . 0 . 0 . 0 . 0 . -5 6 0 0 . . . . 0 . 0 . 0 . 0 . 0 . 0 . 0 . -9 . 30 . -31 10 . . 0 . 0 . 0 . 0 . 0 . 0 . 0 . -9 . 21 -10 0 . . . 0 . 0 . 0 . 0 . 0 . -5 . 49 . -123 . 115 -36 . . 0 . 0 . 0 . 0 . 0 . -5 . 44 . -79 36 0 . . . 0 . 0 . 0 . 0 . 0 . -43 . 135 . -138 46 . . 0 . 0 . 0 . 0 . 0 . -43 . 92 -46 0 . . . 0 . 0 . 0 . 6 . 0 . -43 . 61 -24 . . 0 . 0 . 0 . 6 . 6 . -37 24 0 . . . 0 . 0 . -2 . 5 . 0 . -7 4 . . 0 . 0 . -2 . 3 . 3 -4 0 0 . . . . 0 . 0 . 0 . 0 . 0 . 0 . -5 . 34 . -63 . 44 -10 . . 0 . 0 . 0 . 0 . 0 . 0 . -5 . 29 . -34 10 0 . . . 0 . 0 . 0 . 0 . 5 . 0 . -74 . 158 . -118 29 . . 0 . 0 . 0 . 0 . 5 . 5 . -69 . 89 -29 0 . . . 0 . 0 . 0 . -15 . 43 . 0 . -99 . 100 -29 . . 0 . 0 . 0 . -15 . 28 . 28 . -71 29 0 . . . 0 . 0 . 9 . -37 . 43 . 0 . -26 11 . . 0 . 0 . 9 . -28 . 15 . 15 -11 0 . . . 0 . -1 . 6 . -11 . 7 . 0 -1 . . 0 . -1 . 5 . -6 . 1 1 0 0 . . . . 0 . 0 . 0 . 0 . 0 . 5 . 0 . -37 . 58 . -31 5 . . 0 . 0 . 0 . 0 . 0 . 5 . 5 . -32 . 26 -5 0 . . . 0 . 0 . 0 . 9 . -49 . 74 . 0 . -82 . 60 -12 . . 0 . 0 . 0 . 9 . -40 . 34 . 34 . -48 12 0 . . . 0 . 0 . -12 . 69 . -135 . 99 . 0 . -30 9 . . 0 . 0 . -12 . 57 . -78 . 21 . 21 -9 0 . . . 0 . 3 . -23 . 57 . -61 . 26 . 0 -2 . . 0 . 3 . -20 . 37 . -24 . 2 2 0 . . . 0 . 1 . -4 . 6 . -4 1 . . 0 . 1 . -3 . 3 -1 0 0 . . . . 0 . 0 . 0 . 0 . 9 . -34 . 37 . 0 . -21 . 10 -1 . . 0 . 0 . 0 . 0 . 9 . -25 . 12 . 12 . -9 1 0 . . . 0 . 0 . 5 . -42 . 123 . -158 . 82 . 0 . -12 2 . . 0 . 0 . 5 . -37 . 86 . -72 . 10 . 10 -2 0 . . . 0 . -3 . 29 . -93 . 138 . -100 . 30 . 0 -1 . . 0 . -3 . 26 . -67 . 71 . -29 . 1 1 0 . . . 0 . -3 . 14 . -26 . 24 . -11 2 . . 0 . -3 . 11 . -15 . 9 -2 0 0 . . . . 0 . 0 . 0 . 5 . -30 . 63 . -58 . 21 . 0 -1 . . 0 . 0 . 0 . 5 . -25 . 38 . -20 . 1 1 0 . . . 0 . 1 . -13 . 57 . -115 . 118 . -60 12 . . 0 . 1 . -12 . 45 . -70 . 48 -12 0 . . . 0 . 3 . -17 . 39 . -46 . 29 . -9 1 . . 0 . 3 . -14 . 25 . -21 . 8 -1 0 0 . . . . 0 . 0 . 1 . -10 . 31 . -44 . 31 . -10 1 . . 0 . 0 . 1 . -9 . 22 . -22 . 9 -1 0 . . . 0 . -1 . 8 . -24 . 36 . -29 . 12 -2 . . 0 . -1 . 7 . -17 . 19 . -10 2 0 0 . . . . 0 . 0 . -1 . 5 . -10 . 10 . -5 1 . . 0 . 0 . -1 . 4 . -6 . 4 -1 0 0 0") (by decide +kernel) (r0 x u P Y) (by simp [ev, at4, rr, mm, LL]; try ring)

end CountingPolytopes.SixPrinted
