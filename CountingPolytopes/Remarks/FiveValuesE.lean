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

/-- part 5 of the theorem `five` -/
theorem five5 (x u P Y : ℝ) :
    val 17 20 x u P Y = -((x - P) * (x * u + P) * (LL x u P Y) * x ^ 2 * (mm x u) ^ 2) * R3 x u P Y :=
  fv (q := H% ". 0 . 0 . . 0 . 0 . . . 0 . 0 . 0 . 0 -1 0 . . . 0 . 0 1 . . 0 . 0 1 0 0 . . 0 . . . 0 . 0 . 0 . 0 . 1 -1 0 . . . 0 . 0 . -1 . -1 3 . . 0 . 0 . -1 1 0 . . . 0 . 2 -3 . . 0 . 2 -2 0 0 . . . . 0 . 0 . 0 . 0 . 0 1 0 . . . 0 . 0 . 0 . 1 . -5 3 . . 0 . 0 . 0 -1 0 . . . 0 . -2 . 5 . 0 -3 . . 0 . -2 . 4 -2 0 . . . 1 . -4 3 . . 1 . -2 1 0 0 . . . . 0 . 0 . 0 . 0 . 2 -3 0 . . . 0 . 0 . -2 . 0 . 6 -3 . . 0 . 0 . -2 2 0 . . . -1 . 7 . -10 . 3 1 . . -1 . 3 . -3 1 0 . . . -1 . 2 -1 0 0 . . . . 0 . 0 . 0 . 0 . -3 3 0 . . . 0 . -3 . 9 . -6 . -1 1 . . 0 . -1 . 2 -1 0 . . . 2 . -6 . 6 -2 0 0 . . . . 0 . 0 . -2 . 3 . 0 -1 0 . . . -1 . 5 . -8 . 5 -1 0 0 . . . . 0 . -1 . 3 . -3 1 0 0 0") (by decide +kernel) (r3 x u P Y) (by simp [ev, at4, rr, mm, LL]; try ring)

end CountingPolytopes.SixPrinted
