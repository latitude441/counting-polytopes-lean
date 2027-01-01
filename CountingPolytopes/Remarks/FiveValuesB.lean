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

/-- part 2 of the theorem `five` -/
theorem five2 (x u P Y : ℝ) :
    val 23 2 x u P Y = -(u * x * (x - 1) * (x - u) * (x + u - P) * (x * u + P) * (mm x u) * ((mm x u) + P)) * R0 x u P Y :=
  fv (q := H% ". 0 . . 0 . . . 0 . 0 . 0 . 0 . 0 -1 0 . . . 0 . 0 . 0 . 0 2 0 . . . 0 . 0 . 0 -1 0 0 . . . . 0 . 0 . 0 . 0 . 0 . 0 -1 0 . . . 0 . 0 . 0 . 0 . -2 5 0 . . . 0 . 0 . 0 . 2 -6 0 . . . 0 . 0 . 0 2 0 0 . . . . 0 . 0 . 0 . 0 . 0 . -2 3 0 . . . 0 . 0 . 0 . 0 . 6 -8 0 . . . 0 . 0 . -2 . -2 6 0 . . . 0 . 1 . -1 -1 0 0 . . . . 0 . 0 . 0 . 0 . 0 . 4 -3 0 . . . 0 . 0 . 2 . -4 . -4 5 0 . . . 0 . -2 . 6 . -2 -2 0 . . . 0 . -1 1 0 0 . . . . 0 . 0 . 0 . 2 . -2 . -2 1 0 . . . 0 . 1 . -6 . 8 . -1 -1 0 . . . 0 . 2 . -4 2 0 0 . . . . 0 . 0 . 1 . -4 3 0 . . . 0 . -1 . 4 . -4 1 0 0 . . . . 0 . 0 . -1 . 2 -1 0 0 0") (by decide +kernel) (r0 x u P Y) (by simp [ev, at4, rr, mm, LL]; try ring)

end CountingPolytopes.SixPrinted
