/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.FiveValuesA
public import CountingPolytopes.Remarks.FiveValuesB
public import CountingPolytopes.Remarks.FiveValuesC
public import CountingPolytopes.Remarks.FiveValuesD
public import CountingPolytopes.Remarks.FiveValuesE

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 9.2: the five values that are not identically 0

=== HAND PROOF
Expansion of the five values and of the five products.

=== FIDELITY
Printed text: "The other five values are products of polynomials that divide values off the table, times one of four polynomials R_0,R_1,R_2,R_3 [...] F_19(v_2) and F_23(v_2) give R_0=0, F_19(v_5) gives R_1=0,
F_19(v_4) gives R_2=0, F_17(v_20) gives R_3=0. (9.1)" Lean: `five`, the products in factored form, for all real x, u, P, Y.
Reader verdicts:
- `CountingPolytopes.SixPrinted.five`: SAME, Section 9.2, display (9.1), the five values as products: The five values as explicit products times R_0, R_0, R_1, R_2, R_3, in the printed assignment; `factors_divide` is on the factors.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/

open Module PT4 PT4.T21 PT4.T21.H Short.Table Short.Six

namespace CountingPolytopes.SixPrinted

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- **The five other values (9.1).** -/
theorem five (x u P Y : ℝ) :
    val 19 2 x u P Y = -(u * (Y - u + 1) * x * (x - 1) * (x - u) * (x * u + P) * ((mm x u) + P) * (x + u - P) ^ 2 * (mm x u) ^ 3) * R0 x u P Y ∧
    val 23 2 x u P Y = -(u * x * (x - 1) * (x - u) * (x + u - P) * (x * u + P) * (mm x u) * ((mm x u) + P)) * R0 x u P Y ∧
    val 19 5 x u P Y = u * x * (x - u) * (x + u - P) * ((mm x u) + P) * (mm x u) ^ 2 * R1 x u P Y ∧
    val 19 4 x u P Y = u * x * (x + u - P) * (x * u + P) * ((mm x u) + P) * (mm x u) ^ 3 * R2 x u P Y ∧
    val 17 20 x u P Y = -((x - P) * (x * u + P) * (LL x u P Y) * x ^ 2 * (mm x u) ^ 2) * R3 x u P Y :=
  ⟨five1 x u P Y, five2 x u P Y, five3 x u P Y, five4 x u P Y, five5 x u P Y⟩

end CountingPolytopes.SixPrinted

#print axioms CountingPolytopes.SixPrinted.five
