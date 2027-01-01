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
# Appendix B: the four printed polynomials R0, R1, R2, R3

=== HAND PROOF
Comparison of the coefficients with the polynomials of the library.

=== FIDELITY
Printed text (Appendix B): the four polynomials. Lean: `R0`, `R1`, `R2`, `R3`, in parts of 40 terms in the printed order; `r0` to `r3` say that these are the polynomials that the library uses.
Reader verdicts:
- `CountingPolytopes.SixPrinted.r0`: SAME, Appendix B, the polynomial R_0: For all real x, u, P, Y the library polynomial equals `R0`, and `R0` is the printed polynomial, all 45 terms; no hypothesis. That it comes from the values in (9.1) is `CountingPolytopes.SixPrinted.five`.
- `CountingPolytopes.SixPrinted.r1`: SAME, Appendix B, the polynomial R_1: For all real x, u, P, Y the library polynomial equals `R1`, and `R1` is the printed polynomial, all 121 terms; no hypothesis. That it comes from the values in (9.1) is `CountingPolytopes.SixPrinted.five`.
- `CountingPolytopes.SixPrinted.r2`: SAME, Appendix B, the polynomial R_2: For all real x, u, P, Y the library polynomial equals `R2`, and `R2` is the printed polynomial, all 141 terms; no hypothesis. That it comes from the values in (9.1) is `CountingPolytopes.SixPrinted.five`.
- `CountingPolytopes.SixPrinted.r3`: SAME, Appendix B, the polynomial R_3: For all real x, u, P, Y the library polynomial equals `R3`, and `R3` is the printed polynomial, all 146 terms; no hypothesis. That it comes from the values in (9.1) is `CountingPolytopes.SixPrinted.five`.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/

open Module PT4 PT4.T21 PT4.T21.H Short.Table Short.Six

namespace CountingPolytopes.SixPrinted

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- the terms 1 to 40 of the printed polynomial `R_0` -/
def R0a (x u P Y : ℝ) : ℝ := 2 * x^5 * u^2 - 5 * x^4 * u^3 + 4 * x^3 * u^4 - x^2 * u^5 - 4 * x^5 * u + 4 * x^4 * u^2 + 3 * x^4 * u * P + x^4 * u * Y + 4 * x^3 * u^3 - 4 * x^3 * u^2 * P - x^3 * u^2 * Y - 2 * x^3 * u * P * Y - 5 * x^2 * u^4 + x^2 * u^3 * P + 2 * x^2 * u^2 * P * Y + x * u^5 + 2 * x^5 + 3 * x^4 * u - 3 * x^4 * P - x^4 * Y - 6 * x^3 * u^2 - 3 * x^3 * u * P + x^3 * P^2 + 3 * x^3 * P * Y - 2 * x^2 * u^3 + 7 * x^2 * u^2 * P + x^2 * u^2 * Y + x^2 * u * P * Y - 2 * x^2 * P^2 * Y - x^2 * P * Y^2 + 3 * x * u^4 - 2 * x * u^3 * P - 2 * x * u^2 * P * Y + x * P^2 * Y^2 - 2 * x^4 + 4 * x^3 * P + 3 * x^2 * u^2 - 2 * x^2 * P^2 - 2 * x^2 * P * Y - 3 * x * u^2 * P

/-- the terms 41 to 45 of the printed polynomial `R_0` -/
def R0b (x u P Y : ℝ) : ℝ := 2 * x * P^2 * Y - u^4 + u^3 * P - x^2 * P + x * P^2

/-- the printed polynomial `R_0` -/
def R0 (x u P Y : ℝ) : ℝ := R0a x u P Y + R0b x u P Y

/-- the terms 1 to 40 of the printed polynomial `R_1` -/
def R1a (x u P Y : ℝ) : ℝ := x^7 * u^3 - 2 * x^6 * u^4 + x^5 * u^5 - 3 * x^7 * u^2 + 2 * x^6 * u^3 + 4 * x^5 * u^4 + x^5 * u^3 * P - 3 * x^4 * u^5 - x^4 * u^4 * P + x^4 * u^4 * Y - x^4 * u^3 * P * Y - x^3 * u^5 * Y + x^3 * u^4 * P * Y + 3 * x^7 * u + 3 * x^6 * u^2 - x^6 * u * P - 6 * x^5 * u^3 - x^5 * u^2 * P - x^5 * u * P^2 - x^5 * u * P * Y - x^4 * u^4 - x^4 * u^3 * P - 4 * x^4 * u^3 * Y + x^4 * u^2 * P^2 + 2 * x^4 * u^2 * P * Y + 2 * x^4 * u * P^2 * Y + x^4 * u * P * Y^2 + 3 * x^3 * u^5 + 2 * x^3 * u^4 * P - x^3 * u^4 * Y + 2 * x^3 * u^3 * P * Y - 2 * x^3 * u^2 * P^2 * Y + x^3 * u^2 * P * Y^2 - x^3 * u * P^2 * Y^2 + 3 * x^2 * u^5 * Y - 4 * x^2 * u^4 * P * Y + x^2 * u^3 * P^2 * Y - x^7 - 4 * x^6 * u + x^6 * P

/-- the terms 41 to 80 of the printed polynomial `R_1` -/
def R1b (x u P Y : ℝ) : ℝ := -x^5 * u^2 + 3 * x^5 * u * P - x^4 * u^3 + 5 * x^4 * u^2 * P + 5 * x^4 * u^2 * Y + x^4 * u * P^2 - 2 * x^4 * u * P * Y - 4 * x^3 * u^4 + 4 * x^3 * u^3 * P + 8 * x^3 * u^3 * Y - 4 * x^3 * u^2 * P^2 - 8 * x^3 * u^2 * P * Y - x^3 * u * P * Y^2 - x^2 * u^5 - x^2 * u^4 * P - 2 * x^2 * u^3 * P * Y + 3 * x^2 * u^2 * P^2 * Y - x^2 * u^2 * P * Y^2 + x^2 * u * P^2 * Y^2 - 3 * x * u^5 * Y + 5 * x * u^4 * P * Y - 2 * x * u^3 * P^2 * Y + x^6 + 2 * x^5 * u - 2 * x^5 * P + 6 * x^4 * u^2 - 7 * x^4 * u * P - 2 * x^4 * u * Y + x^4 * P^2 + 2 * x^4 * P * Y + 11 * x^3 * u^3 - 14 * x^3 * u^2 * P - 7 * x^3 * u^2 * Y + 3 * x^3 * u * P^2 + 7 * x^3 * u * P * Y - 2 * x^3 * P^2 * Y + 6 * x^2 * u^4 - 10 * x^2 * u^3 * P - 7 * x^2 * u^3 * Y + 6 * x^2 * u^2 * P^2

/-- the terms 81 to 120 of the printed polynomial `R_1` -/
def R1c (x u P Y : ℝ) : ℝ := 10 * x^2 * u^2 * P * Y - 3 * x^2 * u * P^2 * Y - x * u^4 * Y + 3 * x * u^3 * P * Y - 2 * x * u^2 * P^2 * Y + u^5 * Y - 2 * u^4 * P * Y + u^3 * P^2 * Y - 2 * x^4 * u + 2 * x^4 * P - 8 * x^3 * u^2 + 9 * x^3 * u * P + x^3 * u * Y - 2 * x^3 * P^2 - x^3 * P * Y - 10 * x^2 * u^3 + 15 * x^2 * u^2 * P + 3 * x^2 * u^2 * Y - 5 * x^2 * u * P^2 - 4 * x^2 * u * P * Y + x^2 * P^2 * Y - 4 * x * u^4 + 8 * x * u^3 * P + 3 * x * u^3 * Y - 4 * x * u^2 * P^2 - 5 * x * u^2 * P * Y + 2 * x * u * P^2 * Y + u^4 * Y - 2 * u^3 * P * Y + u^2 * P^2 * Y + x^3 * u - x^3 * P + 3 * x^2 * u^2 - 4 * x^2 * u * P + x^2 * P^2 + 3 * x * u^3 - 5 * x * u^2 * P + 2 * x * u * P^2 + u^4 - 2 * u^3 * P

/-- the terms 121 to 121 of the printed polynomial `R_1` -/
def R1d (x u P Y : ℝ) : ℝ := u^2 * P^2

/-- the printed polynomial `R_1` -/
def R1 (x u P Y : ℝ) : ℝ := R1a x u P Y + R1b x u P Y + R1c x u P Y + R1d x u P Y

/-- the terms 1 to 40 of the printed polynomial `R_2` -/
def R2a (x u P Y : ℝ) : ℝ := x^7 * u^3 - 3 * x^6 * u^4 + 3 * x^5 * u^5 - x^4 * u^6 - 2 * x^7 * u^2 + 3 * x^6 * u^3 + 2 * x^6 * u^2 * P + 2 * x^5 * u^4 - 4 * x^5 * u^3 * P - x^5 * u^2 * P * Y - 5 * x^4 * u^5 + 2 * x^4 * u^4 * P + x^4 * u^4 * Y + x^4 * u^3 * P * Y + 2 * x^3 * u^6 - 2 * x^3 * u^5 * Y + x^3 * u^4 * P * Y + x^2 * u^6 * Y - x^2 * u^5 * P * Y + x^7 * u + x^6 * u^2 - 3 * x^6 * u * P - 4 * x^5 * u^3 - x^5 * u^2 * P + 2 * x^5 * u * P^2 + 3 * x^5 * u * P * Y + 2 * x^4 * u^4 + 7 * x^4 * u^3 * P - 3 * x^4 * u^3 * Y - 2 * x^4 * u^2 * P^2 + x^4 * u^2 * P * Y - 3 * x^4 * u * P^2 * Y - x^4 * u * P * Y^2 + x^3 * u^5 - 3 * x^3 * u^4 * P + 2 * x^3 * u^4 * Y - 3 * x^3 * u^3 * P * Y + 2 * x^3 * u^2 * P^2 * Y + x^3 * u^2 * P * Y^2 + x^3 * u * P^2 * Y^2

/-- the terms 41 to 80 of the printed polynomial `R_2` -/
def R2b (x u P Y : ℝ) : ℝ := -x^2 * u^6 + 3 * x^2 * u^5 * Y - 4 * x^2 * u^4 * P * Y + 2 * x^2 * u^3 * P^2 * Y - x^2 * u^2 * P^2 * Y^2 - 2 * x * u^6 * Y + 3 * x * u^5 * P * Y - x * u^4 * P^2 * Y - x^6 * u + x^6 * P + 7 * x^5 * u * P - 2 * x^5 * P^2 - 3 * x^5 * P * Y - 2 * x^4 * u^3 + 2 * x^4 * u^2 * Y - 6 * x^4 * u * P^2 - 7 * x^4 * u * P * Y + x^4 * P^3 + 6 * x^4 * P^2 * Y + 2 * x^4 * P * Y^2 - 4 * x^3 * u^3 * P + 2 * x^3 * u^3 * Y + 4 * x^3 * u^2 * P^2 + 6 * x^3 * u * P^2 * Y + x^3 * u * P * Y^2 - 3 * x^3 * P^3 * Y - 4 * x^3 * P^2 * Y^2 + 3 * x^2 * u^5 - 2 * x^2 * u^4 * P - 3 * x^2 * u^4 * Y + x^2 * u^3 * P^2 + 4 * x^2 * u^3 * P * Y - 5 * x^2 * u^2 * P^2 * Y - x^2 * u^2 * P * Y^2 + x^2 * u * P^3 * Y + 2 * x^2 * P^3 * Y^2 - 2 * x * u^5 * Y + 4 * x * u^4 * P * Y - 2 * x * u^3 * P^2 * Y + x * u^2 * P^2 * Y^2

/-- the terms 81 to 120 of the printed polynomial `R_2` -/
def R2c (x u P Y : ℝ) : ℝ := -x * u * P^3 * Y^2 + u^6 * Y - 2 * u^5 * P * Y + u^4 * P^2 * Y - 3 * x^5 * P + 2 * x^4 * u^2 - 7 * x^4 * u * P + 6 * x^4 * P^2 + 5 * x^4 * P * Y + 3 * x^3 * u^3 - 3 * x^3 * u^2 * P - x^3 * u^2 * Y + 7 * x^3 * u * P^2 + 5 * x^3 * u * P * Y - 3 * x^3 * P^3 - 10 * x^3 * P^2 * Y - x^3 * P * Y^2 - 2 * x^2 * u^4 + 2 * x^2 * u^3 * P - x^2 * u^3 * Y - 2 * x^2 * u^2 * P^2 + x^2 * u^2 * P * Y - 4 * x^2 * u * P^2 * Y - x^2 * u * P * Y^2 + 5 * x^2 * P^3 * Y + 2 * x^2 * P^2 * Y^2 - 3 * x * u^5 + 5 * x * u^4 * P + x * u^4 * Y - 2 * x * u^3 * P^2 - x * u^3 * P * Y + x * u^2 * P^2 * Y - x * u * P^3 * Y + x * u * P^2 * Y^2 - x * P^3 * Y^2 + u^5 * Y - 2 * u^4 * P * Y + u^3 * P^2 * Y + 3 * x^4 * P - x^3 * u^2

/-- the terms 121 to 141 of the printed polynomial `R_2` -/
def R2d (x u P Y : ℝ) : ℝ := 4 * x^3 * u * P - 6 * x^3 * P^2 - 2 * x^3 * P * Y - x^2 * u^3 + 2 * x^2 * u^2 * P - 4 * x^2 * u * P^2 - 2 * x^2 * u * P * Y + 3 * x^2 * P^3 + 4 * x^2 * P^2 * Y + x * u^4 - x * u^3 * P + 2 * x * u * P^2 * Y - 2 * x * P^3 * Y + u^5 - 2 * u^4 * P + u^3 * P^2 - x^3 * P - x^2 * u * P + 2 * x^2 * P^2 + x * u * P^2 - x * P^3

/-- the printed polynomial `R_2` -/
def R2 (x u P Y : ℝ) : ℝ := R2a x u P Y + R2b x u P Y + R2c x u P Y + R2d x u P Y

/-- the terms 1 to 40 of the printed polynomial `R_3` -/
def R3a (x u P Y : ℝ) : ℝ := x^6 * u^3 * P - 3 * x^5 * u^4 * P + 3 * x^4 * u^5 * P - x^3 * u^6 * P - 3 * x^6 * u^2 * P - x^6 * u^2 * Y + 4 * x^5 * u^3 * P + 2 * x^5 * u^3 * Y + 3 * x^5 * u^2 * P^2 + 3 * x^5 * u^2 * P * Y + 4 * x^4 * u^4 * P - 6 * x^4 * u^3 * P^2 - 7 * x^4 * u^3 * P * Y - 3 * x^4 * u^2 * P^2 * Y - 8 * x^3 * u^5 * P - 2 * x^3 * u^5 * Y + 3 * x^3 * u^4 * P^2 + 5 * x^3 * u^4 * P * Y + 6 * x^3 * u^3 * P^2 * Y + 3 * x^2 * u^6 * P + x^2 * u^6 * Y - x^2 * u^5 * P * Y - 3 * x^2 * u^4 * P^2 * Y + 3 * x^6 * u * P + 2 * x^6 * u * Y + 3 * x^5 * u^2 * P - 2 * x^5 * u^2 * Y - 6 * x^5 * u * P^2 - 7 * x^5 * u * P * Y - 13 * x^4 * u^3 * P - 4 * x^4 * u^3 * Y - x^4 * u^2 * P^2 + 8 * x^4 * u^2 * P * Y + 3 * x^4 * u * P^3 + 11 * x^4 * u * P^2 * Y + x^4 * u * P * Y^2 + 3 * x^3 * u^4 * P + 4 * x^3 * u^4 * Y + 16 * x^3 * u^3 * P^2 + 6 * x^3 * u^3 * P * Y

/-- the terms 41 to 80 of the printed polynomial `R_3` -/
def R3b (x u P Y : ℝ) : ℝ := -3 * x^3 * u^2 * P^3 - 9 * x^3 * u^2 * P^2 * Y - x^3 * u^2 * P * Y^2 - 6 * x^3 * u * P^3 * Y - 4 * x^3 * u * P^2 * Y^2 + 7 * x^2 * u^5 * P + 2 * x^2 * u^5 * Y - 9 * x^2 * u^4 * P^2 - 10 * x^2 * u^4 * P * Y - 7 * x^2 * u^3 * P^2 * Y + 6 * x^2 * u^2 * P^3 * Y + 4 * x^2 * u^2 * P^2 * Y^2 + 3 * x^2 * u * P^3 * Y^2 - 3 * x * u^6 * P - 2 * x * u^6 * Y + 3 * x * u^5 * P * Y + 5 * x * u^4 * P^2 * Y - 3 * x * u^2 * P^3 * Y^2 - x^6 * P - x^6 * Y - 6 * x^5 * u * P + 3 * x^5 * P^2 + 4 * x^5 * P * Y + 4 * x^4 * u^2 * P + 3 * x^4 * u^2 * Y + 14 * x^4 * u * P^2 + 2 * x^4 * u * P * Y - 3 * x^4 * P^3 - 8 * x^4 * P^2 * Y - x^4 * P * Y^2 + 10 * x^3 * u^3 * P - 11 * x^3 * u^2 * P^2 - 10 * x^3 * u^2 * P * Y - 8 * x^3 * u * P^3 - 12 * x^3 * u * P^2 * Y + x^3 * P^4 + 8 * x^3 * P^3 * Y + 5 * x^3 * P^2 * Y^2 - 6 * x^2 * u^4 * P - 3 * x^2 * u^4 * Y

/-- the terms 81 to 120 of the printed polynomial `R_3` -/
def R3c (x u P Y : ℝ) : ℝ := -14 * x^2 * u^3 * P^2 + 2 * x^2 * u^3 * P * Y + 9 * x^2 * u^2 * P^3 + 17 * x^2 * u^2 * P^2 * Y + x^2 * u^2 * P * Y^2 + 10 * x^2 * u * P^3 * Y + 2 * x^2 * u * P^2 * Y^2 - 3 * x^2 * P^4 * Y - 7 * x^2 * P^3 * Y^2 - x^2 * P^2 * Y^3 - 2 * x * u^5 * P + 9 * x * u^4 * P^2 + 4 * x * u^4 * P * Y + 2 * x * u^3 * P^2 * Y - 12 * x * u^2 * P^3 * Y - 4 * x * u^2 * P^2 * Y^2 - 2 * x * u * P^3 * Y^2 + 3 * x * P^4 * Y^2 + 2 * x * P^3 * Y^3 + u^6 * P + u^6 * Y - 2 * u^5 * P * Y - 2 * u^4 * P^2 * Y + 3 * u^2 * P^3 * Y^2 - P^4 * Y^3 + 2 * x^5 * P + 3 * x^4 * u * P - 7 * x^4 * P^2 - 2 * x^4 * P * Y - 5 * x^3 * u^2 * P - 10 * x^3 * u * P^2 + 8 * x^3 * P^3 + 10 * x^3 * P^2 * Y - 2 * x^2 * u^3 * P + 13 * x^2 * u^2 * P^2 + 2 * x^2 * u^2 * P * Y + 7 * x^2 * u * P^3 + 4 * x^2 * u * P^2 * Y - 3 * x^2 * P^4 - 14 * x^2 * P^3 * Y

/-- the terms 121 to 146 of the printed polynomial `R_3` -/
def R3d (x u P Y : ℝ) : ℝ := -3 * x^2 * P^2 * Y^2 + 2 * x * u^4 * P + 4 * x * u^3 * P^2 - 9 * x * u^2 * P^3 - 8 * x * u^2 * P^2 * Y - 4 * x * u * P^3 * Y + 6 * x * P^4 * Y + 6 * x * P^3 * Y^2 - 3 * u^4 * P^2 + 6 * u^2 * P^3 * Y - 3 * P^4 * Y^2 - x^4 * P + 5 * x^3 * P^2 + x^2 * u^2 * P + 2 * x^2 * u * P^2 - 7 * x^2 * P^3 - 3 * x^2 * P^2 * Y - 4 * x * u^2 * P^2 - 2 * x * u * P^3 + 3 * x * P^4 + 6 * x * P^3 * Y + 3 * u^2 * P^3 - 3 * P^4 * Y - x^2 * P^2 + 2 * x * P^3 - P^4

/-- the printed polynomial `R_3` -/
def R3 (x u P Y : ℝ) : ℝ := R3a x u P Y + R3b x u P Y + R3c x u P Y + R3d x u P Y

theorem r0 (x u P Y : ℝ) : ev (at4 x u P Y) Cc.Z0 = R0 x u P Y := by simp [Cc.Z0, ev, at4, rr, R0, R0a, R0b]; ring
theorem r1 (x u P Y : ℝ) : ev (at4 x u P Y) Cc.Z3 = R1 x u P Y := by simp [Cc.Z3, ev, at4, rr, R1, R1a, R1b, R1c, R1d]; ring
theorem r2 (x u P Y : ℝ) : ev (at4 x u P Y) Cc.Z2 = R2 x u P Y := by simp [Cc.Z2, ev, at4, rr, R2, R2a, R2b, R2c, R2d]; ring
theorem r3 (x u P Y : ℝ) : ev (at4 x u P Y) Cc.Z1 = R3 x u P Y := by simp [Cc.Z1, ev, at4, rr, R3, R3a, R3b, R3c, R3d]; ring

end CountingPolytopes.SixPrinted

#print axioms CountingPolytopes.SixPrinted.r0
#print axioms CountingPolytopes.SixPrinted.r1
#print axioms CountingPolytopes.SixPrinted.r2
#print axioms CountingPolytopes.SixPrinted.r3
