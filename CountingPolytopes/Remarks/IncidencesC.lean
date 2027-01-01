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
# Section 9.2: the incidences of the rows 16, 17, 18 are identities (part of the theorem `incidences`)

=== HAND PROOF
Expansion of the values.

=== FIDELITY
Part of the count of the 155 incidences that are 0 as polynomials; the statement is assembled in Incidences.
An auxiliary module: the theorem that it is a part of has the reader verdict.
-/

open Module PT4 PT4.T21 PT4.T21.H Short.Table Short.Six

namespace CountingPolytopes.SixPrinted

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem z16 : rowOK 16 = true := by decide +kernel
theorem z17 : rowOK 17 = true := by decide +kernel
theorem z18 : rowOK 18 = true := by decide +kernel

end CountingPolytopes.SixPrinted
