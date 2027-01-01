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
# Section 9.2: the incidences of the row 22 are identities (part of the theorem `incidences`)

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

theorem z22_4 : isZ (dotH (frm 22) (vtx 4)) = true := by decide +kernel
theorem z22_10 : isZ (dotH (frm 22) (vtx 10)) = true := by decide +kernel
theorem z22_18 : isZ (dotH (frm 22) (vtx 18)) = true := by decide +kernel
theorem z22_20 : isZ (dotH (frm 22) (vtx 20)) = true := by decide +kernel
theorem z22 : rowOK 22 = true := by
  rw [rowOK, show rows.getD 22 [] = [4, 10, 18, 20] from rfl]
  simp only [List.all_cons, List.all_nil, z22_4, z22_10, z22_18, z22_20, Bool.or_true, Bool.and_true]

end CountingPolytopes.SixPrinted
