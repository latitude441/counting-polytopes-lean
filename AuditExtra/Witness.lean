/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The hypotheses of Theorems 1.1 and 1.2 can hold

Each theorem says that there are values which satisfy all hypotheses of one of the two main theorems. So neither of the two theorems is true only because its hypotheses
contradict each other.
-/

namespace AuditExtra.Witness

/-- The hypotheses of `CountingPolytopes.thm_count` hold for `d = 4` and `ε = 1`. -/
theorem thm_count : ∃ d : ℕ, 4 ≤ d ∧ ∃ ε : ℝ, 0 < ε := ⟨4, le_refl 4, 1, one_pos⟩

/-- The hypotheses of `CountingPolytopes.thm_every` hold for `d = 4` and `N = 19`, the least case of the theorem. -/
theorem thm_every : ∃ d : ℕ, 4 ≤ d ∧ ∃ N : ℕ, d + 15 ≤ N := ⟨4, le_refl 4, 19, le_refl 19⟩

end AuditExtra.Witness
