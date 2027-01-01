/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.IncidencesA
public import CountingPolytopes.Remarks.IncidencesB
public import CountingPolytopes.Remarks.IncidencesC
public import CountingPolytopes.Remarks.IncidencesD
public import CountingPolytopes.Remarks.IncidencesE
public import CountingPolytopes.Remarks.IncidencesF
public import CountingPolytopes.Remarks.IncidencesG
public import CountingPolytopes.Remarks.IncidencesH

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 9.2: the four printed examples and the 160 incidences

=== HAND PROOF
Expansion of each of the 160 values. 155 are the polynomial 0.

=== FIDELITY
Printed text: "Table 9.1 has 160 incidences. The value F_j(v) is 0 as a polynomial for 155 of them." Lean: `incidences` (the count; the five exceptions; the value 0 for all real x, u, P, Y, which is the same as
the polynomial 0). That the five others are not the polynomial 0 is `others_not_zero`.
Printed text: "For example, F_5=(-x, x^2-xu+x+u, x(u-x), 0, 0), F_14=(xu, 0, xu-x-u+P, -xu-P, x+u-xu), v_8=-(xu+P, xu+P, 0, xu, 0), v_10=(2xu-x-u, xu-x, xu-x-u, xu-x-u, xu-x-u)." Lean: `examples`.
Reader verdicts:
- `CountingPolytopes.SixPrinted.incidences`: SAME, Section 9.2, 160 incidences, 155 identities: 160 incidences, the value 0 for all but the five named ones, so 155; the rows equal Table 9.1.
- `CountingPolytopes.SixPrinted.others_not_zero`: WEAKER, Section 9.2, the five other values are not the polynomial 0: Missing: the link from the encoded product to the value F(v); the statement is only on the encoded coefficients. The printed sentence itself is given by `incidences`, `five` and `factors_divide`.
- `CountingPolytopes.SixPrinted.examples`: SAME, Section 9.2, the four printed examples: F_5, F_14, v_8, v_10 as printed.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/

open Module PT4 PT4.T21 PT4.T21.H Short.Table Short.Six

namespace CountingPolytopes.SixPrinted

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- **The four printed examples.** -/
theorem examples (x u P Y : ℝ) : pf 5 x u P Y = ![-x, x ^ 2 - x * u + x + u, x * (u - x), 0, 0] ∧
    pf 14 x u P Y = ![x * u, 0, x * u - x - u + P, -(x * u) - P, x + u - x * u] ∧
    pv 8 x u P Y = -![x * u + P, x * u + P, 0, x * u, 0] ∧
    pv 10 x u P Y = ![2 * x * u - x - u, x * u - x, x * u - x - u, x * u - x - u, x * u - x - u] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pf, ev_eqV (by decide +kernel : eqV (frm 5) (H% ". 0 -1", H% ". . . . 0 1 0 0 . . . . 1 -1 0 0 1", H% ". 0 . . . . 0 1 0 0 -1", H% "0", H% "0") = true)]
    refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, ev, at4, rr] <;> (try first | ring1 | (left; ring1))
  · rw [pf, ev_eqV (by decide +kernel : eqV (frm 14) (H% ". 0 . . . . 0 1 0 0 0", H% "0", H% ". . . . 0 -1 0 1 . . . . -1 1 0 0 0", H% ". . 0 -1 . . . . 0 -1 0 0 0", H% ". . . . 0 1 0 0 . . . . 1 -1 0 0 0") = true)]
    refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, ev, at4, rr] <;> (try first | ring1 | (left; ring1))
  · rw [pv, ev_eqV (by decide +kernel : eqV (vtx 8) (H% ". . 0 -1 . . . . 0 -1 0 0 0", H% ". . 0 -1 . . . . 0 -1 0 0 0", H% "0", H% ". 0 . . . . 0 -1 0 0 0", H% "0") = true)]
    refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, ev, at4, rr] <;> (try first | ring1 | (left; ring1))
  · rw [pv, ev_eqV (by decide +kernel : eqV (vtx 10) (H% ". . . . 0 -1 0 0 . . . . -1 2 0 0 0", H% ". 0 . . . . -1 1 0 0 0", H% ". . . . 0 -1 0 0 . . . . -1 1 0 0 0", H% ". . . . 0 -1 0 0 . . . . -1 1 0 0 0", H% ". . . . 0 -1 0 0 . . . . -1 1 0 0 0") = true)]
    refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, ev, at4, rr] <;> (try first | ring1 | (left; ring1))

theorem zeros : ∀ f < 25, rowOK f = true := by
  intro f hf
  interval_cases f
  exacts [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24]

/-- **The 160 incidences**: `155` values are 0 for all numbers, that is, as polynomials. -/
theorem incidences : (rows.map List.length).sum = 160 ∧ others.length = 5 ∧ others.Nodup ∧ (∀ e ∈ others, e.1 < 25 ∧ e.2 ∈ rows.getD e.1 []) ∧
    ∀ f < 25, ∀ v ∈ rows.getD f [], (f, v) ∉ others → ∀ x u P Y : ℝ, val f v x u P Y = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, fun f hf v hv ho x u P Y => ?_⟩
  have h := List.all_eq_true.1 (zeros f hf) v hv
  rw [Bool.or_eq_true, List.contains_iff_mem] at h
  rw [val, pf, pv, ← ev_dotH]
  exact ev_isZ _ _ (h.resolve_left ho)

/-- the five others are not the polynomial 0 -/
theorem others_not_zero : ∀ e ∈ others, isZ (dotH (frm e.1) (vtx e.2)) = false := by decide +kernel

end CountingPolytopes.SixPrinted

#print axioms CountingPolytopes.SixPrinted.examples
#print axioms CountingPolytopes.SixPrinted.incidences
#print axioms CountingPolytopes.SixPrinted.others_not_zero
