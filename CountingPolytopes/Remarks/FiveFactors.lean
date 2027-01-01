/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.FiveValues
public import CountingPolytopes.Remarks.RuleOfFour
public import CountingPolytopes.Remarks.LastTwoForms

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 9.2: the factors of the five values divide values off the table

=== HAND PROOF
The factors are `u, x, x-1, x-u, xu+P, m, m+P, x+u-P, Y-u+1, x-P, L`. By Table 9.2 and by the value of `F₂₂` at the vertex `11` they divide, in this order, `F₁₄(1), F₇(7), F₇(0), F₅(14), F₁₄(3), F₁₄(0), F₁₄(14), F₂₂(11), F₂₀(3), F₂₂(11), F₁₀(16)`,
and in each case the vertex is off the row.

=== FIDELITY
Printed text (Section 9.2): "The other five values are products of polynomials that divide values off the table, times one of four polynomials R_0,R_1,R_2,R_3". Lean: `factors_divide`, for the eleven factors that occur in `five`. `IsP φ` says
that the function `φ` of `x, u, P, Y` is given by a polynomial with integer coefficients (a term of the type `H` of the library).
Reader verdicts:
- `CountingPolytopes.SixPrinted.factors_divide`: SAME, Section 9.2, the factors divide values off the table: All 11 factors that occur in `five` divide a value off the table, as polynomials with integer coefficients.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/

open Module PT4 PT4.T21 PT4.T21.H Short.Table Short.Six

namespace CountingPolytopes.SixPrinted

/-- `φ` is a polynomial in `x, u, P, Y` with integer coefficients -/
def IsP (φ : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop := ∃ q : H, ∀ x u P Y, φ x u P Y = ev (at4 x u P Y) q

namespace IsP
theorem one : IsP fun _ _ _ _ => 1 := ⟨H.c 1, fun _ _ _ _ => by simp [ev]⟩
theorem vx : IsP fun x _ _ _ => x := ⟨H.h (H.c 0) (H.c 1), fun _ _ _ _ => by simp [ev, at4, rr]⟩
theorem vP : IsP fun _ _ P _ => P := ⟨H.h (H.h (H.c 0) (H.c 1)) (H.c 0), fun _ _ _ _ => by simp [ev, at4, rr]⟩
theorem vY : IsP fun _ _ _ Y => Y := ⟨H.h (H.h (H.h (H.c 0) (H.c 1)) (H.c 0)) (H.c 0), fun _ _ _ _ => by simp [ev, at4, rr]⟩
theorem vu : IsP fun _ u _ _ => u := ⟨H.h (H.h (H.h (H.h (H.c 0) (H.c 1)) (H.c 0)) (H.c 0)) (H.c 0), fun _ _ _ _ => by simp [ev, at4, rr]⟩
variable {φ ψ : ℝ → ℝ → ℝ → ℝ → ℝ}
theorem add (a : IsP φ) (b : IsP ψ) : IsP fun x u P Y => φ x u P Y + ψ x u P Y := by
  obtain ⟨p, hp⟩ := a; obtain ⟨q, hq⟩ := b
  exact ⟨H.add p q, fun x u P Y => by rw [ev_add, ← hp, ← hq]⟩
theorem mul (a : IsP φ) (b : IsP ψ) : IsP fun x u P Y => φ x u P Y * ψ x u P Y := by
  obtain ⟨p, hp⟩ := a; obtain ⟨q, hq⟩ := b
  exact ⟨H.mul p q, fun x u P Y => by rw [ev_mul, ← hp, ← hq]⟩
theorem neg (a : IsP φ) : IsP fun x u P Y => -φ x u P Y := by
  obtain ⟨p, hp⟩ := a
  exact ⟨H.smul (-1) p, fun x u P Y => by rw [ev_smul, ← hp]; simp⟩
theorem sub (a : IsP φ) (b : IsP ψ) : IsP fun x u P Y => φ x u P Y - ψ x u P Y := by
  simpa only [sub_eq_add_neg] using a.add b.neg
theorem pow (a : IsP φ) (n : ℕ) : IsP fun x u P Y => φ x u P Y ^ n := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa only [pow_succ] using ih.mul a
theorem m : IsP fun x u _ _ => mm x u := by simp only [mm]; exact ((vx.mul vu).sub vx).sub vu
theorem L : IsP LL := by
  show IsP fun x u P Y => LL x u P Y
  simp only [LL]
  exact ((((((vx.pow 2).sub ((vx.pow 2).mul vu)).add (vx.mul (vu.pow 2))).sub (vx.mul vP)).sub (vu.pow 2)).add (vP.mul vY)).add vP
end IsP

/-- the factor `φ` divides, as a polynomial, the value of a form at a vertex that is off its row -/
def DividesOff (φ : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  IsP φ ∧ ∃ (f : Fin 25) (v : Fin 21), v ∉ T21 f ∧ ∃ q, IsP q ∧ ∀ x u P Y, val f v x u P Y = φ x u P Y * q x u P Y

open IsP in
/-- **The eleven factors in the five values divide values off the table.** -/
theorem factors_divide : DividesOff (fun _ u _ _ => u) ∧ DividesOff (fun x _ _ _ => x) ∧ DividesOff (fun x _ _ _ => x - 1) ∧ DividesOff (fun x u _ _ => x - u) ∧
    DividesOff (fun x u P _ => x * u + P) ∧ DividesOff (fun x u _ _ => mm x u) ∧ DividesOff (fun x u P _ => mm x u + P) ∧ DividesOff (fun x u P _ => x + u - P) ∧
    DividesOff (fun _ u _ Y => Y - u + 1) ∧ DividesOff (fun x _ P _ => x - P) ∧ DividesOff LL := by
  have w : IsP fun x u P _ => x * u + P := (vx.mul vu).add vP
  have x1 : IsP fun x _ _ _ => x - 1 := vx.sub one
  have xu : IsP fun x u _ _ => x - u := vx.sub vu
  have mP : IsP fun x u P _ => mm x u + P := m.add vP
  have xuP : IsP fun x u P _ => x + u - P := (vx.add vu).sub vP
  have xP : IsP fun x _ P _ => x - P := vx.sub vP
  refine ⟨⟨vu, 14, 1, by decide, _, vx, fun x u P Y => ?_⟩, ⟨vx, 7, 7, by decide, _, one.neg, fun x u P Y => ?_⟩, ⟨x1, 7, 0, by decide, _, one, fun x u P Y => ?_⟩, ⟨xu, 5, 14, by decide, _, vx.neg, fun x u P Y => ?_⟩,
    ⟨w, 14, 3, by decide, _, one.neg, fun x u P Y => ?_⟩, ⟨m, 14, 0, by decide, _, one.neg, fun x u P Y => ?_⟩, ⟨mP, 14, 14, by decide, _, one, fun x u P Y => ?_⟩,
    ⟨xuP, 22, 11, by decide, _, ((((((((vu.mul xu).mul xP).mul w).mul mP).mul L)).mul (x1.pow 2)).mul (m.pow 2)), fun x u P Y => ?_⟩,
    ⟨(vY.sub vu).add one, 20, 3, by decide, _, x1.mul w, fun x u P Y => ?_⟩,
    ⟨xP, 22, 11, by decide, _, ((((((((vu.mul xu).mul xuP).mul w).mul mP).mul L)).mul (x1.pow 2)).mul (m.pow 2)), fun x u P Y => ?_⟩, ⟨L, 10, 16, by decide, _, w, fun x u P Y => ?_⟩⟩
  · exact (t_14_1 x u P Y).trans (by ring)
  · exact (t_7_7 x u P Y).trans (by ring)
  · exact (t_7_0 x u P Y).trans (by ring)
  · exact (t_5_14 x u P Y).trans (by ring)
  · exact (t_14_3 x u P Y).trans (by ring)
  · exact (t_14_0 x u P Y).trans (by ring)
  · exact (t_14_14 x u P Y).trans (by ring)
  · exact (last_two x u P Y).2.trans (by ring)
  · exact (t_20_3 x u P Y).trans (by ring)
  · exact (last_two x u P Y).2.trans (by ring)
  · exact (t_10_16 x u P Y).trans (by ring)

end CountingPolytopes.SixPrinted

#print axioms CountingPolytopes.SixPrinted.factors_divide
