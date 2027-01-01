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
# Sines and cosines of the multiples of an angle, over a field

This file comes from the Lean proofs of the companion paper "Projectively unique polytopes in every dimension at least four: their number and their fields of realization" [CI]; the numbers of theorems and sections are those of that paper. Its names keep the prefix `UniquePolytopes`. This file has the one lemma that this repository uses.

HAND PROOF. Let `c = cos θ` be in the field `L` and `s = sin θ ≠ 0`. Then `s² = 1 - c²` is in `L`. Induction on `t`: `cos ((t+1)θ) = cos (tθ) c - (sin (tθ)/s) s²` and `sin ((t+1)θ)/s = (sin (tθ)/s) c + cos (tθ)`.

STATEMENTS.
* `trig_mem` : if `sin θ ≠ 0` and `cos θ` is in the subfield `L` of `ℝ`, then `cos (tθ)` and `sin (tθ)/sin θ` are in `L`, for each natural number `t`.
-/

namespace UniquePolytopes.Strength

theorem trig_mem (L : Subfield ℝ) (θ : ℝ) (hs : Real.sin θ ≠ 0) (hc : Real.cos θ ∈ L) (t : ℕ) :
    Real.cos (t * θ) ∈ L ∧ Real.sin (t * θ) / Real.sin θ ∈ L := by
  induction t with
  | zero => simp [L.one_mem, L.zero_mem]
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : ((t + 1 : ℕ) : ℝ) * θ = t * θ + θ := by push_cast; ring
    have sq : Real.sin θ * Real.sin θ ∈ L := by
      have : Real.sin θ * Real.sin θ = 1 - Real.cos θ * Real.cos θ := by linear_combination Real.sin_sq_add_cos_sq θ
      rw [this]; exact L.sub_mem L.one_mem (L.mul_mem hc hc)
    rw [e, Real.cos_add, Real.sin_add]
    constructor
    · have : Real.cos (t * θ) * Real.cos θ - Real.sin (t * θ) * Real.sin θ = Real.cos (t * θ) * Real.cos θ - Real.sin (t * θ) / Real.sin θ * (Real.sin θ * Real.sin θ) := by
        field_simp
      rw [this]; exact L.sub_mem (L.mul_mem h1 hc) (L.mul_mem h2 sq)
    · have : (Real.sin (t * θ) * Real.cos θ + Real.cos (t * θ) * Real.sin θ) / Real.sin θ = Real.sin (t * θ) / Real.sin θ * Real.cos θ + Real.cos (t * θ) := by
        field_simp
      rw [this]; exact L.add_mem (L.mul_mem h2 hc) h1

end UniquePolytopes.Strength
