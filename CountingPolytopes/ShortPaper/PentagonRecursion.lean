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
# Example 6.2 of the short counting paper (ex:pentagon): the recursion for a pentagon, and the star polygons
-/

namespace CountingPolytopes.ShortPaper.PentagonRecursion

open Real

theorem golden (l : ℝ) : l ^ 2 = l + 1 ↔ l = (1 + √5) / 2 ∨ l = (1 - √5) / 2 := by
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  constructor
  · intro h
    have : (l - (1 + √5) / 2) * (l - (1 - √5) / 2) = 0 := by linear_combination h - h5 / 4
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> linear_combination h5 / 4

theorem cos_72 : 1 + 2 * cos (2 * π / 5) = (1 + √5) / 2 := by
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul, cos_pi_div_five]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  linear_combination this / 4

theorem cos_144 : 1 + 2 * cos (2 * π * 2 / 5) = (1 - √5) / 2 := by
  have h : cos (2 * π / 5) = (√5 - 1) / 4 := by have := cos_72; linarith
  rw [show 2 * π * 2 / 5 = 2 * (2 * π / 5) by ring, cos_two_mul, h]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  linear_combination this / 4

/-- **Example 6.2, the pentagon.** Let `f(0) = f(1) = 0`, `f(2) = 1` and `f(j+2) - f(j-1) = λ (f(j+1) - f(j))` for all `j ≥ 1`. Then `f(3) = λ`, `f(4) = λ(λ-1)`, `f(5) = (λ-1)(λ²-λ-1)` and `f(6) = λ(λ-2)(λ²-λ-1)`. The pentagon closes up, `f(5) = f(6) = 0`, if and only if `λ² = λ + 1`.
If it closes up and `f(3) > 0`, then `λ = (1+√5)/2 = 1 + 2cos 72°`, and the values are `0, 0, 1, λ, 1`. The other root of the equation is `(1-√5)/2 = 1 + 2cos 144°`, and it is negative.
HAND PROOF. The recursion for `j = 1, 2, 3, 4` gives the four values in turn. `f(5) = f(6) = 0` holds if `λ² - λ - 1 = 0`; if this number is not 0, then `λ - 1 = 0` and `λ(λ - 2) = 0`, and this is impossible. The equation has the roots `(1±√5)/2`; the smaller one is negative, as `√5 > 1`. For `λ² = λ + 1`,
`f(4) = λ² - λ = 1`. The cosines come from `cos 36° = (1+√5)/4`.
FIDELITY. The printed example up to "The other root is negative". The recursion is written for `f(j+3) - f(j)`, `j ≥ 0`, so for the printed `j ≥ 1`; the printed text has it for all `j` with `f(j+5) = f(j)`, so the hypothesis here is weaker. The scaling `f(2) = 1` is a hypothesis as in the print. "It belongs to the regular pentagram"
is the theorem `star_polygon` with `n = 5`, `m = 2`, by the value `1 + 2cos(2π·2/5)`. -/
theorem pentagon {f : ℕ → ℝ} {l : ℝ} (h0 : f 0 = 0) (h1 : f 1 = 0) (h2 : f 2 = 1) (hr : ∀ j, f (j + 3) - f j = l * (f (j + 2) - f (j + 1))) :
    (f 3 = l ∧ f 4 = l * (l - 1) ∧ f 5 = (l - 1) * (l ^ 2 - l - 1) ∧ f 6 = l * (l - 2) * (l ^ 2 - l - 1)) ∧
    (f 5 = 0 ∧ f 6 = 0 ↔ l ^ 2 = l + 1) ∧
    (f 5 = 0 → f 6 = 0 → 0 < f 3 → l = (1 + √5) / 2 ∧ l = 1 + 2 * cos (2 * π / 5) ∧ f 3 = l ∧ f 4 = 1) ∧
    (∀ r : ℝ, r ^ 2 = r + 1 ↔ r = (1 + √5) / 2 ∨ r = (1 - √5) / 2) ∧ (1 - √5) / 2 < 0 ∧ (1 - √5) / 2 = 1 + 2 * cos (2 * π * 2 / 5) := by
  have e3 : f 3 = l := by have := hr 0; rw [h0, h1, h2] at this; linarith
  have e4 : f 4 = l * (l - 1) := by have := hr 1; rw [h1, h2, e3] at this; linarith
  have e5 : f 5 = (l - 1) * (l ^ 2 - l - 1) := by have := hr 2; rw [h2, e3, e4] at this; linear_combination this
  have e6 : f 6 = l * (l - 2) * (l ^ 2 - l - 1) := by have := hr 3; rw [e3, e4, e5] at this; linear_combination this
  have neg : (1 - √5) / 2 < 0 := by
    have : (1 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hiff : f 5 = 0 ∧ f 6 = 0 ↔ l ^ 2 = l + 1 := by
    rw [e5, e6]
    constructor
    · rintro ⟨g5, g6⟩
      rcases mul_eq_zero.mp g5 with h | h
      · have : l = 1 := by linarith
        subst this; norm_num at g6
      · linarith
    · intro h
      have : l ^ 2 - l - 1 = 0 := by linarith
      rw [this]; simp
  refine ⟨⟨e3, e4, e5, e6⟩, hiff, fun g5 g6 g3 => ?_, golden, neg, cos_144.symm⟩
  have h := hiff.mp ⟨g5, g6⟩
  have hl : l = (1 + √5) / 2 := by
    rcases (golden l).mp h with h | h
    · exact h
    · rw [e3, h] at g3; linarith
  exact ⟨hl, by rw [cos_72]; exact hl, e3, by rw [e4]; linear_combination h⟩

/-- the vertex `p_j = (cos(2πmj/n), sin(2πmj/n))` of the regular polygon that goes `m` times around -/
noncomputable def vert (n m : ℕ) (j : ℤ) : ℝ × ℝ := (cos (2 * π * m * j / n), sin (2 * π * m * j / n))

/-- the form of the line through `p_(j-1)` and `p_j` -/
noncomputable def edge (n m : ℕ) (j : ℤ) (x : ℝ × ℝ) : ℝ := cos (π * m / n) - cos (π * m * (2 * j - 1) / n) * x.1 - sin (π * m * (2 * j - 1) / n) * x.2

/-- **Example 6.2, the star polygons.** Let `n ≥ 1` and `m` be natural numbers. The values `f(j)` of the forms of the edges `p_(j-1) p_j` at the vertex `p_0` of the regular polygon with the vertices `p_j = (cos(2πmj/n), sin(2πmj/n))` satisfy the recursion with `λ = 1 + 2cos(2πm/n)`. They are 0 for `j = 0, 1`, and they
close up: `f(j+n) = f(j)`.
HAND PROOF. Put `α = πm/n`. The form of the edge is `cos α - ⟨x, (cos (2j-1)α, sin (2j-1)α)⟩`; at `p_i` it is `cos α - cos((2j-1-2i)α)`, and this is 0 for `i = j` and `i = j-1`. So `f(j) = cos α - cos((2j-1)α)`, and `f(0) = f(1) = 0`. The recursion is
`cos((2j-3)α) - cos((2j+3)α) = (1 + 2cos 2α)(cos((2j-1)α) - cos((2j+1)α))`. With `u = 2jα` the left side is `2 sin u sin 3α` and the right side is `(1 + 2cos 2α) 2 sin u sin α`, and `sin 3α = (1 + 2cos 2α) sin α`. For `j + n` the angle grows by `2πm`.
FIDELITY. The printed sentence "for general `n` the regular star polygons satisfy the recursion with `λ = 1 + 2cos(2πm/n)`, `m ≥ 2`, and they close up". It is proved here for each `m`; for `m = 1` it is the regular polygon. "The facet forms at one vertex" are `edge n m j` at `p_0`, and the first two parts say that these are the forms of the lines of the edges. -/
theorem star_polygon {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (∀ j : ℤ, edge n m j (vert n m j) = 0 ∧ edge n m j (vert n m (j - 1)) = 0) ∧
    edge n m 0 (vert n m 0) = 0 ∧ edge n m 1 (vert n m 0) = 0 ∧
    (∀ j : ℤ, edge n m (j + 2) (vert n m 0) - edge n m (j - 1) (vert n m 0) = (1 + 2 * cos (2 * π * m / n)) * (edge n m (j + 1) (vert n m 0) - edge n m j (vert n m 0))) ∧
    ∀ j : ℤ, edge n m (j + n) (vert n m 0) = edge n m j (vert n m 0) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  set α : ℝ := π * m / n with hα
  have key : ∀ i j : ℤ, edge n m j (vert n m i) = cos α - cos ((2 * j - 1 - 2 * i) * α) := fun i j => by
    have e1 : π * m * (2 * j - 1) / n = (2 * j - 1) * α := by rw [hα]; ring
    have e2 : 2 * π * m * i / n = 2 * i * α := by rw [hα]; ring
    rw [edge, vert, e1, e2, show (2 * (j : ℝ) - 1 - 2 * i) * α = (2 * j - 1) * α - 2 * i * α by ring, cos_sub]
    ring
  have val : ∀ j : ℤ, edge n m j (vert n m 0) = cos α - cos ((2 * j - 1) * α) := fun j => by rw [key]; congr 2; push_cast; ring
  have zero : ∀ j : ℤ, edge n m j (vert n m j) = 0 ∧ edge n m j (vert n m (j - 1)) = 0 := fun j => by
    constructor
    · rw [key, show (2 * (j : ℝ) - 1 - 2 * j) * α = -α by ring, cos_neg, sub_self]
    · rw [key, show (2 * (j : ℝ) - 1 - 2 * ((j - 1 : ℤ) : ℝ)) * α = α by push_cast; ring, sub_self]
  refine ⟨zero, (zero 0).1, by have := (zero 1).2; rwa [sub_self] at this, fun j => ?_, fun j => ?_⟩
  · rw [val, val, val, val, show 2 * π * m / n = 2 * α by rw [hα]; ring]
    push_cast
    rw [show (2 * ((j : ℝ) + 2) - 1) * α = 2 * j * α + 3 * α by ring, show (2 * ((j : ℝ) - 1) - 1) * α = 2 * j * α - 3 * α by ring,
      show (2 * ((j : ℝ) + 1) - 1) * α = 2 * j * α + α by ring, show (2 * (j : ℝ) - 1) * α = 2 * j * α - α by ring]
    simp only [cos_add, cos_sub]
    rw [sin_three_mul, cos_two_mul]
    have := sin_sq_add_cos_sq α
    linear_combination (-(8 * sin (2 * j * α) * sin α)) * this
  · rw [val, val]
    push_cast
    rw [show (2 * ((j : ℝ) + n) - 1) * α = (2 * j - 1) * α + (m : ℝ) * (2 * π) by rw [hα]; field_simp; ring]
    rw [Real.cos_add_nat_mul_two_pi]

end CountingPolytopes.ShortPaper.PentagonRecursion
