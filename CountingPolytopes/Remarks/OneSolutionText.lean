/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.HubAppendix

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 8.4 of "Projective uniqueness and the number of convex polytopes": the sign of a₁, the equivalent system and the table of separators

SOURCE. Section 8.4, the proof of Lemma 8.3: the first sentences and the table of the separators.

=== HAND PROOF
1. `equivalent_system`. `HubAppendix.expansion` has `a₁ = D⁴(T² + H + 1)`, `a₂b₁ - a₁b₂ = D²Φ(ω, D)` and `c₂b₁² - c₁a₁b₁ - c₀a₁² = D³ΘΨ(ω, D)` with `ω = H - 1`. As `D > 0` and `H > 1`, all factors of `a₁` are positive, so `a₁ > 0`. At `s = b₁/a₁` we have
`a₁e₂ = a₂b₁ - a₁b₂` and `a₁²e₃ = c₂b₁² - c₁a₁b₁ - c₀a₁²`. The equation `e₁ = 0` is `s = b₁/a₁`. For this `s`, `e₂ = 0` is `Φ = 0` and `e₃ = 0` is `Ψ = 0`, because `a₁`, `D` and `Θ` are positive.
2. `table`. The rows are lists of integers. The sign changes are read off. At a separator, which is a rational number, the value of a row is a rational number, and its sign is compared for each pair of adjacent rows.

=== FIDELITY
Printed text: "Put ω=H-1>0 and write e_i=a_i s-b_i for i=1,2. Then a_1=D⁴(T²+H+1)>0. Expansion of (8.13) gives, with Φ,Ψ of lists (A1) and (A2), a_2b_1-a_1b_2=D²Φ(ω,D), c_2b_1²-c_1a_1b_1-c_0a_1²=D³ΘΨ(ω,D). At s=b_1/a_1 the left sides are a_1e_2 and a_1²e_3.
Thus the system is equivalent to s=b_1/a_1 and Φ=Ψ=0."
"In the blocks below each row has the indicated single sign change, ignoring zero entries. The last column gives the separators, one for each pair of adjacent rows of the block, in the same order. If we substitute a separator, then the first row of its pair is positive
and the second one is negative." "Rows preceding each block are positive and those following it negative." The table: (A1), row 6, -→+; (A2), rows 5-11, -→+, 1/8,1/4,1/3,1/2,1,2; (A3), rows 2-10, +→-, 3,2,7/4,3/2,7/5,4/3,5/4,11/9;
(A4), rows 0-15, -→+, 5/7,3/4,4/5,6/7,1,10/9,6/5,4/3,7/5,3/2,5/3,7/4,9/5,15/8,2.
Lean: `E1, E2, E3` are `e₁, e₂, e₃`, and `F5 ω D = Φ`, `F6 ω D = Ψ`. The numbers `a₁, b₁, a₂, b₂` are given by the identities `eᵢ = aᵢs - bᵢ` for all `s`. `N5, N6, M5, M6` are the lists (A1) to (A4); a row is the list of its coefficients in ascending order, and `evZ r t` is its value at
`t`. "The row is positive" for the rows before a block means that all coefficients are `≥ 0` and one is `> 0`; "negative" is the same with the other sign. The separators alone are also in `HubPrinted.separators`; `table` has also the column "Change" and the rows outside the blocks.
Reader verdicts:
- `CountingPolytopes.OneSolutionText.equivalent_system`: SAME, Section 8.4, proof of Lemma 8.3, a_1 > 0 and the equivalent system: a_1 = D^4(T^2+H+1) > 0, both identities in the form a_1 e_2 and a_1^2 e_3 at s = b_1/a_1, and the equivalence, for H > 1, D > 0, Theta > 0 as in the lemma.
- `CountingPolytopes.OneSolutionText.table`: SAME, Section 8.4, the table in the proof of Lemma 8.3: All four lines (rows, change, separators) and the signs of the rows before and after each block; the four lists of integers are the printed ones. The rule of Descartes, property (S) and the link of the lists (A3), (A4) to Phi and Psi are not part of it.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

open PT4 PT4.HubN

namespace CountingPolytopes.OneSolutionText

/-- **`a₁ > 0`, and the equivalent system** (proof of Lemma 8.3). Let `H > 1`, `D > 0`, `T = H + D` and `Θ > 0`, and write `eᵢ = aᵢ s - bᵢ`. Then `a₁ = D⁴(T² + H + 1) > 0`; at `s = b₁/a₁` the numbers `a₁e₂` and `a₁²e₃` are `D²Φ` and `D³ΘΨ`; and
`e₁ = e₂ = e₃ = 0` if and only if `s = b₁/a₁` and `Φ = Ψ = 0`. -/
theorem equivalent_system (H D T Θ a1 b1 a2 b2 : ℝ) (hH : 1 < H) (hD : 0 < D) (hT : T = H + D) (hΘ : Θ = H * T ^ 2 - 2 * H * D - D ^ 2) (h0 : 0 < Θ)
    (h1 : ∀ s, E1 H D s = a1 * s - b1) (h2 : ∀ s, E2 H D s = a2 * s - b2) :
    a1 = D ^ 4 * (T ^ 2 + H + 1) ∧ 0 < a1 ∧
    a1 * E2 H D (b1 / a1) = D ^ 2 * F5 (H - 1) D ∧ a1 ^ 2 * E3 H D (b1 / a1) = D ^ 3 * Θ * F6 (H - 1) D ∧
    ∀ s, (E1 H D s = 0 ∧ E2 H D s = 0 ∧ E3 H D s = 0) ↔ (s = b1 / a1 ∧ F5 (H - 1) D = 0 ∧ F6 (H - 1) D = 0) := by
  obtain ⟨x1, x2, x3, x4⟩ := HubAppendix.expansion H D T a1 b1 a2 b2 hT h1 h2
  have p : 0 < a1 := by rw [x1, hT]; positivity
  have y2 : a1 * E2 H D (b1 / a1) = D ^ 2 * F5 (H - 1) D := by rw [h2, ← x2]; field_simp
  have y3 : a1 ^ 2 * E3 H D (b1 / a1) = D ^ 3 * Θ * F6 (H - 1) D := by rw [x3, hΘ, ← x4]; field_simp
  refine ⟨x1, p, y2, y3, fun s => ⟨fun ⟨e1, e2, e3⟩ => ?_, fun ⟨hs, f5, f6⟩ => ?_⟩⟩
  · have hs : s = b1 / a1 := by rw [eq_div_iff p.ne']; rw [h1] at e1; linarith
    rw [← hs, e2, mul_zero] at y2
    rw [← hs, e3, mul_zero] at y3
    exact ⟨hs, (mul_eq_zero.1 y2.symm).resolve_left (by positivity), (mul_eq_zero.1 y3.symm).resolve_left (by positivity)⟩
  · rw [← hs, f5, mul_zero] at y2
    rw [← hs, f6, mul_zero] at y3
    refine ⟨?_, (mul_eq_zero.1 y2).resolve_left p.ne', (mul_eq_zero.1 y3).resolve_left (by positivity)⟩
    rw [h1, hs]; field_simp; ring

/-- the row as a polynomial with rational values -/
def ev : List ℤ → ℚ → ℚ
  | [], _ => 0
  | a :: l, t => (a : ℚ) + t * ev l t

theorem ev_cast (l : List ℤ) (q : ℚ) : evZ l (q : ℝ) = (ev l q : ℚ) := by
  induction l with
  | nil => simp [ev, evZ]
  | cons a l ih => simp [ev, evZ, ih]

/-- the row has the sign change `- → +`: up to a place all entries are `≤ 0`, then all are `≥ 0`, and there are a negative and a positive entry -/
def MinusPlus (r : List ℤ) : Prop := (∃ k ∈ List.range (r.length + 1), (∀ a ∈ r.take k, a ≤ 0) ∧ ∀ a ∈ r.drop k, 0 ≤ a) ∧ (∃ a ∈ r, a < 0) ∧ ∃ a ∈ r, 0 < a
/-- the row has the sign change `+ → -` -/
def PlusMinus (r : List ℤ) : Prop := (∃ k ∈ List.range (r.length + 1), (∀ a ∈ r.take k, 0 ≤ a) ∧ ∀ a ∈ r.drop k, a ≤ 0) ∧ (∃ a ∈ r, 0 < a) ∧ ∃ a ∈ r, a < 0
/-- all entries of the row are `≥ 0`, and one is `> 0` -/
def Plus (r : List ℤ) : Prop := (∀ a ∈ r, 0 ≤ a) ∧ ∃ a ∈ r, 0 < a
/-- all entries of the row are `≤ 0`, and one is `< 0` -/
def Minus (r : List ℤ) : Prop := (∀ a ∈ r, a ≤ 0) ∧ ∃ a ∈ r, a < 0

instance : DecidablePred MinusPlus := fun _ => by unfold MinusPlus; infer_instance
instance : DecidablePred PlusMinus := fun _ => by unfold PlusMinus; infer_instance
instance : DecidablePred Plus := fun _ => by unfold Plus; infer_instance
instance : DecidablePred Minus := fun _ => by unfold Minus; infer_instance

/-- the separators `S` for the adjacent rows `i, i+1, …` of the list `L` -/
def Sep (L : List (List ℤ)) (i : ℕ) (S : List ℚ) : Prop :=
  ∀ j < S.length, 0 < evZ (L.getD (i + j) []) ((S.getD j 0 : ℚ) : ℝ) ∧ evZ (L.getD (i + j + 1) []) ((S.getD j 0 : ℚ) : ℝ) < 0

theorem sep_of {L : List (List ℤ)} {i : ℕ} {S : List ℚ} (h : ∀ j < S.length, 0 < ev (L.getD (i + j) []) (S.getD j 0) ∧ ev (L.getD (i + j + 1) []) (S.getD j 0) < 0) : Sep L i S := fun j hj => by
  obtain ⟨h1, h2⟩ := h j hj
  rw [ev_cast, ev_cast]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- **The table of the sign changes and of the separators.** The rows of a list have the numbers 0, 1, 2, …. -/
theorem table :
    (N5.length = 9 ∧ (∀ i < 6, Plus (N5.getD i [])) ∧ MinusPlus (N5.getD 6 []) ∧ ∀ i < 9, 7 ≤ i → Minus (N5.getD i [])) ∧
    (N6.length = 14 ∧ (∀ i < 5, Plus (N6.getD i [])) ∧ (∀ i < 12, 5 ≤ i → MinusPlus (N6.getD i [])) ∧ (∀ i < 14, 12 ≤ i → Minus (N6.getD i [])) ∧ Sep N6 5 [1 / 8, 1 / 4, 1 / 3, 1 / 2, 1, 2]) ∧
    (M5.length = 11 ∧ (∀ i < 2, Plus (M5.getD i [])) ∧ (∀ i < 11, 2 ≤ i → PlusMinus (M5.getD i [])) ∧ Sep M5 2 [3, 2, 7 / 4, 3 / 2, 7 / 5, 4 / 3, 5 / 4, 11 / 9]) ∧
    (M6.length = 16 ∧ (∀ i < 16, MinusPlus (M6.getD i [])) ∧
      Sep M6 0 [5 / 7, 3 / 4, 4 / 5, 6 / 7, 1, 10 / 9, 6 / 5, 4 / 3, 7 / 5, 3 / 2, 5 / 3, 7 / 4, 9 / 5, 15 / 8, 2]) := by
  refine ⟨⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, sep_of (by decide +kernel)⟩,
    ⟨rfl, by decide +kernel, by decide +kernel, sep_of (by decide +kernel)⟩, rfl, by decide +kernel, sep_of (by decide +kernel)⟩

end CountingPolytopes.OneSolutionText

#print axioms CountingPolytopes.OneSolutionText.equivalent_system
#print axioms CountingPolytopes.OneSolutionText.table
