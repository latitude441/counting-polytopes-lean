/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Hub.Model

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 8: the identities (8.14), the separators, and Table 8.2

=== HAND PROOF
Identities (8.14). Both sides are polynomials with integer coefficients in `H, D` (with `ω = H - 1`, `T = H + D`). Expand both sides and compare. At `s = b₁/a₁` the numbers
`a₁ e₂ = a₂ b₁ - a₁ b₂` and `a₁² e₃ = c₂ b₁² - c₁ a₁ b₁ - c₀ a₁²` follow by substitution. As `a₁ = D⁴ (T² + H + 1) > 0`, `D > 0` and `Θ > 0`, the system `e₁ = e₂ = e₃ = 0` is the same as
`s = b₁/a₁` and `Φ = Ψ = 0`.
Separators. For each pair of neighbouring rows of a block, insert the printed rational number in both rows: the first value is positive and the second one is negative.
Table 8.2. By (8.3), `Z_{j+1} - Z_j` has the `p`-part `Δ_{j+1}` and the `q`-part `Δ_j`, `Z_j - A_j` has the `p`-part `Δ_j` and the `q`-part `0`, and `Z_j - A_{j+1}` has the `p`-part `0` and the
`q`-part `-Δ_j`. Also `Δ_{j+1} = (-D (Δ_j)₂, (Δ_j)₁ + T (Δ_j)₂)`. Insert this in `χ_J`, `χ_W`, `χ_U`. The inequalities: `κ₁ - (1+s) = Λ > 0`. The difference `b - a` in the first line is
`(κ₁ - 1 - s)(T - 1) = Λ (T - 1) > 0`. In the second and the fifth line `κ₁ = Λ + 1 + s ≥ 1`. In the third line `g - (1+s) = (H-1)(1+s) + D s > 0`. In the fourth line `H > 1`.

=== FIDELITY
Printed text (proof of Lemma 8.3): "Put omega=H-1>0 and write e_i=a_i s-b_i for i=1,2. Then a_1=D^4(T^2+H+1)>0. Expansion of (8.13) gives, with Phi,Psi of lists (A1) and (A2),
a_2b_1-a_1b_2=D^2 Phi(omega,D), c_2b_1^2-c_1a_1b_1-c_0a_1^2=D^3 Theta Psi(omega,D). (8.14) At s=b_1/a_1 the left sides are a_1e_2 and a_1^2e_3. Thus the system is equivalent to s=b_1/a_1 and
Phi=Psi=0." Lean: `F5`, `F6` are `Φ`, `Ψ`; the lists `N5`, `N6` of the library are the printed lists (A1), (A2). `E1, E2, E3, c0, c1, c2` are the printed `e₁, e₂, e₃, c₀, c₁, c₂`.
`a1, b1, a2, b2` below are defined by the printed (8.13). `system_iff` is stated for `D > 0`, `Θ > 0`, `H > 1`.
Printed text (same proof): "The last column gives the separators, one for each pair of adjacent rows of the block, in the same order. If we substitute a separator, then the first row of its pair is
positive and the second one is negative." Lean: `separators`, for the four printed lines of the table (the block of list (A1) has one row and no separator).
Printed text (Table 8.2): the five differences with `i`, `a`, `b`, and "have the form a(Delta_i)_1+b(Delta_i)_2 with i=j or i=j+1 and 0<a<=b". Lean: `table_differences` gives the five equations for all
`H, D, s`, and `table_coefficients` the inequalities `0 < a ≤ b` for `H > 1`, `D > 0`, `s > 0`, `Λ > 0`, which are part of (8.9). `chi`, `cw`, `cu` are `χ_J`, `χ_W`, `χ_U`; `PA`, `PZ` are `A_k`, `Z_k` of (8.3);
`ck T D k` is `Δ_k`.
Reader verdicts:
- `CountingPolytopes.HubPrinted.table_differences`: SAME, Table 8.2, the differences (8.15): All five rows, with the printed i, a, b, for every j; Delta_k enters through the printed recursion Delta_{k+1}=M Delta_k.
- `CountingPolytopes.HubPrinted.table_coefficients`: SAME, Table 8.2 and the text after (8.15), 0<a<=b: All pairs a, b of the five rows, under H>1, D>0, s>0, Lambda>0 from (8.9).
- `CountingPolytopes.HubPrinted.separators`: SAME, Section 8.4, the separators: All 29 printed separators, with the printed rows and signs. The "Change" column is not part of it.
- `CountingPolytopes.HubPrinted.system_iff`: SAME, Section 8.4, equivalent system: a_1>0 and the printed equivalence; the hypothesis Theta>0 is redundant but is also printed.
- `CountingPolytopes.HubPrinted.identities`: SAME, (8.14): Both identities; e_1, e_2, c_0, c_1, c_2, a_1 and lists (A1), (A2) equal the printed ones (exact check).
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/

open PT4 PT4.HubN

namespace CountingPolytopes.HubPrinted

noncomputable section

def a1 (H D : ℝ) : ℝ := H^2*D^4 + 2*H*D^5 + D^6 + H*D^4 + D^4
def b1 (H D : ℝ) : ℝ := -(-H^5 - 4*H^4*D - 5*H^3*D^2 - 2*H^2*D^3 + 3*H^3*D + 7*H^2*D^2 + 3*H*D^3 - 2*H*D^2 - D^3)
def a2 (H D : ℝ) : ℝ := H^3*D^4 + 2*H^2*D^5 + H*D^6 - 2*H*D^5 - D^6 + H^3*D^2 + 2*H^2*D^3 + H*D^4 - 2*H*D^3 - 2*D^4
def b2 (H D : ℝ) : ℝ := -(-H^4*D^2 - 2*H^3*D^3 - H^2*D^4 + H^3*D^2 + 4*H^2*D^3 + 2*H*D^4 - 2*H*D^3 - D^4 + H^3 + 2*H^2*D + H*D^2 - H^2 - 3*H*D - D^2 + D)
/-- the number `Θ` of (8.7), with `T = H + D` -/
def Th (H D : ℝ) : ℝ := H * (H + D) ^ 2 - 2 * H * D - D ^ 2

theorem linear_in_s (H D s : ℝ) : E1 H D s = a1 H D * s - b1 H D ∧ E2 H D s = a2 H D * s - b2 H D ∧ a1 H D = D ^ 4 * ((H + D) ^ 2 + H + 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [E1, E2, a1, a2, b1, b2] <;> ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **The identities (8.14).** -/
theorem identities (H D : ℝ) : a2 H D * b1 H D - a1 H D * b2 H D = D ^ 2 * F5 (H - 1) D ∧
    c2 H D * b1 H D ^ 2 - c1 H D * a1 H D * b1 H D - c0 H D * a1 H D ^ 2 = D ^ 3 * Th H D * F6 (H - 1) D := by
  constructor
  · simp only [F5, N5, List.map_cons, List.map_nil, evL, evZ, a1, a2, b1, b2]; push_cast; ring
  · simp only [F6, N6, List.map_cons, List.map_nil, evL, evZ, a1, b1, c0, c1, c2, Th]; push_cast; ring

/-- **The system `e₁ = e₂ = e₃ = 0`** is equivalent to `s = b₁/a₁` and `Φ = Ψ = 0`. -/
theorem system_iff {H D : ℝ} (hH : 1 < H) (hD : 0 < D) (hT : 0 < Th H D) (s : ℝ) : 0 < a1 H D ∧
    ((E1 H D s = 0 ∧ E2 H D s = 0 ∧ E3 H D s = 0) ↔ s = b1 H D / a1 H D ∧ F5 (H - 1) D = 0 ∧ F6 (H - 1) D = 0) := by
  obtain ⟨l1, l2, l3⟩ := linear_in_s H D s
  obtain ⟨i1, i2⟩ := identities H D
  have ha : 0 < a1 H D := by rw [l3]; positivity
  refine ⟨ha, ?_⟩
  have hs : E1 H D s = 0 ↔ s = b1 H D / a1 H D := by rw [l1, eq_div_iff ha.ne', sub_eq_zero, mul_comm]
  rw [← hs]
  refine and_congr_right fun h => ?_
  have e : a1 H D * s = b1 H D := by linarith
  have k2 : a1 H D * E2 H D s = D ^ 2 * F5 (H - 1) D := by rw [← i1, l2, ← e]; ring
  have k3 : a1 H D ^ 2 * E3 H D s = D ^ 3 * Th H D * F6 (H - 1) D := by rw [← i2, E3, ← e]; ring
  have m2 : E2 H D s = 0 ↔ F5 (H - 1) D = 0 := by
    constructor <;> intro z
    · rw [z, mul_zero] at k2; exact (mul_eq_zero.1 k2.symm).resolve_left (by positivity)
    · rw [z, mul_zero] at k2; exact (mul_eq_zero.1 k2).resolve_left ha.ne'
  have m3 : E3 H D s = 0 ↔ F6 (H - 1) D = 0 := by
    constructor <;> intro z
    · rw [z, mul_zero] at k3; exact (mul_eq_zero.1 k3.symm).resolve_left (by positivity)
    · rw [z, mul_zero] at k3; exact (mul_eq_zero.1 k3).resolve_left (by positivity)
  rw [m2, m3]

/-- the value of a row at a rational number -/
def evQ : List ℤ → ℚ → ℚ
  | [], _ => 0
  | a :: l, t => a + t * evQ l t

/-- the check of a block: the rows from the number `i` on, and the separators in their order -/
def block (N : List (List ℤ)) : ℕ → List ℚ → Prop
  | _, [] => True
  | i, r :: l => 0 < evQ (N.getD i []) r ∧ evQ (N.getD (i + 1) []) r < 0 ∧ block N (i + 1) l

end

/-- **The separators** in the proof of Lemma 8.3: at each separator the first row of its pair is positive and the second one is negative. -/
theorem separators : block N6 5 [1/8, 1/4, 1/3, 1/2, 1, 2] ∧ block M5 2 [3, 2, 7/4, 3/2, 7/5, 4/3, 5/4, 11/9] ∧
    block M6 0 [5/7, 3/4, 4/5, 6/7, 1, 10/9, 6/5, 4/3, 7/5, 3/2, 5/3, 7/4, 9/5, 15/8, 2] := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [block, N6, M5, M6, evQ, List.getD]

/-- the number `g` of Table 8.2 -/
noncomputable def gT (H D s : ℝ) : ℝ := H * (1 + s) + D * s
/-- the number `κ₁` of (8.8) -/
noncomputable def kap (H D s : ℝ) : ℝ := H - D ^ 2 * s
/-- the entry `a (Δ_i)₁ + b (Δ_i)₂` -/
noncomputable def entry (H D : ℝ) (i : ℕ) (a b : ℝ) : ℝ := a * (ck (H + D) D i).1 + b * (ck (H + D) D i).2

/-- **Table 8.2**, the five differences. -/
theorem table_differences (H D s : ℝ) (j : ℕ) :
    chi H D s ⬝ᵥ PZ (H + D) D (j + 1) - chi H D s ⬝ᵥ PZ (H + D) D j = entry H D j (kap H D s - (1 + s)) (kap H D s * (H + D) - D - gT H D s) ∧
    chi H D s ⬝ᵥ PZ (H + D) D j - chi H D s ⬝ᵥ PA (H + D) D j = entry H D j 1 (kap H D s) ∧
    chi H D s ⬝ᵥ PZ (H + D) D j - chi H D s ⬝ᵥ PA (H + D) D (j + 1) = entry H D j (1 + s) (gT H D s) ∧
    cw H ⬝ᵥ PA (H + D) D (j + 1) - cw H ⬝ᵥ PA (H + D) D j = entry H D j 1 H ∧
    cu H D s ⬝ᵥ PZ (H + D) D (j + 1) - cu H D s ⬝ᵥ PZ (H + D) D j = entry H D (j + 1) 1 (kap H D s) := by
  obtain ⟨a, b⟩ := sg_ck (H + D) D j
  obtain ⟨a', b'⟩ := sg_ck (H + D) D (j + 1)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [chi, cw, cu, PZ, PA, dotv, entry, kap, gT, a', b', a, b] <;> (try simp only [ck]) <;> ring

/-- **Table 8.2**, the inequalities `0 < a ≤ b` in each line. The hypotheses are the inequalities (8.9) that are needed; `Λ = H - 1 - s (D² + 1)`. -/
theorem table_coefficients {H D s : ℝ} (hH : 1 < H) (hD : 0 < D) (hs : 0 < s) (hL : 0 < H - 1 - s * (D ^ 2 + 1)) :
    (0 < kap H D s - (1 + s) ∧ kap H D s - (1 + s) ≤ kap H D s * (H + D) - D - gT H D s) ∧ (0 < (1 : ℝ) ∧ 1 ≤ kap H D s) ∧ (0 < 1 + s ∧ 1 + s ≤ gT H D s) ∧
      (0 < (1 : ℝ) ∧ 1 ≤ H) := by
  have h1 : 0 < kap H D s - (1 + s) := by rw [kap]; linarith
  have h2 : 0 < (kap H D s - (1 + s)) * (H + D - 1) := mul_pos h1 (by linarith)
  have h3 : 0 < (H - 1) * (1 + s) := mul_pos (by linarith) (by linarith)
  have h4 : 0 < D * s := mul_pos hD hs
  refine ⟨⟨h1, ?_⟩, ⟨one_pos, by linarith⟩, ⟨by linarith, ?_⟩, one_pos, hH.le⟩
  · have e : kap H D s * (H + D) - D - gT H D s - (kap H D s - (1 + s)) = (kap H D s - (1 + s)) * (H + D - 1) := by rw [gT]; ring
    linarith
  · rw [gT]; linarith

end CountingPolytopes.HubPrinted

#print axioms CountingPolytopes.HubPrinted.identities
#print axioms CountingPolytopes.HubPrinted.system_iff
#print axioms CountingPolytopes.HubPrinted.separators
#print axioms CountingPolytopes.HubPrinted.table_differences
#print axioms CountingPolytopes.HubPrinted.table_coefficients
