/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CountingPolytopes.Remarks.TypeBounds
import CountingPolytopes.Remarks.LabelledTypes

/-!
# Hand proof and fidelity statement

"Projective uniqueness and the number of convex polytopes", Table 1.1 with its caption: the numbers of the table are constants in bounds.

=== HAND PROOF
Let d ≥ 4, let t(d,N) be the number of the types without labels of all d-polytopes with N vertices, and u(d,N) the number of those that are projectively unique.
Row 1. The theorem of Padrol, Philippe and Santos gives at least (N!)^(d-2-o(1)) labelled types. Each type has at most N! labellings. So t(d,N) ≥ N^((d-3-ε)N) for large N (`TypeBounds.larger_bound`).
Row 2. This is Theorem 1.1 (`TypeBounds.lower`).
Row 3. The theorem of Alon gives at most N^((d²+ε)N) labelled types. Each type has at least N!/N^d labelled types. So t(d,N) ≤ N^((d²-1+ε)N) for large N (`Labelled.types_upper`). The two files count with two definitions; the counts are equal, because both take the sets of the vertex sets of the faces (`labelled_eq`) and the classes of combinatorial equivalence (`types_eq`).
The table puts d = 4, …, 11 into d-3, d(⌊d/2⌋-1) and d²-1.

=== STATEMENTS AND FIDELITY
Reader verdicts:
- `CountingPolytopes.TableBounds.table_1_1_bounds`: SAME, Table 1.1 with its caption: All 24 numbers agree and stand as constants in the bounds; the first and the last row count all d-polytopes, the second row the projectively unique ones. The first and the last row assume the two theorems that the paper cites for them.
- `CountingPolytopes.TableBounds.bounds`: SAME, Table 1.1, the three formulas: The three bounds for each d >= 4, with the same two cited theorems for the first and the last row and none for the second.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
Printed (caption of Table 1.1): "Constants c in bounds N^((c±ε)N) for types without labels. The first two rows are lower bounds and the last one is an upper bound. The first row counts all d-polytopes; it is the bound of [PPS] for labelled types, divided by N!. The second row holds for the projectively unique types and, by Theorem 5.11, also for the simplicial ones. The last row is an upper bound for all d-polytopes; it follows from the theorem of Alon and Proposition 5.6." Rows: "d-3, from [PPS]"; "d(⌊d/2⌋-1), Theorem 1.1"; "d²-1, from [Al]".
* bounds : the three bounds for each d ≥ 4.
* table : the eight printed columns (d, row 1, row 2, row 3).
* table_1_1_bounds : for each printed column, each ε > 0 and all large N the three bounds with the printed numbers.
`typeNumber N d` is the number of the types without labels of all d-polytopes with N vertices, and `uniqueNumber N d` the number of those that are projectively unique.
Named hypotheses, as in the paper: row 1 has PadrolPhilippeSantos_Theorem_1_1 (Math. Ann. 389 (2024), Theorem 1.1), row 3 has Alon_Theorem_5_1 (Mathematika 33 (1986), Theorem 5.1), row 2 has none. Both are the statements of the repository. The two sources were not read again for this file.
-/

namespace CountingPolytopes.TableBounds

open UniquePolytopes.Remark13 (typeNumber uniqueNumber labelledNumber Alon_Theorem_5_1 PadrolPhilippeSantos_Theorem_1_1 Pol)

/-- the two counts of labelled types are equal -/
theorem labelled_eq (d N : ℕ) : Nat.card (Labelled.LabelledTypes d N fun _ => True) = labelledNumber N d := by
  rw [labelledNumber, ← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun S => ?_)
  constructor
  · rintro ⟨v, h1, -, rfl⟩; exact ⟨⟨v, h1⟩, rfl⟩
  · rintro ⟨p, rfl⟩; exact ⟨p.1, p.2, trivial, rfl⟩

/-- the two counts of types without labels are equal -/
theorem types_eq (d N : ℕ) : Nat.card (Labelled.Types d N fun _ => True) = typeNumber N d := by
  rw [typeNumber]
  refine Nat.card_congr (Quotient.congr (ra := Labelled.typeSetoid d N fun _ => True) (rb := UniquePolytopes.Remark13.typeSetoid N d)
    (Equiv.subtypeEquivRight fun v => and_iff_left trivial) fun a b => ?_)
  exact Iff.rfl

/-- **The three bounds** for each `d ≥ 4`. The first one uses the theorem of Padrol, Philippe and Santos, the third one the theorem of Alon, and the second one no published theorem. -/
theorem bounds (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    (PadrolPhilippeSantos_Theorem_1_1 → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) ^ (((d : ℝ) - 3 - ε) * N) ≤ typeNumber N d) ∧
    (∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ uniqueNumber N d) ∧
    (Alon_Theorem_5_1 → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (typeNumber N d : ℝ) ≤ (N : ℝ) ^ (((d : ℝ) ^ 2 - 1 + ε) * N)) := by
  refine ⟨fun pps => (TypeBounds.larger_bound pps).2.2.2 d hd ε hε, TypeBounds.lower d hd ε hε, fun alon => ?_⟩
  obtain ⟨N0, h⟩ := Labelled.types_upper d (fun η hη => by
    obtain ⟨N1, h1⟩ := alon d hd η hη
    exact ⟨N1, fun N hN => by rw [labelled_eq]; exact h1 N hN⟩) ε hε
  exact ⟨N0, fun N hN => by rw [← types_eq]; exact h N hN⟩

/-- **Table 1.1** as it is printed: the columns `(d, row 1, row 2, row 3)`. -/
def table : List (ℕ × ℕ × ℕ × ℕ) :=
  [(4, 1, 4, 15), (5, 2, 5, 24), (6, 3, 12, 35), (7, 4, 14, 48), (8, 5, 24, 63), (9, 6, 27, 80), (10, 7, 40, 99), (11, 8, 44, 120)]

/-- **Table 1.1 with its caption.** Let `(d, a, b, c)` be a column of the table and `ε > 0`. For all large `N` there are at least `N^((a - ε)N)` types of `d`-polytopes with `N`
vertices, at least `N^((b - ε)N)` types of projectively unique ones, and at most `N^((c + ε)N)` types of `d`-polytopes with `N` vertices. -/
theorem table_1_1_bounds : ∀ r ∈ table, ∀ ε : ℝ, 0 < ε →
    (PadrolPhilippeSantos_Theorem_1_1 → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) ^ (((r.2.1 : ℝ) - ε) * N) ≤ typeNumber N r.1) ∧
    (∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) ^ (((r.2.2.1 : ℝ) - ε) * N) ≤ uniqueNumber N r.1) ∧
    (Alon_Theorem_5_1 → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (typeNumber N r.1 : ℝ) ≤ (N : ℝ) ^ (((r.2.2.2 : ℝ) + ε) * N)) := by
  have num : ∀ r ∈ table, 4 ≤ r.1 ∧ r.1 = r.2.1 + 3 ∧ r.2.2.1 = r.1 * (r.1 / 2 - 1) ∧ r.1 ^ 2 = r.2.2.2 + 1 := by decide
  rintro ⟨d, a, b, c⟩ hr ε hε
  obtain ⟨h4, h1, h2, h3⟩ := num _ hr
  dsimp only at h4 h1 h2 h3 ⊢
  have e1 : (a : ℝ) = (d : ℝ) - 3 := by rw [h1]; push_cast; ring
  have e2 : (b : ℝ) = (d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) := by rw [h2, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have e3 : (c : ℝ) = (d : ℝ) ^ 2 - 1 := by
    have : (d : ℝ) ^ 2 = c + 1 := by exact_mod_cast h3
    linarith
  rw [e1, e2, e3]
  exact bounds d h4 ε hε

end CountingPolytopes.TableBounds
