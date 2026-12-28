/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CountingPolytopes.Remarks.FromEight
import CountingPolytopes.Remarks.SimplexExcess

/-!
# Hand proof and fidelity statement

"Projective uniqueness and the number of convex polytopes", Section 7, "Dimensions four to seven", with display (7.2).

=== HAND PROOF
Let N = d + 1 + e. The product of two simplices of dimensions a and b has the dimension a + b and the excess ab (`product_excess`). The family with four parameters gives the excess ab + ac + cf in each dimension d ≥ a + b + c + f (`four_numbers`). A pyramid has the excess of its base (`pyramid_excess`). For N ≥ d + 17 use Theorem 1.2. If N < d + 17 and (d, N) is not in the list (7.2), then e ≤ 4, 6, 9, 12 for d = 4, 5, 6, 7. The excesses 4, 6, 9, 12 in the dimensions 4, 5, 6, 7 are the products for (2,2), (2,3), (3,3), (3,4). The other ones have the numbers (a,b,c,f) of Table 7.1 with a + b + c + f ≤ d, or they are pyramids.

=== STATEMENTS AND FIDELITY
Reader verdicts:
- `CountingPolytopes.DimsFourToSeven.four_to_seven`: SAME, Section 7, display (7.2): Existence for 4 <= d <= 7 and all N >= d+1 except the printed pairs.
- `CountingPolytopes.DimsFourToSeven.card_openPairs`: SAME, Section 7, display (7.2), the number 29: The list is the printed one, pair for pair, and it has 29 elements.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
Printed: "With Theorem 1.2 we get all N ≥ d+1 except the following 29 pairs (d,N), which our constructions do not reach: d=4: 10≤N≤20, d=5: 13≤N≤21, d=6: 17≤N≤22, d=7: 21≤N≤23."
* openPairs : the list (7.2) as a finite set of pairs (d, N).
* card_openPairs : it has 29 elements.
* four_to_seven : for 4 ≤ d ≤ 7 and each N ≥ d + 1 with (d, N) not in the list there is a projectively unique d-polytope with exactly N vertices.
Differences: that the constructions do not reach the 29 pairs is a remark on the text and is not stated. Nothing is claimed about the existence for these pairs.
-/

namespace CountingPolytopes.DimsFourToSeven

open SimplexExcess

/-- The list (7.2): the pairs `(d, N)` that the constructions do not reach. -/
def openPairs : Finset (ℕ × ℕ) :=
  {4} ×ˢ Finset.Icc 10 20 ∪ {5} ×ˢ Finset.Icc 13 21 ∪ {6} ×ˢ Finset.Icc 17 22 ∪ {7} ×ˢ Finset.Icc 21 23

/-- The list has 29 pairs. -/
theorem card_openPairs : openPairs.card = 29 := by decide

/-- the four numbers of Table 7.1, as an excess -/
theorem excess_four (a b c f d : ℕ) (hb : 1 ≤ b) (hf : 1 ≤ f) (hd : a + b + c + f ≤ d) : HasExcess d (a * b + a * c + c * f) :=
  FromEight.four_numbers a b c f d hb hf hd

/-- **Display (7.2).** For `4 ≤ d ≤ 7` and each `N ≥ d + 1` that is not in the list there is a projectively unique `d`-polytope with exactly `N` vertices. -/
theorem four_to_seven (d N : ℕ) (h4 : 4 ≤ d) (h7 : d ≤ 7) (hN : d + 1 ≤ N) (h : (d, N) ∉ openPairs) :
    ∃ v : Fin N → Fin d → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v := by
  rcases Nat.lt_or_ge N (d + 17) with hlt | hge
  swap
  · exact CountingPolytopes.thm_every d h4 N hge
  obtain ⟨e, rfl⟩ : ∃ e, N = d + 1 + e := ⟨N - (d + 1), by omega⟩
  show HasExcess d e
  have t0 : HasExcess d 0 := excess_four 0 1 0 1 d le_rfl le_rfl (by omega)
  have t1 : HasExcess d 1 := excess_four 0 1 1 1 d le_rfl le_rfl (by omega)
  have t2 : HasExcess d 2 := excess_four 0 1 1 2 d le_rfl (by omega) (by omega)
  have t3 : HasExcess d 3 := excess_four 1 1 1 1 d le_rfl le_rfl (by omega)
  have t5 : 5 ≤ d → HasExcess d 5 := fun k => excess_four 1 1 2 1 d le_rfl le_rfl (by omega)
  have t7 : 6 ≤ d → HasExcess d 7 := fun k => excess_four 1 1 2 2 d le_rfl (by omega) (by omega)
  have t8 : 6 ≤ d → HasExcess d 8 := fun k => excess_four 2 1 2 1 d le_rfl le_rfl (by omega)
  have t10 : 7 ≤ d → HasExcess d 10 := fun k => excess_four 1 1 3 2 d le_rfl (by omega) (by omega)
  have t11 : 7 ≤ d → HasExcess d 11 := fun k => excess_four 2 1 3 1 d le_rfl le_rfl (by omega)
  have p4 : HasExcess 4 4 := product_excess 2 2
  have p6 : HasExcess 5 6 := product_excess 2 3
  have p9 : HasExcess 6 9 := product_excess 3 3
  have p12 : HasExcess 7 12 := product_excess 3 4
  have p45 := pyramid_excess p4
  have p46 := pyramid_excess p45
  have p47 := pyramid_excess p46
  have p66 := pyramid_excess p6
  have p67 := pyramid_excess p66
  have p97 := pyramid_excess p9
  simp only [openPairs, Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc] at h
  interval_cases d
  · have : e ≤ 4 := by omega
    interval_cases e <;> assumption
  · have : e ≤ 6 := by omega
    have := t5 (by norm_num)
    interval_cases e <;> assumption
  · have : e ≤ 9 := by omega
    have := t5 (by norm_num); have := t7 (by norm_num); have := t8 (by norm_num)
    interval_cases e <;> assumption
  · have : e ≤ 12 := by omega
    have := t5 (by norm_num); have := t7 (by norm_num); have := t8 (by norm_num); have := t10 (by norm_num); have := t11 (by norm_num)
    interval_cases e <;> assumption

end CountingPolytopes.DimsFourToSeven
