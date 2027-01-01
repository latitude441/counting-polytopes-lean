/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Odd
public import Library.CapsAllDims.Pair

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 3: the cells as facets of the direct sum, and the printed classes (3.4)

=== HAND PROOF
Facets. By (3.2) the form of the cell `t` has the value `A(t_l - j)` at `v^l_j`. The number `A(s)` is `0` for `s = 0, 1` and positive for the other residues. So the form is at least `0` at all
vertices, and it is `0` exactly at `v^l_{t_l}` and `v^l_{t_l - 1}`, and for odd `d` at `a_σ`. These `2k` vectors are independent: let a combination be `0`. In the plane `l` it is
`c a_{t+1/2} + c' a_{t-1/2} = 0`, and the two vectors have the angle `θ` between them with `0 < θ < π`, so `c = c' = 0`. For odd `d` the vectors `v^l_j` have `u = 0` and `a_σ` has `u ≠ 0`. So the
vertices on the hyperplane of the cell span a space of dimension `d` in the space of dimension `d + 1`. All vertices are on one side. So the cell gives a facet.
Classes. The cell `(a, b')` relative to a centre of class `b` has the class `b + a - 3b'`. For the eight families this gives the `22` and the `30` classes of the two lists. If the class of `(t, r)`
is `b + a - 3b'`, then `(t, r)` is the cell `(a, b')` relative to the cap with `j = r - b'` of this family. So a pair is in a hole (in a rim) exactly if its class is in the first (second) list. The
numbers from `-3` to `51` are different modulo `n ≥ 55`. For fixed `t` the map `r ↦ t - 3r` is a bijection, because `3` is a unit, and for fixed `r` the map `t ↦ t - 3r` is a bijection. So each row and
each column has exactly `30` rim pairs.

=== FIDELITY
Printed text (Section 3.1): "So T_{t,sigma} is 0 exactly at the vertices v^l_{t_l-1}, v^l_{t_l} of the k polygons and at a_sigma. These d vectors are independent. So each cell gives a facet of the direct sum of
the k polygons and, for delta=1, of the segment with the ends a_+-." Lean: `facet_even` and `facet_odd`. The statement is on the vectors: the form of the cell is at least 0 at all vertex vectors of the direct
sum, it is 0 exactly at the printed ones, and these are independent; their number is `d` and the space has dimension `d + 1` (`2k + 1` and `2k + 2`). The word "facet" is read as this. For odd `d` the
library uses the coordinates `((y; h - u), 2u)`; `ap false` and `ap true` are `a_+` and a positive multiple of `a_-`, and the sign `+` is `false`.
Printed text (Section 3.2): "the cells in the holes of these 8n caps have the classes H={0,1,5,6,10,11,15,18,20,23,25,28,32,34,35,36,38,42,44,45,46,48}, and those in the rims have the classes
B={-3,-2,-1,2,3,4,7,8,9,12,13,14,16,17,19,21,22,24,26,27,29,31,33,37,39,41,43,47,49,51}. [...] The number of the pairs of a cap family and a cell of its hole is 22=|H|. [...] So the holes of different caps are
disjoint. The sets H and B are disjoint, and |B|=30. [...] each row and each column of (Z/n)^2 contains exactly 30 rim pairs. (3.4)" Lean: `holeClasses`, `rimClasses` are the printed lists; `class_sets` has their
lengths and that they are disjoint, also modulo `n`; `hole_iff` and `rim_iff` say that a pair is in a hole (a rim) of one of the caps exactly if its class is in the list; `holes_disjoint` says that the holes of
different caps are disjoint; `thirty` is (3.4), for `n ≥ 55` and `3` a unit modulo `n`.
Reader verdicts:
- `CountingPolytopes.SumPrinted.facet_even`: SAME, Section 3.1, cells are facets, even d: Form >= 0 at the polygon vertices, zero at exactly the printed 2k ones, these independent, dimension 2k+1; also for n>=7. The word "facet" itself is not in the Lean text.
- `CountingPolytopes.SumPrinted.facet_odd`: SAME, Section 3.1, cells are facets, odd d: As `SumPrinted.facet_even` with the two apexes: the form is zero at a_sigma, positive at the other apex, and the d zero vectors are independent; coordinates (h-u, 2u).
- `CountingPolytopes.SumPrinted.thirty`: SAME, (3.4): Exactly 30 rim pairs in each row and in each column, n>=55 prime to 3.
- `CountingPolytopes.SumPrinted.class_sets`: SAME, Section 3.2, the class sets H and B: Sizes 22 and 30, disjoint and distinct mod n, hole cells add to 22; the two lists equal the printed ones.
- `CountingPolytopes.SumPrinted.holes_disjoint`: SAME, Section 3.2, holes of different caps are disjoint: All 8n caps; holes are the lists of Lemma 3.1.
- `CountingPolytopes.SumPrinted.hole_iff`: SAME, Section 3.2, classes of the holes: Hole cells are exactly the cells with class in H; holes are the lists of Lemma 3.1.
- `CountingPolytopes.SumPrinted.rim_iff`: SAME, Section 3.2, classes of the rims: Rim cells are exactly the cells with class in B; rims are the lists of Lemma 3.1.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/

open Module PT4.Cap PT4.Dim

namespace CountingPolytopes.SumPrinted

variable {n : ℕ} [NeZero n]

/-- the place `t_l` for `false` and `t_l - 1` for `true` -/
def edge {k : ℕ} (t : Ce k n) (a : Fin k × Bool) : ZMod n := if a.2 then t a.1 - 1 else t a.1

theorem TT_edge {k : ℕ} (hn : 7 ≤ n) (t : Ce k n) (l : Fin k) (j : ZMod n) : 0 ≤ TT t (pv l j) ∧ (TT t (pv l j) = 0 ↔ j = t l ∨ j = t l - 1) := by
  rw [TT_pv]
  obtain ⟨h1, h2⟩ := Ker.A_sign hn (t l - j)
  refine ⟨h1, h2.trans (or_congr ?_ ?_)⟩
  · rw [sub_eq_zero, eq_comm]
  · constructor <;> intro h <;> linear_combination -h

theorem edge_angle (t : ZMod n) : Real.cos (ang (t - 1) + th n / 2) = Real.cos (ang t - th n / 2) ∧ Real.sin (ang (t - 1) + th n / 2) = Real.sin (ang t - th n / 2) := by
  obtain ⟨m, hm⟩ := Ker.ang_add t (-1)
  have e : t - 1 = t + ((-1 : ℤ) : ZMod n) := by push_cast; ring
  have a : ang (t - 1) + th n / 2 = ang t - th n / 2 + m * (2 * Real.pi) := by rw [e, hm]; push_cast; ring
  rw [a, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

theorem edge_independent {k : ℕ} (hn : 7 ≤ n) (t : Ce k n) : LinearIndependent ℝ fun a : Fin k × Bool => (pv a.1 (edge t a) : Sp k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ l, c (l, false) = 0 ∧ c (l, true) = 0 := by
    intro l
    have e := congrArg (fun y : Sp k => y.1 l) hc
    simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, Prod.fst_zero, Pi.zero_apply, Fintype.sum_prod_type, Fintype.sum_bool] at e
    rw [Finset.sum_eq_single l] at e
    · have g0 := edge_angle (t l)
      have e0 : c (l, true) * Real.cos (ang (t l) - th n / 2) + c (l, false) * Real.cos (ang (t l) + th n / 2) = 0 := by
        rw [← g0.1]; simpa [pv, edge] using congrFun e 0
      have e1 : c (l, true) * Real.sin (ang (t l) - th n / 2) + c (l, false) * Real.sin (ang (t l) + th n / 2) = 0 := by
        rw [← g0.2]; simpa [pv, edge] using congrFun e 1
      have hs : 0 < Real.sin (th n) := Ker.sin_th (by omega)
      have d1 : c (l, true) * Real.sin (th n) = 0 := by
        have : Real.sin (th n) = Real.sin ((ang (t l) + th n / 2) - (ang (t l) - th n / 2)) := by congr 1; ring
        rw [this, Real.sin_sub]
        linear_combination Real.sin (ang (t l) + th n / 2) * e0 - Real.cos (ang (t l) + th n / 2) * e1
      have d2 : c (l, false) * Real.sin (th n) = 0 := by
        have : Real.sin (th n) = Real.sin ((ang (t l) + th n / 2) - (ang (t l) - th n / 2)) := by congr 1; ring
        rw [this, Real.sin_sub]
        linear_combination Real.cos (ang (t l) - th n / 2) * e1 - Real.sin (ang (t l) - th n / 2) * e0
      exact ⟨(mul_eq_zero.1 d2).resolve_right hs.ne', (mul_eq_zero.1 d1).resolve_right hs.ne'⟩
    · intro i _ hi
      simp [pv, Pi.single_eq_of_ne (Ne.symm hi)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rintro ⟨l, b⟩
  cases b
  · exact (key l).1
  · exact (key l).2

/-- **Section 3.1, even `d = 2k`**: each cell gives a facet of the direct sum of the `k` polygons. -/
theorem facet_even {k : ℕ} (hn : 7 ≤ n) (t : Ce k n) : finrank ℝ (Sp k) = 2 * k + 1 ∧ (∀ l j, 0 ≤ TT t (pv l j) ∧ (TT t (pv l j) = 0 ↔ j = t l ∨ j = t l - 1)) ∧
    LinearIndependent ℝ (fun a : Fin k × Bool => (pv a.1 (edge t a) : Sp k)) ∧ Fintype.card (Fin k × Bool) = 2 * k := by
  refine ⟨finrank_Sp k, TT_edge hn t, edge_independent hn t, ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- **Section 3.1, odd `d = 2k + 1`**: each cell with a sign gives a facet of the direct sum of the `k` polygons and the segment. The vertex vectors are `(pv l j, 0)` and the two ends `ap b`. -/
theorem facet_odd {m : ℕ} (hn : 7 ≤ n) (t : Ce (m + 1) n) (b : Bool) : finrank ℝ (Sp (m + 1) × ℝ) = 2 * (m + 1) + 1 + 1 ∧
    (∀ l j, 0 ≤ TO (t, b) (pv l j, 0) ∧ (TO (t, b) (pv l j, 0) = 0 ↔ j = t l ∨ j = t l - 1)) ∧ (∀ b', 0 ≤ TO (t, b) (ap (m + 1) b') ∧ (TO (t, b) (ap (m + 1) b') = 0 ↔ b' = b)) ∧
    LinearIndependent ℝ (fun a : Option (Fin (m + 1) × Bool) => (a.elim (ap (m + 1) b) fun a => (pv a.1 (edge t a), 0) : Sp (m + 1) × ℝ)) ∧
    Fintype.card (Option (Fin (m + 1) × Bool)) = 2 * (m + 1) + 1 := by
  refine ⟨End.finrank_SpO _, fun l j => ?_, fun b' => ?_, ?_, ?_⟩
  · rw [End.TO_zero]; exact TT_edge hn t l j
  · obtain ⟨h1, h2, h3, h4⟩ := End.TO_ap (m := m) t
    cases b <;> cases b' <;> simp [h1, h2, h3, h4]
  · rw [linearIndependent_option]
    refine ⟨?_, ?_⟩
    · exact (edge_independent hn t).map' (LinearMap.inl ℝ (Sp (m + 1)) ℝ) (LinearMap.ker_eq_bot.2 LinearMap.inl_injective)
    · intro hm
      have le : Submodule.span ℝ (Set.range ((fun a : Option (Fin (m + 1) × Bool) => (a.elim (ap (m + 1) b) fun a => (pv a.1 (edge t a), 0) : Sp (m + 1) × ℝ)) ∘ some)) ≤
          LinearMap.ker (LinearMap.snd ℝ (Sp (m + 1)) ℝ) := by
        rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; rfl
      have := le hm
      rw [LinearMap.mem_ker] at this
      cases b <;> simp [ap] at this
  · rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- the printed set `𝖧` -/
def holeClasses : List ℤ := [0, 1, 5, 6, 10, 11, 15, 18, 20, 23, 25, 28, 32, 34, 35, 36, 38, 42, 44, 45, 46, 48]
/-- the printed set `𝖡` -/
def rimClasses : List ℤ := [-3, -2, -1, 2, 3, 4, 7, 8, 9, 12, 13, 14, 16, 17, 19, 21, 22, 24, 26, 27, 29, 31, 33, 37, 39, 41, 43, 47, 49, 51]

/-- the classes of the cells of a list relative to a centre of class `b` -/
def classes (b : ℕ) (l : List (ℤ × ℤ)) : List ℤ := l.map fun e => b + e.1 - 3 * e.2

omit [NeZero n] in
theorem cls_iff {k : Kind} {b : ℕ} {l : List (ℤ × ℤ)} (s : Cl n) : (∃ j : ZMod n, ∃ e ∈ l, s = shift (3 * j + (b : ZMod n), j) e) ↔ ∃ c ∈ classes b l, s.1 - 3 * s.2 = (c : ZMod n) := by
  constructor
  · rintro ⟨j, e, he, rfl⟩
    exact ⟨_, List.mem_map.2 ⟨e, he, rfl⟩, by simp only [shift]; push_cast; ring⟩
  · rintro ⟨c, hc, e⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    refine ⟨s.2 - a.2, a, ha, Prod.ext ?_ ?_⟩
    · simp only [shift]; push_cast at e; linear_combination e
    · simp only [shift]; ring

theorem lists : (∀ c, c ∈ holeClasses ↔ ∃ i : Fin 8, c ∈ classes (fam i).2 (fam i).1.hole) ∧ ∀ c, c ∈ rimClasses ↔ ∃ i : Fin 8, c ∈ classes (fam i).2 (fam i).1.bd := by
  constructor
  · intro c
    constructor
    · have h : ∀ c ∈ holeClasses, ∃ i : Fin 8, c ∈ classes (fam i).2 (fam i).1.hole := by decide
      exact h c
    · have h : ∀ i : Fin 8, ∀ c ∈ classes (fam i).2 (fam i).1.hole, c ∈ holeClasses := by decide
      rintro ⟨i, hi⟩; exact h i c hi
  · intro c
    constructor
    · have h : ∀ c ∈ rimClasses, ∃ i : Fin 8, c ∈ classes (fam i).2 (fam i).1.bd := by decide
      exact h c
    · have h : ∀ i : Fin 8, ∀ c ∈ classes (fam i).2 (fam i).1.bd, c ∈ rimClasses := by decide
      rintro ⟨i, hi⟩; exact h i c hi

omit [NeZero n] in
/-- **The holes**: a pair `(t, r)` is in the hole of one of the `8n` caps exactly if its class `t - 3r` is in the printed set `𝖧`. -/
theorem hole_iff (s : Cl n) : (∃ a : Fin 8 × ZMod n, InHole (fam a.1).1 (fce a) s) ↔ ∃ c ∈ holeClasses, s.1 - 3 * s.2 = (c : ZMod n) := by
  have h := fun i : Fin 8 => cls_iff (k := (fam i).1) (b := (fam i).2) (l := (fam i).1.hole) s
  constructor
  · rintro ⟨⟨i, j⟩, hs⟩
    obtain ⟨c, hc, e⟩ := (h i).1 ⟨j, hs⟩
    exact ⟨c, (lists.1 c).2 ⟨i, hc⟩, e⟩
  · rintro ⟨c, hc, e⟩
    obtain ⟨i, hi⟩ := (lists.1 c).1 hc
    obtain ⟨j, hs⟩ := (h i).2 ⟨c, hi, e⟩
    exact ⟨(i, j), hs⟩

omit [NeZero n] in
/-- **The rims**: `(t, r)` is a rim pair exactly if its class is in the printed set `𝖡`. -/
theorem rim_iff (s : Cl n) : FB s ↔ ∃ c ∈ rimClasses, s.1 - 3 * s.2 = (c : ZMod n) := by
  have h := fun i : Fin 8 => cls_iff (k := (fam i).1) (b := (fam i).2) (l := (fam i).1.bd) s
  constructor
  · rintro ⟨⟨i, j⟩, hs⟩
    obtain ⟨c, hc, e⟩ := (h i).1 ⟨j, hs⟩
    exact ⟨c, (lists.2 c).2 ⟨i, hc⟩, e⟩
  · rintro ⟨c, hc, e⟩
    obtain ⟨i, hi⟩ := (lists.2 c).1 hc
    obtain ⟨j, hs⟩ := (h i).2 ⟨c, hi, e⟩
    exact ⟨(i, j), hs⟩

omit [NeZero n] in
/-- integers from `-3` to `51` that are equal modulo `n ≥ 55` are equal -/
theorem int_eq (hn : 55 ≤ n) {c c' : ℤ} (h1 : -3 ≤ c ∧ c ≤ 51) (h2 : -3 ≤ c' ∧ c' ≤ 51) (e : (c : ZMod n) = (c' : ZMod n)) : c = c' := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
  have := Int.eq_zero_of_abs_lt_dvd e (by rw [abs_lt]; constructor <;> omega)
  omega

theorem bounds : (∀ c ∈ holeClasses, -3 ≤ c ∧ c ≤ 51) ∧ ∀ c ∈ rimClasses, -3 ≤ c ∧ c ≤ 51 := by decide

omit [NeZero n] in
/-- **The two sets**: `22` and `30` elements, disjoint, also modulo `n ≥ 55`; and `22` is the number of the pairs of a family and a cell of its hole. -/
theorem class_sets (hn : 55 ≤ n) : holeClasses.length = 22 ∧ holeClasses.Nodup ∧ rimClasses.length = 30 ∧ rimClasses.Nodup ∧ (∑ i : Fin 8, (fam i).1.hole.length) = 22 ∧
    (∀ c ∈ holeClasses, ∀ c' ∈ rimClasses, (c : ZMod n) ≠ (c' : ZMod n)) ∧ (holeClasses.map fun c : ℤ => (c : ZMod n)).Nodup ∧ (rimClasses.map fun c : ℤ => (c : ZMod n)).Nodup := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun c hc c' hc' e => ?_, ?_, ?_⟩
  · have h : ∀ c ∈ holeClasses, c ∉ rimClasses := by decide
    exact h c hc (int_eq hn (bounds.1 c hc) (bounds.2 c' hc') e ▸ hc')
  · exact List.Nodup.map_on (fun c hc c' hc' e => int_eq hn (bounds.1 c hc) (bounds.1 c' hc') e) (by decide)
  · exact List.Nodup.map_on (fun c hc c' hc' e => int_eq hn (bounds.2 c hc) (bounds.2 c' hc') e) (by decide)

omit [NeZero n] in
/-- **The holes of different caps are disjoint.** -/
theorem holes_disjoint (hn : 55 ≤ n) {a a' : Fin 8 × ZMod n} {s : Cl n} (h : InHole (fam a.1).1 (fce a) s) (h' : InHole (fam a'.1).1 (fce a') s) : a = a' := by
  obtain ⟨i, j⟩ := a
  obtain ⟨i', j'⟩ := a'
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨e', he', k⟩ := h'
  have k1 := congrArg Prod.fst k
  have k2 := congrArg Prod.snd k
  simp only [shift, fce] at k1 k2
  have q : ((((fam i).2 + e.1 - 3 * e.2 : ℤ)) : ZMod n) = (((fam i').2 + e'.1 - 3 * e'.2 : ℤ) : ZMod n) := by push_cast; linear_combination k1 - 3 * k2
  have b : ∀ i : Fin 8, ∀ e ∈ (fam i).1.hole, -3 ≤ ((fam i).2 + e.1 - 3 * e.2 : ℤ) ∧ ((fam i).2 + e.1 - 3 * e.2 : ℤ) ≤ 51 := by decide
  have q' := int_eq hn (b i e he) (b i' e' he') q
  have u : ∀ i i' : Fin 8, ∀ e ∈ (fam i).1.hole, ∀ e' ∈ (fam i').1.hole, ((fam i).2 + e.1 - 3 * e.2 : ℤ) = (fam i').2 + e'.1 - 3 * e'.2 → i = i' ∧ e = e' := by decide
  obtain ⟨rfl, rfl⟩ := u i i' e he e' he' q'
  exact Prod.ext rfl (add_right_cancel k2)

omit [NeZero n] in
/-- **(3.4)**: each row and each column of `(ℤ/n)²` contains exactly `30` rim pairs. -/
theorem thirty (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) : (∀ t : ZMod n, {r : ZMod n | FB (t, r)}.ncard = 30) ∧ ∀ r : ZMod n, {t : ZMod n | FB (t, r)}.ncard = 30 := by
  obtain ⟨-, -, hl, -, -, -, -, hd⟩ := class_sets (n := n) hn
  have card : {c : ZMod n | ∃ c' ∈ rimClasses, c = ((c' : ℤ) : ZMod n)}.ncard = 30 := by
    have : {c : ZMod n | ∃ c' ∈ rimClasses, c = ((c' : ℤ) : ZMod n)} = ((rimClasses.map fun c : ℤ => (c : ZMod n)).toFinset : Set (ZMod n)) := by
      ext c; simp [eq_comm]
    rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup hd, List.length_map, hl]
  obtain ⟨v, hv⟩ := h3.exists_left_inv
  constructor
  · intro t
    rw [← card]
    refine Set.ncard_congr (fun r _ => t - 3 * r) (fun r hr => (rim_iff (t, r)).1 hr) (fun r r' _ _ e => ?_) fun c hc => ⟨v * (t - c), (rim_iff _).2 ?_, ?_⟩
    · have e' : 3 * r = 3 * r' := by linear_combination -e
      exact h3.mul_left_cancel e'
    · have : t - 3 * (v * (t - c)) = c := by linear_combination -(t - c) * hv
      show ∃ c' ∈ rimClasses, t - 3 * (v * (t - c)) = _
      rw [this]; exact hc
    · show t - 3 * (v * (t - c)) = c
      linear_combination -(t - c) * hv
  · intro r
    rw [← card]
    refine Set.ncard_congr (fun t _ => t - 3 * r) (fun t ht => (rim_iff (t, r)).1 ht) (fun t t' _ _ e => sub_left_injective e) fun c hc => ⟨c + 3 * r, (rim_iff _).2 ?_, by ring⟩
    show ∃ c' ∈ rimClasses, c + 3 * r - 3 * r = _
    rw [add_sub_cancel_right]; exact hc

end CountingPolytopes.SumPrinted

#print axioms CountingPolytopes.SumPrinted.facet_even
#print axioms CountingPolytopes.SumPrinted.facet_odd
#print axioms CountingPolytopes.SumPrinted.hole_iff
#print axioms CountingPolytopes.SumPrinted.rim_iff
#print axioms CountingPolytopes.SumPrinted.class_sets
#print axioms CountingPolytopes.SumPrinted.holes_disjoint
#print axioms CountingPolytopes.SumPrinted.thirty
