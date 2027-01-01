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
# Example 2.1 of the short counting paper (ex:twelve): two regular 12-gons and one new vertex
-/

namespace CountingPolytopes.ShortPaper.TwelveGons

open Real

/-- the point `a_s` of the unit circle at the angle `30° s` -/
noncomputable def a (s : Fin 12) : Fin 2 → ℝ := ![cos (π * (s : ℕ) / 6), sin (π * (s : ℕ) / 6)]

/-- the normal vector `(a_t, a_r)` of the facet `(t, r)` in `ℝ⁴ = ℝ² × ℝ²` -/
noncomputable def nor (c : Fin 12 × Fin 12) : Fin 4 → ℝ := ![a c.1 0, a c.1 1, a c.2 0, a c.2 1]

/-- the form of the facet `(t, r)`: `T(y, z) = 1 - a_t · y - a_r · z` -/
noncomputable def T (c : Fin 12 × Fin 12) (x : Fin 4 → ℝ) : ℝ := 1 - nor c ⬝ᵥ x

/-- the point `w = (a_0, a_0)` -/
noncomputable def w : Fin 4 → ℝ := ![1, 0, 1, 0]

/-- twice the cosines, in `ℤ[√3]` -/
def c2 : Fin 12 → ℤ√3 := ![⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-2, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩]

/-- twice the sines, in `ℤ[√3]` -/
def s2 : Fin 12 → ℤ√3 := ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨-2, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩]

/-- the embedding of `ℤ[√3]` in `ℝ` -/
noncomputable def ι : ℤ√3 →+* ℝ := Zsqrtd.toReal (by norm_num)

theorem ι_mk (p q : ℤ) : ι ⟨p, q⟩ = p + q * √3 := by simp [ι, Zsqrtd.toReal, Zsqrtd.lift]

theorem ι_inj : Function.Injective ι := Zsqrtd.toReal_injective (by norm_num) (by
  intro n h
  have h1 : n ≤ 1 := by nlinarith
  have h2 : -1 ≤ n := by nlinarith
  interval_cases n <;> omega)

theorem a_eq (s : Fin 12) : cos (π * (s : ℕ) / 6) = ι (c2 s) / 2 ∧ sin (π * (s : ℕ) / 6) = ι (s2 s) / 2 := by
  have h6 := cos_pi_div_six
  have s6 := sin_pi_div_six
  have h3 := cos_pi_div_three
  have s3 := sin_pi_div_three
  fin_cases s <;> simp only [c2, s2, ι_mk, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
  · simp
  · rw [show π * ((1 : ℕ) : ℝ) / 6 = π / 6 by push_cast; ring, h6, s6]; constructor <;> push_cast <;> ring
  · rw [show π * ((2 : ℕ) : ℝ) / 6 = π / 3 by push_cast; ring, h3, s3]; constructor <;> push_cast <;> ring
  · rw [show π * ((3 : ℕ) : ℝ) / 6 = π / 2 by push_cast; ring, cos_pi_div_two, sin_pi_div_two]; constructor <;> push_cast <;> ring
  · rw [show π * ((4 : ℕ) : ℝ) / 6 = π - π / 3 by push_cast; ring, cos_pi_sub, sin_pi_sub, h3, s3]; constructor <;> push_cast <;> ring
  · rw [show π * ((5 : ℕ) : ℝ) / 6 = π - π / 6 by push_cast; ring, cos_pi_sub, sin_pi_sub, h6, s6]; constructor <;> push_cast <;> ring
  · rw [show π * ((6 : ℕ) : ℝ) / 6 = π by push_cast; ring, cos_pi, sin_pi]; constructor <;> push_cast <;> ring
  · rw [show π * ((7 : ℕ) : ℝ) / 6 = π / 6 + π by push_cast; ring, cos_add_pi, sin_add_pi, h6, s6]; constructor <;> push_cast <;> ring
  · rw [show π * ((8 : ℕ) : ℝ) / 6 = π / 3 + π by push_cast; ring, cos_add_pi, sin_add_pi, h3, s3]; constructor <;> push_cast <;> ring
  · rw [show π * ((9 : ℕ) : ℝ) / 6 = π / 2 + π by push_cast; ring, cos_add_pi, sin_add_pi, cos_pi_div_two, sin_pi_div_two]; constructor <;> push_cast <;> ring
  · rw [show π * ((10 : ℕ) : ℝ) / 6 = 2 * π - π / 3 by push_cast; ring, cos_two_pi_sub, sin_two_pi_sub, h3, s3]; constructor <;> push_cast <;> ring
  · rw [show π * ((11 : ℕ) : ℝ) / 6 = 2 * π - π / 6 by push_cast; ring, cos_two_pi_sub, sin_two_pi_sub, h6, s6]; constructor <;> push_cast <;> ring

/-- twice the value of the form of a cell at `w` -/
def t2 (c : Fin 12 × Fin 12) : ℤ√3 := 2 - c2 c.1 - c2 c.2

theorem T_w (c : Fin 12 × Fin 12) : T c w = 1 - cos (π * (c.1 : ℕ) / 6) - cos (π * (c.2 : ℕ) / 6) := by
  simp [T, nor, w, a, dotProduct, Fin.sum_univ_four]; ring

theorem T_t2 (c : Fin 12 × Fin 12) : T c w = ι (t2 c) / 2 := by
  rw [T_w, (a_eq _).1, (a_eq _).1, t2, map_sub, map_sub, map_ofNat]; ring

/-- the test for a negative number of `ℤ[√3]` -/
def Neg (z : ℤ√3) : Prop := (z.re < 0 ∧ z.im ≤ 0) ∨ (z.re ≤ 0 ∧ z.im < 0) ∨ (0 ≤ z.re ∧ z.im < 0 ∧ z.re ^ 2 < 3 * z.im ^ 2) ∨ (z.re < 0 ∧ 0 ≤ z.im ∧ 3 * z.im ^ 2 < z.re ^ 2)

instance (z : ℤ√3) : Decidable (Neg z) := by unfold Neg; infer_instance

theorem neg_of (z : ℤ√3) (h : Neg z) : ι z < 0 := by
  obtain ⟨p, q⟩ := z
  rw [ι_mk]
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h0 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h4⟩ | ⟨h1, h2, h4⟩
  · have h1' : (p : ℝ) < 0 := by exact_mod_cast h1
    have h2' : (q : ℝ) ≤ 0 := by exact_mod_cast h2
    nlinarith
  · have h1' : (p : ℝ) ≤ 0 := by exact_mod_cast h1
    have h2' : (q : ℝ) < 0 := by exact_mod_cast h2
    nlinarith
  · have h1' : (0 : ℝ) ≤ p := by exact_mod_cast h1
    have h2' : (q : ℝ) < 0 := by exact_mod_cast h2
    have h4' : (p : ℝ) ^ 2 < 3 * (q : ℝ) ^ 2 := by exact_mod_cast h4
    have : (p : ℝ) < -q * √3 := lt_of_pow_lt_pow_left₀ 2 (by nlinarith) (by rw [mul_pow, h3]; linarith)
    linarith
  · have h1' : (p : ℝ) < 0 := by exact_mod_cast h1
    have h2' : (0 : ℝ) ≤ q := by exact_mod_cast h2
    have h4' : 3 * (q : ℝ) ^ 2 < (p : ℝ) ^ 2 := by exact_mod_cast h4
    have : (q : ℝ) * √3 < -p := lt_of_pow_lt_pow_left₀ 2 (by linarith) (by rw [mul_pow, h3]; linarith)
    linarith

theorem tri : ∀ c, Neg (t2 c) ∨ t2 c = 0 ∨ Neg (-t2 c) := by decide +kernel

theorem neg_iff (c) : T c w < 0 ↔ Neg (t2 c) := by
  rw [T_t2]
  constructor
  · intro h
    rcases tri c with h1 | h1 | h1
    · exact h1
    · rw [h1, map_zero] at h; norm_num at h
    · have := neg_of _ h1; rw [map_neg] at this; linarith
  · intro h; have := neg_of _ h; linarith

theorem zero_iff (c) : T c w = 0 ↔ t2 c = 0 := by
  rw [T_t2, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact ι_inj (h.trans (map_zero ι).symm)
    · norm_num at h
  · intro h; left; rw [h, map_zero]

theorem pos_iff (c) : 0 < T c w ↔ Neg (-t2 c) := by
  constructor
  · intro h
    rcases tri c with h1 | h1 | h1
    · exact absurd ((neg_iff c).mpr h1) (not_lt.mpr h.le)
    · exact absurd ((zero_iff c).mpr h1) h.ne'
    · exact h1
  · intro h; rw [T_t2]; have := neg_of _ h; rw [map_neg] at this; linarith

/-- the eight cells `(3,0), (-3,0), (0,3), (0,-3), (2,2), (2,-2), (-2,2), (-2,-2)` -/
def z : Fin 8 → Fin 12 × Fin 12 := ![(3, 0), (-3, 0), (0, 3), (0, -3), (2, 2), (2, -2), (-2, 2), (-2, -2)]

/-- twice the normal vectors, in `ℤ[√3]` -/
def nz (c : Fin 12 × Fin 12) : Fin 4 → ℤ√3 := ![c2 c.1, s2 c.1, c2 c.2, s2 c.2]

theorem nz_eq (c) (i : Fin 4) : ι (nz c i) = 2 * nor c i := by
  have h1 := a_eq c.1
  have h2 := a_eq c.2
  fin_cases i <;> simp [nz, nor, a, h1.1, h1.2, h2.1, h2.2] <;> ring

/-- the four cells `c 0, ..., c 3` determine the point `w`: no other point is on the four hyperplanes -/
def Determines (c : Fin 4 → Fin 12 × Fin 12) : Prop := ∀ x, (∀ i, T (c i) x = 0) → x = w

/-- twice the matrix of the four normal vectors -/
def mz (c : Fin 4 → Fin 12 × Fin 12) : Matrix (Fin 4) (Fin 4) (ℤ√3) := fun i => nz (c i)

theorem determines_iff {c : Fin 4 → Fin 12 × Fin 12} (h0 : ∀ i, T (c i) w = 0) : Determines c ↔ (mz c).det ≠ 0 := by
  have hdet : (mz c).det ≠ 0 ↔ ((mz c).map ι).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, map_ne_zero_iff _ ι_inj]
  have hrow : ∀ i v, ((mz c).map ι).mulVec v i = 2 * (nor (c i) ⬝ᵥ v) := fun i v => by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, mz, nz_eq, Finset.mul_sum, mul_assoc]
  have hT : ∀ i v, T (c i) (w + v) = -(nor (c i) ⬝ᵥ v) := fun i v => by
    have := h0 i
    simp only [T, dotProduct_add] at this ⊢; linarith
  rw [hdet]
  constructor
  · intro h hd
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    refine hv (add_eq_left.mp (h (w + v) fun i => ?_))
    have := congrFun hv0 i
    rw [hrow] at this
    rw [hT]; simp only [Pi.zero_apply] at this; linarith
  · intro hd x hx
    have : x - w = 0 := Matrix.eq_zero_of_mulVec_eq_zero hd (funext fun i => by
      have h1 := hT i (x - w)
      rw [add_sub_cancel, hx i] at h1
      rw [hrow, Pi.zero_apply]; linarith)
    exact sub_eq_zero.mp this

/-- the neighbours of a cell: `(t+1, r)`, `(t-1, r)`, `(t, r+1)`, `(t, r-1)` -/
def nb (c : Fin 12 × Fin 12) : Fin 4 → Fin 12 × Fin 12 := ![(c.1 + 1, c.2), (c.1 - 1, c.2), (c.1, c.2 + 1), (c.1, c.2 - 1)]

open Classical in
/-- **Example 2.1 of the short paper.** Two regular 12-gons with the facets `(t, r)`, `t, r` modulo 12, of their direct sum on the hyperplanes `T_(t,r)(y, z) = 1 - a_t·y - a_r·z = 0`, and `w = (a_0, a_0)`.
1. `T_(t,r)(w) = 1 - cos 30°t - cos 30°r`.
2. There are 144 cells. The form is 0 at `w` exactly for the eight cells `(±3, 0), (0, ±3), (±2, ±2)`, negative for 21 cells and positive for 115.
3. The hyperplanes of the cells `(±3, 0), (0, ±3)` meet in the point `w` only. Of the 70 sets of four among the eight cells exactly 61 determine `w`.
4. For each small `s > 0` and each `w'` that is close enough to `(1-s)w` (the distance depends on `s`) the forms are negative at `w'` exactly for the 21 cells, and positive for the 123 others.
5. The set `H` of the 21 cells has 20 sides, and `144 - 21 + 20 = 143`.
HAND PROOF. The cosines and sines of the multiples of 30° are half of numbers of `ℤ[√3]` (`a_eq`). So part 2 is a comparison of integers `p² , 3q²` for each cell. For part 3: four hyperplanes through `w` have only `w` in common if and only if the determinant of the normal vectors is not 0; the 70 determinants are
numbers of `ℤ[√3]`, and 9 of them are 0. For part 4: `T((1-s)w) = (1-s) T(w) + s`. This is `s > 0` at the eight cells, positive where `T(w) > 0`, and negative where `T(w) < 0` if `s < 1` is small. The forms are continuous. For part 5 count the pairs of a cell of `H` and a neighbour outside `H`.
FIDELITY. The printed numbers and formulas. A set of four of the eight cells is a sequence `i < j < k < l` of indices. In part 4 the word "close enough" is a neighbourhood of `(1-s)w`; the point `w'` in it may be in general position. NOT in this theorem: that the direct sum has these 144 facets and 24 vertices (this is
`CountingPolytopes.DirectSum.direct_sum` and `CountingPolytopes.SumPrinted.facet_even` of the release), and the fact that the hull with the new vertex `w'` has the old facets outside `H` and one facet for each side of `H` (this is `CountingPolytopes.ShortPaper.NewVertex.facets_sum`, for the same two polygons in the same position). "143 facets" is here only the count of part 5; the 143 facets and the 25 vertices of the polytope are in `CountingPolytopes.ShortPaper.TwelveGons.example_count`. -/
theorem example_twelve :
    (∀ c, T c w = 1 - cos (π * (c.1 : ℕ) / 6) - cos (π * (c.2 : ℕ) / 6)) ∧
    (Finset.univ : Finset (Fin 12 × Fin 12)).card = 144 ∧ ({c | T c w = 0} = Set.range z ∧ Function.Injective z) ∧
    (Finset.univ.filter fun c => T c w < 0).card = 21 ∧ (Finset.univ.filter fun c => 0 < T c w).card = 115 ∧
    Determines (fun i => z (Fin.castLE (by norm_num) i)) ∧
    (Finset.univ.filter fun q : Fin 8 × Fin 8 × Fin 8 × Fin 8 => q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2).card = 70 ∧
    (Finset.univ.filter fun q : Fin 8 × Fin 8 × Fin 8 × Fin 8 => (q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2) ∧ Determines ![z q.1, z q.2.1, z q.2.2.1, z q.2.2.2]).card = 61 ∧
    (∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s < s₀ → ∀ᶠ w' in nhds ((1 - s) • w), ∀ c, (T c w < 0 → T c w' < 0) ∧ (0 ≤ T c w → 0 < T c w')) ∧
    ((Finset.univ.filter fun e : (Fin 12 × Fin 12) × Fin 4 => T e.1 w < 0 ∧ ¬T (nb e.1 e.2) w < 0).card = 20 ∧ 144 - 21 + 20 = 143) := by
  have z0 : ∀ i, T (z i) w = 0 := fun i => (zero_iff _).mpr ((by decide +kernel : ∀ i, t2 (z i) = 0) i)
  refine ⟨T_w, by simp, ⟨?_, by decide +kernel⟩, ?_, ?_, ?_, by decide +kernel, ?_, ?_, ?_, by norm_num⟩
  · ext c
    rw [Set.mem_setOf_eq, zero_iff, Set.mem_range]
    exact (by decide +kernel : ∀ c, t2 c = 0 ↔ ∃ i, z i = c) c
  · rw [Finset.filter_congr fun c _ => neg_iff c]
    have : (Finset.univ.filter fun c => Neg (t2 c)).card = 21 := by decide +kernel
    convert this
  · rw [Finset.filter_congr fun c _ => pos_iff c]
    have : (Finset.univ.filter fun c => Neg (-t2 c)).card = 115 := by decide +kernel
    convert this
  · exact (determines_iff fun i => z0 _).mpr (by decide +kernel)
  · have hq : ∀ q : Fin 8 × Fin 8 × Fin 8 × Fin 8, Determines ![z q.1, z q.2.1, z q.2.2.1, z q.2.2.2] ↔ (mz ![z q.1, z q.2.1, z q.2.2.1, z q.2.2.2]).det ≠ 0 := fun q =>
      determines_iff fun i => by fin_cases i <;> exact z0 _
    rw [Finset.filter_congr fun q _ => and_congr_right fun _ => hq q]
    have : (Finset.univ.filter fun q : Fin 8 × Fin 8 × Fin 8 × Fin 8 => (q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2) ∧ (mz ![z q.1, z q.2.1, z q.2.2.1, z q.2.2.2]).det ≠ 0).card = 61 := by decide +kernel
    convert this
  · -- part 4
    have hT : ∀ c s, T c ((1 - s) • w) = (1 - s) * T c w + s := fun c s => by simp only [T, dotProduct_smul, smul_eq_mul]; ring
    have hcont : ∀ c, Continuous (T c) := fun c => by unfold T dotProduct; fun_prop
    have hs : ∀ c, ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∀ s : ℝ, 0 < s → s < e → T c w < 0 → T c ((1 - s) • w) < 0 := fun c => by
      by_cases h : T c w < 0
      · refine ⟨min 1 (-T c w / (1 - T c w)), lt_min one_pos (div_pos (by linarith) (by linarith)), min_le_left _ _, fun s h0 h1 _ => ?_⟩
        have h2 := (lt_div_iff₀ (by linarith)).mp (h1.trans_le (min_le_right _ _))
        rw [hT]; nlinarith
      · exact ⟨1, one_pos, le_rfl, fun s _ _ h' => absurd h' h⟩
    choose e he0 he1 he using hs
    refine ⟨Finset.univ.inf' Finset.univ_nonempty e, (Finset.lt_inf'_iff _).mpr fun c _ => he0 c, fun s h0 h1 => ?_⟩
    rw [Filter.eventually_all]
    intro c
    have h1c : s < e c := h1.trans_le (Finset.inf'_le _ (Finset.mem_univ c))
    refine Filter.Eventually.and ?_ ?_
    · by_cases h : T c w < 0
      · filter_upwards [(hcont c).continuousAt.eventually_lt continuousAt_const (he c s h0 h1c h)] with x hx _ using hx
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
    · by_cases h : 0 ≤ T c w
      · have h2 : 0 < T c ((1 - s) • w) := by rw [hT]; have := h1c.trans_le (he1 c); nlinarith
        filter_upwards [continuousAt_const.eventually_lt (hcont c).continuousAt h2] with x hx _ using hx
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
  · rw [Finset.filter_congr fun e _ => and_congr (neg_iff _) (not_congr (neg_iff _))]
    have : (Finset.univ.filter fun e : (Fin 12 × Fin 12) × Fin 4 => Neg (t2 e.1) ∧ ¬Neg (t2 (nb e.1 e.2))).card = 20 := by decide +kernel
    convert this

end CountingPolytopes.ShortPaper.TwelveGons
