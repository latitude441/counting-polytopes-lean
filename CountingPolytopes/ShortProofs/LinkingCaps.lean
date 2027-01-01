/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Link

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Lemma 5.3 of "Projective uniqueness and the number of convex polytopes": linking caps

=== HAND PROOF
Printed: Lemma 5.3. Let n ≥ 55 be odd and B₀(j) = 1 - cos(jθ). For a cell c let b_c = (y; u; h) with y_m = a_(c_m), u = (B₀(2) - B₀(1)) / 2 and h = k - (B₀(1) + B₀(2)) / 2. Then u > 0, h > 0, and
  T_(t,1)(b_c) = Σ B₀(t_m - c_m) - B₀(2),   T_(t,-1)(b_c) = Σ B₀(t_m - c_m) - B₀(1).      (1)
The hole of b_c contains (c, 1) and (c, -1). Each cell with T_(t,σ)(b_c) ≤ 0 has |t_m - c_m| ≤ 2 for all m. The forms T_t with t = c ± 2e_m have rank 2k, and so have the forms with t = c ± e_m. There are d cells with independent forms that are zero at b_c. If c ≠ c', then the vectors y of b_c and b_(c') are independent.

1. The formulas. The scalar product of a_(t_m) and a_(c_m) is 1 - B₀(t_m - c_m). This gives (1). B₀ is zero at 0 and increases strictly with the distance from 0 modulo n, and 0 < B₀(1) < B₀(2) < 1. So u > 0 and h > 0. At t = c both values in (1) are negative. If |t_m - c_m| > 2 for one m, then B₀(t_m - c_m) > B₀(2), and both values are positive. The value for the sign + is zero at t = c ± 2e_m, and the value for the sign - is zero at t = c ± e_m.

2. The ranks. In the plane m use the coordinates x_m in the direction a_(c_m) and z_m in the direction a quarter turn further. Then for j = 1, 2
  T_t = T_c + B₀(j) x_m ∓ sin(jθ) z_m   at t = c ± j e_m.
On the space T_c = 0 we have h = Σ x_m. There each pair of forms determines x_m and z_m, because B₀(j) and sin(jθ) are positive. So the 2k forms are independent on this space, and the rank is 2k for each of the two j.

3. The d cells. Take the cells (c ± 2e_m, 1) and (c + e_1, -1). These are 2k + 1 = d cells, and their forms are zero at b_c. The first 2k forms are independent already on the space u = 0. They are zero at the apex a_+, and the form of (c + e_1, -1) has the value 2 there. So all d forms are independent.

4. Two centres. If c ≠ c', then c_m ≠ c'_m for some m. The two unit vectors a_(c_m) and a_(c'_m) are different, and they are not opposite, because n is odd. So they are independent, and the two vectors y are independent.

=== STATEMENTS
* linking_caps_paper : the printed Lemma 5.3 for k ≥ 1 and odd n ≥ 55. `cap c` is the vector b_c in the coordinates ((y; h - u), 2u). So the first two inequalities are 2u > 0 and 2h > 0. `V n j` is B₀(j), and `valMinAbs` is the residue of smallest absolute value. The sign + is `false`, and the sign - is `true`. The conclusion has all parts of the lemma in the printed order: the inequalities, the formulas (1), the hole at (c, ±1), the bound |t_m - c_m| ≤ 2, the independence of the 2k forms for the step 2 and for the step 1, the zeros of the forms at b_c, the independence of the d forms, and the independence of the vectors y for c ≠ c'.
* link_caps_short : the form of the lemma that the count of the polytopes uses, for odd n ≥ 64. The `example` compares it with the library theorem `PT4.Dim.link_caps`: the statements are the same. There the caps are scaled by the positive factor 1 / B₀(2), the bound |t_m - c_m| ≤ 2 is replaced by the statement that the cap lies in the box of its centre with a half side of 150 k q, and the rank 2k is written as "the common kernel is a line".
-/

namespace Short.Link

open Module PT4.Dim PT4.Cap PT4.Dim.DLk

variable {k n : ℕ}

theorem plus_value (c t : Ce k n) :
    TT t (bc c).1 = (V n 2)⁻¹ * (sm c t - V n 2) := by
  rw [TT_apply]
  simp only [bc, sm, map_smul, smul_eq_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  ring

theorem minus_value (c t : Ce k n) :
    TO (t, true) (bc c) = (V n 2)⁻¹ * (sm c t - V n 1) := by
  rw [TO_true, plus_value]
  simp only [bc]
  ring

theorem minus_projection (t : Ce k n) (b : Sp k × ℝ) :
    TT t (b.1 + b.2 • ctrS k) = TO (t, true) b := by
  have ho : TT t (ctrS k) = 1 := by rw [TT_apply]; simp [ctrS]
  rw [map_add, map_smul, ho, smul_eq_mul, mul_one, TO_true]

section
variable [NeZero n]

theorem dot_cos (a b : ZMod n) :
    dt b (dv a) = Real.cos (ang (b - a)) := by
  obtain ⟨z, hz⟩ := PT4.Cap.Level.ang_sub b a
  simp only [dt_apply, dv, Matrix.cons_val_zero, Matrix.cons_val_one, hz,
    Real.cos_add_int_mul_two_pi, Real.cos_sub]

theorem centre_sum (c : Ce k n) : sm c c = 0 := by
  simp [sm, dot_cos, ang]

theorem shifted_sum (c : Ce k n) (m : Fin k) (j : ℤ) :
    sm c (cu c m j) = V n j := by
  unfold sm
  rw [Finset.sum_eq_single m (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ m) h)]
  · obtain ⟨z, hz⟩ := PT4.Cap.Level.ang_int j (j : ZMod n) rfl
    rw [cu, Function.update_self, dot_cos, add_sub_cancel_left, hz,
      Real.cos_add_int_mul_two_pi, V]
  · rw [cu, Function.update_of_ne hl, dot_cos, sub_self]
    simp [ang]

theorem first_levels (hn : 55 ≤ n) :
    0 < V n 1 ∧ V n 1 < V n 2 ∧ V n 2 < 1 ∧
    Real.sin (((1 : ℤ) : ℝ) * th n) ≠ 0 ∧ Real.sin (((2 : ℤ) : ℝ) * th n) ≠ 0 := by
  have h7 : 7 ≤ n := by omega
  obtain ⟨hp, hpq, _⟩ := level_pos h7
  unfold PT4.Cap.p at hp hpq
  unfold PT4.Cap.q at hpq
  have ht : 0 < th n := Ker.th_pos
  have h55 : 55 * th n ≤ 2 * Real.pi := by
    rw [← Ker.n_th (n := n)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) ht.le
  have hc : 0 < Real.cos (2 * th n) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  unfold V
  push_cast
  rw [one_mul]
  exact ⟨hp, by linarith, by linarith, (Ker.sin_th (n := n) (by omega)).ne',
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'⟩

theorem small_offset (hn : 7 ≤ n) (a b : ZMod n)
    (h : 1 - dt b (dv a) ≤ V n 2) : ∃ j : ℤ, |j| ≤ 2 ∧ b = a + (j : ZMod n) := by
  have hs : b - a = 0 ∨ b - a = 1 ∨ b - a = -1 ∨ b - a = 2 ∨ b - a = -2 := by
    by_contra he
    have hg := (level_M hn (b - a)).2.2.2 he
    unfold PT4.Cap.q PT4.Cap.M at hg
    rw [dot_cos, V] at h
    push_cast at h
    linarith
  suffices ∃ j : ℤ, |j| ≤ 2 ∧ b - a = (j : ZMod n) by
    obtain ⟨j, hj, he⟩ := this
    exact ⟨j, hj, by rw [← he, add_sub_cancel]⟩
  rcases hs with e | e | e | e | e
  · exact ⟨0, by norm_num, by simpa using e⟩
  · exact ⟨1, by norm_num, by simpa using e⟩
  · exact ⟨-1, by norm_num, by simpa using e⟩
  · exact ⟨2, by norm_num, by simpa using e⟩
  · exact ⟨-2, by norm_num, by simpa using e⟩

theorem localize (hk : 1 ≤ k) (hn : 55 ≤ n) {q : ℕ} (hq : 1 ≤ q)
    (hv : 0 < V n 2) (hu : V n 1 < V n 2) (c t : Ce k n) (b : Bool)
    (h : TO (t, b) (bc c) ≤ 0) : Bx q c t := by
  have hs : sm c t ≤ V n 2 := by
    by_contra! hgt
    cases b
    · rw [TO_false, plus_value] at h
      exact (not_lt_of_ge h) (mul_pos (inv_pos.mpr hv) (sub_pos.mpr hgt))
    · rw [minus_value] at h
      exact (not_lt_of_ge h) (mul_pos (inv_pos.mpr hv) (sub_pos.mpr (hu.trans hgt)))
  have offsets : ∀ l, ∃ j : ℤ, |j| ≤ 2 ∧ t l = c l + (j : ZMod n) := by
    intro l
    refine small_offset (by omega) (c l) (t l) ?_
    refine le_trans (Finset.single_le_sum (f := fun i => 1 - dt (t i) (dv (c i)))
      ?_ (Finset.mem_univ l)) hs
    intro i _
    rw [dot_cos]
    exact sub_nonneg.mpr (Real.cos_le_one _)
  choose j hj he using offsets
  have hprod : 1 ≤ k * q := Nat.succ_le_of_lt (Nat.mul_pos hk hq)
  have hprod' : (1 : ℤ) ≤ k * q := by exact_mod_cast hprod
  exact ⟨j, fun i => lt_of_le_of_lt (hj i) (by linarith), he⟩

end

noncomputable def tangential (a : ZMod n) (y : Fin 2 → ℝ) : ℝ :=
  Real.cos (ang a) * y 1 - Real.sin (ang a) * y 0

theorem even_level (n : ℕ) (j : ℤ) : V n (-j) = V n j := by
  unfold V
  rw [Int.cast_neg, neg_mul, Real.cos_neg]

theorem block_zero (a : ZMod n) (y : Fin 2 → ℝ)
    (hr : dt a y = 0) (hz : tangential a y = 0) : y = 0 := by
  rw [dt_apply] at hr
  unfold tangential at hz
  have h := Real.cos_sq_add_sin_sq (ang a)
  funext i
  fin_cases i
  · change y 0 = 0
    linear_combination Real.cos (ang a) * hr - Real.sin (ang a) * hz - y 0 * h
  · change y 1 = 0
    linear_combination Real.sin (ang a) * hr + Real.cos (ang a) * hz - y 1 * h

section
variable [NeZero n]

theorem rotated_form (c : Ce k n) (m : Fin k) (j : ℤ) (x : Sp k) :
    TT (cu c m j) x = TT c x + V n j * dt (c m) (x.1 m)
      - Real.sin (j * th n) * tangential (c m) (x.1 m) := by
  have hd : ∑ l, (dt (c l) (x.1 l) - dt (cu c m j l) (x.1 l)) =
      dt (c m) (x.1 m) - dt (c m + (j : ZMod n)) (x.1 m) := by
    rw [Finset.sum_eq_single m (fun l _ hl => by rw [cu, Function.update_of_ne hl, sub_self])
      (fun h => absurd (Finset.mem_univ m) h), cu, Function.update_self]
  rw [Finset.sum_sub_distrib] at hd
  calc
    _ = TT c x + (dt (c m) (x.1 m) - dt (c m + (j : ZMod n)) (x.1 m)) := by
      rw [TT_apply, TT_apply]
      linarith only [hd]
    _ = _ := by
      rw [dt_apply (c m + _), Ker.cos_add', Ker.sin_add', Real.cos_add, Real.sin_add,
        dt_apply (c m), V, tangential]
      ring

theorem restricted_kernel (c : Ce k n) (j : ℤ)
    (hv : V n j ≠ 0) (hs : Real.sin (j * th n) ≠ 0) (x : Sp k) (hc : TT c x = 0)
    (hp : ∀ m, TT (cu c m j) x = 0) (hm : ∀ m, TT (cu c m (-j)) x = 0) :
    x = 0 := by
  have hy : x.1 = 0 := by
    funext m
    have ep := hp m
    have em := hm m
    rw [rotated_form, hc, zero_add] at ep em
    rw [even_level, Int.cast_neg, neg_mul, Real.sin_neg] at em
    apply block_zero (c m) (x.1 m)
    · refine (mul_eq_zero.mp ?_).resolve_left hv
      linear_combination (ep + em) / 2
    · refine (mul_eq_zero.mp ?_).resolve_left hs
      linear_combination (em - ep) / 2
  refine Prod.ext hy ?_
  rw [TT_apply, hy] at hc
  simpa using hc

-- Subtract the unique multiple making the central form zero.
theorem level_kernel (c : Ce k n) (j : ℤ) (h2 : V n 2 ≠ 0)
    (hv : V n j ≠ 0) (hs : Real.sin (j * th n) ≠ 0)
    (w : Sp k) (hw : ∀ t : Ce k n, TT t w = (V n 2)⁻¹ * (sm c t - V n j))
    (x : Sp k) (hx : ∀ t : Ce k n, TT t w = 0 → TT t x = 0) :
    ∃ r : ℝ, x = r • w := by
  have hc : TT c w ≠ 0 := by
    rw [hw, centre_sum, zero_sub]
    exact mul_ne_zero (inv_ne_zero h2) (neg_ne_zero.mpr hv)
  let r := TT c x / TT c w
  have kill (m : Fin k) (a : ℤ) (ha : V n a = V n j) :
      TT (cu c m a) (x - r • w) = 0 := by
    have hz : TT (cu c m a) w = 0 := by rw [hw, shifted_sum, ha, sub_self, mul_zero]
    rw [map_sub, map_smul, hx _ hz, hz, smul_zero, sub_zero]
  refine ⟨r, sub_eq_zero.mp (restricted_kernel c j hv hs (x - r • w) ?_
    (fun m => kill m j rfl) (fun m => kill m (-j) (even_level n j)))⟩
  dsimp only [r]
  rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hc, sub_self]

-- One negative cell detects the remaining apex coordinate after projection.
theorem full_kernel (hk : 1 ≤ k) (c : Ce k n)
    (hp : ∀ x : Sp k, (∀ t : Ce k n, TO (t, false) (bc c) = 0 → TT t x = 0) →
      ∃ r : ℝ, x = r • (bc c).1)
    (x : Sp k × ℝ) (hx : ∀ s : Ce k n × Bool, TO s (bc c) = 0 → TO s x = 0) :
    ∃ r : ℝ, x = r • bc c := by
  obtain ⟨r, hr⟩ := hp x.1 fun t ht => by
    have e := hx (t, false) ht
    rwa [TO_false] at e
  have hn : TO (cu c ⟨0, hk⟩ 1, true) (bc c) = 0 := by
    rw [minus_value, shifted_sum, sub_self, mul_zero]
  have ex := hx _ hn
  rw [TO_true, hr, map_smul, smul_eq_mul] at ex
  rw [TO_true] at hn
  refine ⟨r, Prod.ext hr ?_⟩
  change x.2 = r * (bc c).2
  linear_combination ex - r * hn

theorem odd_sine (ho : Odd n) (a b : ZMod n) (hab : a ≠ b) :
    Real.sin (ang a - ang b) ≠ 0 := by
  intro h
  obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.mp h
  have hd : (n : ℤ) ∣ 2 * ((a.val : ℤ) - b.val) := by
    refine ⟨z, ?_⟩
    have he : 2 * ((a.val : ℝ) - b.val) = (n : ℝ) * z := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      calc
        _ = ((a.val : ℝ) - b.val) * ((n : ℝ) * th n) := by rw [Ker.n_th]; ring
        _ = _ := by rw [mul_assoc (n : ℝ) (z : ℝ), hz]; unfold ang; ring
    exact_mod_cast he
  have hcop : IsCoprime (n : ℤ) 2 := by
    have hn : Nat.Coprime n 2 := Nat.coprime_two_right.mpr ho
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr hn
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr (hcop.dvd_of_dvd_mul_left hd)
  push_cast at he
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at he
  exact hab (sub_eq_zero.mp he)

theorem separate_block (ho : Odd n) {a b : ZMod n} (hab : a ≠ b)
    {r s : ℝ} (h : r • dv a = s • dv b) : r = 0 := by
  have det (u : ℝ) (d : ZMod n) :
      tangential b (u • dv d) = u * Real.sin (ang d - ang b) := by
    simp only [tangential, dv, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.sin_sub]
    ring
  have he := congrArg (tangential b) h
  rw [det, det, sub_self, Real.sin_zero, mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_right (odd_sine ho a b hab)

/-! The statement of the paper, clause by clause, for the vector that the paper writes. -/

/-- the forms `T_t` with `t = c ± j e_m` are independent: test them on the hyperplane `T_c = 0`, one block at a time -/
theorem independent_pairs (c : Ce k n) (j : ℤ) (hv : V n j ≠ 0) (hs : Real.sin (j * th n) ≠ 0) :
    LinearIndependent ℝ (fun p : Fin k × Bool => TT (cu c p.1 (if p.2 then j else -j))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have test (m : Fin k) (y : Fin 2 → ℝ) :
      (g (m, true) + g (m, false)) * (V n j * dt (c m) y) - (g (m, true) - g (m, false)) * (Real.sin (j * th n) * tangential (c m) y) = 0 := by
    let x : Sp k := (Pi.single m y, dt (c m) y)
    have hx : TT c x = 0 := by
      rw [TT_apply, Finset.sum_eq_single m (fun l _ hl => by simp [x, Pi.single_eq_of_ne hl]) (fun h => absurd (Finset.mem_univ m) h)]
      simp [x]
    have he := congrArg (fun f => f x) hg
    simp only [LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at he
    rw [Finset.sum_eq_single m (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ m) h)] at he
    · rw [rotated_form, rotated_form, hx, even_level, Int.cast_neg, neg_mul, Real.sin_neg] at he
      simp only [x, Pi.single_eq_same] at he
      linear_combination he
    · rw [rotated_form, rotated_form, hx]
      simp [x, Pi.single_eq_of_ne hl, tangential]
  have hc (a : ZMod n) := Real.cos_sq_add_sin_sq (ang a)
  rintro ⟨m, b⟩
  have a1 := test m (dv (c m))
  have a2 := test m ![-Real.sin (ang (c m)), Real.cos (ang (c m))]
  have r1 : dt (c m) (dv (c m)) = 1 := by rw [dt_apply]; simp only [dv, Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination hc (c m)
  have r2 : tangential (c m) (dv (c m)) = 0 := by unfold tangential; simp only [dv, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have r3 : dt (c m) ![-Real.sin (ang (c m)), Real.cos (ang (c m))] = 0 := by rw [dt_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have r4 : tangential (c m) ![-Real.sin (ang (c m)), Real.cos (ang (c m))] = 1 := by unfold tangential; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination hc (c m)
  rw [r1, r2, mul_zero, mul_zero, sub_zero, mul_one] at a1
  rw [r3, r4, mul_zero, mul_zero, zero_sub, mul_one, neg_eq_zero] at a2
  have b1 := (mul_eq_zero.mp a1).resolve_right hv
  have b2 := (mul_eq_zero.mp a2).resolve_right hs
  cases b <;> linarith

/-- the `d = 2k + 1` cells `(c ± 2 e_m, +)` and `(c + e_1, -)` have independent forms: the apex `(0, 1)` kills the first ones and not the last -/
theorem independent_cells (hk : 1 ≤ k) (c : Ce k n) (hv : V n 2 ≠ 0) (hs : Real.sin (((2 : ℤ) : ℝ) * th n) ≠ 0) :
    LinearIndependent ℝ (fun p : Option (Fin k × Bool) =>
      p.elim (TO (cu c ⟨0, hk⟩ 1, true)) fun p => TO (cu c p.1 (if p.2 then 2 else -2), false)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : g none = 0 := by
    have he := congrArg (fun f => f ((0 : Sp k), (1 : ℝ))) hg
    simpa [Fintype.sum_option, LinearMap.sum_apply, TO_true, TO_false] using he
  have hi := Fintype.linearIndependent_iff.mp (independent_pairs c 2 hv hs) (fun p => g (some p)) (by
    refine LinearMap.ext fun x => ?_
    have he := congrArg (fun f => f (x, (0 : ℝ))) hg
    simpa [Fintype.sum_option, LinearMap.sum_apply, TO_false, h0] using he)
  rintro (_ | p)
  · exact h0
  · exact hi p

/-- the linking cap `(y; u; h)` of the paper in the coordinates `((y; h - u), 2u)`: `y_m = a_{c_m}`, `u = (B₀(2) - B₀(1)) / 2`, `h = k - (B₀(1) + B₀(2)) / 2` -/
noncomputable def cap (c : Ce k n) : Sp k × ℝ := ((fun m => dv (c m), k - V n 2), V n 2 - V n 1)

theorem level_val (a b : ZMod n) : 1 - dt b (dv a) = V n (b - a).valMinAbs := by
  obtain ⟨z, hz⟩ := PT4.Cap.Level.ang_int (b - a).valMinAbs (b - a) (ZMod.coe_valMinAbs _)
  rw [dot_cos, hz, Real.cos_add_int_mul_two_pi, V]

omit [NeZero n] in
theorem cap_scale (h : V n 2 ≠ 0) (c : Ce k n) : cap c = V n 2 • bc c := by
  refine Prod.ext (Prod.ext (funext fun m => ?_) ?_) ?_
  · simp only [cap, bc, Prod.smul_fst, Pi.smul_apply, smul_smul, mul_inv_cancel₀ h, one_smul]
  · simp only [cap, bc, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; field_simp
  · simp only [cap, bc, Prod.smul_snd, smul_eq_mul]; field_simp

/-- **Lemma 5.3, all parts.** -/
theorem linking_caps_paper (hk : 1 ≤ k) (hn : 55 ≤ n) (ho : Odd n) :
    (∀ c : Ce k n,
      0 < (cap c).2 ∧ 0 < 2 * (cap c).1.2 + (cap c).2 ∧
      (∀ t : Ce k n, TO (t, false) (cap c) = ∑ m, V n (t m - c m).valMinAbs - V n 2 ∧
        TO (t, true) (cap c) = ∑ m, V n (t m - c m).valMinAbs - V n 1) ∧
      (∀ s : Bool, TO (c, s) (cap c) < 0) ∧
      (∀ (t : Ce k n) (s : Bool), TO (t, s) (cap c) ≤ 0 → ∀ m, |(t m - c m).valMinAbs| ≤ 2) ∧
      LinearIndependent ℝ (fun p : Fin k × Bool => TT (cu c p.1 (if p.2 then 2 else -2))) ∧
      LinearIndependent ℝ (fun p : Fin k × Bool => TT (cu c p.1 (if p.2 then 1 else -1))) ∧
      (∀ (m : Fin k) (b : Bool), TO (cu c m (if b then 2 else -2), false) (cap c) = 0 ∧ TO (cu c m (if b then 1 else -1), true) (cap c) = 0) ∧
      LinearIndependent ℝ (fun p : Option (Fin k × Bool) =>
        p.elim (TO (cu c ⟨0, hk⟩ 1, true)) fun p => TO (cu c p.1 (if p.2 then 2 else -2), false))) ∧
    ∀ c c' : Ce k n, c ≠ c' → ∀ r s : ℝ, r • (cap c).1.1 = s • (cap c').1.1 → r = 0 ∧ s = 0 := by
  obtain ⟨h1, h12, htop, hs1, hs2⟩ := first_levels hn
  have h2 := h1.trans h12
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have v0 (c t : Ce k n) : TO (t, false) (cap c) = sm c t - V n 2 := by
    rw [cap_scale h2.ne', map_smul, TO_false, plus_value, smul_eq_mul, mul_inv_cancel_left₀ h2.ne']
  have v1 (c t : Ce k n) : TO (t, true) (cap c) = sm c t - V n 1 := by
    rw [cap_scale h2.ne', map_smul, minus_value, smul_eq_mul, mul_inv_cancel_left₀ h2.ne']
  have vs (c t : Ce k n) : sm c t = ∑ m, V n (t m - c m).valMinAbs := Finset.sum_congr rfl fun m _ => level_val _ _
  refine ⟨fun c => ⟨sub_pos.mpr h12, ?_, fun t => ⟨by rw [v0, vs], by rw [v1, vs]⟩, ?_, ?_, independent_pairs c 2 h2.ne' hs2,
    independent_pairs c 1 h1.ne' hs1, ?_, independent_cells hk c h2.ne' hs2⟩, ?_⟩
  · show 0 < 2 * ((k : ℝ) - V n 2) + (V n 2 - V n 1)
    linarith
  · rintro (_ | _)
    · rw [v0, centre_sum]; linarith
    · rw [v1, centre_sum]; linarith
  · intro t s hts m
    have hs : sm c t ≤ V n 2 := by
      cases s
      · rw [v0] at hts; linarith
      · rw [v1] at hts; linarith
    obtain ⟨j, hj, he⟩ := small_offset (by omega) (c m) (t m) (by
      refine le_trans (Finset.single_le_sum (f := fun i => 1 - dt (t i) (dv (c i))) ?_ (Finset.mem_univ m)) hs
      intro i _
      rw [dot_cos]
      exact sub_nonneg.mpr (Real.cos_le_one _))
    have hd : t m - c m = (j : ZMod n) := by rw [he, add_sub_cancel_left]
    have hmin : (t m - c m).valMinAbs = j := by
      rw [hd, ZMod.valMinAbs_spec]
      refine ⟨rfl, ?_⟩
      have := abs_le.mp hj
      constructor <;> omega
    rw [hmin]; exact hj
  · rintro m (_ | _)
    · constructor
      · rw [v0]; simp only [Bool.false_eq_true, ite_false]; rw [shifted_sum, even_level, sub_self]
      · rw [v1]; simp only [Bool.false_eq_true, ite_false]; rw [shifted_sum, even_level, sub_self]
    · constructor
      · rw [v0]; simp only [ite_true]; rw [shifted_sum, sub_self]
      · rw [v1]; simp only [ite_true]; rw [shifted_sum, sub_self]
  · intro c c' hcc r s h
    obtain ⟨m, hm⟩ := Function.ne_iff.mp hcc
    have he : r • dv (c m) = s • dv (c' m) := congrFun h m
    exact ⟨separate_block ho hm he, separate_block ho hm.symm he.symm⟩

end

/-- **Lemma 5.3 in the form that the count uses.** -/
theorem link_caps_short [NeZero n] (hk : 1 ≤ k) (hn : 64 ≤ n) (ho : Odd n) (q : ℕ) (hq : 1 ≤ q) :
    ∃ b : Ce k n → Sp k × ℝ, (∀ c, InBxO q c (b c) ∧
      (∀ x : Sp k, (∀ t : Ce k n, TO (t, false) (b c) = 0 → TT t x = 0) → ∃ r : ℝ, x = r • (b c).1) ∧
      ∀ x : Sp k, (∀ t : Ce k n, TO (t, true) (b c) = 0 → TT t x = 0) → ∃ r : ℝ, x = r • ((b c).1 + (b c).2 • ctrS k)) ∧
      ∀ c c' : Ce k n, c ≠ c' → ∀ r s : ℝ, r • (b c).1.1 = s • (b c').1.1 → r = 0 ∧ s = 0 := by
  obtain ⟨h1, h12, htop, hs1, hs2⟩ := first_levels (n := n) (by omega)
  have h2 := h1.trans h12
  have hi := inv_pos.mpr h2
  refine ⟨bc, fun c => ?_, fun c c' hcc r s h => ?_⟩
  · have hp : ∀ x : Sp k, (∀ t : Ce k n, TO (t, false) (bc c) = 0 → TT t x = 0) →
        ∃ r : ℝ, x = r • (bc c).1 := by
      intro x hx
      refine level_kernel c 2 h2.ne' h2.ne' hs2 (bc c).1 (plus_value c) x ?_
      exact fun t ht => hx t (by rw [TO_false, ht])
    refine ⟨⟨?_, ?_, ?_, ?_, full_kernel hk c hp⟩, hp, ?_⟩
    · rw [plus_value, centre_sum, zero_sub, mul_neg, inv_mul_cancel₀ h2.ne']
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have e : 2 * (bc c).1.2 + (bc c).2 = (V n 2)⁻¹ * (2 * k - V n 2 - V n 1) := by
        simp only [bc]
        ring
      rw [e]
      exact mul_pos hi (by linarith)
    · exact mul_pos hi (sub_pos.mpr h12)
    · rintro ⟨t, b⟩ ht
      exact localize hk (by omega) hq h2 h12 c t b ht
    · intro x hx
      refine level_kernel c 1 h2.ne' h1.ne' hs1 ((bc c).1 + (bc c).2 • ctrS k) ?_ x ?_
      · intro t
        rw [minus_projection, minus_value]
      · intro t ht
        rw [minus_projection] at ht
        exact hx t ht
  · obtain ⟨m, hm⟩ := Function.ne_iff.mp hcc
    have he := congrFun h m
    simp only [bc, Pi.smul_apply, smul_smul] at he
    exact ⟨(mul_eq_zero.mp (separate_block ho hm he)).resolve_right hi.ne',
      (mul_eq_zero.mp (separate_block ho hm.symm he.symm)).resolve_right hi.ne'⟩

example : type_of% @PT4.Dim.link_caps := @link_caps_short

end Short.Link
