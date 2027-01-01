/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.ShortProofs.PairCaps
public import Library.CapsAllDims.KernelOdd

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Lemma 3.4 of "Projective uniqueness and the number of convex polytopes": the valid forms that are zero at a listed vector determine its line

=== HAND PROOF
Printed: Lemma 3.4. Let x be a listed vector. If all valid forms that are zero at x are zero at a vector x*, then x* is a multiple of x. Write x* = (y; u; h). For even d there is no u and there are no signs.

1. General caps. For x = w_m this is a part of the definition of admissible vectors: d valid forms that are zero at x are independent, so their common kernel is a line.

2. Use of a cross. In the other cases choose l with 2 ≤ l ≤ k such that x has coordinates only in the blocks 1 and l and in u, h. All cells of a cross are valid (Lemma 3.3). Take each cross of l, with each sign at which its forms are zero at x. In a cross the index in each other block m takes the values c, c + 1 and c - 1. The three vectors a_c, a_(c+1), a_(c-1) are not on a line, so y_m = 0. If both signs can be used, then u = 0.

3. Pair caps. For a pair cap x each cell of its rim gives one equation for (y₁, y_l, h). By Lemma 3.1 the vector (y₁, y_l, h) is a multiple of the cap.

4. Vertices of the polygons. Each index has at least three different rim partners: the classes 16, 17 and 19 are classes of rim pairs, and 3 is invertible modulo n. Let x be the vertex j of the polygon i. Fix the index of the block i at j and at j + 1. The partner block takes three values that are not on a line, so its coordinate is zero. Two independent equations h = a_j · y_i = a_(j+1) · y_i are left. They determine the line of x.

5. Apexes. For x = a_σ use only the sign σ. Fix each index in turn; this makes both blocks zero. The equation h = σ u is left.

=== STATEMENTS
* kernel_even_short : Lemma 3.4 for d = 2k, with k = m + 1 and m ≥ 1. The `example` compares it with the library theorem `PT4.Dim.kernel_even`: the statements are the same.
* kernel_odd_short : Lemma 3.4 for d = 2k + 1. The `example` compares it with `PT4.Dim.kernel_odd`: the statements are the same.
Conventions: n ≥ 55, 3 invertible modulo n and m ≥ 1 are the hypotheses of the section. `AdmE` and `AdmO` are the definition of admissible vectors. For odd d the Lean coordinates are (y; h - u) and 2u, so the form of a cell with the sign + is T of the first coordinate, and the apexes are positive multiples of (0, 1) and (o, -1).
-/

open Module

namespace Short.Cap
open PT4.Cap PT4.Dim PT4.Cap.Ker

section
variable {n : ℕ} {m : ℕ}

/-- the classes 16, 17, 19 are rim classes -/
theorem cls_rim (t r : ZMod n) (h : t = 3 * r + 16 ∨ t = 3 * r + 17 ∨ t = 3 * r + 19) : FB (t, r) := by
  rcases h with rfl | rfl | rfl
  · exact ⟨(3, r - 1), (1, 1), by simp [fam, Kind.bd], by simp [shift, fce, fam]; ring⟩
  · exact ⟨(3, r), (-1, 0), by simp [fam, Kind.bd], by simp [shift, fce, fam]; ring⟩
  · exact ⟨(3, r), (1, 0), by simp [fam, Kind.bd], by simp [shift, fce, fam]; ring⟩

/-- three distinct rim partners of a column index: `3` is invertible -/
theorem partners (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (t : ZMod n) :
    ∃ r₁ r₂ r₃ : ZMod n, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧ FB (t, r₁) ∧ FB (t, r₂) ∧ FB (t, r₃) := by
  obtain ⟨u, hu⟩ := h3
  have k : ∀ z : ZMod n, 3 * (↑u⁻¹ * z) = z := fun z => by rw [← hu, Units.mul_inv_cancel_left]
  have ne : ∀ (a b : ℕ), a < b → b < 55 → (↑u⁻¹ : ZMod n) * (t - a) ≠ ↑u⁻¹ * (t - b) := fun a b h1 h2 e => by
    have := congrArg (3 * ·) e
    simp only [k] at this
    exact small_ne hn a b h1 h2 (by linear_combination -this)
  refine ⟨↑u⁻¹ * (t - (16 : ℕ)), ↑u⁻¹ * (t - (17 : ℕ)), ↑u⁻¹ * (t - (19 : ℕ)), ne _ _ (by norm_num) (by norm_num), ne _ _ (by norm_num) (by norm_num),
    ne _ _ (by norm_num) (by norm_num), cls_rim _ _ (.inl ?_), cls_rim _ _ (.inr (.inl ?_)), cls_rim _ _ (.inr (.inr ?_))⟩ <;> rw [k] <;> push_cast <;> ring

/-- three distinct rim partners of a row index -/
theorem partners' (hn : 55 ≤ n) (r : ZMod n) :
    ∃ t₁ t₂ t₃ : ZMod n, t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧ FB (t₁, r) ∧ FB (t₂, r) ∧ FB (t₃, r) := by
  have ne : ∀ (a b : ℕ), a < b → b < 55 → 3 * r + (a : ZMod n) ≠ 3 * r + b := fun a b h1 h2 e => small_ne hn a b h1 h2 (add_left_cancel e)
  exact ⟨3 * r + (16 : ℕ), 3 * r + (17 : ℕ), 3 * r + (19 : ℕ), ne _ _ (by norm_num) (by norm_num), ne _ _ (by norm_num) (by norm_num),
    ne _ _ (by norm_num) (by norm_num), cls_rim _ _ (.inl (by push_cast; ring)), cls_rim _ _ (.inr (.inl (by push_cast; ring))), cls_rim _ _ (.inr (.inr (by push_cast; ring)))⟩

variable [NeZero n]

/-- fixing the first index at `t` eliminates the partner block -/
theorem elimU (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (z : E5) (t : ZMod n) (h : ∀ r, FB (t, r) → T (t, r) z = 0) :
    z 2 = 0 ∧ z 3 = 0 ∧ z 4 = Real.cos (ang t) * z 0 + Real.sin (ang t) * z 1 := by
  obtain ⟨r₁, r₂, r₃, h12, h13, h23, v1, v2, v3⟩ := partners hn h3 t
  simp only [T_apply] at h
  obtain ⟨z2, z3⟩ := circle3 r₁ r₂ r₃ h12 h13 h23 0 (z 2) (z 3) (z 4 - Real.cos (ang t) * z 0 - Real.sin (ang t) * z 1)
    (by rw [add_zero]; linear_combination -(h r₁ v1)) (by rw [add_zero]; linear_combination -(h r₂ v2)) (by rw [add_zero]; linear_combination -(h r₃ v3))
  have := h r₁ v1
  rw [z2, z3] at this
  exact ⟨z2, z3, by linear_combination this⟩

theorem elimV (hn : 55 ≤ n) (z : E5) (r : ZMod n) (h : ∀ t, FB (t, r) → T (t, r) z = 0) :
    z 0 = 0 ∧ z 1 = 0 ∧ z 4 = Real.cos (ang r) * z 2 + Real.sin (ang r) * z 3 := by
  obtain ⟨r₁, r₂, r₃, h12, h13, h23, v1, v2, v3⟩ := partners' hn r
  simp only [T_apply] at h
  obtain ⟨z2, z3⟩ := circle3 r₁ r₂ r₃ h12 h13 h23 0 (z 0) (z 1) (z 4 - Real.cos (ang r) * z 2 - Real.sin (ang r) * z 3)
    (by rw [add_zero]; linear_combination -(h r₁ v1)) (by rw [add_zero]; linear_combination -(h r₂ v2)) (by rw [add_zero]; linear_combination -(h r₃ v3))
  have := h r₁ v1
  rw [z2, z3] at this
  exact ⟨z2, z3, by linear_combination this⟩

/-- **crosses**: if the forms of the cross `K_l(t,r)` vanish at `y`, then the blocks other than `0` and `l` vanish and the form `(t,r)` of the pair vanishes -/
theorem crossed (hn : 55 ≤ n) {l : Fin m} {t r c : ZMod n} {y : Sp (m + 1)} (h : ∀ e : Fin m → ZMod n, (∀ j, e j = 0 ∨ e j = 1 ∨ e j = -1) → TT (crs l t r c e) y = 0) :
    ∃ z : E5, y = emb l z ∧ T (t, r) z = 0 := by
  have hz : ∀ j : Fin m, j ≠ l → y.1 j.succ = 0 := by
    intro j hj
    have fs : ∀ u : ZMod n, (u = 1 ∨ u = -1) → dt (c + u) (y.1 j.succ) = dt c (y.1 j.succ) := by
      intro u hu
      have h0 := h 0 (fun _ => .inl rfl)
      have h1 := h (Pi.single j u) (fun i => by
        by_cases hij : i = j
        · subst hij; rw [Pi.single_eq_same]; exact .inr hu
        · rw [Pi.single_eq_of_ne hij]; exact .inl rfl)
      rw [Krn.crs_diff l t r c u hj, h0] at h1
      linarith
    have g1 := fs 1 (.inl rfl)
    have g2 := fs (-1) (.inr rfl)
    have o1 := Krn.one_ne hn
    have o2 := Krn.two_ne hn
    obtain ⟨z0, z1⟩ := circle3 c (c + 1) (c + -1) (fun e => o1 (by linear_combination -e)) (fun e => o1 (by linear_combination e)) (fun e => o2 (by linear_combination e))
      0 (y.1 j.succ 0) (y.1 j.succ 1) (dt c (y.1 j.succ)) (by rw [add_zero, dt_apply]; ring) (by rw [add_zero, ← g1, dt_apply]; ring) (by rw [add_zero, ← g2, dt_apply]; ring)
    funext e; fin_cases e
    · exact z0
    · exact z1
  refine ⟨_, Krn.emb_of_zero l y hz, ?_⟩
  have := h 0 (fun _ => .inl rfl)
  rw [Krn.emb_of_zero l y hz, TT_emb, crs_zero, crs_same] at this
  exact this

theorem emb_inj' (l : Fin m) {z z' : E5} (e : emb l z = emb l z') : z = z' := by
  have e0 := congrFun (congrArg Prod.fst e) 0
  have e1 := congrFun (congrArg Prod.fst e) l.succ
  have e2 := congrArg Prod.snd e
  rw [emb_zero, emb_zero] at e0
  rw [emb_succ, emb_succ] at e1
  funext i
  fin_cases i
  · exact congrFun e0 0
  · exact congrFun e0 1
  · exact congrFun e1 0
  · exact congrFun e1 1
  · exact e2

/-- the forced vectors: use the crosses at all rim pairs where the forms annihilate the vector -/
theorem forced (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (l : Fin m) (b : V4 n) (y : Sp (m + 1))
    (h : ∀ t : Ce (m + 1) n, BC t → I4 (t 0, t l.succ) b → TT t y = 0) : ∃ r : ℝ, y = r • bs (pr l b) := by
  have K : ∀ s : Cl n, FB s → I4 s b → ∃ z : E5, y = emb l z ∧ T s z = 0 := by
    rintro ⟨t, r⟩ hs hi
    obtain ⟨c, hc⟩ := col_three h3 t
    exact crossed hn (c := c) fun e he => h _ (crs_BC hs hc he) (by rw [crs_zero, crs_same]; exact hi)
  obtain ⟨s₀, f0, i0⟩ : ∃ s : Cl n, FB s ∧ I4 s b := by
    rcases b with (i | j) | a
    · obtain ⟨r, _, _, _, _, _, v, _, _⟩ := partners hn h3 i; exact ⟨(i, r), v, .inl rfl⟩
    · obtain ⟨t, _, _, _, _, _, v, _, _⟩ := partners' hn j; exact ⟨(t, j), v, .inl rfl⟩
    · obtain ⟨e, he⟩ : ∃ e, e ∈ (fam a.1).1.bd := by cases (fam a.1).1 <;> exact ⟨_, List.mem_cons_self⟩
      exact ⟨shift (fce a) e, ⟨a, e, he, rfl⟩, ⟨e, he, rfl⟩⟩
  obtain ⟨z, hz, _⟩ := K s₀ f0 i0
  have Kz : ∀ s : Cl n, FB s → I4 s b → T s z = 0 := fun s hs hi => by
    obtain ⟨z', e, h'⟩ := K s hs hi
    rwa [← emb_inj' l (hz.symm.trans e)] at h'
  suffices hh : ∃ r : ℝ, z = r • g4 n b by
    obtain ⟨r, hr⟩ := hh
    exact ⟨r, by rw [hz, hr, map_smul, bs_pr]⟩
  rcases b with (i | j) | a
  · -- a vertex of the first polygon: `t = i, i + 1`
    obtain ⟨z2, z3, e1⟩ := elimU hn h3 z i fun r hr => Kz (i, r) hr (.inl rfl)
    obtain ⟨_, _, e2⟩ := elimU hn h3 z (i + 1) fun r hr => Kz (i + 1, r) hr (.inr rfl)
    obtain ⟨c, c0, c1, c4⟩ := two_eq (by omega) i (z 0) (z 1) (z 4) e1 e2
    refine ⟨c, funext fun k => ?_⟩
    fin_cases k
    · simpa [g4, VE] using c0
    · simpa [g4, VE] using c1
    · simpa [g4, VE] using z2
    · simpa [g4, VE] using z3
    · simpa [g4, VE] using c4
  · -- a vertex of the polygon `l`
    obtain ⟨z2, z3, e1⟩ := elimV hn z j fun r hr => Kz (r, j) hr (.inl rfl)
    obtain ⟨_, _, e2⟩ := elimV hn z (j + 1) fun r hr => Kz (r, j + 1) hr (.inr rfl)
    obtain ⟨c, c0, c1, c4⟩ := two_eq (by omega) j (z 2) (z 3) (z 4) e1 e2
    refine ⟨c, funext fun k => ?_⟩
    fin_cases k
    · simpa [g4, UE] using z2
    · simpa [g4, UE] using z3
    · simpa [g4, UE] using c0
    · simpa [g4, UE] using c1
    · simpa [g4, UE] using c4
  · -- a pair cap: every cell of its rim, then Lemma 3.1
    exact ((holes_short (by omega) (fam a.1).1 ((by decide : ∀ i : Fin 8, (fam i).1 ≠ .O) a.1) (fce a)).2 z).1 fun s hs => Kz s ⟨a, hs⟩ hs

/-- fixing each index in turn eliminates both blocks -/
theorem apexed (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) (y : Sp (m + 1)) (h : ∀ t : Ce (m + 1) n, BC t → TT t y = 0) : y = 0 := by
  let l : Fin m := ⟨0, hm⟩
  have K : ∀ s : Cl n, FB s → ∃ z : E5, y = emb l z ∧ T s z = 0 := by
    rintro ⟨t, r⟩ hs
    obtain ⟨c, hc⟩ := col_three h3 t
    exact crossed hn (c := c) fun e he => h _ (crs_BC hs hc he)
  obtain ⟨r, _, _, _, _, _, v, _, _⟩ := partners hn h3 0
  obtain ⟨z, hz, _⟩ := K _ v
  have Kz : ∀ s : Cl n, FB s → T s z = 0 := fun s hs => by
    obtain ⟨z', e, h'⟩ := K s hs
    rwa [← emb_inj' l (hz.symm.trans e)] at h'
  obtain ⟨z2, z3, e4⟩ := elimU hn h3 z 0 fun r hr => Kz _ hr
  obtain ⟨z0, z1, _⟩ := elimV hn z 0 fun r hr => Kz _ hr
  rw [z0, z1] at e4
  have : z = 0 := by
    funext i; fin_cases i
    · exact z0
    · exact z1
    · exact z2
    · exact z3
    · show z 4 = 0; rw [e4]; ring
  rw [hz, this, map_zero]

variable {κ : Type}

/-- **Lemma 3.4, even `d`.** -/
theorem kernel_even_short (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1)} (hw : AdmE n w) (a : Vd m n κ) (y : Sp (m + 1))
    (h : ∀ t : Ce (m + 1) n, Vl w t → TT t (gd n w a) = 0 → TT t y = 0) : ∃ r : ℝ, y = r • gd n w a := by
  rcases a with a | k
  · obtain ⟨l, b, rfl⟩ := pr_surj hm a
    exact forced hn h3 l b y fun t ht hi => h t (ht.vl hn hm hw) ((bs_pr_zero (by omega) t l (Gen.fb_fv hn _ (ht l)) b).2 hi)
  · exact hw.ker k y h

/-- **Lemma 3.4, odd `d`.** -/
theorem kernel_odd_short (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1) × ℝ} (hw : AdmO n w) (a : Vo m n κ) (y : Sp (m + 1) × ℝ)
    (h : ∀ s : Ce (m + 1) n × Bool, Vlo w s → TO s (go n w a) = 0 → TO s y = 0) : ∃ r : ℝ, y = r • go n w a := by
  rcases a with (b | a) | k
  · cases b
    · -- the apex `a_+`: only the sign `+`
      have hz := apexed hn h3 hm y.1 fun t ht => by
        have := h (t, false) (ht.vlo hn hm hw false) (by rw [TO_false]; exact map_zero _)
        rwa [TO_false] at this
      refine ⟨y.2, Prod.ext ?_ ?_⟩
      · show y.1 = y.2 • (0 : Sp (m + 1))
        rw [hz, smul_zero]
      · show y.2 = y.2 * 1
        rw [mul_one]
    · -- the apex `a_-`: only the sign `-`
      have hz := apexed hn h3 hm (y.1 + y.2 • ctrS (m + 1)) fun t ht => by
        have := h (t, true) (ht.vlo hn hm hw true) (by
          rw [TO_true]
          show TT t (ctrS (m + 1)) + -1 = 0
          rw [TT_ctr, add_neg_cancel])
        rw [TO_true] at this
        rw [map_add, map_smul, TT_ctr, smul_eq_mul, mul_one]; exact this
      refine ⟨-y.2, Prod.ext ?_ ?_⟩
      · show y.1 = -y.2 • ctrS (m + 1)
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hz
      · show y.2 = -y.2 * -1
        ring
  · -- a forced vector: both signs apply, so `u = 0`
    obtain ⟨l, b, rfl⟩ := pr_surj hm a
    have both : ∀ t : Ce (m + 1) n, BC t → I4 (t 0, t l.succ) b → TT t y.1 = 0 ∧ TT t y.1 + y.2 = 0 := by
      intro t ht hi
      have z : TT t (bs (pr l b)) = 0 := (bs_pr_zero (by omega) t l (Gen.fb_fv hn _ (ht l)) b).2 hi
      have h1 := h (t, false) (ht.vlo hn hm hw false) (by rw [TO_false]; exact z)
      have h2 := h (t, true) (ht.vlo hn hm hw true) (by
        rw [TO_true]
        show TT t (bs (pr l b)) + 0 = 0
        rw [z, add_zero])
      rw [TO_false] at h1; rw [TO_true] at h2
      exact ⟨h1, h2⟩
    obtain ⟨r, hr⟩ := forced hn h3 l b y.1 fun t ht hi => (both t ht hi).1
    have hy : y.2 = 0 := by
      obtain ⟨s, hs, hi⟩ := Krn.ex_cell hn h3 b
      obtain ⟨t, ht, t0, t1⟩ := Krn.ex_BC (m := m) h3 l s hs
      obtain ⟨h1, h2⟩ := both t ht (by rw [t0, t1]; exact hi)
      linarith
    refine ⟨r, Prod.ext hr ?_⟩
    show y.2 = r * 0
    rw [hy, mul_zero]
  · exact hw.ker k y h
end
end Short.Cap
example : type_of% @PT4.Dim.kernel_even := @fun _ _ _ _ => Short.Cap.kernel_even_short
example : type_of% @PT4.Dim.kernel_odd := @fun _ _ _ _ => Short.Cap.kernel_odd_short
