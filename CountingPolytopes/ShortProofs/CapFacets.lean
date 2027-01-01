/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.ShortProofs.CapKernel
public import Library.CapsAllDims.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Proposition 3.5 of "Projective uniqueness and the number of convex polytopes": the listed points are the vertices

=== HAND PROOF
Printed: Proposition 3.5. The convex hull of the listed points is a d-polytope, its vertices are the listed points, and these points are different.

1. Dimension. The polygon vectors span each plane y_l, and a combination of three consecutive polygon vectors is a positive multiple of o. For odd d the apexes give the coordinate u. So the listed vectors span the space, and the convex hull has dimension d.

2. The points are different. Compare the listed vectors up to a positive factor. A general cap has a cell of its hole in the free region, and the hole of a pair cap has no such cell. The holes of two general caps are not empty and are disjoint. So a general cap is different from each other listed vector. For the other vectors look at the blocks with a coordinate that is not zero: one block for a polygon vertex, two blocks for a pair cap, no block for an apex. In one polygon the directions of the vertices are different. Two pair caps in the same two blocks have directions that determine the centre, up to half a step, and the class of the centre determines the family. The two apexes have different signs of u.

3. The points are vertices. Let x be a listed vector, and let G be the sum of the valid forms that are zero at x. All valid forms are not negative at all listed vectors. So G ≥ 0 at the listed vectors and G(x) = 0. If G is zero at a listed vector x*, then all valid forms that are zero at x are zero at x*, and x* is a multiple of x by Lemma 3.4. The factor is positive, so x* = x by part 2. So G is positive at all other listed points, and x is a vertex.

=== STATEMENTS
* hpoly_even_short : Proposition 3.5 for even d. The `example` compares it with the library theorem `PT4.Dim.hpoly_even`: the statements are the same.
* hpoly_odd_short : Proposition 3.5 for odd d. The `example` compares it with `PT4.Dim.hpoly_odd`: the statements are the same.
`HPoly` is the homogeneous form of "these points are different and are the vertices of a polytope of full dimension": the vectors span the space, one form is positive at all of them, and for each vector there is a form that is zero at it and positive at all others.
Difference: that all valid forms are not negative at the listed vectors is a remark of the paper after the definition of the listed vectors. Lean takes it from the library.
-/

open Module

namespace Short.Cap
open PT4.Cap PT4.Dim PT4.Cap.Ker PT4.Cap.Comb

section
variable {n : ℕ} [NeZero n] {m : ℕ}

/-- **flooring the direction index**: a positive multiple of a direction at `t` or `t + 1/2` determines `t` -/
theorem floorDir {t t' : ZMod n} {r r' e e' : ℝ} (hr : 0 < r) (hr' : 0 < r') (he : e = 0 ∨ e = th n / 2) (he' : e' = 0 ∨ e' = th n / 2)
    (h0 : r * Real.cos (ang t + e) = r' * Real.cos (ang t' + e')) (h1 : r * Real.sin (ang t + e) = r' * Real.sin (ang t' + e')) : t = t' := by
  have q := Real.sin_sq_add_cos_sq (ang t + e)
  have q' := Real.sin_sq_add_cos_sq (ang t' + e')
  have hrr : r = r' := by
    have : r ^ 2 = r' ^ 2 := by
      calc r ^ 2 = (r * Real.sin (ang t + e)) ^ 2 + (r * Real.cos (ang t + e)) ^ 2 := by linear_combination -r ^ 2 * q
        _ = r' ^ 2 := by rw [h0, h1]; linear_combination r' ^ 2 * q'
    nlinarith
  subst hrr
  have c0 := mul_left_cancel₀ hr.ne' h0
  have c1 := mul_left_cancel₀ hr.ne' h1
  have tp := th_pos (n := n)
  have nt := n_th (n := n)
  have bd : ∀ (t : ZMod n) (e : ℝ), (e = 0 ∨ e = th n / 2) → 0 ≤ ang t + e ∧ ang t + e < 2 * Real.pi := by
    intro t e he
    have h2 : ((t.val : ℝ) + 1) ≤ n := by exact_mod_cast ZMod.val_lt t
    have h3 : (0 : ℝ) ≤ t.val := by positivity
    have h4 : ((t.val : ℝ) + 1) * th n ≤ n * th n := by gcongr
    unfold ang
    rcases he with rfl | rfl
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  obtain ⟨b1, b2⟩ := bd t e he
  obtain ⟨b3, b4⟩ := bd t' e' he'
  have hc : Real.cos ((ang t + e) - (ang t' + e')) = 1 := by rw [Real.cos_sub, c0, c1]; linear_combination q'
  have ha := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 hc
  have hv : ((t.val : ℝ) - t'.val) * th n = e' - e := by unfold ang at ha; linarith
  have h5 : |((t.val : ℝ) - t'.val)| < 1 := by
    have : |((t.val : ℝ) - t'.val)| * th n < 1 * th n := by
      rw [← abs_of_pos tp, ← abs_mul, hv, abs_of_pos tp, one_mul, abs_lt]
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> constructor <;> linarith
    exact lt_of_mul_lt_mul_right this tp.le
  have h6 : |((t.val : ℤ) - t'.val)| < 1 := by exact_mod_cast h5
  have h7 := Int.abs_lt_one_iff.1 h6
  exact ZMod.val_injective n (by omega)

/-- the two directions of a pair cap -/
theorem capDir (hn : 7 ≤ n) (k : Kind) (hk : k ≠ .O) (c : Cl n) : ∃ r r' e e' : ℝ, 0 < r ∧ 0 < r' ∧ (e = 0 ∨ e = th n / 2) ∧ (e' = 0 ∨ e' = th n / 2) ∧
    cap k c 0 = r * Real.cos (ang c.1 + e) ∧ cap k c 1 = r * Real.sin (ang c.1 + e) ∧ cap k c 2 = r' * Real.cos (ang c.2 + e') ∧ cap k c 3 = r' * Real.sin (ang c.2 + e') := by
  obtain ⟨hp, hpq, hQ, _, _⟩ := level_pos hn
  have hq := hp.trans hpq
  cases k
  · exact ⟨p n, Q n, th n / 2, 0, hp, hQ, .inr rfl, .inl rfl, by simp [cap, VE, UC], by simp [cap, VE, UC], by simp [cap, VE, UC], by simp [cap, VE, UC]⟩
  · exact ⟨Q n, p n, 0, th n / 2, hQ, hp, .inl rfl, .inr rfl, by simp [cap, VC, UE], by simp [cap, VC, UE], by simp [cap, VC, UE], by simp [cap, VC, UE]⟩
  · exact ⟨p n, q n, 0, 0, hp, hq, .inl rfl, .inl rfl, by simp [cap, VC, UC], by simp [cap, VC, UC], by simp [cap, VC, UC], by simp [cap, VC, UC]⟩
  · exact ⟨q n, p n, 0, 0, hq, hp, .inl rfl, .inl rfl, by simp [cap, VC, UC], by simp [cap, VC, UC], by simp [cap, VC, UC], by simp [cap, VC, UC]⟩
  · exact absurd rfl hk

theorem famO (i : Fin 8) : (fam i).1 ≠ .O := by revert i; decide

/-- the centre determines the family and the row -/
theorem fce_inj (hn : 55 ≤ n) {a b : Fin 8 × ZMod n} (h : fce a = fce b) : a = b := by
  obtain ⟨i, r⟩ := a; obtain ⟨j, r'⟩ := b
  have h2 : r = r' := by simpa [fce] using congrArg Prod.snd h
  have h1 := congrArg Prod.fst h
  subst h2
  have h3 : ((fam i).2 : ZMod n) = (fam j).2 := by simpa [fce] using h1
  have hb : ∀ i : Fin 8, (fam i).2 < 55 := by decide
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ((hb i).trans_le hn), Nat.mod_eq_of_lt ((hb j).trans_le hn)] at h3
  rw [(by decide : ∀ i j : Fin 8, (fam i).2 = (fam j).2 → i = j) i j h3]

/-- a polygon vertex has an empty hole -/
theorem pv_nonneg (hn : 7 ≤ n) (t : Ce (m + 1) n) (i : Fin (m + 1)) (j : ZMod n) : 0 ≤ TT t (bs (.inl (i, j)) : Sp (m + 1)) := by
  show 0 ≤ TT t (pv i j); rw [TT_pv]; exact (A_sign hn _).1

/-- a pair cap has a hole cell outside the free region -/
theorem cap_hole (hn : 55 ≤ n) (l : Fin m) (q : Fin 8 × ZMod n) : ∃ t : Ce (m + 1) n, TT t (bs (.inr (l, q)) : Sp (m + 1)) < 0 ∧ ¬ Fr t := by
  refine ⟨Fin.cons (fce q).1 fun _ => (fce q).2, ?_, fun h => ?_⟩
  · show TT _ (emb l (cap (fam q.1).1 (fce q))) < 0
    rw [TT_emb]
    exact ((holes_short (by omega) (fam q.1).1 (famO _) (fce q)).1 (fce q)).1 (centre_hole _ _)
  · obtain ⟨c, h1, h2, h3⟩ := h l
    have h4 : ((fam q.1).2 : ZMod n) = (c : ZMod n) := by rw [← h3]; simp [fce]
    have hb := (by decide : ∀ i : Fin 8, (fam i).2 < 52) q.1
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h4
    omega

theorem dir_ne {r a : ℝ} (hr : 0 < r) (h0 : r * Real.cos a = 0) (h1 : r * Real.sin a = 0) : False := by
  have := Real.sin_sq_add_cos_sq a
  rw [(mul_eq_zero.1 h0).resolve_left hr.ne', (mul_eq_zero.1 h1).resolve_left hr.ne'] at this
  norm_num at this

/-- the forced points differ -/
theorem bs_distinct (hn : 55 ≤ n) (a b : Bs m n) (c : ℝ) (hc : 0 < c) (h : (bs b : Sp (m + 1)) = c • bs a) : b = a := by
  have hn7 : 7 ≤ n := by omega
  have hT : ∀ t : Ce (m + 1) n, TT t (bs b) = c * TT t (bs a) := fun t => by rw [h, map_smul, smul_eq_mul]
  rcases a with ⟨i, j⟩ | ⟨l, q⟩ <;> rcases b with ⟨i', j'⟩ | ⟨l', q'⟩
  · -- two polygon vertices
    have h1 : (Pi.single i' ![Real.cos (ang j' + th n / 2), Real.sin (ang j' + th n / 2)] : Fin (m + 1) → Fin 2 → ℝ)
        = c • Pi.single i ![Real.cos (ang j + th n / 2), Real.sin (ang j + th n / 2)] := congrArg Prod.fst h
    have h2 := congrFun h1 i'
    by_cases hi : i' = i
    · subst hi
      rw [Pi.single_eq_same, Pi.smul_apply, Pi.single_eq_same] at h2
      have e0 := congrFun h2 0
      have e1 := congrFun h2 1
      rw [floorDir (t := j') (t' := j) one_pos hc (.inr rfl) (.inr rfl) (by simpa using e0) (by simpa using e1)]
    · rw [Pi.single_eq_same, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero] at h2
      exact (dir_ne one_pos (by simpa using congrFun h2 0) (by simpa using congrFun h2 1)).elim
  · obtain ⟨t, ht, _⟩ := cap_hole hn l' q'
    rw [hT] at ht
    exact absurd ht (not_lt.2 (mul_nonneg hc.le (pv_nonneg hn7 t i j)))
  · obtain ⟨t, ht, _⟩ := cap_hole hn l q
    exact absurd (pv_nonneg hn7 t i' j') (not_le.2 (by rw [hT]; exact mul_neg_of_pos_of_neg hc ht))
  · -- two pair caps: the nonzero block gives `l`, the direction indices give the centre
    have h1 : emb l' (cap (fam q'.1).1 (fce q')) = c • emb l (cap (fam q.1).1 (fce q)) := h
    obtain ⟨r, s, e, e', hr, hs, he, he', a0, a1, a2, a3⟩ := capDir hn7 (fam q.1).1 (famO _) (fce q)
    obtain ⟨r', s', f, f', hr', hs', hf, hf', b0, b1, b2, b3⟩ := capDir hn7 (fam q'.1).1 (famO _) (fce q')
    have k0 := congrFun (congrArg Prod.fst h1) 0
    have k1 := congrFun (congrArg Prod.fst h1) l'.succ
    rw [Prod.smul_fst, Pi.smul_apply, emb_zero, emb_zero] at k0
    rw [Prod.smul_fst, Pi.smul_apply, emb_succ] at k1
    have hl : l' = l := by
      by_contra hl
      rw [emb_ne l _ (Fin.succ_ne_zero _) (fun e => hl (Fin.succ_injective _ e)), smul_zero, b2, b3] at k1
      exact dir_ne hs' (congrFun k1 0) (congrFun k1 1)
    subst hl
    rw [emb_succ, a2, a3, b2, b3] at k1
    rw [a0, a1, b0, b1] at k0
    have c1 := floorDir (t := (fce q').1) (t' := (fce q).1) hr' (mul_pos hc hr) hf he (by simpa [mul_assoc] using congrFun k0 0) (by simpa [mul_assoc] using congrFun k0 1)
    have c2 := floorDir (t := (fce q').2) (t' := (fce q).2) hs' (mul_pos hc hs) hf' he' (by simpa [mul_assoc] using congrFun k1 0) (by simpa [mul_assoc] using congrFun k1 1)
    rw [fce_inj hn (Prod.ext c1 c2)]

/-- the span contains the plane of each polygon and the height -/
theorem polySpan (hn : 7 ≤ n) (y : Sp (m + 1)) : y ∈ Submodule.span ℝ (Set.range (bs : Bs m n → Sp (m + 1))) := by
  have k : ∀ (i : Fin (m + 1)) (z : Fin 2 → ℝ) (h : ℝ), ((Pi.single i z, h) : Sp (m + 1)) ∈ Submodule.span ℝ (Set.range (bs : Bs m n → Sp (m + 1))) := by
    intro i z h
    obtain ⟨a, b, c, e⟩ := PT4.Dim.Glue.span3 (n := n) hn ![z 0, z 1, 0, 0, h] rfl rfl
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    have e4 := congrFun e 4
    simp [VE] at e0 e1 e4
    have : ((Pi.single i z, h) : Sp (m + 1)) = a • bs (.inl (i, (0 : ZMod n))) + b • bs (.inl (i, (1 : ZMod n))) + c • bs (.inl (i, (2 : ZMod n))) := by
      show _ = a • pv i 0 + b • pv i 1 + c • pv i 2
      refine Prod.ext (funext fun i' => funext fun f => ?_) ?_
      · by_cases hi : i' = i
        · subst hi
          fin_cases f
          · simp [pv]; exact e0
          · simp [pv]; exact e1
        · simp [pv, Pi.single_eq_of_ne hi]
      · simp [pv]; exact e4
    rw [this]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  have : y = (∑ i, ((Pi.single i (y.1 i), 0) : Sp (m + 1))) + (Pi.single 0 0, y.2) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.fst_sum]; simp only [Pi.single_zero, add_zero]; exact (Finset.univ_sum_single y.1).symm
    · rw [Prod.snd_add, Prod.snd_sum]; simp
  rw [this]
  exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => k _ _ _) (k _ _ _)

/-- **exposure**: the sum of the valid forms that vanish at a listed vector -/
theorem exposed {ι σ E : Type} [Fintype σ] [AddCommGroup E] [Module ℝ E] (F : σ → Dual ℝ E) (x : ι → E) (V : σ → Prop) (hV : ∀ s, V s → ∀ a, 0 ≤ F s (x a))
    (hk : ∀ a y, (∀ s, V s → F s (x a) = 0 → F s y = 0) → ∃ r : ℝ, y = r • x a) (L : Dual ℝ E) (hL : ∀ a, 0 < L (x a))
    (hd : ∀ a b (c : ℝ), 0 < c → x b = c • x a → b = a) (a : ι) : ∃ H : Dual ℝ E, H (x a) = 0 ∧ ∀ b, b ≠ a → 0 < H (x b) := by
  classical
  refine ⟨∑ s with V s ∧ F s (x a) = 0, F s, ?_, fun b hb => ?_⟩
  · rw [LinearMap.sum_apply]; exact Finset.sum_eq_zero fun s hs => (Finset.mem_filter.1 hs).2.2
  · rw [LinearMap.sum_apply]
    have nn : ∀ s ∈ Finset.univ.filter (fun s => V s ∧ F s (x a) = 0), 0 ≤ F s (x b) := fun s hs => hV s (Finset.mem_filter.1 hs).2.1 b
    refine lt_of_le_of_ne (Finset.sum_nonneg nn) fun h0 => hb ?_
    obtain ⟨r, hr⟩ := hk a (x b) fun s hv hi => (Finset.sum_eq_zero_iff_of_nonneg nn).1 h0.symm s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv, hi⟩)
    have := hL b
    rw [hr, map_smul, smul_eq_mul] at this
    exact hd a b r ((mul_pos_iff_of_pos_right (hL a)).1 this) hr

variable {κ : Type}

/-- **Proposition 3.5, even `d`.** -/
theorem hpoly_even_short (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1)} (hw : AdmE n w) : PU6.HPoly (gd n w) := by
  have hn7 : 7 ≤ n := by omega
  have hh : ∀ a, 0 < LinearMap.snd ℝ (Fin (m + 1) → Fin 2 → ℝ) ℝ (gd n w a) := by
    rintro (a | k)
    · exact Krn.bs_height (by omega) hm a
    · exact hw.ht k
  refine ⟨?_, ⟨_, hh⟩, exposed (fun t : Ce (m + 1) n => TT t) (gd n w) (Vl w) (fun t ht a => ?_) (fun a y h => kernel_even_short hn h3 hm hw a y h) _ hh ?_⟩
  · rw [eq_top_iff]
    exact fun y _ => Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨.inl a, rfl⟩) (polySpan hn7 y)
  · rcases a with a | k
    · exact bs_nonneg hn7 hm t ht.1 a
    · exact ht.2 k
  · intro a b c hc h
    have hT : ∀ t : Ce (m + 1) n, TT t (gd n w b) = c * TT t (gd n w a) := fun t => by rw [h, map_smul, smul_eq_mul]
    -- a forced point and a general cap differ: empty hole, or a hole cell outside the free region
    have fg : ∀ (a : Bs m n) (k : κ) (c : ℝ), 0 < c → (∀ t : Ce (m + 1) n, TT t (w k) = c * TT t (bs a)) → False := by
      intro a k c hc hT
      rcases a with ⟨i, j⟩ | ⟨l, q⟩
      · obtain ⟨t, ht⟩ := hw.ne k
        rw [hT] at ht
        exact absurd ht (not_lt.2 (mul_nonneg hc.le (pv_nonneg hn7 t i j)))
      · obtain ⟨t, ht, hf⟩ := cap_hole hn l q
        exact hf (hw.fr k t (by rw [hT]; exact mul_neg_of_pos_of_neg hc ht))
    rcases a with a | k <;> rcases b with b | k'
    · rw [bs_distinct hn a b c hc h]
    · exact (fg a k' c hc hT).elim
    · refine (fg b k c⁻¹ (inv_pos.2 hc) fun t => ?_).elim
      have : TT t (bs b) = c * TT t (w k) := hT t
      rw [this, inv_mul_cancel_left₀ hc.ne']
    · obtain ⟨t, ht⟩ := hw.ne k
      rw [hw.dj k' k t (by have : TT t (w k') = c * TT t (w k) := hT t; rw [this]; exact mul_neg_of_pos_of_neg hc ht) ht]

/-- **Proposition 3.5, odd `d`.** -/
theorem hpoly_odd_short (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1) × ℝ} (hw : AdmO n w) : PU6.HPoly (go n w) := by
  have hn7 : 7 ≤ n := by omega
  obtain ⟨L, hL⟩ : ∃ L : Dual ℝ (Sp (m + 1) × ℝ), ∀ x, L x = 2 * x.1.2 + x.2 :=
    ⟨(2 : ℝ) • (LinearMap.snd ℝ (Fin (m + 1) → Fin 2 → ℝ) ℝ).comp (LinearMap.fst ℝ (Sp (m + 1)) ℝ) + LinearMap.snd ℝ (Sp (m + 1)) ℝ, fun x => by simp⟩
  have hh : ∀ a, 0 < L (go n w a) := by
    intro a
    rw [hL]
    rcases a with (b | a) | k
    · cases b
      · show (0 : ℝ) < 2 * 0 + 1; norm_num
      · show (0 : ℝ) < 2 * 1 + -1; norm_num
    · have := Krn.bs_height (n := n) (by omega) hm a
      show 0 < 2 * (bs a : Sp (m + 1)).2 + 0
      linarith
    · exact hw.ht k
  have tz : ∀ (s : Ce (m + 1) n × Bool) (a : Bs m n), TO s (go n w (.inl (.inr a))) = TT s.1 (bs a) := by
    rintro ⟨t, e⟩ a
    cases e
    · rw [TO_false]; rfl
    · rw [TO_true]; exact add_zero _
  have ta : ∀ (s : Ce (m + 1) n × Bool) (b : Bool), 0 ≤ TO s (go n w (.inl (.inl b))) := by
    rintro ⟨t, e⟩ b
    have hc : TT t (0 : Sp (m + 1)) = 0 := map_zero _
    have ho := TT_ctr (n := n) t
    cases e <;> cases b
    · rw [TO_false]; exact hc.ge
    · rw [TO_false]; show 0 ≤ TT t (ctrS (m + 1)); rw [ho]; exact zero_le_one
    · rw [TO_true]; show 0 ≤ TT t (0 : Sp (m + 1)) + 1; rw [hc]; norm_num
    · rw [TO_true]; show 0 ≤ TT t (ctrS (m + 1)) + -1; rw [ho]; norm_num
  refine ⟨?_, ⟨_, hh⟩, exposed (fun s : Ce (m + 1) n × Bool => TO s) (go n w) (Vlo w) (fun s hs a => ?_) (fun a y h => kernel_odd_short hn h3 hm hw a y h) _ hh ?_⟩
  · rw [eq_top_iff]
    intro x _
    have hx : x = (x.1, 0) + x.2 • go n w (.inl (.inl false)) := by
      refine Prod.ext ?_ ?_
      · show x.1 = x.1 + x.2 • (0 : Sp (m + 1)); rw [smul_zero, add_zero]
      · show x.2 = 0 + x.2 * 1; ring
    rw [hx]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    have := Submodule.mem_map_of_mem (f := LinearMap.inl ℝ (Sp (m + 1)) ℝ) (polySpan (n := n) hn7 x.1)
    rw [Submodule.map_span] at this
    exact Submodule.span_mono (by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨.inl (.inr a), rfl⟩) this
  · rcases a with (b | a) | k
    · exact ta s b
    · rw [tz]; exact bs_nonneg hn7 hm s.1 hs.1 a
    · exact hs.2 k
  · intro a b c hc h
    have hT : ∀ s : Ce (m + 1) n × Bool, TO s (go n w b) = c * TO s (go n w a) := fun s => by rw [h, map_smul, smul_eq_mul]
    have fg : ∀ (a : Bool ⊕ Bs m n) (k : κ) (c : ℝ), 0 < c → (∀ s : Ce (m + 1) n × Bool, TO s (w k) = c * TO s (go n w (.inl a))) → False := by
      intro a k c hc hT
      rcases a with b | (⟨i, j⟩ | ⟨l, q⟩)
      · obtain ⟨s, hs⟩ := hw.ne k
        rw [hT] at hs
        exact absurd hs (not_lt.2 (mul_nonneg hc.le (ta s b)))
      · obtain ⟨s, hs⟩ := hw.ne k
        rw [hT, tz] at hs
        exact absurd hs (not_lt.2 (mul_nonneg hc.le (pv_nonneg hn7 s.1 i j)))
      · obtain ⟨t, ht, hf⟩ := cap_hole hn l q
        exact hf (hw.fr k (t, false) (by rw [hT, tz]; exact mul_neg_of_pos_of_neg hc ht))
    rcases a with a | k <;> rcases b with b | k'
    · have h1 : (go n w (.inl b)).1 = c • (go n w (.inl a)).1 := by rw [h]; rfl
      have h2 : (go n w (.inl b)).2 = c * (go n w (.inl a)).2 := by rw [h]; rfl
      rcases a with e | a <;> rcases b with e' | b
      · cases e <;> cases e'
        · rfl
        · exfalso; change (-1 : ℝ) = c * 1 at h2; linarith
        · exfalso; change (1 : ℝ) = c * -1 at h2; linarith
        · rfl
      · exfalso
        cases e
        · change (0 : ℝ) = c * 1 at h2; linarith
        · change (0 : ℝ) = c * -1 at h2; linarith
      · exfalso
        cases e'
        · change (1 : ℝ) = c * 0 at h2; linarith
        · change (-1 : ℝ) = c * 0 at h2; linarith
      · rw [bs_distinct hn a b c hc h1]
    · exact (fg a k' c hc hT).elim
    · refine (fg b k c⁻¹ (inv_pos.2 hc) fun t => ?_).elim
      have : TO t (go n w (.inl b)) = c * TO t (w k) := hT t
      rw [this, inv_mul_cancel_left₀ hc.ne']
    · obtain ⟨t, ht⟩ := hw.ne k
      rw [hw.dj k' k t (by have : TO t (w k') = c * TO t (w k) := hT t; rw [this]; exact mul_neg_of_pos_of_neg hc ht) ht]
end
end Short.Cap
example : type_of% @PT4.Dim.hpoly_even := @Short.Cap.hpoly_even_short
example : type_of% @PT4.Dim.hpoly_odd := @Short.Cap.hpoly_odd_short
