/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.ShortProofs.PairCaps
public import CountingPolytopes.ShortProofs.FiveSpace
public import CountingPolytopes.ShortProofs.LevelFunctions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Lemma 4.5 of "Projective uniqueness and the number of convex polytopes": the standard form of a pair

=== HAND PROOF
Printed: Lemma 4.5. There is a linear bijection g from ℝ⁵ = ℝ² × ℝ² × ℝ to 𝒱 + 𝒰 with g(o) = o* and F_(t,r)(g(y, z, h)) = h - a_t · y - a_r · z for all rim pairs. It takes the standard vectors of the two polygons and of all caps to positive multiples of V_i, U_j and W_w. (The forms are scaled so that F_(t,r)(o*) = 1.)

1. Two evaluation maps. Let T take a vector of ℝ⁵ to the list of the numbers T_(t,r) at this vector, for all rim pairs (t, r). Let F take a vector of 𝒱 + 𝒰 to the list of the numbers F_(t,r). If all T_(t,r) are zero at a vector, then by Lemma 3.1 the vector is a multiple of D(0, 0) and of D(5, 0), so it is zero. So T is injective.

2. The images. By the scaling and by Lemma 4.4, T at o and at the standard vectors of the two polygons gives the same lists as F at o*, at V_i / ς_i and at U_j / ς'_j. The directions of a polygon span its plane, so o and these standard vectors span ℝ⁵. So the image of T is contained in the image of F. By Lemma 4.3 the space 𝒱 + 𝒰 has dimension 5, and the image of T has dimension 5. So the images are equal and F is injective. Put g = F⁻¹ T. This is a linear bijection, and it has the two properties in the first sentence.

3. The caps. Let w be a cap. All forms of its rim are zero at W_w, so all T_(t,r) of the rim are zero at g⁻¹(W_w). By Lemma 3.1, g⁻¹(W_w) is a multiple of w. A rim pair that is not in the rim of w has positive values at w and at W_w. So the factor is positive.

=== STATEMENTS
* standard_short : the printed Lemma 4.5 for the vectors of one pair in a real vector space of finite dimension. g is an injective linear map from ℝ⁵, and its image is the span of the vectors, which is 𝒱 + 𝒰. g(ctr) = o, where `ctr` is the vector (0, 0, 1). For each rim pair s the number F s o is positive and F s (g y) = F s o · T s y. Each vector x a is a positive multiple of g of the standard vector `g4 n a`; the names a run through both polygons and all 8n caps.
* standard5 : the same in a space of dimension 5, where g is a bijection.
Differences between the statement and the paper: (1) the forms are not scaled, so the factor F s o stands in the formula; with F s o = 1 this is the printed formula. (2) The hypotheses on the forms F and on the spaces Z are those of Lemma 4.3. (3) The vector o* is given by the conclusion ("there are o and g"), not as data. (4) The library has no theorem with this complete statement. The last `example` shows that standard5 gives the library theorem `PT4.Dim.pair_unique` (g exists and takes the standard vectors to positive multiples of the given ones).
-/

open Module

namespace Short.Cap
open PT4.Cap PT4.Dim PT4.Cap.Pl PT4.Dim.Flat

section
variable {n : ℕ} [NeZero n]

/-- a vector of the plane of one polygon and the height is a combination of two vertices and the centre -/
theorem planeV (hn : 7 ≤ n) (y0 y1 : ℝ) : ∃ a b : ℝ, (![y0, y1, 0, 0, 0] : E5) = a • VE (0 : ZMod n) + b • VE (1 : ZMod n) - ((a + b) * Real.cos (th n / 2)) • ctr := by
  obtain ⟨u, hu⟩ : ∃ u, u = th n / 2 := ⟨_, rfl⟩
  obtain ⟨v0, v1, _, _⟩ := PT4.Dim.Glue.four (n := n) u hu
  have s := (PT4.Dim.Glue.nz (n := n) hn u hu).1
  rw [mul_comm] at s
  have e : Real.sin (3 * u) * Real.cos u - Real.cos (3 * u) * Real.sin u = Real.sin (u * 2) := by rw [← Real.sin_sub]; congr 1; ring
  refine ⟨(y0 * Real.sin (3 * u) - y1 * Real.cos (3 * u)) / Real.sin (u * 2), (y1 * Real.cos u - y0 * Real.sin u) / Real.sin (u * 2), ?_⟩
  rw [v0, v1, ← hu]
  funext i
  fin_cases i <;> simp [ctr] <;> field_simp
  · rw [← e]; ring
  · rw [← e]; ring
  · ring

theorem planeU (hn : 7 ≤ n) (y0 y1 : ℝ) : ∃ a b : ℝ, (![0, 0, y0, y1, 0] : E5) = a • UE (0 : ZMod n) + b • UE (1 : ZMod n) - ((a + b) * Real.cos (th n / 2)) • ctr := by
  obtain ⟨a, b, e⟩ := planeV (n := n) hn y0 y1
  refine ⟨a, b, ?_⟩
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e4 := congrFun e 4
  funext i
  fin_cases i
  · simp [UE, ctr]
  · simp [UE, ctr]
  · simpa [UE, VE, ctr] using e0
  · simpa [UE, VE, ctr] using e1
  · simpa [UE, VE, ctr] using e4

/-- `T` is injective on the rim pairs: `ker T ⊆ ℝ D(0,0) ∩ ℝ D(5,0) = 0` -/
theorem T_inj (hn : 55 ≤ n) (y : E5) (h : ∀ s : Cl n, FB s → T s y = 0) : y = 0 := by
  have h7 : 7 ≤ n := by omega
  obtain ⟨r, e⟩ := ((holes_short h7 .D (by decide) (fce ((0 : Fin 8), (0 : ZMod n)))).2 y).1 fun s hs => h s ⟨(0, 0), hs⟩
  obtain ⟨r', e'⟩ := ((holes_short h7 .D (by decide) (fce ((1 : Fin 8), (0 : ZMod n)))).2 y).1 fun s hs => h s ⟨(1, 0), hs⟩
  obtain ⟨hp, _, hQ, _, _⟩ := level_pos h7
  have a0 : ang (0 : ZMod n) = 0 := by simp [ang]
  have a5 : ang (5 : ZMod n) = 5 * th n := by
    rw [ang, show (5 : ZMod n) = ((5 : ℕ) : ZMod n) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; norm_num
  have q0 := (congrFun e 2).symm.trans (congrFun e' 2)
  have q1 := (congrFun e 0).symm.trans (congrFun e' 0)
  simp [cap, VE, UC, fce, fam, a0, a5] at q0 q1
  have hr : r = r' := by rcases q0 with h | h; exact h; exact absurd h hQ.ne'
  have hlt : Real.cos (5 * th n + th n / 2) < Real.cos (th n / 2) := by
    have t0 := PT4.Cap.Ker.th_pos (n := n)
    have hb : 11 * (th n / 2) ≤ Real.pi := by
      have h55 : (55 : ℝ) ≤ n := by exact_mod_cast hn
      have := PT4.Cap.Ker.n_th (n := n)
      nlinarith
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have hr0 : r = 0 := by
    rw [← hr] at q1
    have q2 : r * (p n * (Real.cos (th n / 2) - Real.cos (5 * th n + th n / 2))) = 0 := by first | linear_combination q1 | linear_combination -q1
    exact (mul_eq_zero.1 q2).resolve_right (mul_pos hp (sub_pos.2 hlt)).ne'
  rw [e, hr0, zero_smul]

/-- **Lemma 4.5 in a space of dimension five.** -/
theorem standard5 (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (hd : finrank ℝ E = 5) (x : V4 n → E)
    (F : Cl n → Dual ℝ E) (H : ∀ s, FB s → ∀ a, 0 ≤ F s (x a) ∧ (F s (x a) = 0 ↔ I4 s a)) :
    ∃ (o : E) (g : E5 ≃ₗ[ℝ] E), g ctr = o ∧ (∀ s, FB s → 0 < F s o ∧ ∀ y, F s (g y) = F s o * T s y) ∧ ∀ a, ∃ c : ℝ, 0 < c ∧ x a = c • g (g4 n a) := by
  have h7 : 7 ≤ n := by omega
  have h10 : 10 ≤ n := by omega
  -- Lemma 4.3 with `Z(t,r)` the kernel of the form
  have hF : ∀ s, FB s → finrank ℝ (LinearMap.ker (F s)) ≤ 4 := by
    intro s hs
    have hne : F s ≠ 0 := by
      intro h0
      have q := (H s hs (.inl (.inl (s.1 + 1)))).2.1 (by rw [h0]; rfl)
      rcases q with q | q
      · exact nz1 h10 (by linear_combination -q)
      · exact nz2 h10 (by linear_combination -q)
    have hlt : LinearMap.ker (F s) < ⊤ := lt_top_iff_ne_top.2 fun h => hne (LinearMap.ker_eq_top.1 h)
    have := Submodule.finrank_lt hlt.ne
    omega
  obtain ⟨d5, 𝒱, 𝒰, o, d1, d2, mV, mU, bV, bU, o0, line, sup, sgn⟩ := five_short hn h3 x F (fun s => LinearMap.ker (F s)) H hF
    fun s hs a ha => LinearMap.mem_ker.2 ((H s hs a).2.2 ha)
  have top : Submodule.span ℝ (Set.range x) = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [d5, hd])
  have eV : Submodule.span ℝ (Set.range fun i => x (.inl (.inl i))) = 𝒱 :=
    le_antisymm (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact mV i)) ((bV 0).2 ▸ Submodule.span_mono (by rintro _ (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩))
  have eU : Submodule.span ℝ (Set.range fun i => x (.inl (.inr i))) = 𝒰 :=
    le_antisymm (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact mU i)) ((bU 0).2 ▸ Submodule.span_mono (by rintro _ (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩))
  have ho : o ∈ 𝒱 ⊓ 𝒰 := line ▸ Submodule.mem_span_singleton_self o
  obtain ⟨S1, S2⟩ := Pair.gsides hn h3 x F H
  have dec : ∀ v : E, ∃ y ∈ 𝒱, ∃ w ∈ 𝒰, v = y + w := fun v => by
    have : v ∈ 𝒱 ⊔ 𝒰 := by rw [sup, top]; trivial
    obtain ⟨y, hy, w, hw, e⟩ := Submodule.mem_sup.1 this
    exact ⟨y, hy, w, hw, e.symm⟩
  have pV : ∀ i k : ZMod n, ∃ a b c : ℝ, x (.inl (.inl k)) = a • x (.inl (.inl (i - 1))) + b • x (.inl (.inl i)) + c • x (.inl (.inl (i + 1))) := fun i k => by
    obtain ⟨a, b, c, e⟩ := Submodule.mem_span_triple.1 ((bV i).2.ge (mV k)); exact ⟨a, b, c, e.symm⟩
  have pU : ∀ i k : ZMod n, ∃ a b c : ℝ, x (.inl (.inr k)) = a • x (.inl (.inr (i - 1))) + b • x (.inl (.inr i)) + c • x (.inl (.inr (i + 1))) := fun i k => by
    obtain ⟨a, b, c, e⟩ := Submodule.mem_span_triple.1 ((bU i).2.ge (mU k)); exact ⟨a, b, c, e.symm⟩
  -- Lemma 4.4
  have lV := levels_short h10 hd S1 S2 pU pV o (eV ▸ ho.1) (eU ▸ ho.2) (fun t r h => sgn _ h) (fun v => by rw [eV, eU]; exact dec v)
  have lU := levels_short h10 hd S2 S1 pV pU o (eU ▸ ho.2) (eV ▸ ho.1) (fun r t h => sgn _ h) (fun v => by
    rw [eV, eU]; obtain ⟨y, hy, w, hw, e⟩ := dec v; exact ⟨w, hw, y, hy, by rw [e, add_comm]⟩)
  -- the two evaluation maps, indexed by the rim pairs
  let ET : E5 →ₗ[ℝ] ({s : Cl n // FB s} → ℝ) := LinearMap.pi fun s => T s.1
  let EF : E →ₗ[ℝ] ({s : Cl n // FB s} → ℝ) := LinearMap.pi fun s => (F s.1 o)⁻¹ • F s.1
  have fT : ∀ y s, ET y s = T s.1 y := fun y s => rfl
  have fF : ∀ y s, EF y s = (F s.1 o)⁻¹ * F s.1 y := fun y s => rfl
  have Tinj : Function.Injective ET := (injective_iff_map_eq_zero _).2 fun y hy => T_inj hn y fun s hs => congrFun hy ⟨s, hs⟩
  have ec : ET ctr = EF o := by
    funext s; rw [fT, fF, (T_points s.1 0).2.2.2.2, inv_mul_cancel₀ (sgn _ s.2).ne']
  have ev : ∀ i, ∃ c : ℝ, 0 < c ∧ EF (x (.inl (.inl i))) = c • ET (VE i) := fun i => by
    obtain ⟨c, hc, e⟩ := lV i
    refine ⟨c, hc, funext fun s => ?_⟩
    have := e s.1.1 s.1.2 s.2
    rw [Pi.smul_apply, fT, fF, (T_points s.1 i).1, smul_eq_mul]
    rw [show F s.1 (x (.inl (.inl i))) = _ from this]
    field_simp [(sgn _ s.2).ne']
  have eu : ∀ i, ∃ c : ℝ, 0 < c ∧ EF (x (.inl (.inr i))) = c • ET (UE i) := fun i => by
    obtain ⟨c, hc, e⟩ := lU i
    refine ⟨c, hc, funext fun s => ?_⟩
    have := e s.1.2 s.1.1 s.2
    rw [Pi.smul_apply, fT, fF, (T_points s.1 i).2.2.1, smul_eq_mul]
    rw [show F s.1 (x (.inl (.inr i))) = _ from this]
    field_simp [(sgn _ s.2).ne']
  have le : LinearMap.range ET ≤ LinearMap.range EF := by
    have rc : ET ctr ∈ LinearMap.range EF := ⟨o, ec.symm⟩
    have rv : ∀ i, ET (VE i) ∈ LinearMap.range EF := fun i => by
      obtain ⟨c, hc, e⟩ := ev i
      exact ⟨c⁻¹ • x (.inl (.inl i)), by rw [map_smul, e, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩
    have ru : ∀ i, ET (UE i) ∈ LinearMap.range EF := fun i => by
      obtain ⟨c, hc, e⟩ := eu i
      exact ⟨c⁻¹ • x (.inl (.inr i)), by rw [map_smul, e, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩
    rintro _ ⟨y, rfl⟩
    obtain ⟨a, b, e1⟩ := planeV (n := n) h7 (y 0) (y 1)
    obtain ⟨a', b', e2⟩ := planeU (n := n) h7 (y 2) (y 3)
    have : y = ![y 0, y 1, 0, 0, 0] + ![0, 0, y 2, y 3, 0] + y 4 • ctr := by funext i; fin_cases i <;> simp [ctr]
    rw [this, e1, e2]
    simp only [map_add, map_sub, map_smul]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (rv _)) (Submodule.smul_mem _ _ (rv _))) (Submodule.smul_mem _ _ rc))
      (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (ru _)) (Submodule.smul_mem _ _ (ru _))) (Submodule.smul_mem _ _ rc))) (Submodule.smul_mem _ _ rc)
  have r1 : finrank ℝ (LinearMap.range ET) = 5 := by rw [LinearMap.finrank_range_of_inj Tinj]; simp
  have r2 : finrank ℝ (LinearMap.range EF) ≤ 5 := hd ▸ LinearMap.finrank_range_le EF
  have eqr : LinearMap.range ET = LinearMap.range EF := Submodule.eq_of_le_of_finrank_le le (by rw [r1]; exact r2)
  have Finj : Function.Injective EF := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have := LinearMap.finrank_range_add_finrank_ker EF
    rw [← eqr, r1, hd] at this
    omega
  let g : E5 ≃ₗ[ℝ] E := (LinearEquiv.ofInjective ET Tinj).trans ((LinearEquiv.ofEq _ _ eqr).trans (LinearEquiv.ofInjective EF Finj).symm)
  have hg : ∀ y, EF (g y) = ET y := fun y => by
    have := congrArg Subtype.val ((LinearEquiv.ofInjective EF Finj).apply_symm_apply (LinearEquiv.ofEq _ _ eqr (LinearEquiv.ofInjective ET Tinj y)))
    exact this
  have hg' : ∀ s, FB s → ∀ y, F s (g y) = F s o * T s y := fun s hs y => by
    have e := congrFun (hg y) ⟨s, hs⟩
    rw [fT, fF] at e
    rw [← e, mul_inv_cancel_left₀ (sgn _ hs).ne']
  refine ⟨o, g, Finj (by rw [hg, ec]), fun s hs => ⟨sgn _ hs, hg' s hs⟩, ?_⟩
  rintro ((i | j) | a)
  · obtain ⟨c, hc, e⟩ := ev i
    exact ⟨c, hc, Finj (by rw [e, map_smul, hg]; rfl)⟩
  · obtain ⟨c, hc, e⟩ := eu j
    exact ⟨c, hc, Finj (by rw [e, map_smul, hg]; rfl)⟩
  · -- a cap: rim vanishing and Lemma 3.1, then one rim pair outside its rim
    have hk : (fam a.1).1 ≠ .O := (by decide : ∀ i : Fin 8, (fam i).1 ≠ .O) a.1
    obtain ⟨hs, hker⟩ := holes_short h7 (fam a.1).1 hk (fce a)
    have q : ∀ s, FB s → F s (x (.inr a)) = F s o * T s (g.symm (x (.inr a))) := fun s hs => by rw [← hg' s hs, g.apply_symm_apply]
    obtain ⟨c, hc⟩ := (hker (g.symm (x (.inr a)))).1 fun s hr => by
      have hb : FB s := ⟨a, hr⟩
      have := (H s hb (.inr a)).2.2 hr
      rw [q s hb] at this
      exact (mul_eq_zero.1 this).resolve_left (sgn _ hb).ne'
    refine ⟨c, ?_, by rw [show g4 n (.inr a) = cap (fam a.1).1 (fce a) from rfl, ← map_smul, ← hc, g.apply_symm_apply]⟩
    obtain ⟨s, hb, hr⟩ : ∃ s : Cl n, FB s ∧ ¬ InBd (fam a.1).1 (fce a) s := by
      by_contra hcon
      push Not at hcon
      have h0 := T_inj hn (cap (fam a.1).1 (fce a)) fun s hb => (hs s).2.1 (hcon s hb)
      have := (hs (fce a)).1 ⟨(0, 0), by cases (fam a.1).1 <;> simp [Kind.hole], by simp [shift]⟩
      rw [h0, map_zero] at this
      exact lt_irrefl _ this
    have p1 : 0 < F s (x (.inr a)) := lt_of_le_of_ne (H s hb _).1 fun e => hr ((H s hb (.inr a)).2.1 e.symm)
    have p2 : 0 ≤ T s (cap (fam a.1).1 (fce a)) := by
      by_contra hneg
      exact absurd (hs s) fun h => (PT4.Cap.Gen.fb_fv hn s hb a) (by
        by_contra hh; exact hneg (h.2.2 hh hr).le)
    rw [q s hb, hc, map_smul, smul_eq_mul] at p1
    have p3 := (mul_pos_iff_of_pos_left (sgn _ hb)).1 p1
    rcases p2.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at p3; exact absurd p3 (lt_irrefl _)
    · exact (mul_pos_iff_of_pos_right h0).1 p3

/-- **Lemma 4.5: the standard form of a pair.** -/
theorem standard_short (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (x : V4 n → E)
    (F : Cl n → Dual ℝ E) (Z : Cl n → Submodule ℝ E)
    (H : ∀ s, FB s → ∀ a, 0 ≤ F s (x a) ∧ (F s (x a) = 0 ↔ I4 s a)) (hZ : ∀ s, FB s → finrank ℝ (Z s) ≤ 4) (hx : ∀ s, FB s → ∀ a, I4 s a → x a ∈ Z s) :
    ∃ (o : E) (g : E5 →ₗ[ℝ] E), Function.Injective g ∧ LinearMap.range g = Submodule.span ℝ (Set.range x) ∧ g ctr = o ∧
      (∀ s, FB s → 0 < F s o ∧ ∀ y, F s (g y) = F s o * T s y) ∧ ∀ a, ∃ c : ℝ, 0 < c ∧ x a = c • g (g4 n a) := by
  have d5 := (five_short hn h3 x F Z H hZ hx).1
  set S := Submodule.span ℝ (Set.range x)
  obtain ⟨o, g, h1, h2, h4⟩ := standard5 hn h3 (E := S) d5 (fun a => ⟨x a, Submodule.subset_span ⟨a, rfl⟩⟩) (fun s => (F s).comp S.subtype) H
  refine ⟨o, S.subtype.comp g.toLinearMap, S.injective_subtype.comp g.injective, ?_, by simp [h1], fun s hs => ?_, fun a => ?_⟩
  · rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  · exact h2 s hs
  · obtain ⟨c, hc, e⟩ := h4 a
    exact ⟨c, hc, congrArg Subtype.val e⟩
end
example : type_of% @PT4.Dim.pair_unique := fun hn h3 hd x F H => by
  obtain ⟨-, g, -, -, h⟩ := standard5 hn h3 hd x F H
  choose c hc using h
  exact ⟨g, c, hc⟩

end Short.Cap
