/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.ShortProofs.CapFacets
public import CountingPolytopes.ShortProofs.FiveSpace
public import CountingPolytopes.ShortProofs.StandardForm
public import Library.CapsAllDims.Cross
public import Library.CapsAllDims.EndLibrary
public import Library.CapsAllDims.Even
public import Library.CapsAllDims.Odd

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Theorem 4.1 of "Projective uniqueness and the number of convex polytopes": projective uniqueness

=== HAND PROOF
Printed: Theorem 4.1. Let w_1, ..., w_M be admissible vectors. Then the polytope with the listed vertices is projectively unique. Put δ = 0 for even d and δ = 1 for odd d. For a realization let F_s be the form of the valid cell s, and write V, A_+, A_-, W, B for the vectors that correspond to the listed vectors v, a_+, a_-, w and to the general caps.

1. The map g. For each l from 2 to k the caps of the pair (1, l) force a recursion with a constant coefficient. The closing of the polygon and the signs give the maps g_l of the regular polygons (Lemmas 4.4 and 4.5). The rays of v_0, v_1, v_2, v_3 of the first polygon are common to all pairs, and any three of these vectors are independent. So the maps g_l agree on the first polygon after a positive factor. Together they give a linear map g on ℝ^(2k+1). By Lemma 4.6 it is injective, and after a positive scaling of the forms F_(t,σ)(g(x)) = T_t(x) for each valid cell (t, σ).

2. Even d. Then g is a bijection by dimension. Put ĝ = g.

3. Odd d: the apexes. Choose an index r such that both cells (r, 1) and (r, -1) are valid (Lemma 3.3). Scale A_+ and A_- by positive numbers so that F_(r,-1)(A_+) = 2 and F_(r,1)(A_-) = 2. The form F_(r,-1) - F_(r,1) has the values 2 and -2 at A_+ and A_-, and by dimension its kernel is the image of g. So A_+ + A_- = g(z) with T_r(z) = 2. Since F_(t,1) is zero at A_+ and F_(t,-1) is zero at A_-, for valid cells
  F_(t,1)(A_+) = 0,   F_(t,-1)(A_+) = T_t(z).      (*)

4. Odd d: the linking caps. Let w = (y; u; h) be one of the two linking caps. A_+ is not in the image of g, so the corresponding vector is B = g(x) + β A_+. By (*), F_(t,1)(B) = T_t(x) and F_(t,-1)(B) = T_t(x + β z). For each sign σ the forms T_t of the valid cells (t, σ) that are zero at w have rank 2k by the definition of linking caps, and they are zero at (y; h - σ u). So x is a multiple of (y; h - u), and x + β z is a multiple of (y; h + u). These two lines are different, because y and u are not zero. If β = 0, then x is on both lines, so x = 0 and B = 0, which is false. So β z is not zero and z is in the plane of (y; 0) and o. The second linking cap (y'; u'; h') gives the plane of (y'; 0) and o. Since y and y' are independent, the two planes meet in the line of o. Since T_r(z) = 2, we get z = 2 o.

5. Odd d: the extension. Extend g from the space u = 0 by ĝ(a_+) = A_+. This is a bijection. It takes a_- = 2 o - a_+ to A_-. By (*), F_s(ĝ(x)) = T_s(x) also at a_+, so it holds everywhere, for each valid cell s.

6. The end. In both cases let x be a listed vector and X the corresponding vector. If a valid form T_s is zero at x, then F_s(X) = 0, so T_s is zero at ĝ⁻¹(X). By Lemma 3.4, ĝ⁻¹(X) = λ x. Some valid T_s is not zero at x by Lemma 4.6. Then λ = F_s(X) / T_s(x) > 0. So ĝ takes each listed vector to a positive multiple of the corresponding vector, and the polytope is projectively unique.

=== STATEMENTS
* rigid_even_short : Theorem 4.1 for d = 2k, with k = m + 1 and m ≥ 1. The `example` compares it with the library theorem `PT4.Dim.even_poly`: the statements are the same.
* rigid_odd_short : Theorem 4.1 for d = 2k + 1. The `example` compares it with `PT4.Dim.odd_poly`: the statements are the same.
Both statements have two parts. `HPoly` : the listed points are the vertices of a polytope of full dimension (Proposition 3.5). `HPU` : for each family of vectors with the same faces there are a linear bijection and positive factors that take the listed vectors to it. This is the definition of projectively unique in Section 2 of the paper.
* pair_core_short : the use of Lemmas 4.3, 4.4 and 4.5 for one pair. vertex_factor : part 6.
Conventions and differences: n ≥ 55 and 3 invertible modulo n are the hypotheses of the paper. `AdmE` and `AdmO` are the definition of admissible vectors. In the odd case the Lean coordinates are (y; h - u) and 2u. So the vector (0, 1) is one half of a_+, and the Lean map is ĝ(y, r) = g(y) + (r / 2) A_+.
Lemmas 3.3, 4.2 and 4.6 stand before this proof in the paper, and Lean takes them from the library.
-/

open Module

namespace Short.Cap
open PT4.Cap PT4.Dim PT4.Cap.Ker PT4.Cap.Comb

/-- **One pair of blocks: Lemmas 4.3, 4.4 and 4.5.** -/
theorem pair_core_short {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {n : ℕ} [NeZero n] (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (y : V4 n → E)
    (K : ∀ s : Cl n, ∃ (f : Dual ℝ E) (Z : Submodule ℝ E), FB s → finrank ℝ Z ≤ 4 ∧ ∀ a, (0 ≤ f (y a) ∧ (f (y a) = 0 ↔ I4 s a)) ∧ (I4 s a → y a ∈ Z)) :
    ∃ (g : E5 →ₗ[ℝ] E) (c : V4 n → ℝ), Function.Injective g ∧ ∀ a, 0 < c a ∧ y a = c a • g (g4 n a) := by
  choose f Z hK using K
  obtain ⟨_, g, hg, _, _, _, h⟩ := standard_short hn h3 y f Z (fun s hs a => ((hK s hs).2 a).1) (fun s hs => (hK s hs).1) (fun s hs a => ((hK s hs).2 a).2)
  choose c hc using h
  exact ⟨g, c, hg, hc⟩

open PT4.Dim.Cross in
theorem pair_even_short {n : ℕ} [NeZero n] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {m : ℕ} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hd : finrank ℝ E = 2 * (m + 1) + 1) (x : Bs m n → E) (F : Ce (m + 1) n → Dual ℝ E)
    (H : ∀ t : Ce (m + 1) n, (∀ l : Fin m, FB (t 0, t l.succ)) → ∀ a, 0 ≤ F t (x a) ∧ (F t (x a) = 0 ↔ TT t (bs a) = 0)) (l : Fin m) :
    ∃ (g : E5 →ₗ[ℝ] E) (c : V4 n → ℝ), Function.Injective g ∧ ∀ a, 0 < c a ∧ x (pr l a) = c a • g (g4 n a) := by
  refine pair_core_short hn h3 (fun a => x (pr l a)) ?_
  rintro ⟨t, r⟩
  obtain ⟨c, hc⟩ := col_three h3 t
  by_cases hs : FB (t, r)
  swap
  · exact ⟨0, ⊥, fun h => absurd h hs⟩
  have b0 : BC (crs l t r c 0) := crs_BC hs hc fun _ => .inl rfl
  have b1 : ∀ (j : Fin m) (b : Bool), BC (crs l t r c (off n j b)) := fun j b => crs_BC hs hc (off_step j b)
  obtain ⟨Z, hZ, mZ⟩ := ker_dim (J := {j : Fin m // j ≠ l} × Bool) (F (crs l t r c 0)) (fun i => F (crs l t r c (off n i.1.1 i.2))) (fun j => x (.inl (j.1.1.succ, nb c j.2)))
    (x (pr l (.inl (.inl (t + 1)))))
    (fun h => by
      have h' := (on_pair hn b0 _).1 ((H _ b0 _).2.1 h)
      obtain ⟨o1, o2⟩ := small hn
      rcases h' with h' | h'
      · exact o1 (add_eq_left.1 h'.symm)
      · exact o2 (by have h'' : t = t + 1 + 1 := h'; linear_combination -h''))
    (fun j => (H _ b0 _).2.2 ((vert hn b0 j.1.1 j.1.2 j.2).2 (.inl rfl)))
    (fun i j hij => (H _ (b1 _ _) _).2.2 ((vert hn (b1 _ _) j.1.1 j.1.2 j.2).2 (off_other i.1.1 j.1.1 i.2 j.2 (ne_val hij))))
    (fun j h => off_self hn j.1.1 j.2 ((vert hn (b1 _ _) j.1.1 j.1.2 j.2).1 ((H _ (b1 _ _) _).2.1 h)))
  refine ⟨F (crs l t r c 0), Z, fun _ => ⟨?_, fun a => ⟨⟨(H _ b0 _).1, (H _ b0 _).2.trans (on_pair hn b0 a)⟩, fun ha => ?_⟩⟩⟩
  · rw [card_J, hd] at hZ
    have := l.pos
    omega
  · exact mZ _ ((H _ b0 _).2.2 ((on_pair hn b0 a).2 ha)) fun j => (H _ (b1 _ _) _).2.2 ((on_pair hn (b1 _ _) a).2 ha)
open PT4.Dim.Cross in
theorem pair_odd_short {n : ℕ} [NeZero n] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {m : ℕ} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hd : finrank ℝ E = 2 * (m + 1) + 2) (x : Bs m n → E) (F : Ce (m + 1) n × Bool → Dual ℝ E) (A : E)
    (H : ∀ t : Ce (m + 1) n, (∀ l : Fin m, FB (t 0, t l.succ)) → ∀ b a, 0 ≤ F (t, b) (x a) ∧ (F (t, b) (x a) = 0 ↔ TT t (bs a) = 0))
    (hA : ∀ t : Ce (m + 1) n, (∀ l : Fin m, FB (t 0, t l.succ)) → F (t, false) A = 0 ∧ 0 < F (t, true) A) (l : Fin m) :
    ∃ (g : E5 →ₗ[ℝ] E) (c : V4 n → ℝ), Function.Injective g ∧ ∀ a, 0 < c a ∧ x (pr l a) = c a • g (g4 n a) := by
  refine pair_core_short hn h3 (fun a => x (pr l a)) ?_
  rintro ⟨t, r⟩
  obtain ⟨c, hc⟩ := col_three h3 t
  by_cases hs : FB (t, r)
  swap
  · exact ⟨0, ⊥, fun h => absurd h hs⟩
  have b0 : BC (crs l t r c 0) := crs_BC hs hc fun _ => .inl rfl
  have b1 : ∀ (j : Fin m) (b : Bool), BC (crs l t r c (off n j b)) := fun j b => crs_BC hs hc (off_step j b)
  obtain ⟨Z, hZ, mZ⟩ := ker_dim (J := Option ({j : Fin m // j ≠ l} × Bool)) (F (crs l t r c 0, false))
    (fun i => i.elim (F (crs l t r c 0, true)) fun i => F (crs l t r c (off n i.1.1 i.2), false)) (fun j => j.elim A fun j => x (.inl (j.1.1.succ, nb c j.2)))
    (x (pr l (.inl (.inl (t + 1)))))
    (fun h => by
      have h' := (on_pair hn b0 _).1 ((H _ b0 _ _).2.1 h)
      obtain ⟨o1, o2⟩ := small hn
      rcases h' with h' | h'
      · exact o1 (add_eq_left.1 h'.symm)
      · exact o2 (by have h'' : t = t + 1 + 1 := h'; linear_combination -h''))
    (by
      rintro (_ | j)
      · exact (hA _ b0).1
      · exact (H _ b0 _ _).2.2 ((vert hn b0 j.1.1 j.1.2 j.2).2 (.inl rfl)))
    (by
      rintro (_ | i) (_ | j) hij
      · exact absurd rfl hij
      · exact (H _ b0 _ _).2.2 ((vert hn b0 j.1.1 j.1.2 j.2).2 (.inl rfl))
      · exact (hA _ (b1 _ _)).1
      · exact (H _ (b1 _ _) _ _).2.2 ((vert hn (b1 _ _) j.1.1 j.1.2 j.2).2 (off_other i.1.1 j.1.1 i.2 j.2 (ne_val fun e => hij (congrArg some e)))))
    (by
      rintro (_ | j)
      · exact (hA _ b0).2.ne'
      · exact fun h => off_self hn j.1.1 j.2 ((vert hn (b1 _ _) j.1.1 j.1.2 j.2).1 ((H _ (b1 _ _) _ _).2.1 h)))
  refine ⟨F (crs l t r c 0, false), Z, fun _ => ⟨?_, fun a => ⟨⟨(H _ b0 _ _).1, (H _ b0 _ _).2.trans (on_pair hn b0 a)⟩, fun ha => ?_⟩⟩⟩
  · rw [Fintype.card_option, card_J, hd] at hZ
    have := l.pos
    omega
  · refine mZ _ ((H _ b0 _ _).2.2 ((on_pair hn b0 a).2 ha)) ?_
    rintro (_ | j)
    · exact (H _ b0 _ _).2.2 ((on_pair hn b0 a).2 ha)
    · exact (H _ (b1 _ _) _ _).2.2 ((on_pair hn (b1 _ _) a).2 ha)

/-- The last paragraph of the proof: `g⁻¹ X = λ x` by Lemma 3.4, some valid form is not zero at `x`, and `λ = F_s(X) / T_s(x) > 0`. -/
theorem vertex_factor {S E' Λ V : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup E'] [Module ℝ E'] (T : Λ → Dual ℝ S) (ok : Λ → Prop) (X : V → S)
    (ker : ∀ a y, (∀ s, ok s → T s (X a) = 0 → T s y = 0) → ∃ r : ℝ, y = r • X a) (nn : ∀ s, ok s → ∀ a, 0 ≤ T s (X a)) (nz : ∀ a, ∃ s, ok s ∧ T s (X a) ≠ 0)
    (Θ : S ≃ₗ[ℝ] E') (F : Λ → Dual ℝ E') (μ : Λ → ℝ) (hμ : ∀ s, ok s → 0 < μ s) (hF : ∀ s, ok s → ∀ y, F s (Θ y) = μ s * T s y)
    (x' : V → E') (H : ∀ s, ok s → ∀ a, 0 ≤ F s (x' a) ∧ (F s (x' a) = 0 ↔ T s (X a) = 0)) : ∃ c : V → ℝ, ∀ a, 0 < c a ∧ x' a = c a • Θ (X a) := by
  have val : ∀ s, ok s → ∀ a, F s (x' a) = μ s * T s (Θ.symm (x' a)) := fun s hs a => by rw [← hF s hs, Θ.apply_symm_apply]
  have line : ∀ a, ∃ r : ℝ, Θ.symm (x' a) = r • X a := fun a => ker a _ fun s hs h0 => by
    have := (H s hs a).2.mpr h0
    rw [val s hs] at this
    exact (mul_eq_zero.mp this).resolve_left (hμ s hs).ne'
  choose c hc using line
  refine ⟨c, fun a => ?_⟩
  have hx : x' a = c a • Θ (X a) := by rw [← map_smul, ← hc, Θ.apply_symm_apply]
  refine ⟨?_, hx⟩
  obtain ⟨s, hs, h0⟩ := nz a
  have pT : 0 < T s (X a) := (nn s hs a).lt_of_ne' h0
  have pF : 0 < F s (x' a) := (H s hs a).1.lt_of_ne' fun e => h0 ((H s hs a).2.mp e)
  have q : c a = F s (x' a) / (μ s * T s (X a)) := by
    rw [hx, map_smul, hF s hs, smul_eq_mul, mul_div_cancel_right₀ _ (mul_pos (hμ s hs) pT).ne']
  rw [q]
  exact div_pos pF (mul_pos (hμ s hs) pT)

section
variable {n : ℕ} [NeZero n] {m : ℕ} {κ : Type}

theorem finrank_SpO (k : ℕ) : finrank ℝ (Sp k × ℝ) = 2 * k + 2 := by rw [Module.finrank_prod, finrank_Sp, Module.finrank_self]

/-- `F ∘ G` is a positive multiple of `T` when it has the sign pattern of `T` at the polygon vertices (equation (g) and Lemma 4.6) -/
theorem scaled (hn : 7 ≤ n) {E' : Type} [AddCommGroup E'] [Module ℝ E'] (x : Bs m n → E') (G : Sp (m + 1) →ₗ[ℝ] E') (C : Bs m n → ℝ) (hC : ∀ a, 0 < C a ∧ x a = C a • G (bs a))
    (t : Ce (m + 1) n) (F : Dual ℝ E') (H : ∀ a, 0 ≤ F (x a) ∧ (F (x a) = 0 ↔ TT t (bs a) = 0)) : 0 < F (G (ctrS (m + 1))) ∧ ∀ y, F (G y) = F (G (ctrS (m + 1))) * TT t y := by
  refine form_pos hn t (F.comp G) (fun l j => ?_) 0
  have h1 := H (.inl (l, j))
  obtain ⟨c0, e⟩ := hC (.inl (l, j))
  rw [e, map_smul, smul_eq_mul] at h1
  exact ⟨(mul_nonneg_iff_of_pos_left c0).1 h1.1, fun e => h1.2.1 (by rw [show F (G (bs (.inl (l, j)))) = 0 from e, mul_zero]),
    fun e => (mul_eq_zero.1 (h1.2.2 e)).resolve_left c0.ne'⟩

/-- **Projective uniqueness for even `d`, with the vertices given as vectors.** -/
theorem hpu_even_short (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1)} (hw : AdmE n w) : PU6.HPU (gd n w) := by
  have hn7 : 7 ≤ n := by omega
  intro E' _ _ _ hd x' hF
  have nn : ∀ t : Ce (m + 1) n, Vl w t → ∀ a, 0 ≤ TT t (gd n w a) := by
    rintro t ht (a | a)
    · exact bs_nonneg hn7 hm t ht.1 a
    · exact ht.2 a
  have key : ∀ t : Ce (m + 1) n, ∃ F : Dual ℝ E', Vl w t → ∀ a, 0 ≤ F (x' a) ∧ (F (x' a) = 0 ↔ TT t (gd n w a) = 0) := by
    intro t
    by_cases ht : Vl w t
    · obtain ⟨F, h⟩ := hF (TT t) (nn t ht)
      exact ⟨F, fun _ => h⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose F H using key
  have hd' : finrank ℝ E' = 2 * (m + 1) + 1 := by rw [hd, finrank_Sp]
  choose g c hg hc using fun l : Fin m => pair_even_short hn h3 hd' (fun a => x' (.inl a)) F (fun t ht a => H t (BC.vl hn hm hw ht) (.inl a)) l
  obtain ⟨G, C, hC⟩ := glue_pairs hn7 hm (fun a => x' (.inl a)) g c hg hc
  have hmul := fun t ht => scaled hn7 (fun a => x' (.inl a)) G C hC t (F t) fun a => H t ht (.inl a)
  have inj : Function.Injective G := (injective_iff_map_eq_zero _).2 fun y hy => apexed hn h3 hm y fun t ht => by
    obtain ⟨p1, p2⟩ := hmul t (BC.vl hn hm hw ht)
    have := p2 y
    rw [hy, map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left p1.ne'
  obtain ⟨k, hk⟩ := vertex_factor (fun t => TT t) (Vl w) (gd n w) (fun a y h => kernel_even_short hn h3 hm hw a y h) nn
    (fun a => by
      by_contra hcon
      push Not at hcon
      obtain ⟨l, hl⟩ := (hpoly_even_short hn h3 hm hw).pos
      have := hl a
      rw [apexed hn h3 hm _ fun t ht => hcon t (BC.vl hn hm hw ht), map_zero] at this
      exact lt_irrefl _ this) (LinearEquiv.ofInjectiveOfFinrankEq G inj (by rw [hd', finrank_Sp])) F (fun t => F t (G (ctrS (m + 1)))) (fun t ht => (hmul t ht).1) (fun t ht y => (hmul t ht).2 y) x' H
  exact ⟨_, k, hk⟩

theorem TO_z (s : Ce (m + 1) n × Bool) (y : Sp (m + 1)) : TO s (y, 0) = TT s.1 y := by
  obtain ⟨t, b⟩ := s
  cases b
  · rw [TO_false]
  · rw [TO_true]; exact add_zero _

set_option maxHeartbeats 400000 in
/-- **Projective uniqueness for odd `d`, with the vertices given as vectors.** -/
theorem hpu_odd_short (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1) × ℝ} (hw : AdmO n w) : PU6.HPU (go n w) := by
  have hn7 : 7 ≤ n := by omega
  intro E' _ _ _ hd x' hF
  have ap1 : ∀ t : Ce (m + 1) n, TO (t, false) (ap (m + 1) false) = 0 ∧ TO (t, true) (ap (m + 1) false) = 1 ∧ TO (t, false) (ap (m + 1) true) = 1 ∧ TO (t, true) (ap (m + 1) true) = 0 := by
    intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [TO_false]; exact map_zero _
    · rw [TO_true]; simp [ap]
    · rw [TO_false]; exact TT_ctr t
    · rw [TO_true]; show TT t (ctrS (m + 1)) + (-1) = 0; rw [TT_ctr]; ring
  have nn : ∀ s : Ce (m + 1) n × Bool, Vlo w s → ∀ a, 0 ≤ TO s (go n w a) := by
    rintro ⟨t, e⟩ hs ((b | a) | a)
    · obtain ⟨h1, h2, h3, h4⟩ := ap1 t
      cases b <;> cases e
      · exact h1.ge
      · exact h2.ge.trans' zero_le_one
      · exact h3.ge.trans' zero_le_one
      · exact h4.ge
    · show 0 ≤ TO (t, e) (bs a, 0)
      rw [TO_z]; exact bs_nonneg hn7 hm t hs.1 a
    · exact hs.2 a
  -- the valid forms separate
  have sepO : ∀ y : Sp (m + 1) × ℝ, (∀ s : Ce (m + 1) n × Bool, Vlo w s → TO s y = 0) → y = 0 := by
    intro y h
    have z1 := apexed hn h3 hm y.1 fun t ht => by have := h (t, false) (BC.vlo hn hm hw ht false); rwa [TO_false] at this
    obtain ⟨c, hc⟩ := col_three (n := n) h3 0
    have hb : BC (crs (⟨0, hm⟩ : Fin m) 0 c c 0) := crs_BC hc.1 hc fun _ => .inl rfl
    have := h _ (BC.vlo hn hm hw hb true)
    rw [TO_true, z1, map_zero, zero_add] at this
    exact Prod.ext z1 this
  have key : ∀ s : Ce (m + 1) n × Bool, ∃ F : Dual ℝ E', Vlo w s → ∀ a, 0 ≤ F (x' a) ∧ (F (x' a) = 0 ↔ TO s (go n w a) = 0) := by
    intro s
    by_cases hs : Vlo w s
    · obtain ⟨F, h⟩ := hF (TO s) (nn s hs)
      exact ⟨F, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose F H using key
  have hd' : finrank ℝ E' = 2 * (m + 1) + 2 := by rw [hd, finrank_SpO]
  have H1 : ∀ s : Ce (m + 1) n × Bool, Vlo w s → ∀ a, 0 ≤ F s (x' (.inl (.inr a))) ∧ (F s (x' (.inl (.inr a))) = 0 ↔ TT s.1 (bs a) = 0) := by
    intro s hs a
    have := H s hs (.inl (.inr a))
    rwa [show go n w (.inl (.inr a)) = (bs a, 0) from rfl, TO_z] at this
  -- the injection `g`
  obtain ⟨G, C, hC⟩ : ∃ (G : Sp (m + 1) →ₗ[ℝ] E') (C : Bs m n → ℝ), ∀ a, 0 < C a ∧ x' (.inl (.inr a)) = C a • G (bs a) := by
    choose g c hg hc using fun l : Fin m => pair_odd_short hn h3 hd' (fun a => x' (.inl (.inr a))) F (x' (.inl (.inl false))) (fun t ht b a => H1 (t, b) (BC.vlo hn hm hw ht b) a)
      (fun t ht => ⟨(H _ (BC.vlo hn hm hw ht false) (.inl (.inl false))).2.2 (ap1 t).1,
        lt_of_le_of_ne (H _ (BC.vlo hn hm hw ht true) (.inl (.inl false))).1 fun e => one_ne_zero ((ap1 t).2.1.symm.trans ((H _ (BC.vlo hn hm hw ht true) (.inl (.inl false))).2.1 e.symm))⟩) l
    exact glue_pairs hn7 hm (fun a => x' (.inl (.inr a))) g c hg hc
  -- normalize the forms: `Φ s ∘ g = T`
  have hs0 : ∀ s : Ce (m + 1) n × Bool, Vlo w s → 0 < F s (G (ctrS (m + 1))) ∧ ∀ y, F s (G y) = F s (G (ctrS (m + 1))) * TT s.1 y := by
    intro s hs
    exact scaled hn7 (fun a => x' (.inl (.inr a))) G C hC s.1 (F s) (H1 s hs)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Ce (m + 1) n × Bool → Dual ℝ E', ∀ s v, Φ s v = (F s (G (ctrS (m + 1))))⁻¹ * F s v := by
    refine ⟨fun s => (F s (G (ctrS (m + 1))))⁻¹ • F s, fun s v => ?_⟩
    simp only [LinearMap.smul_apply, smul_eq_mul]
  have ΦG : ∀ s, Vlo w s → ∀ y, Φ s (G y) = TT s.1 y := fun s hs y => by rw [hΦ, (hs0 s hs).2 y, inv_mul_cancel_left₀ (hs0 s hs).1.ne']
  have HΦ : ∀ s, Vlo w s → ∀ a, 0 ≤ Φ s (x' a) ∧ (Φ s (x' a) = 0 ↔ TO s (go n w a) = 0) := fun s hs a => by
    have p1 := inv_pos.2 (hs0 s hs).1
    rw [hΦ]
    exact ⟨mul_nonneg p1.le (H s hs a).1, by rw [mul_eq_zero, or_iff_right p1.ne']; exact (H s hs a).2⟩
  -- one cell with both signs valid
  obtain ⟨r, hr⟩ : ∃ r : Ce (m + 1) n, BC r := by
    obtain ⟨c, hc⟩ := col_three (n := n) h3 0
    exact ⟨_, crs_BC (l := (⟨0, hm⟩ : Fin m)) (e := fun _ => 0) hc.1 hc fun _ => .inl rfl⟩
  have v0 := BC.vlo hn hm hw hr false
  have v1 := BC.vlo hn hm hw hr true
  have pos : ∀ s, Vlo w s → ∀ a, TO s (go n w a) ≠ 0 → 0 < Φ s (x' a) := fun s hs a h => lt_of_le_of_ne (HΦ s hs a).1 fun e => h ((HΦ s hs a).2.1 e.symm)
  -- rescale the apexes
  obtain ⟨α, hα, P, hP⟩ : ∃ α : ℝ, 0 < α ∧ ∃ P, P = α • x' (.inl (.inl false)) ∧ Φ (r, true) P = 2 := by
    have h := pos _ v1 (.inl (.inl false)) (by show TO (r, true) (ap (m + 1) false) ≠ 0; rw [(ap1 r).2.1]; exact one_ne_zero)
    exact ⟨2 / Φ (r, true) (x' (.inl (.inl false))), by positivity, _, rfl, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h.ne']⟩
  obtain ⟨β, hβ, N, hN⟩ : ∃ β : ℝ, 0 < β ∧ ∃ N, N = β • x' (.inl (.inl true)) ∧ Φ (r, false) N = 2 := by
    have h := pos _ v0 (.inl (.inl true)) (by show TO (r, false) (ap (m + 1) true) ≠ 0; rw [(ap1 r).2.2.1]; exact one_ne_zero)
    exact ⟨2 / Φ (r, false) (x' (.inl (.inl true))), by positivity, _, rfl, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h.ne']⟩
  have P0 : ∀ t : Ce (m + 1) n, Vlo w (t, false) → Φ (t, false) P = 0 := fun t ht => by
    rw [hP.1, map_smul, (HΦ _ ht (.inl (.inl false))).2.2 (ap1 t).1, smul_zero]
  have N0 : ∀ t : Ce (m + 1) n, Vlo w (t, true) → Φ (t, true) N = 0 := fun t ht => by
    rw [hN.1, map_smul, (HΦ _ ht (.inl (.inl true))).2.2 (ap1 t).2.2.2, smul_zero]
  have injG : Function.Injective G := (injective_iff_map_eq_zero _).2 fun y hy => apexed hn h3 hm y fun t ht => by
    rw [← ΦG (t, false) (BC.vlo hn hm hw ht false) y, hy, map_zero]
  -- `𝒢 = im g` is the kernel of the difference of the two forms at `r`
  obtain ⟨z, hz⟩ : ∃ z, P + N = G z := by
    have hD : (Φ (r, true) - Φ (r, false)) ≠ 0 := fun h => by
      have := congrArg (fun φ : Dual ℝ E' => φ P) h
      simp only [LinearMap.sub_apply, hP.2, P0 r v0, LinearMap.zero_apply] at this
      norm_num at this
    have le : LinearMap.range G ≤ LinearMap.ker (Φ (r, true) - Φ (r, false)) := by
      rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, ΦG _ v1, ΦG _ v0, sub_self]
    have r1 : finrank ℝ (LinearMap.range G) = 2 * (m + 1) + 1 := by rw [LinearMap.finrank_range_of_inj injG, finrank_Sp]
    have r2 : finrank ℝ (LinearMap.ker (Φ (r, true) - Φ (r, false))) < finrank ℝ E' :=
      Submodule.finrank_lt fun h => hD (LinearMap.ker_eq_top.1 h)
    have e := Submodule.eq_of_le_of_finrank_le le (by omega)
    have : P + N ∈ LinearMap.range G := by
      rw [e, LinearMap.mem_ker, LinearMap.sub_apply, map_add, map_add, hP.2, N0 r v1, P0 r v0, hN.2]; ring
    obtain ⟨z, hz⟩ := this
    exact ⟨z, hz.symm⟩
  have Tz : TT r z = 2 := by rw [← ΦG _ v0 z, ← hz, map_add, P0 r v0, hN.2, zero_add]
  -- equation (apex)
  have P1 : ∀ t : Ce (m + 1) n, Vlo w (t, true) → Φ (t, true) P = TT t z := fun t ht => by rw [← ΦG _ ht z, ← hz, map_add, N0 t ht, add_zero]
  have Pn : ∀ y, G y ≠ P := by
    intro y hy
    have e0 := ΦG _ v0 y
    have e1 := ΦG _ v1 y
    rw [hy, P0 r v0] at e0
    rw [hy, hP.2] at e1
    exact two_ne_zero (e1.trans e0.symm)
  -- the extension of `g` with `ĝ(a_+) = A_+`; the coordinates are `(y; h - u)` and `2u`
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (Sp (m + 1) × ℝ) →ₗ[ℝ] E', ∀ y r, Ψ (y, r) = G y + (r / 2) • P :=
    ⟨G.coprod (LinearMap.toSpanSingleton ℝ E' ((1 / 2 : ℝ) • P)), fun y r => by simp [smul_smul, div_eq_mul_inv]⟩
  have injΨ : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨y, ρ⟩ h
    rw [hΨ] at h
    by_cases hr : ρ = 0
    · rw [hr, zero_div, zero_smul, add_zero] at h
      rw [injG (h.trans (map_zero G).symm), hr]; rfl
    · exfalso
      refine Pn (-((ρ / 2)⁻¹) • y) ?_
      rw [map_smul, eq_neg_of_add_eq_zero_left h, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ (div_ne_zero hr two_ne_zero), one_smul]
  let Θ : (Sp (m + 1) × ℝ) ≃ₗ[ℝ] E' := LinearEquiv.ofInjectiveOfFinrankEq Ψ injΨ (by rw [hd', finrank_SpO])
  have nz : ∀ a, ∃ s : Ce (m + 1) n × Bool, Vlo w s ∧ TO s (go n w a) ≠ 0 := by
    intro a
    by_contra hcon
    push Not at hcon
    obtain ⟨l, hl⟩ := (hpoly_odd_short hn h3 hm hw).pos
    have := hl a
    rw [sepO _ hcon, map_zero] at this
    exact lt_irrefl _ this
  -- a linking cap
  have link : ∀ a, Lk n w a → (w a).1.1 ≠ 0 → ∃ p q : ℝ, z = p • (w a).1 + q • ctrS (m + 1) := by
    rintro a ⟨u0, L1, L2⟩ hne
    obtain ⟨⟨x, β⟩, hB⟩ := Θ.surjective (x' (.inr a))
    replace hB : x' (.inr a) = G x + (β / 2) • P := by rw [← hB]; exact hΨ x β
    obtain ⟨c, hc⟩ := L1 x fun t ht h0 => by
      have := (HΦ _ ht (.inr a)).2.2 h0
      rwa [hB, map_add, map_smul, P0 t ht, smul_zero, add_zero, ΦG _ ht] at this
    obtain ⟨c', hc'⟩ := L2 (x + (β / 2) • z) fun t ht h0 => by
      have := (HΦ _ ht (.inr a)).2.2 h0
      rw [hB, map_add, map_smul, P1 t ht, ΦG _ ht] at this
      rw [map_add, map_smul]; exact this
    -- the two lines differ, so `β ≠ 0`
    have b0 : β / 2 ≠ 0 := by
      intro b0
      rw [b0, zero_smul, add_zero, hc] at hc'
      have e1 : c • (w a).1.1 = c' • (w a).1.1 := by have := congrArg Prod.fst hc'; simpa [ctrS] using this
      have e2 : c * (w a).1.2 = c' * ((w a).1.2 + (w a).2 * 1) := congrArg Prod.snd hc'
      have e3 : c = c' := smul_left_injective ℝ hne e1
      have e4 : c * (w a).2 = 0 := by rw [← e3] at e2; linarith
      have c0 := (mul_eq_zero.1 e4).resolve_right u0
      have x0 : x' (.inr a) = 0 := by rw [hB, b0, hc, c0]; simp
      obtain ⟨s, hs, hi⟩ := nz (.inr a)
      exact hi ((HΦ s hs (.inr a)).2.1 (by rw [x0, map_zero]))
    refine ⟨(β / 2)⁻¹ * (c' - c), (β / 2)⁻¹ * (c' * (w a).2), ?_⟩
    have e : (β / 2) • z = (c' - c) • (w a).1 + (c' * (w a).2) • ctrS (m + 1) := by
      rw [eq_sub_of_add_eq' hc', hc]; module
    calc z = (β / 2)⁻¹ • ((β / 2) • z) := by rw [smul_smul, inv_mul_cancel₀ b0, one_smul]
      _ = _ := by rw [e, smul_add, smul_smul, smul_smul]
  -- the two planes meet in the line of the centre, and `T_r(z) = 2`
  have z2 : z = (2 : ℝ) • ctrS (m + 1) := by
    obtain ⟨a, b, La, Lb, ind⟩ := hw.lk
    obtain ⟨p, q, e⟩ := link a La fun h => one_ne_zero (ind 1 0 (by rw [h, smul_zero, zero_smul])).1
    obtain ⟨p', q', e'⟩ := link b Lb fun h => one_ne_zero (ind 0 1 (by rw [h, smul_zero, zero_smul])).2
    have h1 : p • (w a).1.1 = p' • (w b).1.1 := by
      have := congrArg Prod.fst (e.symm.trans e')
      simpa [ctrS] using this
    rw [(ind _ _ h1).1, zero_smul, zero_add] at e
    rw [e, map_smul, TT_ctr, smul_eq_mul, mul_one] at Tz
    rw [e, Tz]
  -- `F_s ∘ ĝ = T_s` for every valid `s`
  have ΦΘ : ∀ s, Vlo w s → ∀ y, Φ s (Θ y) = 1 * TO s y := by
    rintro ⟨t, b⟩ hs ⟨y, ρ⟩
    rw [show Θ (y, ρ) = G y + (ρ / 2) • P from hΨ y ρ, map_add, map_smul, ΦG _ hs, one_mul]
    cases b
    · rw [P0 t hs, smul_zero, add_zero, TO_false]
    · rw [P1 t hs, z2, map_smul, TT_ctr, TO_true, smul_eq_mul, smul_eq_mul, mul_one, div_mul_cancel₀ _ two_ne_zero]
  obtain ⟨k, hk⟩ := vertex_factor (fun s => TO s) (Vlo w) (go n w) (fun a y h => kernel_odd_short hn h3 hm hw a y h) nn nz Θ Φ (fun _ => 1) (fun _ _ => one_pos) ΦΘ x' HΦ
  exact ⟨Θ, k, hk⟩

/-- **Theorem 4.1, even `d`: the listed points are the vertices, and the polytope is projectively unique.** -/
theorem rigid_even_short (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) (w : κ → Sp (m + 1)) (hw : AdmE n w) : PU6.HPoly (gd n w) ∧ PU6.HPU (gd n w) :=
  ⟨hpoly_even_short hn h3 hm hw, hpu_even_short hn h3 hm hw⟩
/-- **Theorem 4.1, odd `d`: the listed points are the vertices, and the polytope is projectively unique.** -/
theorem rigid_odd_short (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) (w : κ → Sp (m + 1) × ℝ) (hw : AdmO n w) : PU6.HPoly (go n w) ∧ PU6.HPU (go n w) :=
  ⟨hpoly_odd_short hn h3 hm hw, hpu_odd_short hn h3 hm hw⟩
end
end Short.Cap
example : type_of% @PT4.Dim.even_poly := @Short.Cap.rigid_even_short
example : type_of% @PT4.Dim.odd_poly := @Short.Cap.rigid_odd_short
