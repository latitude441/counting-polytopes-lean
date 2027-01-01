/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.ShortProofs.Rigidity

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Lemma 4.6 of "Projective uniqueness and the number of convex polytopes": the map g on the forms of the valid cells

=== HAND PROOF
Printed: Lemma 4.6. (a) For each valid cell (t, σ) there is a number μ > 0 with F_(t,σ) ∘ g = μ T_t. (b) If x is in the space of the listed vectors and T_s(x) = 0 for all valid cells s, then x = 0. In particular, g is injective.

Setting. w_1, ..., w_M are admissible vectors. A realization gives one vector X_a in a space E* for each listed vector x_a, and one form F_s on E* for each valid cell s, with
  F_s(X_a) ≥ 0,   F_s(X_a) = 0 if and only if T_s(x_a) = 0.      (F)
For l = 2, ..., k the linear map g_l : ℝ⁵ → E* takes the standard vectors of the pair (1, l) to positive multiples of the corresponding vectors X_a (Lemma 4.5). After a positive scaling all g_l agree on the vectors (y, 0, h). The map g is
  g(y_1, ..., y_k; h) = g_2(y_1, 0, h) + Σ_(l ≥ 2) g_l(0, y_l, 0).      (g)

0. The scaling is possible. The maps g_2 and g_l take each of the four vectors v_0, v_1, v_2, v_3 of the first polygon to multiples of the same vector. Any three of these vectors are independent, and v_3 is a combination of v_0, v_1, v_2 with three coefficients that are not 0. So g_2 = ρ g_l on the space of the vectors (y, 0, h), with one number ρ > 0. Replace g_l by ρ g_l.

1. By (g), g is equal to g_l on the space of the pair (1, l): g_2 and g_l agree on the vectors (y, 0, h), and the other summands are 0. So g takes each polygon vertex v^l_j and each pair cap (without the coordinate u) to a positive multiple of the corresponding vector.

2. Part (a). Let (t, σ) be a valid cell. By step 1 and (F) the form F_(t,σ) ∘ g is not negative at all polygon vertices v^l_j, and it is 0 at v^l_j if and only if T_t is 0 there. So both forms are 0 at the 2k independent vectors v^l_(t_l - 1), v^l_(t_l). The space has dimension 2k + 1 and T_t is not 0. So F_(t,σ) ∘ g = μ T_t for a number μ. At v^1_(t_1 + 1) both forms are positive, so μ > 0. The number μ is the value of F_(t,σ) ∘ g at o = (0; 1), because T_t(o) = 1.

3. Part (b). Let T_s(x) = 0 for all valid s. By Lemma 3.4 for v^1_0 and for v^1_1 the vector x is a multiple of both. These two vectors are independent, so x = 0.

4. g is injective. Let g(y; h) = 0. By (a), μ T_t(y; h) = 0 with μ > 0 for each valid cell (t, σ). So all T_s with s valid are 0 at (y; 0; h), where the coordinate u is 0. By (b), (y; h) = 0.

=== STATEMENTS
* glue_even_paper : Lemma 4.6 for d = 2k, k = m + 1, m ≥ 1. The three parts of the conclusion are (a), (b), and "g is injective".
* glue_odd_paper : Lemma 4.6 for d = 2k + 1. In (a) the cell is (t, σ) with a sign σ, and the form on the right side is T_t on ℝ^(2k+1).
* maps_even, maps_odd : the maps g_l of the lemma exist for each family of vectors X and forms F with (F) in a space E* of dimension d + 1. So the hypotheses `hg` and `hc` of the lemma can be satisfied.
* glueMap : the map g. `glueMap_apply` is the printed formula (g). `glueMap_emb` : g is g_l on the space of a pair.
* normalize : step 0.
Notation. `Vd` and `Vo` are the names of the listed vectors, `gd n w` and `go n w` the listed vectors, `Vl w t` and `Vlo w s` say that a cell is valid. `pr l a` is the name, in the list of all forced vectors, of the vector `a` of the pair (1, l + 2). `g4 n a` is the standard vector with the name `a` in ℝ⁵: a vertex of the first polygon, a vertex of the second polygon, or one of the 8n caps.
Differences from the paper.
1. The paper takes the forms F_s and the vectors X_a from a polytope with the same face lattice. Lean takes each family of vectors and forms with the property (F). The paper says that it uses only (F). So the Lean statement is more general.
2. The paper takes the maps g_l from Lemma 4.5. Lean takes each family of linear maps g_l that sends the standard vectors to positive multiples of the X_a and agrees on the vectors (y, 0, h). The maps of the paper have these properties.
3. Lean writes the vectors of odd dimension in the coordinates ((y; h - u), 2u). A vector with u = 0 is ((y; h), 0) in both forms. The sign + is `false`, and the sign - is `true`.
4. The conditions n ≥ 55 and "3 is invertible modulo n" are the general conditions of Section 3.
The proof takes part (b) from the library.
-/

open Module

namespace Short.Glue
open PT4.Cap PT4.Dim PT4.Cap.Ker PT4.Cap.Comb Short.Cap

variable {n m : ℕ}

/-- the map `g` of the paper: `g (y; h) = g_2 (y_1, 0, h) + ∑ g_l (0, y_l, 0)` -/
noncomputable def glueMap {E : Type} [AddCommGroup E] [Module ℝ E] (hm : 1 ≤ m) (g : Fin m → E5 →ₗ[ℝ] E) : Sp (m + 1) →ₗ[ℝ] E :=
  (g ⟨0, hm⟩).comp Glue.p0 + ∑ l, (g l).comp (Glue.p1 l)

/-- the formula for `g`, as it is printed -/
theorem glueMap_apply {E : Type} [AddCommGroup E] [Module ℝ E] (hm : 1 ≤ m) (g : Fin m → E5 →ₗ[ℝ] E) (y : Sp (m + 1)) :
    glueMap hm g y = g ⟨0, hm⟩ ![y.1 0 0, y.1 0 1, 0, 0, y.2] + ∑ l : Fin m, g l ![0, 0, y.1 l.succ 0, y.1 l.succ 1, 0] := by
  rw [glueMap, LinearMap.add_apply, LinearMap.sum_apply]; rfl

/-- `g` on the space of one pair is `g_l` -/
theorem glueMap_emb {E : Type} [AddCommGroup E] [Module ℝ E] (hm : 1 ≤ m) (g : Fin m → E5 →ₗ[ℝ] E)
    (hc : ∀ l l' (y : E5), y 2 = 0 → y 3 = 0 → g l y = g l' y) (l : Fin m) (z : E5) : glueMap hm g (emb l z) = g l z := by
  rw [glueMap, LinearMap.add_apply, LinearMap.sum_apply, Finset.sum_eq_single l]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, Glue.p0_emb, Glue.p1_emb, hc ⟨0, hm⟩ l _ (by simp) (by simp), ← map_add]
    congr 1
    funext e; fin_cases e <;> simp
  · intro j _ hj
    rw [LinearMap.comp_apply, Glue.p1_ne l j hj, map_zero]
  · intro hl; exact absurd (Finset.mem_univ _) hl

/-- `g` maps the polygon vertices and the pair caps to positive multiples of the corresponding vectors -/
theorem glueMap_bs {E : Type} [AddCommGroup E] [Module ℝ E] (hm : 1 ≤ m) (x : Bs m n → E) (g : Fin m → E5 →ₗ[ℝ] E)
    (hg : ∀ l a, ∃ c : ℝ, 0 < c ∧ g l (g4 n a) = c • x (pr l a)) (hc : ∀ l l' (y : E5), y 2 = 0 → y 3 = 0 → g l y = g l' y) (a : Bs m n) :
    ∃ C : ℝ, 0 < C ∧ x a = C • glueMap hm g (bs a) := by
  obtain ⟨l, b, rfl⟩ := pr_surj hm a
  obtain ⟨c, c0, e⟩ := hg l b
  exact ⟨c⁻¹, inv_pos.2 c0, by rw [bs_pr, glueMap_emb hm g hc, e, inv_smul_smul₀ c0.ne']⟩

section
variable [NeZero n] {κ : Type}

/-- positive multiples of the maps of the pairs agree on the first polygon -/
theorem normalize {E : Type} [AddCommGroup E] [Module ℝ E] (hn : 7 ≤ n) (hm : 1 ≤ m) (x : Bs m n → E) (g : Fin m → E5 →ₗ[ℝ] E) (c : Fin m → V4 n → ℝ)
    (hg : ∀ l, Function.Injective (g l)) (h : ∀ l a, 0 < c l a ∧ x (pr l a) = c l a • g l (g4 n a)) :
    ∃ g' : Fin m → E5 →ₗ[ℝ] E, (∀ l a, ∃ c : ℝ, 0 < c ∧ g' l (g4 n a) = c • x (pr l a)) ∧ ∀ l l' (y : E5), y 2 = 0 → y 3 = 0 → g' l y = g' l' y := by
  obtain ⟨l0, _⟩ : ∃ l0 : Fin m, l0 = ⟨0, hm⟩ := ⟨_, rfl⟩
  have key : ∀ l, ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : E5, y 2 = 0 → y 3 = 0 → g l0 y = ρ • g l y := by
    intro l
    refine Glue.scale hn (g l0) (g l) (hg l) (fun i => (c l0 (.inl (.inl i)))⁻¹ * c l (.inl (.inl i))) (fun i => mul_pos (inv_pos.2 (h l0 _).1) (h l _).1) fun i => ?_
    have e1 : x (.inl (0, i)) = c l0 (.inl (.inl i)) • g l0 (VE i) := (h l0 (.inl (.inl i))).2
    have e2 : x (.inl (0, i)) = c l (.inl (.inl i)) • g l (VE i) := (h l (.inl (.inl i))).2
    rw [mul_smul, ← e2, e1, inv_smul_smul₀ (h l0 _).1.ne']
  choose ρ hρ hs using key
  refine ⟨fun l => ρ l • g l, fun l a => ⟨ρ l * (c l a)⁻¹, mul_pos (hρ l) (inv_pos.2 (h l a).1), ?_⟩, fun l l' y y2 y3 => ?_⟩
  · rw [(h l a).2, LinearMap.smul_apply, smul_smul, mul_assoc, inv_mul_cancel₀ (h l a).1.ne', mul_one]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, ← hs l y y2 y3, ← hs l' y y2 y3]

/-- **The maps `g_l` of the paper exist, even `d`.** -/
theorem maps_even (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1)} (hw : AdmE n w)
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (hd : finrank ℝ E = 2 * (m + 1) + 1) (X : Vd m n κ → E) (F : Ce (m + 1) n → Dual ℝ E)
    (hF : ∀ t, Vl w t → ∀ a, 0 ≤ F t (X a) ∧ (F t (X a) = 0 ↔ TT t (gd n w a) = 0)) :
    ∃ g : Fin m → E5 →ₗ[ℝ] E, (∀ l a, ∃ c : ℝ, 0 < c ∧ g l (g4 n a) = c • X (.inl (pr l a))) ∧ ∀ l l' (y : E5), y 2 = 0 → y 3 = 0 → g l y = g l' y := by
  choose g c hg hc using fun l : Fin m => pair_even_short hn h3 hd (fun a => X (.inl a)) F (fun t ht a => hF t (BC.vl hn hm hw ht) (.inl a)) l
  exact normalize (by omega) hm (fun a => X (.inl a)) g c hg hc

/-- **The maps `g_l` of the paper exist, odd `d`.** -/
theorem maps_odd (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1) × ℝ} (hw : AdmO n w)
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (hd : finrank ℝ E = 2 * (m + 1) + 2) (X : Vo m n κ → E) (F : Ce (m + 1) n × Bool → Dual ℝ E)
    (hF : ∀ s, Vlo w s → ∀ a, 0 ≤ F s (X a) ∧ (F s (X a) = 0 ↔ TO s (go n w a) = 0)) :
    ∃ g : Fin m → E5 →ₗ[ℝ] E, (∀ l a, ∃ c : ℝ, 0 < c ∧ g l (g4 n a) = c • X (.inl (.inr (pr l a)))) ∧ ∀ l l' (y : E5), y 2 = 0 → y 3 = 0 → g l y = g l' y := by
  have H1 : ∀ s : Ce (m + 1) n × Bool, Vlo w s → ∀ a, 0 ≤ F s (X (.inl (.inr a))) ∧ (F s (X (.inl (.inr a))) = 0 ↔ TT s.1 (bs a) = 0) := by
    intro s hs a
    have := hF s hs (.inl (.inr a))
    rwa [show go n w (.inl (.inr a)) = (bs a, 0) from rfl, TO_z] at this
  have a0 : ∀ t : Ce (m + 1) n, TO (t, false) (ap (m + 1) false) = 0 := fun t => by rw [TO_false]; exact map_zero _
  have a1 : ∀ t : Ce (m + 1) n, TO (t, true) (ap (m + 1) false) = 1 := fun t => by rw [TO_true]; simp [ap]
  choose g c hg hc using fun l : Fin m => pair_odd_short hn h3 hd (fun a => X (.inl (.inr a))) F (X (.inl (.inl false))) (fun t ht b a => H1 (t, b) (BC.vlo hn hm hw ht b) a)
    (fun t ht => ⟨(hF _ (BC.vlo hn hm hw ht false) (.inl (.inl false))).2.2 (a0 t),
      lt_of_le_of_ne (hF _ (BC.vlo hn hm hw ht true) (.inl (.inl false))).1 fun e => one_ne_zero ((a1 t).symm.trans ((hF _ (BC.vlo hn hm hw ht true) (.inl (.inl false))).2.1 e.symm))⟩) l
  exact normalize (by omega) hm (fun a => X (.inl (.inr a))) g c hg hc

/-- **Lemma 4.6, even `d`.** -/
theorem glue_even_paper (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1)} (hw : AdmE n w)
    {E : Type} [AddCommGroup E] [Module ℝ E] (X : Vd m n κ → E) (F : Ce (m + 1) n → Dual ℝ E)
    (hF : ∀ t, Vl w t → ∀ a, 0 ≤ F t (X a) ∧ (F t (X a) = 0 ↔ TT t (gd n w a) = 0))
    (g : Fin m → E5 →ₗ[ℝ] E) (hg : ∀ l a, ∃ c : ℝ, 0 < c ∧ g l (g4 n a) = c • X (.inl (pr l a)))
    (hc : ∀ l l' (y : E5), y 2 = 0 → y 3 = 0 → g l y = g l' y) :
    (∀ t, Vl w t → ∃ μ : ℝ, 0 < μ ∧ (F t).comp (glueMap hm g) = μ • TT t) ∧
    (∀ x : Sp (m + 1), (∀ t : Ce (m + 1) n, Vl w t → TT t x = 0) → x = 0) ∧
    Function.Injective (glueMap hm g) := by
  choose C hC using glueMap_bs hm (fun a => X (.inl a)) g hg hc
  have hmul := fun t ht => scaled (by omega) (fun a => X (.inl a)) (glueMap hm g) C hC t (F t) fun a => hF t ht (.inl a)
  have sep : ∀ x : Sp (m + 1), (∀ t : Ce (m + 1) n, Vl w t → TT t x = 0) → x = 0 := fun x h => End.sep_even hn h3 hm hw x h
  refine ⟨fun t ht => ⟨_, (hmul t ht).1, LinearMap.ext (hmul t ht).2⟩, sep, (injective_iff_map_eq_zero _).2 fun y hy => sep y fun t ht => ?_⟩
  have := (hmul t ht).2 y
  rw [hy, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (hmul t ht).1.ne'

/-- **Lemma 4.6, odd `d`.** -/
theorem glue_odd_paper (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1) × ℝ} (hw : AdmO n w)
    {E : Type} [AddCommGroup E] [Module ℝ E] (X : Vo m n κ → E) (F : Ce (m + 1) n × Bool → Dual ℝ E)
    (hF : ∀ s, Vlo w s → ∀ a, 0 ≤ F s (X a) ∧ (F s (X a) = 0 ↔ TO s (go n w a) = 0))
    (g : Fin m → E5 →ₗ[ℝ] E) (hg : ∀ l a, ∃ c : ℝ, 0 < c ∧ g l (g4 n a) = c • X (.inl (.inr (pr l a))))
    (hc : ∀ l l' (y : E5), y 2 = 0 → y 3 = 0 → g l y = g l' y) :
    (∀ t σ, Vlo w (t, σ) → ∃ μ : ℝ, 0 < μ ∧ (F (t, σ)).comp (glueMap hm g) = μ • TT t) ∧
    (∀ x : Sp (m + 1) × ℝ, (∀ s : Ce (m + 1) n × Bool, Vlo w s → TO s x = 0) → x = 0) ∧
    Function.Injective (glueMap hm g) := by
  choose C hC using glueMap_bs hm (fun a => X (.inl (.inr a))) g hg hc
  have hmul : ∀ s : Ce (m + 1) n × Bool, Vlo w s → 0 < F s (glueMap hm g (ctrS (m + 1))) ∧ ∀ y, F s (glueMap hm g y) = F s (glueMap hm g (ctrS (m + 1))) * TT s.1 y := by
    intro s hs
    refine scaled (by omega) (fun a => X (.inl (.inr a))) (glueMap hm g) C hC s.1 (F s) fun a => ?_
    have := hF s hs (.inl (.inr a))
    rwa [show go n w (.inl (.inr a)) = (bs a, 0) from rfl, TO_z] at this
  have sep : ∀ x : Sp (m + 1) × ℝ, (∀ s : Ce (m + 1) n × Bool, Vlo w s → TO s x = 0) → x = 0 := fun x h => End.sep_odd hn h3 hm hw x h
  refine ⟨fun t σ ht => ⟨_, (hmul _ ht).1, LinearMap.ext (hmul _ ht).2⟩, sep, (injective_iff_map_eq_zero _).2 fun y hy => ?_⟩
  refine congrArg Prod.fst (sep (y, 0) fun s hs => ?_)
  have := (hmul s hs).2 y
  rw [hy, map_zero] at this
  rw [TO_z]
  exact (mul_eq_zero.1 this.symm).resolve_left (hmul s hs).1.ne'

end
end Short.Glue

#print axioms Short.Glue.maps_even
#print axioms Short.Glue.maps_odd
#print axioms Short.Glue.glue_even_paper
#print axioms Short.Glue.glue_odd_paper
