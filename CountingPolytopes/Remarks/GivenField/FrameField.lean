/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.GivenField.ProductUnique

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The frame and the field

=== STATEMENTS
`frame_all`: two linear maps that agree up to positive factors on four consecutive sides of each polygon agree up to one factor. `field_all`: if positive multiples of the images of these sides and of a vector `y` have coordinates in a field `L`, then a positive multiple of `y` has coordinates in `L`.

=== HAND PROOF
Four consecutive side vectors `s0, .., s3` of a parabola satisfy `s3 = s0 - 3 s1 + 3 s2`, and three of them are a basis. So the factors are equal, or their quotients are in `L`. All planes have the constant function, so the factors of different polygons agree. Then one multiple of the map has a matrix with entries in `L`, and the inverse carries vectors over `L` to vectors over `L`; Lean uses an `L`-linear projection of `ℝ` on `L` in the place of the inverse matrix.

=== FIDELITY
A step of the proof of `even_dimensions` in `GivenFieldCount.lean`, which is Theorem 6.2 of the paper for even `d`. The printed proof takes the same way; nobody has compared this module with it line by line. No published result is assumed.
-/

open Module

namespace UniquePolytopes.Product

open PT4.Red PT4.Arith PT4.PapLay

/-! ## 1. Four tangent vectors of a parabola -/

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- the vector of the side between the columns `a - 1` and `a` -/
def sd (a : ℝ) : Fin 3 → ℝ := ![a * (a - 1), -(a + (a - 1)), 1]

/-- the relation of four consecutive side vectors -/
theorem sd_rel (a : ℝ) : sd (a + 3) = sd a - (3 : ℝ) • sd (a + 1) + (3 : ℝ) • sd (a + 2) := by
  funext k; fin_cases k <;> simp [sd] <;> ring

/-- three consecutive side vectors are a basis -/
theorem sd_std (a : ℝ) (e : Fin 3 → ℝ) : e = ((e 0 + e 1 * (a + 1) + e 2 * (a + 1) ^ 2) / 2) • sd a + (e 2 - (e 0 + e 1 * (a + 1) + e 2 * (a + 1) ^ 2) / 2 - (e 0 + e 1 * a + e 2 * a ^ 2) / 2) • sd (a + 1) + ((e 0 + e 1 * a + e 2 * a ^ 2) / 2) • sd (a + 2) := by
  funext k; fin_cases k <;> simp [sd] <;> ring

theorem sd_ind (a : ℝ) {p q r : ℝ} (h : p • sd a + q • sd (a + 1) + r • sd (a + 2) = 0) : p = 0 ∧ q = 0 ∧ r = 0 := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp [sd] at h0 h1 h2
  have p0 : p = 0 := by linear_combination (1 / 2) * h0 + (a + 1) / 2 * h1 + (a + 1) ^ 2 / 2 * h2
  have r0 : r = 0 := by linear_combination (1 / 2) * h0 + a / 2 * h1 + a ^ 2 / 2 * h2
  exact ⟨p0, by linear_combination h2 - p0 - r0, r0⟩

theorem sd_indG {G : (Fin 3 → ℝ) →ₗ[ℝ] E} (hG : Function.Injective G) (a : ℝ) {p q r : ℝ} (h : p • G (sd a) + q • G (sd (a + 1)) + r • G (sd (a + 2)) = 0) : p = 0 ∧ q = 0 ∧ r = 0 := by
  refine sd_ind a (hG ?_)
  rw [map_zero, map_add, map_add, map_smul, map_smul, map_smul]; exact h

/-- two maps that agree up to factors on four consecutive side vectors agree up to one factor -/
theorem frame3 (G1 G2 : (Fin 3 → ℝ) →ₗ[ℝ] E) (hG : Function.Injective G2) (a : ℝ) (C : Fin 4 → ℝ) (h : ∀ q : Fin 4, G1 (sd (a + (q : ℕ))) = C q • G2 (sd (a + (q : ℕ)))) (e : Fin 3 → ℝ) :
    G1 e = C 0 • G2 e := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat, show ((3 : Fin 4) : ℕ) = 3 from rfl] at h0 h1 h2 h3
  rw [sd_rel, map_add, map_sub, map_smul, map_smul, h0, h1, h2, map_add, map_sub, map_smul, map_smul] at h3
  obtain ⟨x, y, z⟩ := sd_indG hG a (p := C 0 - C 3) (q := 3 * (C 3 - C 1)) (r := 3 * (C 2 - C 3)) (by refine Eq.trans ?_ (sub_eq_zero.2 h3); module)
  have c1 : C 1 = C 0 := by linarith
  have c2 : C 2 = C 0 := by linarith
  rw [c1] at h1; rw [c2] at h2
  rw [sd_std a e]
  simp only [map_add, map_smul, h0, h1, h2, smul_add, smul_comm (C 0)]

/-- coordinates over a field `L`, seen by a projection `π` of `ℝ` on `L`: `p` is the projection of the space -/
theorem field3 {L : Subfield ℝ} {π : ℝ → ℝ} (p1 : ∀ x, π x ∈ L) (p2 : ∀ x ∈ L, π x = x) {p : E → E} (pa : ∀ u v, p (u + v) = p u + p v) (ps : ∀ (c : ℝ) v, p v = v → p (c • v) = π c • v)
    (G : (Fin 3 → ℝ) →ₗ[ℝ] E) (hG : Function.Injective G) (a : ℝ) (ha : a ∈ L) (C : Fin 4 → ℝ) (hC : ∀ q, 0 < C q) (h : ∀ q : Fin 4, p (C q • G (sd (a + (q : ℕ)))) = C q • G (sd (a + (q : ℕ))))
    (e : Fin 3 → ℝ) (he : ∀ k, e k ∈ L) : p (C 0 • G e) = C 0 • G e := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have c0 := (hC 0).ne'; have c1 := (hC 1).ne'; have c2 := (hC 2).ne'; have c3 := (hC 3).ne'
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat, show ((3 : Fin 4) : ℕ) = 3 from rfl] at h0 h1 h2 h3
  have rel : C 3 • G (sd (a + 3)) = (C 3 / C 0) • (C 0 • G (sd a)) + (-3 * C 3 / C 1) • (C 1 • G (sd (a + 1))) + (3 * C 3 / C 2) • (C 2 • G (sd (a + 2))) := by
    rw [sd_rel, map_add, map_sub, map_smul, map_smul, smul_smul, smul_smul, smul_smul, div_mul_cancel₀ _ c0, div_mul_cancel₀ _ c1, div_mul_cancel₀ _ c2]
    module
  have rel' := congrArg p rel
  rw [h3, pa, pa, ps _ _ h0, ps _ _ h1, ps _ _ h2, rel] at rel'
  obtain ⟨x, y, z⟩ := sd_indG hG a (p := (C 3 / C 0 - π (C 3 / C 0)) * C 0) (q := (-3 * C 3 / C 1 - π (-3 * C 3 / C 1)) * C 1) (r := (3 * C 3 / C 2 - π (3 * C 3 / C 2)) * C 2) (by refine Eq.trans ?_ (sub_eq_zero.2 rel'); module)
  have x' : C 3 / C 0 ∈ L := by rw [sub_eq_zero.1 ((mul_eq_zero.1 x).resolve_right c0)]; exact p1 _
  have y' : -3 * C 3 / C 1 ∈ L := by rw [sub_eq_zero.1 ((mul_eq_zero.1 y).resolve_right c1)]; exact p1 _
  have z' : 3 * C 3 / C 2 ∈ L := by rw [sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_right c2)]; exact p1 _
  have t : (3 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 3
  have m1 : C 0 / C 1 ∈ L := by
    have := L.div_mem y' (L.mul_mem (L.neg_mem t) x')
    rwa [show -3 * C 3 / C 1 / (-3 * (C 3 / C 0)) = C 0 / C 1 by field_simp] at this
  have m2 : C 0 / C 2 ∈ L := by
    have := L.div_mem z' (L.mul_mem t x')
    rwa [show 3 * C 3 / C 2 / (3 * (C 3 / C 0)) = C 0 / C 2 by field_simp] at this
  have l2 : (2 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 2
  have fx : ∀ (c : ℝ) v, c ∈ L → p v = v → p (c • v) = c • v := fun c v hc hv => by rw [ps _ _ hv, p2 _ hc]
  have a1 : a + 1 ∈ L := L.add_mem ha L.one_mem
  have P : (e 0 + e 1 * (a + 1) + e 2 * (a + 1) ^ 2) / 2 ∈ L := L.div_mem (L.add_mem (L.add_mem (he 0) (L.mul_mem (he 1) a1)) (L.mul_mem (he 2) (L.pow_mem a1 2))) l2
  have R : (e 0 + e 1 * a + e 2 * a ^ 2) / 2 ∈ L := L.div_mem (L.add_mem (L.add_mem (he 0) (L.mul_mem (he 1) ha)) (L.mul_mem (he 2) (L.pow_mem ha 2))) l2
  have Q := L.sub_mem (L.sub_mem (he 2) P) R
  have E1 : C 0 • G e = ((e 0 + e 1 * (a + 1) + e 2 * (a + 1) ^ 2) / 2) • (C 0 • G (sd a)) +
      ((e 2 - (e 0 + e 1 * (a + 1) + e 2 * (a + 1) ^ 2) / 2 - (e 0 + e 1 * a + e 2 * a ^ 2) / 2) * (C 0 / C 1)) • (C 1 • G (sd (a + 1))) + (((e 0 + e 1 * a + e 2 * a ^ 2) / 2) * (C 0 / C 2)) • (C 2 • G (sd (a + 2))) := by
    conv_lhs => rw [sd_std a e]
    rw [map_add, map_add, map_smul, map_smul, map_smul, smul_smul _ (C 1), smul_smul _ (C 2), mul_assoc, mul_assoc, div_mul_cancel₀ _ c1, div_mul_cancel₀ _ c2]
    module
  rw [E1, pa, pa, fx _ _ P h0, fx _ _ (L.mul_mem Q m1) h1, fx _ _ (L.mul_mem R m2) h2]

end

/-! ## 2. The frame of the product -/

section
variable {m : ℕ}

/-- the functions of a column in `ℝ^5` -/
def cI : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun e := ![e 0, e 1, e 2, 0, 0]
  map_add' a b := by funext k; fin_cases k <;> simp
  map_smul' a b := by funext k; fin_cases k <;> simp

/-- the functions of a row in `ℝ^5` -/
def rI : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun e := ![e 0, 0, 0, e 1, e 2]
  map_add' a b := by funext k; fin_cases k <;> simp
  map_smul' a b := by funext k; fin_cases k <;> simp

/-- the functions of the column of the place `l` -/
def cE (l : Fin m) : (Fin 3 → ℝ) →ₗ[ℝ] Sp m := (emb l).comp cI

/-- the functions of the row -/
def rE (l : Fin m) : (Fin 3 → ℝ) →ₗ[ℝ] Sp m := (emb l).comp rI

theorem emb_inj (l : Fin m) : Function.Injective (emb l) := by
  intro a b h
  have h0 := congrFun h none
  have h1 := congrFun h (some (.inl (l, 0)))
  have h2 := congrFun h (some (.inl (l, 1)))
  have h3 := congrFun h (some (.inr 0))
  have h4 := congrFun h (some (.inr 1))
  simp [emb] at h0 h1 h2 h3 h4
  funext k; fin_cases k <;> assumption

theorem cE_inj (l : Fin m) : Function.Injective (cE l) := by
  intro a b h
  have := emb_inj l h
  funext k
  fin_cases k
  exacts [congrFun this 0, congrFun this 1, congrFun this 2]

theorem rE_inj (l : Fin m) : Function.Injective (rE l) := by
  intro a b h
  have := emb_inj l h
  funext k
  fin_cases k
  exacts [congrFun this 0, congrFun this 3, congrFun this 4]

theorem emb_split (l l0 : Fin m) (e : Fin 5 → ℝ) : emb l e = cE l ![e 0, e 1, e 2] + rE l0 ![0, e 3, e 4] := by
  funext j
  rcases j with _ | ⟨i, k⟩ | k
  · simp [emb, cE, rE, cI, rI]
  · simp [emb, cE, rE, cI, rI]
  · fin_cases k <;> simp [emb, cE, rE, cI, rI]

theorem one_same (l l0 : Fin m) : cE l ![1, 0, 0] = rE l0 ![1, 0, 0] := by
  funext j
  rcases j with _ | ⟨i, k⟩ | k <;> simp [emb, cE, rE, cI, rI]

/-- the frame: two maps that agree up to positive factors on four consecutive sides of each polygon agree up to one factor -/
theorem frame_all {E : Type} [AddCommGroup E] [Module ℝ E] (hm : 0 < m) (G1 G2 : Sp m →ₗ[ℝ] E) (hG : Function.Injective G2) (a b : ℝ) (C : Fin m → Fin 4 → ℝ) (D : Fin 4 → ℝ)
    (h1 : ∀ l (q : Fin 4), G1 (cE l (sd (a + (q : ℕ)))) = C l q • G2 (cE l (sd (a + (q : ℕ))))) (h2 : ∀ q : Fin 4, G1 (rE ⟨0, hm⟩ (sd (b + (q : ℕ)))) = D q • G2 (rE ⟨0, hm⟩ (sd (b + (q : ℕ))))) (y : Sp m) :
    G1 y = D 0 • G2 y := by
  have r := frame3 (G1.comp (rE ⟨0, hm⟩)) (G2.comp (rE ⟨0, hm⟩)) (hG.comp (rE_inj _)) b D h2
  have c := fun l => frame3 (G1.comp (cE l)) (G2.comp (cE l)) (hG.comp (cE_inj _)) a (C l) (h1 l)
  simp only [LinearMap.comp_apply] at r c
  have cd : ∀ l, C l 0 = D 0 := by
    intro l
    have e1 := c l ![1, 0, 0]
    have e2 := r ![1, 0, 0]
    rw [← one_same l] at e2
    rw [e1] at e2
    refine smul_left_injective ℝ (?_ : G2 (cE l ![1, 0, 0]) ≠ 0) e2
    intro h0
    have := congrFun ((hG.comp (cE_inj l)) (a₁ := ![1, 0, 0]) (a₂ := 0) (by simpa using h0)) 0
    simp at this
  have : G1 = D 0 • G2 := ext_emb hm fun l e => by
    rw [emb_split l ⟨0, hm⟩, map_add, map_add, c, r, cd]
    simp only [LinearMap.smul_apply]
  rw [this]; rfl

/-- **The field of a frame.** If a positive multiple of the image of each of four consecutive sides of each polygon has coordinates in `L`, and if a positive multiple of the image of `y` has coordinates in `L`,
then all quotients of the coordinates of `y` are in `L`: a multiple `μ y` has coordinates in `L`. -/
theorem field_all {E : Type} [AddCommGroup E] [Module ℝ E] {L : Subfield ℝ} {π : ℝ → ℝ} (p1 : ∀ x, π x ∈ L) (p2 : ∀ x ∈ L, π x = x)
    {p : E → E} (pa : ∀ u v, p (u + v) = p u + p v) (ps : ∀ (c : ℝ) v, p v = v → p (c • v) = π c • v)
    (hm : 0 < m) (G : Sp m →ₗ[ℝ] E) (hG : Function.Injective G) (a b : ℝ) (ha : a ∈ L) (hb : b ∈ L) (C : Fin m → Fin 4 → ℝ) (D : Fin 4 → ℝ) (hC : ∀ l q, 0 < C l q) (hD : ∀ q, 0 < D q)
    (h1 : ∀ l (q : Fin 4), p (C l q • G (cE l (sd (a + (q : ℕ))))) = C l q • G (cE l (sd (a + (q : ℕ))))) (h2 : ∀ q : Fin 4, p (D q • G (rE ⟨0, hm⟩ (sd (b + (q : ℕ))))) = D q • G (rE ⟨0, hm⟩ (sd (b + (q : ℕ)))))
    {y : Sp m} {k : ℝ} (hk : 0 < k) (hy : p (k • G y) = k • G y) : ∃ μ : ℝ, 0 < μ ∧ ∀ j, μ * y j ∈ L := by
  have r := field3 p1 p2 pa ps (G.comp (rE ⟨0, hm⟩)) (hG.comp (rE_inj _)) b hb D hD h2
  have c := fun l => field3 p1 p2 pa ps (G.comp (cE l)) (hG.comp (cE_inj _)) a ha (C l) (hC l) (h1 l)
  simp only [LinearMap.comp_apply] at r c
  have o : ∀ k : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) k ∈ L := by intro k; fin_cases k; exacts [L.one_mem, L.zero_mem, L.zero_mem]
  have cd : ∀ l, C l 0 / D 0 ∈ L := by
    intro l
    have e1 := c l _ o
    have e2 := r _ o
    rw [← one_same l] at e2
    have ne : D 0 • G (cE l ![1, 0, 0]) ≠ 0 := fun h0 => by
      have h0 := (smul_eq_zero.1 h0).resolve_left (hD 0).ne'
      have := congrFun ((hG.comp (cE_inj l)) (a₁ := ![1, 0, 0]) (a₂ := 0) (by simpa using h0)) 0
      simp at this
    have e3 : C l 0 • G (cE l ![1, 0, 0]) = (C l 0 / D 0) • (D 0 • G (cE l ![1, 0, 0])) := by rw [smul_smul, div_mul_cancel₀ _ (hD 0).ne']
    rw [e3, ps _ _ e2] at e1
    rw [← smul_left_injective ℝ ne e1]; exact p1 _
  -- the map D 0 • G has coordinates in L
  have em : ∀ l (e : Fin 5 → ℝ), (∀ k, e k ∈ L) → p (D 0 • G (emb l e)) = D 0 • G (emb l e) := by
    intro l e he
    have q1 := c l ![e 0, e 1, e 2] (by intro k; fin_cases k; exacts [he 0, he 1, he 2])
    have q2 := r ![0, e 3, e 4] (by intro k; fin_cases k; exacts [L.zero_mem, he 3, he 4])
    have q3 : D 0 • G (cE l ![e 0, e 1, e 2]) = (C l 0 / D 0)⁻¹ • (C l 0 • G (cE l ![e 0, e 1, e 2])) := by
      rw [smul_smul, inv_div, div_mul_cancel₀ _ (hC l 0).ne']
    rw [emb_split l ⟨0, hm⟩, map_add, smul_add, pa, q2, q3, ps _ _ q1, p2 _ (L.inv_mem (cd l))]
  classical
  have p0 : p 0 = 0 := by have := pa 0 0; rw [add_zero] at this; exact left_eq_add.1 this
  have psum : ∀ {ι : Type} (s : Finset ι) (f : ι → E), p (∑ i ∈ s, f i) = ∑ i ∈ s, p (f i) := by
    intro ι s f
    induction s using Finset.induction_on with
    | empty => simpa using p0
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, pa, ih]
  have bas : ∀ j : Option ((Fin m × Fin 2) ⊕ Fin 2), p (D 0 • G (Pi.single j 1)) = D 0 • G (Pi.single j 1) := by
    intro j
    have ex : ∃ l i, (Pi.single j 1 : Sp m) = emb l (Pi.single i 1) := by
      rcases j with _ | ⟨i, k⟩ | k
      · refine ⟨⟨0, hm⟩, 0, ?_⟩
        funext j; rcases j with _ | ⟨i, k⟩ | k <;> simp [emb]
      · refine ⟨i, if k = 0 then 1 else 2, ?_⟩
        funext j; rcases j with _ | ⟨i', k'⟩ | k'
        · fin_cases k <;> simp [emb]
        · fin_cases k <;> fin_cases k' <;> simp [emb, Pi.single_apply]
        · fin_cases k <;> fin_cases k' <;> simp [emb]
      · refine ⟨⟨0, hm⟩, if k = 0 then 3 else 4, ?_⟩
        funext j; rcases j with _ | ⟨i', k'⟩ | k'
        · fin_cases k <;> simp [emb]
        · fin_cases k <;> fin_cases k' <;> simp [emb]
        · fin_cases k <;> fin_cases k' <;> simp [emb, Pi.single_apply]
    obtain ⟨l, i, e⟩ := ex
    rw [e]
    refine em l _ fun k => ?_
    by_cases h : k = i
    · subst h; simp
    · rw [Pi.single_eq_of_ne h]; exact L.zero_mem
  have key : ∀ z : Sp m, p (D 0 • G z) = D 0 • G (fun j => π (z j)) := by
    intro z
    have sm : ∀ z : Sp m, D 0 • G z = ∑ j, z j • (D 0 • G (Pi.single j 1)) := by
      intro z
      conv_lhs => rw [← Finset.univ_sum_single z]
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm (z j), ← map_smul G (z j), ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [sm, psum, sm]
    exact Finset.sum_congr rfl fun j _ => ps _ _ (bas j)
  refine ⟨k / D 0, div_pos hk (hD 0), fun j => ?_⟩
  have h3 : k • G y = D 0 • G ((k / D 0) • y) := by rw [map_smul, smul_smul, mul_div_cancel₀ _ (hD 0).ne']
  rw [h3, key] at hy
  have := congrFun (hG (smul_right_injective _ (hD 0).ne' hy)) j
  rw [show k / D 0 * y j = ((k / D 0) • y) j from rfl, ← this]
  exact p1 _

end

end UniquePolytopes.Product

#print axioms UniquePolytopes.Product.frame_all
#print axioms UniquePolytopes.Product.field_all
