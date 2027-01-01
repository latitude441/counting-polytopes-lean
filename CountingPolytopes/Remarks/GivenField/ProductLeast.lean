/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.GivenField.FrameField
public import Library.Classes.Exist

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The least field of the product

=== STATEMENTS
`cols_in`: if a linear image of the fixed vertices has coordinates in `L` up to positive factors, then all columns are in `L`. `chart_L`: if the columns and the further caps are in `L`, then in some chart all vertices have positive heights and coordinates in `L`.

=== HAND PROOF
`cols_in`: by `field_all` a multiple of each side vector `(x x', -(x + x'), 1)` is over `L`, so the sum `x + x'` of two neighbours is in `L`; the first column is `0`. `chart_L`: take the sum of the forms of the valid cells as the height.

=== FIDELITY
A step of the proof of `even_dimensions` in `GivenFieldCount.lean`, which is Theorem 6.2 of the paper for even `d`. The printed proof takes the same way; nobody has compared this module with it line by line. No published result is assumed.
-/

open Module

namespace UniquePolytopes.Product

open PT4.Red PT4.Arith PT4.PapLay

section
variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset PT4.Arith.Ell} {m : ℕ} {B : Type} {W : B → Sp m}

/-- the side with the number `N1 + |Y| + q` of the column polygon of the place `l` -/
theorem col_sd (hs : System N1 M1 Y C₁) (l : Fin m) {q : ℕ} (hq : q ≤ 99) :
    x0 (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) (.inl (l, ((N1 + Y.card + q : ℕ) : ZMod (nn N1 Y)))) = cE l (sd ((N1 : ℝ) + 1 + q)) := by
  have hg : PT4.Arith.Good N1 Y := hs.hY
  have h : N1 + Y.card + q + 1 < nn N1 Y := by simp only [nn]; omega
  have e1 := col_big hg q (by omega)
  have e2 := col_big hg (q + 1) (by omega)
  rw [← add_assoc] at e2
  show emb l _ = emb l (cI _)
  congr 1
  have h' : N1 + Y.card + q < nn N1 Y := by omega
  generalize N1 + Y.card + q = u at *
  push_cast at e2
  funext k
  fin_cases k <;> simp [vec, vt h', side, h, e1, e2, cI, sd] <;> ring

/-- the side with the number `r` of the row polygon -/
theorem row_sd (hm : 0 < m) {r : ℕ} (hr : r + 1 < mm M1) :
    x0 (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) (.inr (.inl (r : ZMod (mm M1)))) = rE ⟨0, hm⟩ (sd ((1 : ℝ) + r)) := by
  have h := x0_pr (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) (⟨0, hm⟩ : Fin m) (.inr (.inl (r : ZMod (mm M1))))
  rw [show (pr ⟨0, hm⟩ (.inr (.inl (r : ZMod (mm M1)))) : Fx N1 M1 Y C₁ m) = .inr (.inl (r : ZMod (mm M1))) from rfl, row_vec hr] at h
  rw [h]
  show emb _ _ = emb _ (rI _)
  congr 1
  funext k
  fin_cases k <;> simp [rI, sd] <;> ring

variable (N1 M1 Y C₁ m) in
/-- the names of the frame -/
def fr : (Fin m ⊕ Unit) × Fin 4 → Fx N1 M1 Y C₁ m
  | (.inl l, q) => .inl (l, ((N1 + Y.card + (q : ℕ) : ℕ) : ZMod (nn N1 Y)))
  | (.inr _, q) => .inr (.inl ((q : ℕ) : ZMod (mm M1)))

/-- the frame for the counting step -/
theorem frame (hs : System N1 M1 Y C₁) (hm : 0 < m) (G1 G2 : Sp m →ₗ[ℝ] Sp m) (hG : Function.Injective G2) (C : (Fin m ⊕ Unit) × Fin 4 → ℝ) (hC : ∀ q, 0 < C q)
    (h : ∀ q, G1 (x0 (fr N1 M1 Y C₁ m q)) = C q • G2 (x0 (fr N1 M1 Y C₁ m q))) : ∃ r : ℝ, 0 < r ∧ ∀ x, G1 x = r • G2 x := by
  refine ⟨C (.inr (), 0), hC _, frame_all hm G1 G2 hG (N1 + 1) 1 (fun l q => C (.inl l, q)) (fun q => C (.inr (), q)) (fun l q => ?_) (fun q => ?_)⟩
  · have := h (.inl l, q)
    simp only [fr] at this
    rwa [col_sd hs l (by omega)] at this
  · have := h (.inr (), q)
    simp only [fr] at this
    rwa [row_sd hm (by simp only [mm]; omega)] at this

/-- **The field, first half.** If a linear image of the fixed vectors has coordinates in `L` up to positive factors, then all columns are in `L`. -/
theorem cols_in (hs : System N1 M1 Y C₁) (hm : 0 < m) {d : ℕ} (G : Sp m →ₗ[ℝ] ℝ × (Fin d → ℝ)) (hG : Function.Injective G) (L : Subfield ℝ) (k : Fx N1 M1 Y C₁ m → ℝ) (hk : ∀ a, 0 < k a)
    (h : ∀ a, (k a • G (x0 a)).1 ∈ L ∧ ∀ j, (k a • G (x0 a)).2 j ∈ L) : ∀ y ∈ Y, y ∈ L := by
  have hg : PT4.Arith.Good N1 Y := hs.hY
  obtain ⟨π, p1, p2, p3, p4⟩ := proj_L L
  let p : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ) := fun v => (π v.1, fun j => π (v.2 j))
  have pf : ∀ v : ℝ × (Fin d → ℝ), v.1 ∈ L → (∀ j, v.2 j ∈ L) → p v = v := fun v h1 h2 => Prod.ext (p2 _ h1) (funext fun j => p2 _ (h2 j))
  have pa : ∀ u v, p (u + v) = p u + p v := fun u v => Prod.ext (p3 _ _) (funext fun j => p3 _ _)
  have ps : ∀ (c : ℝ) v, p v = v → p (c • v) = π c • v := by
    intro c v hv
    have h1 : π v.1 = v.1 := congrArg Prod.fst hv
    have h2 : ∀ j, π (v.2 j) = v.2 j := fun j => congrFun (congrArg Prod.snd hv) j
    refine Prod.ext ?_ (funext fun j => ?_)
    · show π (c * v.1) = π c * v.1
      exact p4 _ (by rw [← h1]; exact p1 _) _
    · show π (c * v.2 j) = π c * v.2 j
      exact p4 _ (by rw [← h2]; exact p1 _) _
  have fx := fun a => pf _ (h a).1 (h a).2
  have main := fun a => field_all p1 p2 pa ps hm G hG (N1 + 1) 1 (L.add_mem (natCast_mem L N1) L.one_mem) L.one_mem (fun l q => k (fr N1 M1 Y C₁ m (.inl l, q))) (fun q => k (fr N1 M1 Y C₁ m (.inr (), q)))
    (fun _ _ => hk _) (fun _ => hk _) (fun l q => by
      have := fx (fr N1 M1 Y C₁ m (.inl l, q))
      rwa [show x0 (fr N1 M1 Y C₁ m (.inl l, q)) = _ from col_sd hs l (by omega)] at this)
    (fun q => by
      have := fx (fr N1 M1 Y C₁ m (.inr (), q))
      rwa [show x0 (fr N1 M1 Y C₁ m (.inr (), q)) = _ from row_sd hm (by simp only [mm]; omega)] at this) (hk a) (fx a)
  -- neighbours
  have nb : ∀ t : ℕ, t + 1 < nn N1 Y → col N1 Y t + col N1 Y (t + 1) ∈ L := by
    intro t ht
    obtain ⟨μ, μ0, hμ⟩ := main (.inl (⟨0, hm⟩, (t : ZMod (nn N1 Y))))
    have a1 := hμ (some (.inl (⟨0, hm⟩, 0)))
    have a2 := hμ (some (.inl (⟨0, hm⟩, 1)))
    simp [x0, emb, vec, vt (show t < nn N1 Y by omega), side, ht] at a1 a2
    have μ1 := μ0.ne'
    have := L.div_mem (L.neg_mem a1) a2
    rwa [show -(μ * (-col N1 Y (t + 1) + -col N1 Y t)) / μ = col N1 Y t + col N1 Y (t + 1) by field_simp; ring] at this
  have c0 : col N1 Y 0 = 0 := by
    obtain ⟨t, ht, e⟩ := col_surj hg (x := 0) (.inr ⟨0, by omega, by simp⟩)
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0] at e; exact e
    · have := col_mono hg h0 ht
      rcases col_mem hg (t := 0) (by simp only [nn]; omega) with h1 | ⟨j, -, h1⟩
      · linarith [(hg _ h1).1]
      · have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
  have all : ∀ t : ℕ, t < nn N1 Y → col N1 Y t ∈ L := by
    intro t
    induction t with
    | zero => intro _; rw [c0]; exact L.zero_mem
    | succ t ih =>
      intro ht
      have := L.sub_mem (nb t ht) (ih (by omega))
      rwa [add_sub_cancel_left] at this
  intro y hy
  obtain ⟨t, ht, e⟩ := col_surj hg (x := y) (.inl hy)
  rw [← e]; exact all t ht

/-- the form of a cell has coefficients in `L` -/
theorem PhiC_L (hs : System N1 M1 Y C₁) (L : Subfield ℝ) (hY : ∀ y ∈ Y, y ∈ L) (t : Fin m → ZMod (nn N1 Y)) (r : ZMod (mm M1)) {y : Sp m} (hy : ∀ j, y j ∈ L) : PhiC N1 Y t r y ∈ L := by
  have c : ∀ l, col N1 Y (t l).val ∈ L := fun l => PT4.Cls.col_L (sys0 hs) L hY (ZMod.val_lt _)
  have r' : ((r.val : ℕ) : ℝ) ∈ L := natCast_mem L _
  rw [PhiC, Phi_apply]
  refine L.add_mem (L.add_mem (L.add_mem (hy _) (L.sum_mem fun i _ => L.add_mem (L.mul_mem (hy _) (c i)) (L.mul_mem (hy _) (L.pow_mem (c i) 2)))) (L.mul_mem (hy _) r')) (L.mul_mem (hy _) (L.pow_mem r' 2))

/-- the fixed vectors have coordinates in `L` up to positive factors -/
theorem x0_L (hs : System N1 M1 Y C₁) (L : Subfield ℝ) (hY : ∀ y ∈ Y, y ∈ L) (a : Fx N1 M1 Y C₁ m) : ∃ s : ℝ, 0 < s ∧ ∀ j, s * x0 a j ∈ L := by
  have em : ∀ (l : Fin m) (e : Fin 5 → ℝ) (s : ℝ), (∀ k, s * e k ∈ L) → ∀ j, s * emb l e j ∈ L := by
    intro l e s h j
    rcases j with _ | ⟨i, k⟩ | k
    · exact h 0
    · show s * (if i = l then (if k = 0 then e 1 else e 2) else 0) ∈ L
      split_ifs
      exacts [h 1, h 2, by rw [mul_zero]; exact L.zero_mem]
    · show s * (if k = 0 then e 3 else e 4) ∈ L
      split_ifs
      exacts [h 3, h 4]
  have c : ∀ t : ℕ, t < nn N1 Y → col N1 Y t ∈ L := fun t ht => PT4.Cls.col_L (sys0 hs) L hY ht
  have sdL : ∀ (n : ℕ) (f : ℕ → ℝ) (t : ℕ), t < n → (∀ t < n, f t ∈ L) → ∀ k, side n f t k ∈ L := by
    intro n f t ht hf k
    unfold side
    split_ifs with h
    · fin_cases k
      exacts [L.mul_mem (hf _ ht) (hf _ h), L.neg_mem (L.add_mem (hf _ ht) (hf _ h)), L.one_mem]
    · fin_cases k
      exacts [L.neg_mem (L.mul_mem (hf _ ht) (hf _ (by omega))), L.add_mem (hf _ ht) (hf _ (by omega)), L.neg_mem L.one_mem]
  rcases a with ⟨l, t⟩ | r | ⟨l, c'⟩
  · refine ⟨1, one_pos, em l _ 1 fun k => ?_⟩
    rw [one_mul]
    have := sdL _ (col N1 Y) t.val (ZMod.val_lt t) c
    fin_cases k
    exacts [this 0, this 1, this 2, L.zero_mem, L.zero_mem]
  · refine ⟨1, one_pos, fun j => ?_⟩
    rw [one_mul]
    have := sdL _ (fun k => (k : ℝ)) r.val (ZMod.val_lt r) fun t _ => natCast_mem L t
    rcases j with _ | ⟨i, k⟩ | k
    · exact this 0
    · exact L.zero_mem
    · show (if k = 0 then _ else _) ∈ L
      split_ifs
      exacts [this 1, this 2]
  · have h := (PT4.Cls.cap_pos (sys0 hs) c').2
    refine ⟨((cap N1 M1 Y (fam C₁) c').mu)⁻¹, inv_pos.2 h, em l _ _ fun k => ?_⟩
    have := PT4.Cls.cap_L (sys0 hs) L hY c' k
    rwa [div_eq_inv_mul] at this

/-- **The field, second half.** If the columns and the further caps are in `L`, then in some chart all vertices have positive heights and, up to positive factors, coordinates in `L`. -/
theorem chart_L (hs : System N1 M1 Y C₁) (hm : 2 ≤ m) (hW : Adm N1 M1 Y C₁ W) (L : Subfield ℝ) (hY : ∀ y ∈ Y, y ∈ L) (hWL : ∀ b j, W b j ∈ L) {d : ℕ} (hd : d = 2 * m + 2) :
    ∃ Φ : Sp m ≃ₗ[ℝ] ℝ × (Fin d → ℝ), ∃ s : Fx N1 M1 Y C₁ m ⊕ B → ℝ, ∀ a, 0 < s a ∧ 0 < (Φ (s a • XX W a)).1 ∧ (Φ (s a • XX W a)).1 ∈ L ∧ ∀ j, (Φ (s a • XX W a)).2 j ∈ L := by
  classical
  let φ : Dual ℝ (Sp m) := ∑ t : Fin m → ZMod (nn N1 Y), ∑ r : ZMod (mm M1), if Vd N1 M1 Y C₁ W t r then PhiC N1 Y t r else 0
  have φv : ∀ y, φ y = ∑ t : Fin m → ZMod (nn N1 Y), ∑ r : ZMod (mm M1), if Vd N1 M1 Y C₁ W t r then PhiC N1 Y t r y else 0 := by
    intro y
    simp only [φ, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> rfl
  have φL : ∀ y : Sp m, (∀ j, y j ∈ L) → φ y ∈ L := by
    intro y hy
    rw [φv]
    refine L.sum_mem fun t _ => L.sum_mem fun r _ => ?_
    split_ifs
    exacts [PhiC_L hs L hY t r hy, L.zero_mem]
  have pos : ∀ y : Sp m, (∀ t r, Vd N1 M1 Y C₁ W t r → 0 ≤ PhiC N1 Y t r y) → (∃ t r, Vd N1 M1 Y C₁ W t r ∧ 0 < PhiC N1 Y t r y) → 0 < φ y := by
    rintro y h ⟨t, r, h1, h2⟩
    rw [φv]
    have nn0 : ∀ t r, 0 ≤ (if Vd N1 M1 Y C₁ W t r then PhiC N1 Y t r y else 0) := by
      intro t r; split_ifs with k
      exacts [h t r k, le_rfl]
    refine Finset.sum_pos' (fun t _ => Finset.sum_nonneg fun r _ => nn0 t r) ⟨t, Finset.mem_univ _, Finset.sum_pos' (fun r _ => nn0 t r) ⟨r, Finset.mem_univ _, ?_⟩⟩
    rw [ite_eq_left h1]; exact h2
  let o : Sp m := Pi.single none 1
  have o1 : ∀ t r, PhiC (M1 := M1) N1 Y t r o = 1 := by
    intro t r
    rw [PhiC, Phi_apply]; simp [o]
  have φo : 0 < φ o := by
    refine pos o (fun t r _ => by rw [o1]; exact zero_le_one) ?_
    obtain ⟨c1, _, _, c, _, _, _, k, h⟩ := three_big hs hm hW ⟨0, by omega⟩ 0
    exact ⟨_, 0, (h c1 (k c1 (.inl rfl))).1, by rw [o1]; exact one_pos⟩
  let en : Fin d ≃ (Fin m × Fin 2) ⊕ Fin 2 := Fintype.equivOfCardEq (by simp [hd]; ring)
  let Φ0 : Sp m →ₗ[ℝ] ℝ × (Fin d → ℝ) := φ.prod (LinearMap.pi fun j => LinearMap.proj (some (en j)))
  have inj : Function.Injective Φ0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h1 : φ y = 0 := congrArg Prod.fst hy
    have h2 : ∀ i, y (some i) = 0 := by
      intro i
      have := congrFun (congrArg Prod.snd hy) (en.symm i)
      simpa [Φ0] using this
    have h3 : y = y none • o := by
      funext j; rcases j with _ | i
      · simp [o]
      · simp [o, h2]
    rw [h3, map_smul, smul_eq_mul] at h1
    rw [h3, (mul_eq_zero.1 h1).resolve_right φo.ne', zero_smul]
  let Φ : Sp m ≃ₗ[ℝ] ℝ × (Fin d → ℝ) := LinearMap.linearEquivOfInjective Φ0 inj (by rw [finrank_Sp]; simp [hd]; ring)
  have hΦ : ∀ y, Φ y = Φ0 y := fun y => LinearMap.linearEquivOfInjective_apply inj _ y
  have sc : ∀ a : Fx N1 M1 Y C₁ m ⊕ B, ∃ s : ℝ, 0 < s ∧ ∀ j, s * XX W a j ∈ L := by
    rintro (a | b)
    · exact x0_L hs L hY a
    · exact ⟨1, one_pos, fun j => by rw [one_mul]; exact hWL b j⟩
  choose s s0 hs1 using sc
  refine ⟨Φ, s, fun a => ⟨s0 a, ?_, ?_, fun j => ?_⟩⟩
  · rw [hΦ]
    show 0 < φ _
    rw [map_smul, smul_eq_mul]
    obtain ⟨t, r, h1, h2, -⟩ := some_pos hs hm hW a
    exact mul_pos (s0 a) (pos _ (fun t r k => all_nonneg hs hm k a) ⟨t, r, h1, h2⟩)
  · rw [hΦ]; exact φL _ (hs1 a)
  · rw [hΦ]; exact hs1 a _

end

end UniquePolytopes.Product

#print axioms UniquePolytopes.Product.frame
#print axioms UniquePolytopes.Product.cols_in
#print axioms UniquePolytopes.Product.chart_L
