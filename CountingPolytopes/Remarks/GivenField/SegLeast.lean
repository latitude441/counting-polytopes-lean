/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.GivenField.SegUnique
public import CountingPolytopes.Remarks.GivenField.ProductLeast

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The least field of the product with a segment

=== STATEMENTS
`frame`: two linear maps that agree up to positive factors on four sides of each polygon and on the two ends of the segment agree up to one factor. `cols_in`: if a linear image of the fixed vertices has coordinates in `L` up to positive factors, then all columns are in `L`. `chart_L`: if the columns and the further caps are in `L`, then in some chart all vertices have positive heights and coordinates in `L`.

=== HAND PROOF
`frame`: by the frame of the product the maps agree up to a factor `r` on the functions without the sign. The sum of the two ends is twice the constant function, and the images of the ends under the injective map are independent. So the factors at the ends are `r`. `cols_in`: restrict the map to the functions without the sign and use the statement for the product. `chart_L`: take the sum of the forms of the valid cells as the height.

=== FIDELITY
A step of the proof of `odd_dimensions` in `OddFieldCount.lean`, which is Theorem 6.2 of the paper for odd `d`. The printed proof takes the same way; nobody has compared this module with it line by line. No published result is assumed.
-/

open Module

namespace UniquePolytopes.Seg

open PT4.Red PT4.Arith PT4.PapLay UniquePolytopes.Product
open PT4.Cls (Part)

section
variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset PT4.Arith.Ell} {m : ℕ} {B : Type} {Q : ZMod (nn N1 Y) → ZMod (mm M1) → Prop} {W : B → Sq m}

variable (N1 M1 Y C₁ m) in
/-- the names of the frame -/
def frs : ((Fin m ⊕ Unit) × Fin 4) ⊕ Bool → Fs N1 M1 Y C₁ m := Sum.map (fr N1 M1 Y C₁ m) id

/-- the frame for the counting step -/
theorem frame (hs : System N1 M1 Y C₁) (hm : 0 < m) (G1 G2 : Sq m →ₗ[ℝ] Sq m) (hG : Function.Injective G2) (C : ((Fin m ⊕ Unit) × Fin 4) ⊕ Bool → ℝ) (hC : ∀ q, 0 < C q)
    (h : ∀ q, G1 (y0 (frs N1 M1 Y C₁ m q)) = C q • G2 (y0 (frs N1 M1 Y C₁ m q))) : ∃ r : ℝ, 0 < r ∧ ∀ x, G1 x = r • G2 x := by
  have h1 : ∀ x : Sp m, G1 (x, 0) = C (.inl (.inr (), 0)) • G2 (x, 0) := by
    refine frame_all hm (G1.comp (LinearMap.inl ℝ (Sp m) ℝ)) (G2.comp (LinearMap.inl ℝ (Sp m) ℝ)) (hG.comp LinearMap.inl_injective) (N1 + 1) 1 (fun l q => C (.inl (.inl l, q))) (fun q => C (.inl (.inr (), q))) (fun l q => ?_) (fun q => ?_)
    · have := h (.inl (.inl l, q))
      have e : (y0 (frs N1 M1 Y C₁ m (.inl (.inl l, q))) : Sq m) = (cE l (sd ((N1 : ℝ) + 1 + (q : ℕ))), 0) := by
        rw [← col_sd hs l (show (q : ℕ) ≤ 99 by omega)]; rfl
      rw [e] at this; exact this
    · have := h (.inl (.inr (), q))
      have e : (y0 (frs N1 M1 Y C₁ m (.inl (.inr (), q))) : Sq m) = (rE ⟨0, hm⟩ (sd ((1 : ℝ) + (q : ℕ))), 0) := by
        rw [← row_sd (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) hm (show (q : ℕ) + 1 < mm M1 by simp only [mm]; omega)]; rfl
      rw [e] at this; exact this
  obtain ⟨r, hr⟩ : ∃ r, r = C (.inl (.inr (), 0)) := ⟨_, rfl⟩
  rw [← hr] at h1
  have r0 : 0 < r := hr ▸ hC _
  have ht : G1 (one m, 1) = C (.inr true) • G2 (one m, 1) := h (.inr true)
  have hf : G1 (one m, -1) = C (.inr false) • G2 (one m, -1) := h (.inr false)
  have su : ((one m, 1) : Sq m) + (one m, -1) = (2 : ℝ) • (one m, 0) := by
    refine Prod.ext ?_ ?_
    · show one m + one m = (2 : ℝ) • one m; module
    · show (1 : ℝ) + -1 = (2 : ℝ) • (0 : ℝ); simp
  have z : G2 ((C (.inr true) - r) • (one m, 1) + (C (.inr false) - r) • (one m, -1)) = 0 := by
    have a := congrArg G1 su
    have b := congrArg G2 su
    rw [map_add, map_smul] at a b
    rw [ht, hf, h1, smul_comm, ← b] at a
    rw [map_add, map_smul, map_smul]
    linear_combination (norm := module) a
  have z' := hG (z.trans (map_zero G2).symm)
  have z1 := congrFun (congrArg Prod.fst z') none
  have z2 := congrArg Prod.snd z'
  simp [one] at z1 z2
  have e1 : C (.inr true) = r := by linarith
  refine ⟨r, r0, fun x => ?_⟩
  have : x = (x.1 - x.2 • one m, 0) + x.2 • (one m, (1 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · show x.1 = x.1 - x.2 • one m + x.2 • one m; module
    · show x.2 = 0 + x.2 • (1 : ℝ); simp
  rw [this, map_add, map_add, map_smul, map_smul, h1, ht, e1]; module

/-- **The field, first half.** If a linear image of the fixed vectors has coordinates in `L` up to positive factors, then all columns are in `L`. -/
theorem cols_in (hs : System N1 M1 Y C₁) (hm : 0 < m) {d : ℕ} (G : Sq m →ₗ[ℝ] ℝ × (Fin d → ℝ)) (hG : Function.Injective G) (L : Subfield ℝ) (k : Fs N1 M1 Y C₁ m → ℝ) (hk : ∀ a, 0 < k a)
    (h : ∀ a, (k a • G (y0 a)).1 ∈ L ∧ ∀ j, (k a • G (y0 a)).2 j ∈ L) : ∀ y ∈ Y, y ∈ L :=
  Product.cols_in hs hm (G.comp (LinearMap.inl ℝ (Sp m) ℝ)) (hG.comp LinearMap.inl_injective) L (fun a => k (.inl a)) (fun a => hk _) fun a => h (.inl a)

theorem one_L (L : Subfield ℝ) (j) : one m j ∈ L := by
  rcases j with _ | j
  · simp [one, L.one_mem]
  · simp [one, L.zero_mem]

theorem sg_L (L : Subfield ℝ) (s : Bool) : sg s ∈ L := by
  cases s
  exacts [L.neg_mem L.one_mem, L.one_mem]

/-- **The field, second half.** If the columns and the further caps are in `L`, then in some chart all vertices have positive heights and, up to positive factors, coordinates in `L`. -/
theorem chart_L (hs : System N1 M1 Y C₁) (hm : 0 < m) (q : Part N1 M1 Y (fam C₁) Q) (hW : Adm N1 M1 Y C₁ Q W) (L : Subfield ℝ) (hY : ∀ y ∈ Y, y ∈ L) (hWL : ∀ b, (∀ j, (W b).1 j ∈ L) ∧ (W b).2 ∈ L) {d : ℕ} (hd : d = 2 * m + 3) :
    ∃ Φ : Sq m ≃ₗ[ℝ] ℝ × (Fin d → ℝ), ∃ s : Fs N1 M1 Y C₁ m ⊕ B → ℝ, ∀ a, 0 < s a ∧ 0 < (Φ (s a • XX W a)).1 ∧ (Φ (s a • XX W a)).1 ∈ L ∧ ∀ j, (Φ (s a • XX W a)).2 j ∈ L := by
  classical
  let φ : Dual ℝ (Sq m) := ∑ t : Fin m → ZMod (nn N1 Y), ∑ r : ZMod (mm M1), ∑ s : Bool, if Vd N1 M1 Y C₁ W t r s then Ps N1 Y t r s else 0
  have φv : ∀ y, φ y = ∑ t : Fin m → ZMod (nn N1 Y), ∑ r : ZMod (mm M1), ∑ s : Bool, if Vd N1 M1 Y C₁ W t r s then Ps N1 Y t r s y else 0 := by
    intro y
    simp only [φ, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> rfl
  have φL : ∀ y : Sq m, (∀ j, y.1 j ∈ L) → y.2 ∈ L → φ y ∈ L := by
    intro y hy hy2
    rw [φv]
    refine L.sum_mem fun t _ => L.sum_mem fun r _ => L.sum_mem fun s _ => ?_
    split_ifs
    · rw [Ps_apply]
      exact L.add_mem (PhiC_L hs L hY t r hy) (L.mul_mem (sg_L L s) hy2)
    · exact L.zero_mem
  have pos : ∀ y : Sq m, (∀ t r s, Vd N1 M1 Y C₁ W t r s → 0 ≤ Ps N1 Y t r s y) → (∃ t r s, Vd N1 M1 Y C₁ W t r s ∧ 0 < Ps N1 Y t r s y) → 0 < φ y := by
    rintro y h ⟨t, r, s, h1, h2⟩
    rw [φv]
    have nn0 : ∀ t r s, 0 ≤ (if Vd N1 M1 Y C₁ W t r s then Ps N1 Y t r s y else 0) := by
      intro t r s; split_ifs with k
      exacts [h t r s k, le_rfl]
    refine Finset.sum_pos' (fun t _ => Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => nn0 t r s)
      ⟨t, Finset.mem_univ _, Finset.sum_pos' (fun r _ => Finset.sum_nonneg fun s _ => nn0 t r s) ⟨r, Finset.mem_univ _, Finset.sum_pos' (fun s _ => nn0 t r s) ⟨s, Finset.mem_univ _, ?_⟩⟩⟩
    rw [ite_eq_left h1]; exact h2
  have o1 : ∀ (t : Fin m → ZMod (nn N1 Y)) (r : ZMod (mm M1)) s, Ps N1 Y t r s (one m, 0) = 1 := by
    intro t r s
    rw [Ps_apply]; simp only [mul_zero, add_zero]; exact Phi_one _ _
  have φo : 0 < φ (one m, 0) := by
    refine pos _ (fun t r s _ => by rw [o1]; exact zero_le_one) ?_
    obtain ⟨c1, _, k, _⟩ := q.nb 0
    exact ⟨_, 0, true, (cell_Q q hW ⟨0, hm⟩ true k k).1, by rw [o1]; exact one_pos⟩
  let en : Fin d ≃ Option ((Fin m × Fin 2) ⊕ Fin 2) := Fintype.equivOfCardEq (by simp [hd]; ring)
  let co : Option ((Fin m × Fin 2) ⊕ Fin 2) → Dual ℝ (Sq m) := fun i => match i with
    | none => LinearMap.snd ℝ (Sp m) ℝ
    | some i => (LinearMap.proj (some i)).comp (LinearMap.fst ℝ (Sp m) ℝ)
  let Φ0 : Sq m →ₗ[ℝ] ℝ × (Fin d → ℝ) := φ.prod (LinearMap.pi fun j => co (en j))
  have inj : Function.Injective Φ0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h1 : φ y = 0 := congrArg Prod.fst hy
    have h2 : ∀ i, co i y = 0 := by
      intro i
      have : co (en (en.symm i)) y = 0 := congrFun (congrArg Prod.snd hy) (en.symm i)
      rwa [Equiv.apply_symm_apply] at this
    have h3 : y = y.1 none • ((one m, 0) : Sq m) := by
      refine Prod.ext (funext fun j => ?_) ?_
      · rcases j with _ | i
        · simp [one]
        · have : y.1 (some i) = 0 := h2 (some i)
          simp [one, this]
      · have : y.2 = 0 := h2 none
        simp [this]
    rw [h3, map_smul, smul_eq_mul] at h1
    rw [h3, (mul_eq_zero.1 h1).resolve_right φo.ne', zero_smul]
  let Φ : Sq m ≃ₗ[ℝ] ℝ × (Fin d → ℝ) := LinearMap.linearEquivOfInjective Φ0 inj (by rw [finrank_Sq]; simp [hd]; ring)
  have hΦ : ∀ y, Φ y = Φ0 y := fun y => LinearMap.linearEquivOfInjective_apply inj _ y
  have sc : ∀ a : Fs N1 M1 Y C₁ m ⊕ B, ∃ s : ℝ, 0 < s ∧ (∀ j, (s • XX W a).1 j ∈ L) ∧ (s • XX W a).2 ∈ L := by
    rintro ((a | s) | b)
    · obtain ⟨s, s0, h⟩ := x0_L hs L hY a
      exact ⟨s, s0, h, by show s * 0 ∈ L; rw [mul_zero]; exact L.zero_mem⟩
    · exact ⟨1, one_pos, fun j => by rw [one_smul]; exact one_L L j, by rw [one_smul]; exact sg_L L s⟩
    · exact ⟨1, one_pos, fun j => by rw [one_smul]; exact (hWL b).1 j, by rw [one_smul]; exact (hWL b).2⟩
  choose s s0 hs1 hs2 using sc
  refine ⟨Φ, s, fun a => ⟨s0 a, ?_, ?_, fun j => ?_⟩⟩
  · rw [hΦ]
    show 0 < φ _
    rw [map_smul, smul_eq_mul]
    obtain ⟨t, r, s', h1, h2, -⟩ := some_pos hs hm q hW a
    exact mul_pos (s0 a) (pos _ (fun t r s' k => all_nonneg hs hm k a) ⟨t, r, s', h1, h2⟩)
  · rw [hΦ]; exact φL _ (hs1 a) (hs2 a)
  · rw [hΦ]
    show co (en j) (s a • XX W a) ∈ L
    generalize en j = i
    rcases i with _ | i
    · exact hs2 a
    · exact hs1 a _

end

end UniquePolytopes.Seg

#print axioms UniquePolytopes.Seg.frame
#print axioms UniquePolytopes.Seg.cols_in
#print axioms UniquePolytopes.Seg.chart_L
