/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.GivenField.ProductMain

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The product is a projectively unique polytope

=== STATEMENTS
`hpoly`: the fixed vertices and admissible further caps are the vertex vectors of a polytope of dimension `2m + 2`. `hpu`: this polytope is projectively unique.

=== HAND PROOF
`hpoly`: the sum of the forms of the valid cells is positive at all vertices; the sum of the forms that are zero at a vertex is positive at all others (`known`); the vectors span by `cell_form`. `hpu`: let `x'` be the vectors of a polytope with the same faces. For each pair `l` and each valid cell, the vertices of the pair on this cell are in the common kernel of `2(m-1)+1` independent forms of the other places (`ker_dim`), so in a space of dimension 4. So `pair_any` gives an injective map `g_l` for each pair. The maps agree on the functions of the row up to a factor (`scale`), so they give one map `G` of `Sp m`. The form of each valid cell is, after `G`, a positive multiple of `Phi`, so `G` is injective (`sep`). Each further cap goes to a positive multiple of its image by the condition `ker`.

=== FIDELITY
A step of the proof of `even_dimensions` in `GivenFieldCount.lean`, which is Theorem 6.2 of the paper for even `d`. The printed proof takes the same way; nobody has compared this module with it line by line. No published result is assumed.
-/

open Module

namespace UniquePolytopes.Product

open PT4.Red PT4.Arith PT4.PapLay

section
variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset PT4.Arith.Ell} {m : ℕ} {B : Type} {W : B → Sp m}

/-- a linear map that agrees with a multiple of the form of a cell on the sides on this cell -/
theorem form_eq (hs : System N1 M1 Y C₁) (hm : 0 < m) (φ : Dual ℝ (Sp m)) (t : Fin m → ZMod (nn N1 Y)) (r : ZMod (mm M1))
    (h : ∀ l (v : Vtx {w // w ∈ C₁} N1 M1 Y), Inc N1 M1 Y (fam C₁) (t l) r v → φ (x0 (pr l v)) = 0) :
    φ = φ (emb ⟨0, hm⟩ (Pi.single 0 1)) • PhiC N1 Y t r := by
  refine ext_emb hm fun l e => ?_
  have one : ∀ l : Fin m, emb l (Pi.single 0 1) = emb ⟨0, hm⟩ (Pi.single 0 1) := by
    intro l; funext j
    rcases j with _ | ⟨i, k⟩ | k <;> simp [emb]
  have z : ∀ v : Vtx {w // w ∈ C₁} N1 M1 Y, Inc N1 M1 Y (fam C₁) (t l) r v → (φ.comp (emb l)) (vec N1 M1 Y (fam C₁) v) = 0 := by
    intro v hv
    rw [LinearMap.comp_apply, ← x0_pr]; exact h l v hv
  have e1 := cell_form (sys0 hs) (φ.comp (emb l)) (t l) r (z _ (.inr (by ring))) (z _ (.inl rfl)) (z _ (.inr (by ring))) (z _ (.inl rfl)) e
  rw [LinearMap.smul_apply, PhiC_emb, smul_eq_mul, ← one l]
  exact e1

/-- **The product is a polytope.** -/
theorem hpoly (hs : System N1 M1 Y C₁) (hm : 2 ≤ m) (hW : Adm N1 M1 Y C₁ W) : PU6.HPoly (XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) W) := by
  classical
  refine ⟨?_, ?_, fun a => ?_⟩
  · by_contra hne
    obtain ⟨φ, φ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have z : ∀ a, φ (XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) W a) = 0 := fun a => hφ (Submodule.subset_span ⟨a, rfl⟩)
    have e := fun t r => form_eq hs (by omega : 0 < m) φ t r fun l v _ => z (.inl (pr l v))
    have hg : PT4.Arith.Good N1 Y := hs.hY
    obtain ⟨p, hp⟩ : ∃ p, p = φ (emb ⟨0, by omega⟩ (Pi.single 0 1)) := ⟨_, rfl⟩
    have a0 := congrArg (fun ψ : Dual ℝ (Sp m) => ψ (emb ⟨0, by omega⟩ (Pi.single 1 1))) (e (fun _ => 0) 0)
    have a1 := congrArg (fun ψ : Dual ℝ (Sp m) => ψ (emb ⟨0, by omega⟩ (Pi.single 1 1))) (e (fun _ => 1) 0)
    simp only [LinearMap.smul_apply, PhiC_emb, smul_eq_mul, TT, T, pt] at a0 a1
    simp at a0 a1
    have ne : col N1 Y (1 : ZMod (nn N1 Y)).val - col N1 Y (0 : ZMod (nn N1 Y)).val ≠ 0 := fun h0 =>
      nz1 (n := nn N1 Y) (by simp only [nn]; omega) (ZMod.val_injective _ (col_inj hg (ZMod.val_lt _) (ZMod.val_lt _) (sub_eq_zero.1 h0)))
    have p0 : φ (emb ⟨0, by omega⟩ (Pi.single 0 1)) = 0 := by
      have : φ (emb ⟨0, by omega⟩ (Pi.single 0 1)) * (col N1 Y (1 : ZMod (nn N1 Y)).val - col N1 Y (0 : ZMod (nn N1 Y)).val) = 0 := by
        simp only [ZMod.val_zero]
        linear_combination a0 - a1
      exact (mul_eq_zero.1 this).resolve_right ne
    apply φ0
    rw [e (fun _ => 0) 0, p0, zero_smul]
  · refine ⟨∑ t : Fin m → ZMod (nn N1 Y), ∑ r : ZMod (mm M1), if Vd N1 M1 Y C₁ W t r then PhiC N1 Y t r else 0, fun a => ?_⟩
    obtain ⟨t, r, h1, h2, -⟩ := some_pos hs hm hW a
    simp only [LinearMap.sum_apply]
    have nn0 : ∀ t r, 0 ≤ (if Vd N1 M1 Y C₁ W t r then PhiC N1 Y t r else 0 : Dual ℝ (Sp m)) (XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) W a) := by
      intro t r; split_ifs with h
      · exact all_nonneg hs hm h a
      · exact le_rfl
    refine Finset.sum_pos' (fun t _ => Finset.sum_nonneg fun r _ => nn0 t r) ⟨t, Finset.mem_univ _, Finset.sum_pos' (fun r _ => nn0 t r) ⟨r, Finset.mem_univ _, ?_⟩⟩
    rw [ite_eq_left h1]; exact h2
  · refine ⟨∑ t : Fin m → ZMod (nn N1 Y), ∑ r : ZMod (mm M1), if Vd N1 M1 Y C₁ W t r ∧ PhiC N1 Y t r (XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) W a) = 0 then PhiC N1 Y t r else 0, ?_, fun j hj => ?_⟩
    · simp only [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun r _ => ?_
      split_ifs with h
      · exact h.2
      · rfl
    · simp only [LinearMap.sum_apply]
      have nn0 : ∀ t r, 0 ≤ (if Vd N1 M1 Y C₁ W t r ∧ PhiC N1 Y t r (XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) W a) = 0 then PhiC N1 Y t r else 0 : Dual ℝ (Sp m)) (XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) W j) := by
        intro t r; split_ifs with h
        · exact all_nonneg hs hm h.1 j
        · exact le_rfl
      obtain ⟨t, r, h1, h2, h3⟩ : ∃ t r, Vd N1 M1 Y C₁ W t r ∧ PhiC N1 Y t r (XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) W a) = 0 ∧ PhiC N1 Y t r (XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) W j) ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hj (known hs hm hW a j hc)
      refine Finset.sum_pos' (fun t _ => Finset.sum_nonneg fun r _ => nn0 t r) ⟨t, Finset.mem_univ _, Finset.sum_pos' (fun r _ => nn0 t r) ⟨r, Finset.mem_univ _, ?_⟩⟩
      rw [ite_eq_left ⟨h1, h2⟩]
      exact lt_of_le_of_ne (all_nonneg hs hm h1 j) h3.symm

/-- the map glued from the maps of the pairs -/
noncomputable def glue {E : Type} [AddCommGroup E] [Module ℝ E] (l0 : Fin m) (g : Fin m → (Fin 5 → ℝ) →ₗ[ℝ] E) : Sp m →ₗ[ℝ] E := (g l0).comp rowPart + ∑ l, (g l).comp (colPart l)

theorem glue_emb {E : Type} [AddCommGroup E] [Module ℝ E] (l0 : Fin m) (g : Fin m → (Fin 5 → ℝ) →ₗ[ℝ] E)
    (h : ∀ l e, e 1 = 0 → e 2 = 0 → g l e = g l0 e) (l : Fin m) (e : Fin 5 → ℝ) : glue l0 g (emb l e) = g l e := by
  classical
  simp only [glue, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply, rowPart_emb, colPart_emb]
  rw [Finset.sum_eq_single l (fun i _ hi => by rw [ite_eq_right hi, map_zero]) (by simp), ite_eq_left rfl, ← h l _ (by simp) (by simp), ← map_add]
  congr 1
  funext k; fin_cases k <;> simp

set_option maxHeartbeats 1600000 in
/-- **The product is projectively unique.** -/
theorem hpu (hs : System N1 M1 Y C₁) (hm : 2 ≤ m) (hW : Adm N1 M1 Y C₁ W) : PU6.HPU (XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) W) := by
  classical
  intro E' _ _ _ hdim x' H
  have hm0 : 0 < m := by omega
  have hdE : finrank ℝ E' = 2 * m + 3 := by rw [hdim, finrank_Sp]
  have HF : ∀ t r, Vd N1 M1 Y C₁ W t r → ∃ F : Dual ℝ E', ∀ a, 0 ≤ F (x' a) ∧ (F (x' a) = 0 ↔ PhiC N1 Y t r (XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) W a) = 0) :=
    fun t r h => H _ fun a => all_nonneg hs hm h a
  choose! F hF using HF
  have tab : ∀ t r, Vd N1 M1 Y C₁ W t r → ∀ l (v : Vtx {w // w ∈ C₁} N1 M1 Y), 0 ≤ F t r (x' (.inl (pr l v))) ∧ (F t r (x' (.inl (pr l v))) = 0 ↔ Inc N1 M1 Y (fam C₁) (t l) r v) :=
    fun t r h l v => ⟨(hF t r h _).1, (hF t r h _).2.trans (fix_val hs h.1 l v).2⟩
  choose c c' o1 o2 o3 n1 n2 g1 g2 g3 using big (sys0 hs)
  have two : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  -- the pairs
  have pairs : ∀ l : Fin m, ∃ g : (Fin 5 → ℝ) →ₗ[ℝ] E', Function.Injective g ∧ ∃ k : Vtx {w // w ∈ C₁} N1 M1 Y → ℝ, (∀ i, 0 < k i) ∧ ∀ v, x' (.inl (pr l v)) = k v • g (vec N1 M1 Y (fam C₁) v) := by
    intro l
    obtain ⟨i0, hi0⟩ := exists_ne l
    have V0 : ∀ t r, ok N1 M1 Y (fam C₁) t r → Vd N1 M1 Y C₁ W (cx l t (c r)) r := fun t r o =>
      (hW.big (i := i0) (fun j => by simp only [cx]; split_ifs; exacts [o, o1 r]) (by simp only [cx, hi0, ite_false]; exact g1 r)).1
    have V1 : ∀ t r, ok N1 M1 Y (fam C₁) t r → ∀ i, i ≠ l → ∀ d, (d = c r + 1 ∨ d = c' r) → Vd N1 M1 Y C₁ W (Function.update (cx l t (c r)) i d) r := by
      intro t r o i hi d hd
      have od : ok N1 M1 Y (fam C₁) d r ∧ (N1 : ℝ) ≤ col N1 Y d.val := by rcases hd with rfl | rfl; exacts [⟨o2 r, g2 r⟩, ⟨o3 r, g3 r⟩]
      refine (hW.big (i := i) (fun j => ?_) (by rw [Function.update_self]; exact od.2)).1
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact od.1
      · rw [Function.update_of_ne hj]; exact (V0 t r o).1 j
    let J := {i : Fin m // i ≠ l}
    have cJ : Fintype.card J = m - 1 := by
      simp [J]
    have KZ : ∀ t r, ok N1 M1 Y (fam C₁) t r → ∃ Z : Submodule ℝ E', finrank ℝ Z ≤ 4 ∧ ∀ v, Inc N1 M1 Y (fam C₁) t r v → x' (.inl (pr l v)) ∈ Z := by
      intro t r o
      have nn1 := nz1 (n := nn N1 Y) (by simp only [nn]; omega)
      have nn2 := nz2 (n := nn N1 Y) (by simp only [nn]; omega)
      have mm1 := nz1 (n := mm M1) (by simp only [mm]; omega)
      have mm2 := nz2 (n := mm M1) (by simp only [mm]; omega)
      have c0 : ∀ i : J, cx l t (c r) i.1 = c r := fun i => by simp only [cx, i.2, ite_false]
      have cu : ∀ (i j : J) d, Function.update (cx l t (c r)) i.1 d j.1 = if j = i then d else c r := by
        intro i j d
        by_cases h : j = i
        · subst h; simp
        · rw [Function.update_of_ne (fun e => h (Subtype.ext e)), ite_eq_right h]; exact c0 j
      -- the values at the two sides at the column c r of the place j
      obtain ⟨Z, dZ, mZ⟩ := ker_dim (J := J) (F (cx l t (c r)) r) (fun i => F (Function.update (cx l t (c r)) i.1 (c r + 1)) r) (fun i => F (Function.update (cx l t (c r)) i.1 (c' r)) r)
        (x' (.inl (pr l (.inr (.inl (r + 1)))))) (fun i => x' (.inl (pr i.1 (.inl (c r))))) (fun i => x' (.inl (pr i.1 (.inl (c r - 1)))))
        (fun h => by
          rcases (tab _ _ (V0 t r o) l (.inr (.inl (r + 1)))).2.1 h with h | h
          · exact mm1 (by linear_combination -h)
          · exact mm2 (by linear_combination -h))
        (fun i => (tab _ _ (V0 t r o) i.1 (.inl (c r))).2.2 (.inl (c0 i)))
        (fun i => (tab _ _ (V0 t r o) i.1 (.inl (c r - 1))).2.2 (.inr (by rw [c0 i]; ring)))
        (fun i j => (tab _ _ (V1 t r o i.1 i.2 _ (.inl rfl)) j.1 (.inl (c r))).2.2 (by
          show _ = _ ∨ _ = _
          rw [cu]; split_ifs
          exacts [.inr rfl, .inl rfl]))
        (fun i j hij => (tab _ _ (V1 t r o i.1 i.2 _ (.inr rfl)) j.1 (.inl (c r))).2.2 (.inl (by rw [cu, ite_eq_right (Ne.symm hij)])))
        (fun i h => by
          rcases (tab _ _ (V1 t r o i.1 i.2 _ (.inr rfl)) i.1 (.inl (c r))).2.1 h with h | h
          · rw [cu, ite_eq_left rfl] at h; exact n1 r h
          · rw [cu, ite_eq_left rfl] at h; exact n2 r h)
        (fun i j hij => (tab _ _ (V1 t r o i.1 i.2 _ (.inl rfl)) j.1 (.inl (c r - 1))).2.2 (.inr (by rw [cu, ite_eq_right (Ne.symm hij)]; ring)))
        (fun i h => by
          rcases (tab _ _ (V1 t r o i.1 i.2 _ (.inl rfl)) i.1 (.inl (c r - 1))).2.1 h with h | h
          · rw [cu, ite_eq_left rfl] at h; exact nn2 (by linear_combination h)
          · rw [cu, ite_eq_left rfl] at h; exact nn1 (by linear_combination h))
        (fun i j hij => (tab _ _ (V1 t r o i.1 i.2 _ (.inr rfl)) j.1 (.inl (c r - 1))).2.2 (.inr (by rw [cu, ite_eq_right (Ne.symm hij)]; ring)))
      refine ⟨Z, by rw [cJ, hdE] at dZ; omega, fun v hv => (mZ _).2 ⟨?_, fun i => ?_, fun i => ?_⟩⟩
      · exact (tab _ _ (V0 t r o) l v).2.2 (by simpa [cx] using hv)
      · exact (tab _ _ (V1 t r o i.1 i.2 _ (.inl rfl)) l v).2.2 (by rw [Function.update_of_ne (Ne.symm i.2)]; simpa [cx] using hv)
      · exact (tab _ _ (V1 t r o i.1 i.2 _ (.inr rfl)) l v).2.2 (by rw [Function.update_of_ne (Ne.symm i.2)]; simpa [cx] using hv)
    choose! Z hZ1 hZ2 using KZ
    exact pair_any hs (x := fun v => x' (.inl (pr l v))) (F := fun t r => F (cx l t (c r)) r)
      (fun t r o v => by have := tab _ _ (V0 t r o) l v; simpa [cx] using this) Z hZ1 hZ2
  choose g gi k kp hk using pairs
  let l0 : Fin m := ⟨0, hm0⟩
  -- the maps agree on the functions of the row up to a factor
  have sc : ∀ l, ∃ ρ : ℝ, 0 < ρ ∧ ∀ e : Fin 5 → ℝ, e 1 = 0 → e 2 = 0 → g l e = ρ • g l0 e := by
    intro l
    refine ⟨k l0 (.inr (.inl ((0 : ℕ) : ZMod (mm M1)))) / k l (.inr (.inl ((0 : ℕ) : ZMod (mm M1)))), div_pos (kp _ _) (kp _ _), ?_⟩
    refine scale (N1 := N1) (M1 := M1) (X := Y) (C := fam C₁) (g l) (g l0) (gi l0) (fun r => k l0 (.inr (.inl (r : ZMod (mm M1)))) / k l (.inr (.inl (r : ZMod (mm M1))))) fun r _ => ?_
    have e1 := hk l (.inr (.inl (r : ZMod (mm M1))))
    have e2 := hk l0 (.inr (.inl (r : ZMod (mm M1))))
    have e3 : (pr l (.inr (.inl (r : ZMod (mm M1)))) : Fx N1 M1 Y C₁ m) = pr l0 (.inr (.inl (r : ZMod (mm M1)))) := rfl
    rw [e3, e2] at e1
    have p := (kp l (.inr (.inl (r : ZMod (mm M1))))).ne'
    calc g l _ = (k l (.inr (.inl (r : ZMod (mm M1)))))⁻¹ • (k l (.inr (.inl (r : ZMod (mm M1)))) • g l (vec N1 M1 Y (fam C₁) (.inr (.inl (r : ZMod (mm M1)))))) := by
          rw [smul_smul, inv_mul_cancel₀ p, one_smul]
      _ = _ := by rw [← e1, smul_smul, div_eq_inv_mul]
  choose ρ ρp hρ using sc
  let g' : Fin m → (Fin 5 → ℝ) →ₗ[ℝ] E' := fun l => (ρ l)⁻¹ • g l
  let G : Sp m →ₗ[ℝ] E' := glue l0 g'
  have hG : ∀ l e, G (emb l e) = (ρ l)⁻¹ • g l e := by
    refine glue_emb l0 g' fun l e e1 e2 => ?_
    have a := hρ l e e1 e2
    have b := hρ l0 e e1 e2
    show (ρ l)⁻¹ • g l e = (ρ l0)⁻¹ • g l0 e
    rw [a, smul_smul, inv_mul_cancel₀ (ρp l).ne', one_smul]
    conv_rhs => rw [b]
    rw [smul_smul, inv_mul_cancel₀ (ρp l0).ne', one_smul]
  have xG : ∀ l v, x' (.inl (pr l v)) = (k l v * ρ l) • G (x0 (pr l v)) := by
    intro l v
    rw [x0_pr, hG, smul_smul, mul_assoc, mul_inv_cancel₀ (ρp l).ne', mul_one]; exact hk l v
  -- the forms of the cells
  have forms : ∀ t r, Vd N1 M1 Y C₁ W t r → ∃ q : ℝ, 0 < q ∧ ∀ y, F t r (G y) = q * PhiC N1 Y t r y := by
    intro t r h
    have z := form_eq hs hm0 ((F t r).comp G) t r fun l v hv => by
      have e := (tab t r h l v).2.2 hv
      rw [xG, map_smul, smul_eq_mul] at e
      exact (mul_eq_zero.1 e).resolve_left (mul_pos (kp l v) (ρp l)).ne'
    refine ⟨_, ?_, fun y => by have := congrArg (fun ψ : Dual ℝ (Sp m) => ψ y) z; simpa using this⟩
    obtain ⟨v, hv⟩ : ∃ v : Vtx {w // w ∈ C₁} N1 M1 Y, ¬ Inc N1 M1 Y (fam C₁) (t l0) r v := by
      refine ⟨.inr (.inl (r + 1)), ?_⟩
      rintro (h | h)
      · exact nz1 (n := mm M1) (by simp only [mm]; omega) (by linear_combination -h)
      · exact nz2 (n := mm M1) (by simp only [mm]; omega) (by linear_combination -h)
    have a1 := tab t r h l0 v
    have a2 := fix_val hs h.1 l0 v
    have p1 : 0 < F t r (x' (.inl (pr l0 v))) := lt_of_le_of_ne a1.1 fun e => hv (a1.2.1 e.symm)
    have p2 : 0 < PhiC N1 Y t r (x0 (pr l0 v)) := lt_of_le_of_ne a2.1 fun e => hv (a2.2.1 e.symm)
    rw [xG, map_smul, smul_eq_mul] at p1
    have p3 := (mul_pos_iff_of_pos_left (mul_pos (kp l0 v) (ρp l0))).1 p1
    have := congrArg (fun ψ : Dual ℝ (Sp m) => ψ (x0 (pr l0 v))) z
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at this
    rw [this] at p3
    exact (mul_pos_iff_of_pos_right p2).1 p3
  have Ginj : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    refine sep hs hm hW y fun t r h => ?_
    obtain ⟨q, q0, hq⟩ := forms t r h
    have := hq y
    rw [hy, map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left q0.ne'
  let Ge : Sp m ≃ₗ[ℝ] E' := LinearMap.linearEquivOfInjective G Ginj hdim.symm
  have hGe : ∀ y, Ge y = G y := fun y => LinearMap.linearEquivOfInjective_apply Ginj hdim.symm y
  have caps : ∀ b, ∃ q : ℝ, 0 < q ∧ x' (.inr b) = q • G (W b) := by
    intro b
    obtain ⟨q, hq⟩ := hW.ker b (Ge.symm (x' (.inr b))) fun t r h0 => by
      obtain ⟨u1, -, u3⟩ := hW.box b t r h0.le
      have V : Vd N1 M1 Y C₁ W t r := ⟨u1, fun b' => by
        by_cases hb : b' = b
        · subst hb; exact h0.ge
        · exact (u3 b' hb).le⟩
      obtain ⟨q, q0, hq⟩ := forms t r V
      have e := (hF t r V (.inr b)).2.2 h0
      have := hq (Ge.symm (x' (.inr b)))
      rw [← hGe, LinearEquiv.apply_symm_apply, e] at this
      exact (mul_eq_zero.1 this.symm).resolve_left q0.ne'
    have e1 : x' (.inr b) = q • G (W b) := by rw [← hGe, ← map_smul, ← hq, LinearEquiv.apply_symm_apply]
    refine ⟨q, ?_, e1⟩
    obtain ⟨t, r, V, -, p⟩ := some_pos hs hm hW (.inr b)
    obtain ⟨q', q0', hq'⟩ := forms t r V
    have a1 := hF t r V (.inr b)
    have p1 : 0 < F t r (x' (.inr b)) := lt_of_le_of_ne a1.1 fun e => (p b).ne' (a1.2.1 e.symm)
    rw [e1, map_smul, hq', smul_eq_mul] at p1
    exact (mul_pos_iff_of_pos_right (mul_pos q0' (p b))).1 p1
  have all : ∀ a, ∃ q : ℝ, 0 < q ∧ x' a = q • Ge (XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) W a) := by
    rintro (a | b)
    · obtain ⟨l, v, rfl⟩ := pr_surj hm0 a
      exact ⟨_, mul_pos (kp l v) (ρp l), by rw [hGe]; exact xG l v⟩
    · obtain ⟨q, q0, e⟩ := caps b
      exact ⟨q, q0, by rw [hGe]; exact e⟩
  choose q q0 hq using all
  exact ⟨Ge, q, fun a => ⟨q0 a, hq a⟩⟩

end

end UniquePolytopes.Product

#print axioms UniquePolytopes.Product.hpoly
#print axioms UniquePolytopes.Product.hpu
