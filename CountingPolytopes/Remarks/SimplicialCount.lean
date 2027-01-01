/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.SimplicialBase

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

The signs of the cell forms determine a ray

=== HAND PROOF
1. `generic_form`: there is a form φ that is in no proper subspace spanned by η and some of the finitely many forms T_s.
2. `direction`: let w be a vector with η(w) > 0 that is determined up to a factor by the forms T_s that are 0 at w. Then η and these forms span the dual space. Take a smallest set B of them such that φ is in the span of η and T_s, s in B. Then φ = β η + Σ a_s T_s with a_s ≠ 0 for all s in B, η and these forms span the dual space, and some vector z has T_s(z) = a_s for all s in B.
3. `same_ray`: let w, w' be two such vectors, and let p, p' be vectors near w + εz and w' + εz'. So T_s has at p the sign of T_s(w) if this is not 0, and a_s T_s(p) > 0 for s in B; the same for p'. Suppose that each T_s with s in B has the sign of a_s at p' also, and each T_s with s in B' has the sign of a'_s at p also. Then a_s T_s(w') ≥ 0 for s in B, so φ(w') ≥ β η(w'), that is, β' ≥ β. In the same way β ≥ β'. So β = β' and T_s(w') = 0 for all s in B. Since η and these forms span the dual space, w' is a positive multiple of w.

=== STATEMENTS AND FIDELITY
An auxiliary module: the statements are steps of the proof of Theorem 5.11. They were not read by an independent reader.
* The three lemmas are auxiliary.
-/

open Module

namespace CountingPolytopes.Simplicial
open PU6 (HPoly IsPolytope CombEquiv IsFace IsCombIso)
open PT4.Cap

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Cl : Type} [Fintype Cl]

/-- a form that is in no proper span of `η` and some of the forms `T s` -/
theorem generic_form (T : Cl → Dual ℝ E) (η : Dual ℝ E) :
    ∃ φ : Dual ℝ E, ∀ B : Finset Cl, φ ∈ Submodule.span ℝ (insert η (T '' (B : Set Cl))) → Submodule.span ℝ (insert η (T '' (B : Set Cl))) = ⊤ := by
  classical
  let g : Finset Cl → Submodule ℝ (Dual ℝ E) := fun B => Submodule.span ℝ (insert η (T '' (B : Set Cl)))
  let Ps : Finset (Submodule ℝ (Dual ℝ E)) := (Finset.image g (Finset.univ : Finset (Finset Cl))).filter fun W => W ≠ ⊤
  have h := Subspace.biUnion_ne_univ_of_top_notMem (s := Ps) (by simp [Ps])
  obtain ⟨φ, hφ⟩ := (Set.ne_univ_iff_exists_notMem _).1 h
  refine ⟨φ, fun B hB => ?_⟩
  by_contra hne
  apply hφ
  simp only [Set.mem_iUnion]
  exact ⟨g B, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨B, Finset.mem_univ _, rfl⟩, hne⟩, hB⟩

/-- the direction at a vector `w`: the generic form in terms of forms that are 0 at `w` -/
theorem direction (T : Cl → Dual ℝ E) (η φ : Dual ℝ E) (hφ : ∀ B : Finset Cl, φ ∈ Submodule.span ℝ (insert η (T '' (B : Set Cl))) → Submodule.span ℝ (insert η (T '' (B : Set Cl))) = ⊤)
    (w : E) (hw : 0 < η w) (hk : ∀ x, (∀ s, T s w = 0 → T s x = 0) → ∃ r : ℝ, x = r • w) :
    ∃ (B : Finset Cl) (a : Cl → ℝ) (β : ℝ) (z : E), (∀ s ∈ B, T s w = 0 ∧ a s ≠ 0 ∧ T s z = a s) ∧ φ = β • η + ∑ s ∈ B, a s • T s ∧
      Submodule.span ℝ (insert η (T '' (B : Set Cl))) = ⊤ := by
  classical
  let Z : Finset Cl := Finset.univ.filter fun s => T s w = 0
  -- a subspace of the dual with common kernel 0 is everything
  have full : Submodule.span ℝ (insert η (T '' (Z : Set Cl))) = ⊤ := by
    by_contra hne
    obtain ⟨f, f0, f1⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    obtain ⟨x, hx⟩ := (Module.evalEquiv ℝ E).surjective f
    have ev : ∀ ψ : Dual ℝ E, f ψ = ψ x := fun ψ => by rw [← hx]; simp
    obtain ⟨r, hr⟩ := hk x fun s hs => by
      rw [← ev]; exact LinearMap.mem_ker.1 (f1 (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨s, by simpa [Z] using hs, rfl⟩)))
    have h1 : η x = 0 := by rw [← ev]; exact LinearMap.mem_ker.1 (f1 (Submodule.subset_span (Set.mem_insert _ _)))
    rw [hr, map_smul, smul_eq_mul] at h1
    have h2 : r = 0 := (mul_eq_zero.1 h1).resolve_right hw.ne'
    apply f0
    ext ψ
    rw [ev, hr, h2]; simp
  let Fam : Finset (Finset Cl) := Z.powerset.filter fun B => φ ∈ Submodule.span ℝ (insert η (T '' (B : Set Cl)))
  have hne : Fam.Nonempty := ⟨Z, by simp only [Fam, Finset.mem_filter, Finset.mem_powerset]; exact ⟨subset_rfl, by rw [full]; trivial⟩⟩
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image Fam Finset.card hne
  obtain ⟨hBZ, hBφ⟩ := by simpa only [Fam, Finset.mem_filter, Finset.mem_powerset] using hB
  have min' : ∀ s ∈ B, φ ∉ Submodule.span ℝ (insert η (T '' ((B.erase s : Finset Cl) : Set Cl))) := by
    intro s hs h
    have := hmin (B.erase s) (by simp only [Fam, Finset.mem_filter, Finset.mem_powerset]; exact ⟨(Finset.erase_subset _ _).trans hBZ, h⟩)
    exact absurd (Finset.card_erase_lt_of_mem hs) (not_lt.2 this)
  obtain ⟨β, u, hu, hφu⟩ := Submodule.mem_span_insert.1 hBφ
  obtain ⟨a, ha⟩ : ∃ a : Cl → ℝ, ∑ s ∈ B, a s • T s = u := by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℝ).1 hu
    refine ⟨fun s => if h : s ∈ B then a ⟨s, h⟩ else 0, ?_⟩
    rw [← ha, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun s _ => by simp
  have top := hφ B hBφ
  have a0 : ∀ s ∈ B, a s ≠ 0 := by
    intro s hs h
    refine min' s hs (Submodule.mem_span_insert.2 ⟨β, u, ?_, hφu⟩)
    rw [← ha, ← Finset.sum_erase_add _ _ hs, h, zero_smul, add_zero]
    exact Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hr, rfl⟩)
  have sep : ∀ s, ∃ y : E, s ∈ B → T s y = 1 ∧ ∀ r ∈ B, r ≠ s → T r y = 0 := by
    intro s
    by_cases hs : s ∈ B
    · have nm : T s ∉ Submodule.span ℝ (insert η (T '' ((B.erase s : Finset Cl) : Set Cl))) := by
        intro h
        apply min' s hs
        have : Submodule.span ℝ (insert η (T '' (B : Set Cl))) ≤ Submodule.span ℝ (insert η (T '' ((B.erase s : Finset Cl) : Set Cl))) := by
          rw [Submodule.span_le]
          rintro _ (rfl | ⟨r, hr, rfl⟩)
          · exact Submodule.subset_span (Set.mem_insert _ _)
          · by_cases e : r = s
            · rw [e]; exact h
            · exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨r, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨e, hr⟩), rfl⟩)
        exact this hBφ
      obtain ⟨f, f0, f1⟩ := Submodule.exists_le_ker_of_notMem nm
      obtain ⟨x, hx⟩ := (Module.evalEquiv ℝ E).surjective f
      have ev : ∀ ψ : Dual ℝ E, f ψ = ψ x := fun ψ => by rw [← hx]; simp
      rw [ev] at f0
      refine ⟨(T s x)⁻¹ • x, fun _ => ⟨by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ f0], fun r hr e => ?_⟩⟩
      have : T r x = 0 := by
        rw [← ev]; exact LinearMap.mem_ker.1 (f1 (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨r, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨e, hr⟩), rfl⟩)))
      rw [map_smul, this, smul_zero]
    · exact ⟨0, fun h => absurd h hs⟩
  choose y hy using sep
  refine ⟨B, a, β, ∑ s ∈ B, a s • y s, fun s hs => ⟨by simpa [Z] using hBZ hs, a0 s hs, ?_⟩, by rw [hφu, ← ha], top⟩
  rw [map_sum, Finset.sum_eq_single_of_mem s hs fun r hr e => by rw [map_smul, (hy r hr).2 s hs e.symm, smul_zero], map_smul, (hy s hs).1, smul_eq_mul, mul_one]

/-- two vectors for which near points have the same signs are on one ray -/
theorem same_ray (T : Cl → Dual ℝ E) (η φ : Dual ℝ E) (w w' p p' : E) (hw : 0 < η w) (hw' : 0 < η w')
    (B B' : Finset Cl) (a a' : Cl → ℝ) (β β' : ℝ) (h : ∀ s ∈ B, T s w = 0) (h' : ∀ s ∈ B', T s w' = 0)
    (e : φ = β • η + ∑ s ∈ B, a s • T s) (e' : φ = β' • η + ∑ s ∈ B', a' s • T s)
    (top : Submodule.span ℝ (insert η (T '' (B : Set Cl))) = ⊤)
    (a0 : ∀ s ∈ B, a s ≠ 0) (hp : ∀ s ∈ B, 0 < a s * T s p') (hp' : ∀ s ∈ B', 0 < a' s * T s p)
    (n1 : ∀ s, 0 < T s w → 0 < T s p) (n2 : ∀ s, T s w < 0 → T s p < 0) (n1' : ∀ s, 0 < T s w' → 0 < T s p') (n2' : ∀ s, T s w' < 0 → T s p' < 0) :
    ∃ c : ℝ, 0 < c ∧ w' = c • w := by
  have sg : ∀ (b x y : ℝ), 0 < b * y → (0 < x → 0 < y) → (x < 0 → y < 0) → 0 ≤ b * x := by
    intro b x y h1 h2 h3
    rcases lt_trichotomy x 0 with h | h | h
    · have := h3 h; nlinarith [neg_of_mul_pos_left h1 this.le]
    · rw [h, mul_zero]
    · exact (mul_pos ((pos_iff_pos_of_mul_pos h1).2 (h2 h)) h).le
  have t1 : ∀ s ∈ B, 0 ≤ a s * T s w' := fun s hs => sg _ _ _ (hp s hs) (n1' s) (n2' s)
  have t2 : ∀ s ∈ B', 0 ≤ a' s * T s w := fun s hs => sg _ _ _ (hp' s hs) (n1 s) (n2 s)
  have v1 : φ w = β * η w := by
    rw [e]; simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero fun s hs => by rw [h s hs, mul_zero], add_zero]
  have v2 : φ w' = β' * η w' := by
    rw [e']; simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero fun s hs => by rw [h' s hs, mul_zero], add_zero]
  have v3 : φ w' = β * η w' + ∑ s ∈ B, a s * T s w' := by
    rw [e]; simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  have v4 : φ w = β' * η w + ∑ s ∈ B', a' s * T s w := by
    rw [e']; simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  have q1 := Finset.sum_nonneg t1
  have q2 := Finset.sum_nonneg t2
  have b1 : β ≤ β' := le_of_mul_le_mul_right (by linarith : β * η w' ≤ β' * η w') hw'
  have b2 : β' ≤ β := le_of_mul_le_mul_right (by linarith : β' * η w ≤ β * η w) hw
  have z : ∑ s ∈ B, a s * T s w' = 0 := by have := le_antisymm b1 b2; rw [this] at v3; linarith
  have z' : ∀ s ∈ B, T s w' = 0 := fun s hs => (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg t1).1 z s hs)).resolve_left (a0 s hs)
  refine ⟨η w' / η w, div_pos hw' hw, ?_⟩
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun ψ => ?_
  have mem : ψ ∈ Submodule.span ℝ (insert η (T '' (B : Set Cl))) := by rw [top]; trivial
  induction mem using Submodule.span_induction with
  | mem ψ hψ =>
    rcases hψ with rfl | ⟨s, hs, rfl⟩
    · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw.ne', sub_self]
    · rw [map_sub, map_smul, h s hs, z' s hs, smul_zero, sub_zero]
  | zero => rfl
  | add ψ χ _ _ h1 h2 => rw [LinearMap.add_apply, h1, h2, add_zero]
  | smul c ψ _ h1 => rw [LinearMap.smul_apply, h1, smul_zero]
end

end CountingPolytopes.Simplicial
