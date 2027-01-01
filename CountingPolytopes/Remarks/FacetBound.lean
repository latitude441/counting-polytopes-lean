/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FinitelyManyFacets.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 5 of "Projective uniqueness and the number of convex polytopes": the number of facets of a polytope has at most the order N^⌊d/2⌋

=== HAND PROOF
Let `x_i = (1, v_i)` be the vertex vectors of a `d`-polytope with `N` vertices, and let `o` be their sum. Each facet `F` has exactly one form `f_F` that is `≥ 0` at all `x_i`, is `0` exactly at the `x_i` with `i` in `F`, and is `1` at
`o`. Choose a vector `p` that is in no proper subspace that is spanned by `o` and some of the `x_i`; there are finitely many such subspaces. Let `F` be a facet. Choose `d` independent vectors `x_i`, `i ∈ B`, with `B ⊆ F`. With `o` they are
a basis, so `p = β o + ∑_{i ∈ B} λ_i x_i`. All `λ_i` are different from `0`: otherwise `p` is in the span of `o` and `d - 1` of the `x_i`. Let `B⁺` and `B⁻` be the sets of the `i ∈ B` with `λ_i > 0` and with `λ_i < 0`. One of them has at
most `⌊d/2⌋` elements. Let `g` be the form of a facet that contains `B⁺`. Then `g(p) = β + ∑_{i ∈ B⁻} λ_i g(x_i) ≤ β = f_F(p)`. If there is equality, then `g` is `0` on `B`, so `g = f_F`. So `f_F` is the only form with the largest value at
`p` among the forms `f_G` of the facets `G` with `B⁺ ⊆ G`. In the same way it is the only one with the smallest value among those with `B⁻ ⊆ G`. So `F` is determined by the smaller one of the two sets and by its sign. The number of facets is
at most `2 ∑_{j ≤ ⌊d/2⌋} C(N, j) ≤ 2 (N+1)^⌊d/2⌋ ≤ 2^(⌊d/2⌋+1) N^⌊d/2⌋`.

=== FIDELITY
Printed text (Section 5, "The number of facets"): "By the Upper Bound Theorem a d-polytope with N vertices has at most a constant times N^⌊d/2⌋ facets, where the constant depends only on d." (Introduction): "By the Upper Bound Theorem this
is the largest possible order for the number of facets".
Lean: `facets_order` is this sentence, for each `d`, with no hypothesis: the constant is `2^(⌊d/2⌋+1)`. `facets_le` has the sharper number `2 ∑_{j ≤ ⌊d/2⌋} C(N, j)`. `IsFacet v Z`: `Z` is the vertex set of a maximal proper face.
The Upper Bound Theorem of McMullen itself (the exact maximum) is not stated and not used.
Reader verdicts:
- `CountingPolytopes.FacetBound.facets_order`: SAME, Section 5.10, the first sentence: The constant depends only on d. That the order is reached is not stated.
- `CountingPolytopes.FacetBound.facets_le`: STRONGER, Section 5.10, the first sentence: An explicit bound, 2 times the sum of C(N,j) for j <= floor(d/2).
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

open Module

namespace CountingPolytopes.FacetBound
open PT4Fin
open PU6 (IsPolytope IsFace)

/-- a vector outside finitely many proper subspaces -/
theorem generic {E K : Type} [AddCommGroup E] [Module ℝ E] [Finite K] (W : K → Submodule ℝ E) : ∃ p : E, ∀ k, W k ≠ ⊤ → p ∉ W k := by
  classical
  have : Fintype K := Fintype.ofFinite K
  let s : Finset (Submodule ℝ E) := (Finset.univ.image W).filter (· ≠ ⊤)
  have h := Subspace.biUnion_ne_univ_of_top_notMem (s := s) (by simp [s])
  obtain ⟨p, hp⟩ := (Set.ne_univ_iff_exists_notMem _).1 h
  refine ⟨p, fun k hk hpk => hp ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨W k, by simp [s, hk], hpk⟩

variable {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ}

/-- the sum of the vertex vectors -/
def cen (v : ι → Fin d → ℝ) : Eh d := ∑ i, hom v i

/-- the form of a facet with the value 1 at the sum of the vertex vectors -/
theorem facet_form (hs : Submodule.span ℝ (Set.range (hom v)) = ⊤) (F : Fct v) :
    ∃ f : Dual ℝ (Eh d), (∀ i, 0 ≤ f (hom v i)) ∧ (∀ i, f (hom v i) = 0 ↔ i ∈ F.1) ∧ f (cen v) = 1 := by
  obtain ⟨h, h1, h2⟩ := (face_iff v _).1 F.2.1
  obtain ⟨j, hj⟩ : ∃ j, j ∉ F.1 := by
    by_contra hc
    push Not at hc
    exact F.ne_univ v hs (Set.eq_univ_of_forall hc)
  have mem : ∀ i, h (hom v i) = 0 ↔ i ∈ F.1 := fun i => by
    constructor
    · intro e; rw [h2]; exact e
    · intro e; rw [h2] at e; exact e
  have hp : 0 < h (cen v) := by
    rw [cen, map_sum]
    exact Finset.sum_pos' (fun i _ => h1 i) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (h1 j) fun e => hj ((mem j).1 e.symm)⟩
  refine ⟨(h (cen v))⁻¹ • h, fun i => ?_, fun i => ?_, ?_⟩
  · rw [LinearMap.smul_apply, smul_eq_mul]; exact mul_nonneg (inv_pos.2 hp).le (h1 i)
  · rw [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right (inv_pos.2 hp).ne', mem]
  · rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hp.ne']

/-- `d` vertices of the facet that determine its form, and the coordinates of the vector `p` in the basis of them and `cen v` -/
theorem facet_basis (p : Eh d) (hp : ∀ S : Finset ι, Submodule.span ℝ (insert (cen v) (hom v '' (S : Set ι))) ≠ ⊤ → p ∉ Submodule.span ℝ (insert (cen v) (hom v '' (S : Set ι))))
    (F : Fct v) (f : Dual ℝ (Eh d)) (f0 : ∀ i, f (hom v i) = 0 ↔ i ∈ F.1) (f1 : f (cen v) = 1) :
    ∃ (B : Finset ι) (β : ℝ) (l : ι → ℝ), B.card = d ∧ (∀ i ∈ B, i ∈ F.1) ∧ (∀ i ∈ B, l i ≠ 0) ∧ p = β • cen v + ∑ i ∈ B, l i • hom v i ∧
      ∀ g : Dual ℝ (Eh d), (∀ i ∈ B, g (hom v i) = 0) → g (cen v) = 1 → g = f := by
  classical
  obtain ⟨κ, b, hb, hsp, hli⟩ := exists_linearIndependent' ℝ (fun i : F.1 => hom v i)
  have : Finite κ := hli.finite
  let : Fintype κ := Fintype.ofFinite κ
  have rg : Set.range (fun i : F.1 => hom v i) = hom v '' F.1 := by
    ext y; simp
  have c1 : Fintype.card κ = d := by
    rw [← finrank_span_eq_card hli, hsp, rg]; exact F.2.2
  let B : Finset ι := Finset.univ.image fun k : κ => ((b k : F.1) : ι)
  have hBi : Function.Injective fun k : κ => ((b k : F.1) : ι) := Subtype.val_injective.comp hb
  have hBc : B.card = d := by rw [Finset.card_image_of_injective _ hBi, Finset.card_univ, c1]
  have hBF : ∀ i ∈ B, i ∈ F.1 := by
    intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
    exact (b k).2
  have hBs : Submodule.span ℝ (hom v '' (B : Set ι)) = Submodule.span ℝ (hom v '' F.1) := by
    rw [← rg, ← hsp]; congr 1; ext y; simp [B]
  have hBr : finrank ℝ (Submodule.span ℝ (hom v '' (B : Set ι))) = d := by rw [hBs]; exact F.2.2
  have f2 : ∀ y ∈ Submodule.span ℝ (hom v '' (B : Set ι)), f y = 0 := by
    rw [hBs]; exact zero_on_span v F.1 f fun i hi => (f0 i).2 hi
  have top : Submodule.span ℝ (insert (cen v) (hom v '' (B : Set ι))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) ?_
    rw [finrank_Eh]
    have lt : Submodule.span ℝ (hom v '' (B : Set ι)) < Submodule.span ℝ (insert (cen v) (hom v '' (B : Set ι))) := by
      refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert _ _)) fun e => ?_
      have := f2 (cen v) (by rw [e]; exact Submodule.subset_span (Set.mem_insert _ _))
      rw [f1] at this; exact one_ne_zero this
    have := Submodule.finrank_lt_finrank_of_lt lt
    omega
  have hpm : p ∈ Submodule.span ℝ (insert (cen v) (hom v '' (B : Set ι))) := by rw [top]; trivial
  rw [Submodule.mem_span_insert] at hpm
  obtain ⟨β, z, hz, e⟩ := hpm
  obtain ⟨l, rfl⟩ : ∃ l : ι → ℝ, ∑ i ∈ B, l i • hom v i = z := by
    rw [Submodule.mem_span_image_finset_iff_exists_fun] at hz
    obtain ⟨l, hl⟩ := hz
    refine ⟨fun i => if hi : i ∈ B then l ⟨i, hi⟩ else 0, ?_⟩
    rw [← hl, ← Finset.sum_attach B, Finset.univ_eq_attach]
    exact Finset.sum_congr rfl fun i _ => by simp
  refine ⟨B, β, l, hBc, hBF, fun i hi h0 => ?_, e, fun g g0 g1 => ?_⟩
  · -- without `i` the span is too small
    refine hp (B.erase i) (fun t => ?_) ?_
    · have k := finrank_span_finset_le_card (R := ℝ) (insert (cen v) ((B.erase i).image (hom v)))
      rw [Finset.coe_insert, Finset.coe_image, Set.finrank, t, finrank_top, finrank_Eh] at k
      have k1 := Finset.card_insert_le (cen v) ((B.erase i).image (hom v))
      have k2 : ((B.erase i).image (hom v)).card ≤ (B.erase i).card := Finset.card_image_le
      have k3 := Finset.card_erase_of_mem hi
      have k4 := Finset.card_pos.2 ⟨i, hi⟩
      omega
    · rw [e, ← Finset.add_sum_erase _ _ hi, h0, zero_smul, zero_add]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))) (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      exact Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩
  · have fz : f ≠ 0 := by rintro rfl; simp at f1
    obtain ⟨c, hc⟩ := form_unique (Submodule.span ℝ (hom v '' (B : Set ι))) hBr f g fz f2 (fun y hy => by
      have : Submodule.span ℝ (hom v '' (B : Set ι)) ≤ LinearMap.ker g := by
        rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩; exact g0 i hi
      exact this hy)
    have : c = 1 := by rw [hc, LinearMap.smul_apply, f1, smul_eq_mul, mul_one] at g1; exact g1
    rw [hc, this, one_smul]

/-- the comparison at the vector `p`, for one sign `e = 1` or `e = -1` -/
theorem extreme {p : Eh d} {f g : Dual ℝ (Eh d)} {B : Finset ι} {β : ℝ} {l : ι → ℝ} (e : ℝ) (hfB : ∀ i ∈ B, f (hom v i) = 0) (f1 : f (cen v) = 1)
    (hp : p = β • cen v + ∑ i ∈ B, l i • hom v i) (hu : ∀ g : Dual ℝ (Eh d), (∀ i ∈ B, g (hom v i) = 0) → g (cen v) = 1 → g = f)
    (gn : ∀ i, 0 ≤ g (hom v i)) (g1 : g (cen v) = 1) (hz : ∀ i ∈ B, 0 < e * l i → g (hom v i) = 0) (hl : ∀ i ∈ B, e * l i ≠ 0) :
    e * g p ≤ e * f p ∧ (e * g p = e * f p → g = f) := by
  have fp : e * f p = e * β := by
    rw [hp, map_add, map_smul, f1, map_sum, Finset.sum_eq_zero fun i hi => by rw [map_smul, hfB i hi, smul_zero]]; simp
  have gp : e * g p = e * β + ∑ i ∈ B, (e * l i) * g (hom v i) := by
    rw [hp, map_add, map_smul, g1, map_sum, mul_add, Finset.mul_sum]
    simp only [map_smul, smul_eq_mul, mul_one, mul_assoc]
  have sg : ∀ i ∈ B, (e * l i) * g (hom v i) ≤ 0 := fun i hi => by
    rcases lt_or_gt_of_ne (hl i hi) with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg h.le (gn i)
    · rw [hz i hi h, mul_zero]
  have sn := Finset.sum_nonpos sg
  refine ⟨by linarith, fun h => hu g (fun i hi => ?_) g1⟩
  have s0 : ∑ i ∈ B, (e * l i) * g (hom v i) = 0 := by linarith
  have := (Finset.sum_eq_zero_iff_of_nonpos sg).1 s0 i hi
  exact (mul_eq_zero.1 this).resolve_left (hl i hi)

/-- **The number of facets**, the sharper number. -/
theorem facets_le (hv : IsPolytope v) : Nat.card {Z : Set ι // IsFacet v Z} ≤ 2 * ∑ j ∈ Finset.range (d / 2 + 1), (Fintype.card ι).choose j := by
  classical
  have hs := span_of_affine v hv.1
  obtain ⟨p, hp⟩ := generic fun S : Finset ι => Submodule.span ℝ (insert (cen v) (hom v '' (S : Set ι)))
  choose f fn f0 f1 using facet_form hs
  choose B β l hBc hBF hl he hu using fun F => facet_basis p hp F (f F) (f0 F) (f1 F)
  let P : Fct v → Finset ι := fun F => (B F).filter fun i => 0 < l F i
  let Q : Fct v → Finset ι := fun F => (B F).filter fun i => ¬ 0 < l F i
  have hPQ : ∀ F, (P F).card + (Q F).card = d := fun F => by rw [← hBc F]; exact Finset.card_filter_add_card_filter_not _
  -- the smaller set and its sign
  let J : Fct v → Bool × Finset ι := fun F => if (P F).card ≤ d / 2 then (true, P F) else (false, Q F)
  have hJ : ∀ F, (J F).2.card ≤ d / 2 := fun F => by
    have := hPQ F
    by_cases h : (P F).card ≤ d / 2
    · simp only [J, if_pos h]; exact h
    · simp only [J, if_neg h]; omega
  -- one comparison
  have cmp : ∀ (F G : Fct v), J F = J G → ∃ e : ℝ, e * f G p ≤ e * f F p ∧ (e * f G p = e * f F p → f G = f F) ∧ e * f F p ≤ e * f G p := by
    have key : ∀ (e : ℝ) (F G : Fct v), (e = 1 ∧ P F = P G ∨ e = -1 ∧ Q F = Q G) → e * f G p ≤ e * f F p ∧ (e * f G p = e * f F p → f G = f F) := by
      intro e F G h
      refine extreme e (fun i hi => (f0 F i).2 (hBF F i hi)) (f1 F) (he F) (hu F) (fn G) (f1 G) (fun i hi hi' => ?_) (fun i hi => ?_)
      · rw [f0 G]; apply hBF G
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · have : i ∈ P F := Finset.mem_filter.2 ⟨hi, by linarith⟩
          rw [h] at this; exact (Finset.mem_filter.1 this).1
        · have : i ∈ Q F := Finset.mem_filter.2 ⟨hi, by linarith⟩
          rw [h] at this; exact (Finset.mem_filter.1 this).1
      · rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simpa using hl F i hi
    intro F G h
    by_cases a : (P F).card ≤ d / 2 <;> by_cases b : (P G).card ≤ d / 2 <;> simp only [J, a, b, if_true, if_false, Prod.mk.injEq, true_and, false_and, reduceCtorEq] at h
    · exact ⟨1, (key 1 F G (Or.inl ⟨rfl, h⟩)).1, (key 1 F G (Or.inl ⟨rfl, h⟩)).2, (key 1 G F (Or.inl ⟨rfl, h.symm⟩)).1⟩
    · exact ⟨-1, (key (-1) F G (Or.inr ⟨rfl, h⟩)).1, (key (-1) F G (Or.inr ⟨rfl, h⟩)).2, (key (-1) G F (Or.inr ⟨rfl, h.symm⟩)).1⟩
  have inj : Function.Injective J := by
    intro F G h
    obtain ⟨e, h1, h2, h3⟩ := cmp F G h
    have := h2 (le_antisymm h1 h3)
    apply Subtype.ext; ext i
    rw [← f0 F, ← f0 G, this]
  let T : Finset (Bool × Finset ι) := Finset.univ ×ˢ (Finset.range (d / 2 + 1)).biUnion fun j => Finset.powersetCard j Finset.univ
  have hT : T.card ≤ 2 * ∑ j ∈ Finset.range (d / 2 + 1), (Fintype.card ι).choose j := by
    rw [Finset.card_product]
    refine Nat.mul_le_mul (by simp) (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_))
    rw [Finset.card_powersetCard, Finset.card_univ]
  have eq : Nat.card {Z : Set ι // IsFacet v Z} = Nat.card (Fct v) := Nat.card_congr (Equiv.subtypeEquivRight fun Z => isFacet_iff v hv Z)
  let : Fintype (Fct v) := Fintype.ofFinite _
  rw [eq, Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine le_trans (Finset.card_le_card_of_injOn J (fun F _ => ?_) inj.injOn) hT
  simp only [T, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
  exact ⟨_, Nat.lt_succ_of_le (hJ F), Finset.subset_univ _, rfl⟩

theorem sum_choose_le (N : ℕ) : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), N.choose j ≤ (N + 1) ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ]
    have h1 := sum_choose_le N k
    have h2 : N.choose (k + 1) ≤ N ^ (k + 1) := Nat.choose_le_pow N (k + 1)
    have h3 : N ^ k ≤ (N + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ N) k
    calc _ ≤ (N + 1) ^ k + N ^ (k + 1) := by omega
      _ ≤ (N + 1) ^ k + (N + 1) ^ k * N := by rw [pow_succ]; have := Nat.mul_le_mul_right N h3; omega
      _ = (N + 1) ^ (k + 1) := by ring

/-- **The order of the number of facets.** There is a constant `c` that depends only on `d` such that each `d`-polytope with `N` vertices has at most `c N^⌊d/2⌋` facets. -/
theorem facets_order (d : ℕ) : ∃ c : ℕ, ∀ (N : ℕ) (v : Fin N → Fin d → ℝ), IsPolytope v → Nat.card {Z : Set (Fin N) // IsFacet v Z} ≤ c * N ^ (d / 2) := by
  refine ⟨2 ^ (d / 2 + 1), fun N v hv => ?_⟩
  have hN : 1 ≤ N := by
    by_contra h
    obtain rfl : N = 0 := by omega
    have := hv.1
    rw [Set.range_eq_empty, AffineSubspace.span_empty] at this
    exact bot_ne_top this
  have h1 := facets_le hv
  rw [Fintype.card_fin] at h1
  have h2 := sum_choose_le N (d / 2)
  have h3 : (N + 1) ^ (d / 2) ≤ (2 * N) ^ (d / 2) := Nat.pow_le_pow_left (by omega) _
  rw [mul_pow] at h3
  calc _ ≤ 2 * (2 ^ (d / 2) * N ^ (d / 2)) := by omega
    _ = _ := by ring

end CountingPolytopes.FacetBound

#print axioms CountingPolytopes.FacetBound.facets_le
#print axioms CountingPolytopes.FacetBound.facets_order
