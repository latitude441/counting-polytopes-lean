/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.ManyFacets
public import Library.FinitelyManyFacets.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

"Projective uniqueness and the number of convex polytopes", first paragraph of Section 3: the number of facets of the direct sum of k polygons.

=== HAND PROOF
Let θ = 2π/n. The l-th polygon has the vertices a_{j+1/2} = (cos((j+1/2)θ), sin((j+1/2)θ)), j in ℤ/n, in the l-th plane of (ℝ²)^k. The linear bijection Θ(t, y) = (y, t cos(θ/2)) carries (1, a) to the vertex vector v^l_j of Section 3.1.
1. Each cell t in (ℤ/n)^k has the form T_t, which is ≥ 0 at all vertices and is 0 exactly at v^l_j with j = t_l, t_l - 1. A form that is 0 at these vertices is a multiple of T_t (`form_eq`). So the zeros of T_t are the vertices of a facet (`facet_of`).
2. Different cells have different zeros (`cell_inj`).
3. Let H be the form of a facet Z. Then H ≠ 0, because a facet does not contain all vertices. The zeros of H are zeros of T_t for some cell t (`cover`). Both sets of vectors span a space of dimension d, so the spans are equal, and Z is the facet of t.
So the facets correspond to the n^k cells.
4. The points are the vertices of a polytope of dimension 2k: a form that is 0 at all of them is a multiple of T_t and is 0; and the point (l, j) is the only common zero of T_t and T_t', where t_l = j, t'_l = j + 1, and t_i = 0, t'_i = 3 for the other i.

=== STATEMENTS AND FIDELITY
Reader verdicts:
- `CountingPolytopes.FacetNumber.sum_facets`: WEAKER, Section 3, the first paragraph: Missing: polygons that are not regular, and n < 7. `direct_sum` gives the whole sentence.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
Printed: "A direct sum of k polygons with n vertices each has kn vertices and n^k facets."
* point k n (l, j) : the point a_{j+1/2} in the l-th plane of ℝ^(2k); the coordinate (l, c) has the index `finProdFinEquiv (l, c)`. So `point k n` lists the vertices of the direct sum of k regular n-gons with the common centre 0.
* sum_facets : for k ≥ 1 and n ≥ 7 this is a (2k)-polytope with kn vertices and exactly n^k facets. `ManyFacets.facets` counts the faces with an affine hull of dimension d - 1.
Differences: the polygons are regular and n ≥ 7. The paper uses the sentence for regular polygons with n ≥ 55. For general polygons the sentence is `direct_sum` in the module DirectSum; this file is a second proof for regular polygons.
-/

open Module

namespace CountingPolytopes.FacetNumber
open PT4.Cap PT4.Cap.Ker PT4.Dim PT4.Dim.CoreG PT4.Dim.DAr

variable {k n : ℕ}

/-- The vertices of the direct sum of `k` regular `n`-gons: the point `(l, j)` is `(cos((j + 1/2)θ), sin((j + 1/2)θ))` in the `l`-th plane, `θ = 2π/n`. -/
noncomputable def point (k n : ℕ) (i : Fin k × ZMod n) : Fin (k * 2) → ℝ := fun x =>
  if (finProdFinEquiv.symm x).1 = i.1 then
    ![Real.cos ((i.2.val + 1 / 2) * (2 * Real.pi / n)), Real.sin ((i.2.val + 1 / 2) * (2 * Real.pi / n))] (finProdFinEquiv.symm x).2
  else 0

/-- the linear bijection to the space of Section 3.1 -/
noncomputable def Th (k : ℕ) (c : ℝ) (hc : c ≠ 0) : (ℝ × (Fin (k * 2) → ℝ)) ≃ₗ[ℝ] Sp k where
  toFun p := (fun l i => p.2 (finProdFinEquiv (l, i)), c * p.1)
  invFun q := (c⁻¹ * q.2, fun x => q.1 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2)
  map_add' p q := Prod.ext rfl (by simp [mul_add])
  map_smul' r p := Prod.ext rfl (by simp; ring)
  left_inv p := Prod.ext (by simp [hc]) (by funext x; exact congrArg p.2 (finProdFinEquiv.apply_symm_apply x))
  right_inv q := Prod.ext (by funext l i; simp) (by simp [hc])

theorem Th_point [NeZero n] (hc : Real.cos (th n / 2) ≠ 0) (i : Fin k × ZMod n) : Th k _ hc (1, point k n i) = pv i.1 i.2 := by
  refine Prod.ext (funext fun l => funext fun c => ?_) (mul_one _)
  have e : ((i.2.val : ℝ) + 1 / 2) * (2 * Real.pi / n) = ang i.2 + th n / 2 := by rw [ang, th]; ring
  show point k n i (finProdFinEquiv (l, c)) = (Pi.single i.1 ![Real.cos (ang i.2 + th n / 2), Real.sin (ang i.2 + th n / 2)] : Fin k → Fin 2 → ℝ) l c
  simp only [point, Equiv.symm_apply_apply, e]
  by_cases h : l = i.1
  · subst h; simp
  · rw [ite_eq_right h, Pi.single_eq_of_ne h]; rfl

theorem link [NeZero n] (hc : Real.cos (th n / 2) ≠ 0) (i : Fin k × ZMod n) :
    0 < (1 : ℝ) ∧ (pv i.1 i.2 : Sp k) = (1 : ℝ) • Th k _ hc (1, point k n i) := ⟨one_pos, by rw [one_smul, Th_point]⟩

/-- the set of vertices of the cell `t` -/
def cellSet (t : Ce k n) : Set (Fin k × ZMod n) := {i | TT t (pv i.1 i.2) = 0}

theorem TT_ne [NeZero n] (t : Ce k n) : TT t ≠ 0 := fun h => by
  have := LinearMap.congr_fun h (ctrS k); rw [TT_ctr] at this; exact one_ne_zero this

theorem cell_facet [NeZero n] (hn : 7 ≤ n) (t : Ce k n) : PU6.IsFace (point k n) (cellSet t) ∧ ManyFacets.rk (point k n) (cellSet t) = k * 2 := by
  have hc := (cos_half_pos hn).ne'
  refine ManyFacets.facet_of (by rw [CoreG.finrank_Sp]; ring) (link hc) (TT t) (TT_ne t) (fun i => Simplicial.pv_nonneg hn t _ _) fun G hG => ⟨G (ctrS k), LinearMap.ext fun y => ?_⟩
  exact form_eq hn t G (fun l => ⟨hG (l, t l) (Simplicial.pv_zero hn t l).1, hG (l, t l - 1) (Simplicial.pv_zero hn t l).2⟩) y

theorem facet_cell [NeZero n] (hn : 7 ≤ n) (Z : Set (Fin k × ZMod n)) (h1 : PU6.IsFace (point k n) Z) (h2 : ManyFacets.rk (point k n) Z = k * 2) : ∃ t : Ce k n, cellSet t = Z := by
  have hc := (cos_half_pos hn).ne'
  obtain ⟨H, H1, H2⟩ := (Simplicial.face_iff (link hc) Z).1 h1
  -- a cell that contains Z has the same span
  have key : ∀ t : Ce k n, Z ⊆ cellSet t → cellSet t ⊆ Z := by
    intro t ht i hi
    have e : Submodule.span ℝ ((fun i => ((1, point k n i) : ℝ × (Fin (k * 2) → ℝ))) '' Z) = Submodule.span ℝ ((fun i => ((1, point k n i) : ℝ × (Fin (k * 2) → ℝ))) '' cellSet t) :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.image_mono ht)) (h2.trans (cell_facet hn t).2.symm)
    have le : Submodule.span ℝ ((fun i => ((1, point k n i) : ℝ × (Fin (k * 2) → ℝ))) '' Z) ≤ LinearMap.ker (H ∘ₗ (Th k _ hc).toLinearMap) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      rw [H2] at hj
      show H (Th k _ hc (1, point k n j)) = 0
      rw [Th_point]; exact hj
    have := le (e ▸ Submodule.subset_span ⟨i, hi, rfl⟩ : ((1, point k n i) : ℝ × (Fin (k * 2) → ℝ)) ∈ _)
    have h3 : H (Th k _ hc (1, point k n i)) = 0 := this
    rw [Th_point] at h3
    rw [H2]; exact h3
  by_cases h0 : H = 0
  · have hu : Z = Set.univ := by rw [H2, h0]; ext; simp
    let t0 : Ce k n := fun _ => 0
    exact ⟨t0, Set.Subset.antisymm (hu ▸ Set.subset_univ _) (fun i _ => by
      by_contra hi
      -- the cell of 0 has the rank d, and so has the set of all vertices
      have e : Submodule.span ℝ ((fun i => ((1, point k n i) : ℝ × (Fin (k * 2) → ℝ))) '' cellSet t0) = Submodule.span ℝ ((fun i => ((1, point k n i) : ℝ × (Fin (k * 2) → ℝ))) '' Z) :=
        Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.image_mono (hu ▸ Set.subset_univ _))) ((cell_facet hn _).2.trans h2.symm)
      have le : Submodule.span ℝ ((fun i => ((1, point k n i) : ℝ × (Fin (k * 2) → ℝ))) '' cellSet t0) ≤ LinearMap.ker (TT t0 ∘ₗ (Th k _ hc).toLinearMap) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        show TT _ (Th k _ hc (1, point k n j)) = 0
        rw [Th_point]; exact hj
      have h3 : TT t0 (Th k _ hc (1, point k n i)) = 0 := le (e ▸ Submodule.subset_span ⟨i, hu ▸ Set.mem_univ _, rfl⟩ : ((1, point k n i) : ℝ × (Fin (k * 2) → ℝ)) ∈ _)
      rw [Th_point] at h3
      exact hi h3)⟩
  · obtain ⟨t, ht⟩ := Simplicial.cover hn H h0 fun l j => H1 (l, j)
    have hs : Z ⊆ cellSet t := fun i hi => by rw [H2] at hi; exact ht i.1 i.2 hi
    exact ⟨t, Set.Subset.antisymm (key t hs) hs⟩

theorem polytope [NeZero n] (hk : 1 ≤ k) (hn : 7 ≤ n) : PU6.IsPolytope (point k n) := by
  have hc := (cos_half_pos hn).ne'
  refine ⟨PT4Fin.affine_of_span _ ?_, PT4Fin.convexIndependent_of_faces _ fun i => ?_⟩
  · by_contra hne
    obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    have z : ∀ i : Fin k × ZMod n, (f ∘ₗ (Th k _ hc).symm.toLinearMap) (pv i.1 i.2) = 0 := fun i => by
      show f ((Th k _ hc).symm (pv i.1 i.2)) = 0
      rw [← Th_point hc, LinearEquiv.symm_apply_apply]
      have : f (1, point k n i) ∈ (Submodule.span ℝ (Set.range fun i => ((1, point k n i) : PT4Fin.Eh (k * 2)))).map f := Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
      rw [f2] at this; exact (Submodule.mem_bot ℝ).1 this
    have e := fun y => form_eq hn (fun _ => (0 : ZMod n)) (f ∘ₗ (Th k _ hc).symm.toLinearMap) (fun l => ⟨z (l, _), z (l, _)⟩) y
    have c0 : (f ∘ₗ (Th k _ hc).symm.toLinearMap) (ctrS k) = 0 := by
      have := e (pv (⟨0, hk⟩ : Fin k) ((0 : ZMod n) + 1))
      rw [z (⟨0, hk⟩, (0 : ZMod n) + 1)] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (Simplicial.pv_pos hn (fun _ => 0) ⟨0, hk⟩).ne'
    apply f1
    refine LinearMap.ext fun y => ?_
    have := e (Th k _ hc y)
    rw [c0, zero_mul] at this
    have h : f ((Th k _ hc).symm (Th k _ hc y)) = 0 := this
    rwa [LinearEquiv.symm_apply_apply] at h
  · obtain ⟨l, j⟩ := i
    let t : Ce k n := Function.update (fun _ => 0) l j
    let t' : Ce k n := Function.update (fun _ => 3) l (j + 1)
    refine (Simplicial.face_iff (link hc) _).2 ⟨TT t + TT t', fun r => add_nonneg (Simplicial.pv_nonneg hn _ _ _) (Simplicial.pv_nonneg hn _ _ _), ?_⟩
    have nz : ∀ m : ℕ, 0 < m → m < n → ((m : ℕ) : ZMod n) ≠ 0 := fun m h1 h2 e => by
      have := Nat.le_of_dvd h1 ((ZMod.natCast_eq_zero_iff m n).1 e); omega
    ext ⟨l', j'⟩
    rw [Set.mem_singleton_iff, Set.mem_ofPred_eq, LinearMap.add_apply, add_eq_zero_iff_of_nonneg (Simplicial.pv_nonneg hn _ _ _) (Simplicial.pv_nonneg hn _ _ _), TT_pv, TT_pv,
      (A_sign hn _).2, (A_sign hn _).2, Prod.mk.injEq]
    by_cases h : l' = l
    · subst h
      simp only [t, t', Function.update_self, true_and]
      constructor
      · rintro rfl; exact ⟨.inl (sub_self _), .inr (by ring)⟩
      · rintro ⟨a | a, b | b⟩
        · exact (sub_eq_zero.1 a).symm
        · exact (sub_eq_zero.1 a).symm
        · exact absurd (show ((2 : ℕ) : ZMod n) = 0 by push_cast; linear_combination b - a) (nz 2 (by norm_num) (by omega))
        · linear_combination -b
    · simp only [t, t', Function.update_of_ne h, h, false_and, false_iff, not_and]
      rintro (a | a) (b | b)
      · exact nz 3 (by norm_num) (by omega) (by push_cast; linear_combination b - a)
      · exact nz 2 (by norm_num) (by omega) (by push_cast; linear_combination b - a)
      · exact nz 4 (by norm_num) (by omega) (by push_cast; linear_combination b - a)
      · exact nz 3 (by norm_num) (by omega) (by push_cast; linear_combination b - a)

/-- **Section 3, first paragraph.** The direct sum of `k` regular polygons with `n` vertices each is a polytope of dimension `2k` with `kn` vertices and exactly `n^k` facets. -/
theorem sum_facets [NeZero n] (hk : 1 ≤ k) (hn : 7 ≤ n) :
    PU6.IsPolytope (point k n) ∧ Nat.card (Fin k × ZMod n) = k * n ∧ ManyFacets.facets (point k n) = n ^ k := by
  refine ⟨polytope hk hn, by rw [Nat.card_prod, Nat.card_fin, Nat.card_zmod], ?_⟩
  let f : Ce k n → {Z : Set (Fin k × ZMod n) // PU6.IsFace (point k n) Z ∧ ManyFacets.rk (point k n) Z = k * 2} := fun t => ⟨cellSet t, cell_facet hn t⟩
  have hf : Function.Bijective f := by
    refine ⟨fun t t' e => ManyFacets.cell_inj hn fun l j h => ?_, fun Z => ?_⟩
    · have : ((l, j) : Fin k × ZMod n) ∈ cellSet t' := (show cellSet t = cellSet t' from congrArg Subtype.val e) ▸ (show ((l, j) : Fin k × ZMod n) ∈ cellSet t from h)
      exact this
    · obtain ⟨t, ht⟩ := facet_cell hn Z.1 Z.2.1 Z.2.2
      exact ⟨t, Subtype.ext ht⟩
  rw [ManyFacets.facets, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fun, Nat.card_zmod, Nat.card_fin]

end CountingPolytopes.FacetNumber
