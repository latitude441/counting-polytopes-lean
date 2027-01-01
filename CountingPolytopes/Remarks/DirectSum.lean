/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.Duals

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

"Projective uniqueness and the number of convex polytopes", first paragraph of Section 3: the direct sum of k polygons with n vertices each.

=== HAND PROOF
A form g on ℝ × ℝ^d that is ≥ 0 at the vectors (1, v_i) and is not 0 has g(1, 0) > 0 if 0 is an interior point of the polytope (`centre_pos`): the function y ↦ g(1, y) is ≥ 0 on the polytope; if it were 0 at y = 0, it would be linear and ≥ 0 near 0, so 0.
1. Let H be a form on ℝ × (ℝ²)^k, and let H_l be its restriction to ℝ times the l-th plane. The value of H at the vertex (l, j) of the sum is H_l(1, v_lj). All H_l have the same value c = H(1, 0) at (1, 0). Conversely, forms g_l with g_l(1, 0) = 1 come from one form H (`glue`).
2. The sum is a polytope. A form that is 0 at all its vertices has all H_l = 0, so it is 0. The vertex (l, j) is a face: take for g_l the form of the vertex j, divided by its value at (1, 0), and for the other g_m the form with the constant value 1.
3. Facets F_l of the polygons give a facet of the sum with the vertex set S = {(l, j) : j ∈ F_l}: glue their forms. If a face S' with the form H' contains S, then for each l the zeros of H'_l are F_l or all vertices. If they are all vertices for one l, then H'_l = 0, so c = 0, so all H'_m = 0, and S' is the whole polytope. If not, then S' = S.
4. Each facet S of the sum is of this form. Let H be its form. Then c > 0, because c = 0 gives H = 0. If the zeros of H_l were in a larger proper face of the polygon l, then with the form of this face in the place of H_l/c we would get a larger proper face of the sum.
So the facets of the sum are the choices of one edge in each polygon.
5. A polygon has as many edges as vertices (`polygon_edges`). An edge has exactly two vertices: its vectors (1, v_i) span a space of dimension 2, so there are at least two; three vectors in this space have a relation, and the forms of the three vertices show that each two of its coefficients have opposite signs or are both 0, so all are 0 (`edge_two`). So the number of incidences is two times the number of edges. The same holds for a dual polygon. The dual exchanges edges and vertices and keeps the incidences, so the number of incidences is also two times the number of vertices.
So there are n^k facets.

=== STATEMENTS AND FIDELITY
Reader verdicts:
- `CountingPolytopes.DirectSum.direct_sum`: SAME, Section 3, the first paragraph: Any k polygons with n vertices each, with the origin in the interior of each one; k = 1 is also allowed.
- `CountingPolytopes.DirectSum.polygon_edges`: WEAKER, Section 3, the first paragraph: Only the case k = 1. `direct_sum` gives the rest.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
Printed: "A direct sum of k polygons with n vertices each has kn vertices and n^k facets."
* sumPoint v (l, j) : the vertex j of the polygon l, placed in the l-th plane of ℝ^(2k); the coordinate (l, c) has the index `finProdFinEquiv (l, c)`.
* direct_sum : let k ≥ 1, and let v l, l < k, be polygons (2-polytopes) with n vertices each and with 0 as an interior point. Then the points `sumPoint v` are the vertices of a polytope of dimension 2k; it has kn vertices and exactly n^k facets. `Duals.facetNumber` counts the maximal proper faces.
* polygon_edges : a 2-polytope has as many facets as vertices.
Remark: a direct sum is defined for polytopes in complementary subspaces that meet in a common interior point; after a translation this point is 0.
-/

open Module

namespace CountingPolytopes.DirectSum

open PT4Fin (Eh hom Fct IsFacet)
open PU6 (IsPolytope IsFace)
open Duals

/-! ## Forms and interior points -/

section
variable {ι : Type} {d : ℕ}

theorem form_ext {v : ι → Fin d → ℝ} (hv : IsPolytope v) {g : Dual ℝ (Eh d)} (h : ∀ i, g (hom v i) = 0) : g = 0 := by
  refine LinearMap.ext_on_range (PT4Fin.span_of_affine v hv.1) fun i => ?_
  rw [LinearMap.zero_apply]; exact h i

theorem centre_pos {v : ι → Fin d → ℝ} (h0 : (0 : Fin d → ℝ) ∈ interior (convexHull ℝ (Set.range v))) {g : Dual ℝ (Eh d)} (hg : ∀ i, 0 ≤ g (hom v i)) (hne : g ≠ 0) :
    0 < g (1, 0) := by
  have hull : ∀ y ∈ convexHull ℝ (Set.range v), 0 ≤ g (1, y) := fun y hy =>
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact hg i) (PT4Fin.convex_nonneg g) hy
  refine lt_of_le_of_ne (hull 0 (interior_subset h0)) fun e => hne ?_
  have lin : ∀ y : Fin d → ℝ, g (1, y) = g (0, y) := fun y => by
    have : ((1, y) : Eh d) = (1, 0) + (0, y) := by simp
    rw [this, map_add, ← e, zero_add]
  have nn : ∀ y : Fin d → ℝ, 0 ≤ g (0, y) := fun y => by
    have ct : Filter.Tendsto (fun t : ℝ => t • y) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have : Filter.Tendsto (fun t : ℝ => t • y) (nhds 0) (nhds ((0 : ℝ) • y)) := (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at this; exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := ((ct.eventually (mem_interior_iff_mem_nhds.1 h0)).and self_mem_nhdsWithin).exists
    have a := hull _ ht
    have e2 : ((0, t • y) : Eh d) = t • (0, y) := by simp
    rw [lin, e2, map_smul, smul_eq_mul] at a
    exact nonneg_of_mul_nonneg_right a ht0
  refine LinearMap.ext fun x => ?_
  have z : g (0, x.2) = 0 := by
    refine le_antisymm ?_ (nn _)
    have := nn (-x.2)
    have e2 : ((0, -x.2) : Eh d) = -(0, x.2) := by simp
    rw [e2, map_neg] at this; linarith
  have : x = x.1 • ((1, 0) : Eh d) + (0, x.2) := by ext <;> simp
  rw [this, map_add, map_smul, ← e, z, smul_zero, add_zero, LinearMap.zero_apply]

end

/-! ## The direct sum -/

variable {k n : ℕ}

/-- the inclusion of the `l`-th plane -/
def inc (l : Fin k) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin (k * 2) → ℝ) where
  toFun y x := if (finProdFinEquiv.symm x).1 = l then y (finProdFinEquiv.symm x).2 else 0
  map_add' y z := by funext x; dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r y := by funext x; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

/-- the projection to the `l`-th plane -/
def prj (l : Fin k) : (Fin (k * 2) → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x c := x (finProdFinEquiv (l, c))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem prj_inc (l m : Fin k) (y : Fin 2 → ℝ) : prj m (inc l y) = if m = l then y else 0 := by
  funext c
  show (if (finProdFinEquiv.symm (finProdFinEquiv (m, c))).1 = l then y (finProdFinEquiv.symm (finProdFinEquiv (m, c))).2 else 0) = _
  rw [Equiv.symm_apply_apply]
  by_cases h : m = l <;> simp [h]

theorem sum_inc (x : Fin (k * 2) → ℝ) : x = ∑ l, inc l (prj l x) := by
  funext a
  rw [Finset.sum_apply, Finset.sum_eq_single (finProdFinEquiv.symm a).1]
  · show x a = if _ = _ then x (finProdFinEquiv ((finProdFinEquiv.symm a).1, (finProdFinEquiv.symm a).2)) else 0
    rw [ite_eq_left rfl, Prod.mk.eta, Equiv.apply_symm_apply]
  · intro l _ hl; exact ite_eq_right (Ne.symm hl)
  · simp

/-- **The vertices of the direct sum**: the vertex `j` of the polygon `l`, placed in the `l`-th plane. -/
def sumPoint (v : Fin k → Fin n → Fin 2 → ℝ) (i : Fin k × Fin n) : Fin (k * 2) → ℝ := inc i.1 (v i.1 i.2)

/-- the restriction of a form to one plane -/
def part (H : Dual ℝ (Eh (k * 2))) (l : Fin k) : Dual ℝ (Eh 2) := H ∘ₗ LinearMap.prodMap LinearMap.id (inc l)

theorem part_apply (H : Dual ℝ (Eh (k * 2))) (l : Fin k) (t : ℝ) (y : Fin 2 → ℝ) : part H l (t, y) = H (t, inc l y) := rfl

theorem part_zero {H : Dual ℝ (Eh (k * 2))} (hk : 1 ≤ k) (h : ∀ l, part H l = 0) : H = 0 := by
  refine LinearMap.ext fun x => ?_
  have e : x = (x.1, 0) + ∑ l, ((0, inc l (prj l x.2)) : Eh (k * 2)) := by
    refine Prod.ext (by simp [Prod.fst_sum]) ?_
    simp only [Prod.snd_add, Prod.snd_sum, zero_add]; exact sum_inc x.2
  have a : ∀ l y, H (0, inc l y) = 0 := fun l y => by rw [← part_apply, h]; rfl
  have b : H (x.1, 0) = 0 := by
    have := part_apply H ⟨0, hk⟩ x.1 0
    rw [h, map_zero] at this; exact this.symm
  rw [e, map_add, map_sum, b, Finset.sum_eq_zero fun l _ => a l _]; simp

/-- one form from forms with the value 1 at `(1, 0)` -/
def glue (g : Fin k → Dual ℝ (Eh 2)) : Dual ℝ (Eh (k * 2)) := LinearMap.fst ℝ _ _ + ∑ l, g l ∘ₗ LinearMap.inr ℝ ℝ (Fin 2 → ℝ) ∘ₗ prj l ∘ₗ LinearMap.snd ℝ _ _

theorem glue_apply (g : Fin k → Dual ℝ (Eh 2)) (hg : ∀ l, g l (1, 0) = 1) (l : Fin k) (y : Fin 2 → ℝ) : glue g (1, inc l y) = g l (1, y) := by
  have e : ((1, y) : Eh 2) = (1, 0) + (0, y) := by simp
  have : glue g (1, inc l y) = 1 + ∑ m, g m (0, prj m (inc l y)) := by simp [glue, LinearMap.sum_apply]
  rw [this, e, map_add, hg, Finset.sum_eq_single l]
  · rw [prj_inc, ite_eq_left rfl]
  · intro m _ hm; rw [prj_inc, ite_eq_right hm]; exact map_zero (g m)
  · simp

variable {v : Fin k → Fin n → Fin 2 → ℝ}

theorem glue_point (g : Fin k → Dual ℝ (Eh 2)) (hg : ∀ l, g l (1, 0) = 1) (i : Fin k × Fin n) : glue g (hom (sumPoint v) i) = g i.1 (hom (v i.1) i.2) := glue_apply g hg _ _

theorem glue_face (g : Fin k → Dual ℝ (Eh 2)) (hg : ∀ l, g l (1, 0) = 1) (h0 : ∀ l j, 0 ≤ g l (hom (v l) j)) : IsFace (sumPoint v) {i | g i.1 (hom (v i.1) i.2) = 0} :=
  (PT4Fin.face_iff _ _).2 ⟨glue g, fun i => by have := glue_point (v := v) g hg i; exact this ▸ h0 _ _, by ext i; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← glue_point g hg i]⟩

/-- a form with the value 1 at `(1, 0)` for a proper face -/
theorem normal {u : Fin n → Fin 2 → ℝ} (h0 : (0 : Fin 2 → ℝ) ∈ interior (convexHull ℝ (Set.range u))) {Z : Set (Fin n)} (hZ : IsFace u Z) (hne : Z ≠ Set.univ) :
    ∃ g : Dual ℝ (Eh 2), g (1, 0) = 1 ∧ (∀ j, 0 ≤ g (hom u j)) ∧ ∀ j, g (hom u j) = 0 ↔ j ∈ Z := by
  obtain ⟨g, g1, g2⟩ := (PT4Fin.face_iff _ _).1 hZ
  have : g ≠ 0 := by rintro rfl; exact hne (by rw [g2]; ext; simp)
  have c := centre_pos h0 g1 this
  refine ⟨(g (1, 0))⁻¹ • g, inv_mul_cancel₀ c.ne', fun j => mul_nonneg (inv_pos.2 c).le (g1 j), fun j => ?_⟩
  rw [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right (inv_pos.2 c).ne', g2]; rfl

theorem sum_polytope (hk : 1 ≤ k) (hv : ∀ l, IsPolytope (v l)) (h0 : ∀ l, (0 : Fin 2 → ℝ) ∈ interior (convexHull ℝ (Set.range (v l)))) : IsPolytope (sumPoint v) := by
  refine ⟨PT4Fin.affine_of_span _ ?_, PT4Fin.convexIndependent_of_faces _ fun i => ?_⟩
  · by_contra hne
    obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    refine f1 (part_zero hk fun l => form_ext (hv l) fun j => ?_)
    have : f (hom (sumPoint v) (l, j)) ∈ (Submodule.span ℝ (Set.range fun i => ((1, sumPoint v i) : Eh (k * 2)))).map f := Submodule.mem_map_of_mem (Submodule.subset_span ⟨(l, j), rfl⟩)
    rw [f2] at this; exact (Submodule.mem_bot ℝ).1 this
  · obtain ⟨l, j⟩ := i
    have hne : ({j} : Set (Fin n)) ≠ Set.univ := by
      intro h
      have hr : Set.range (v l) = {v l j} := by rw [← Set.image_univ, ← h, Set.image_singleton]
      have := h0 l
      rw [hr, convexHull_singleton, interior_singleton] at this
      exact this
    obtain ⟨g, g1, g2, g3⟩ := normal (h0 l) (PT4Fin.face_vertex (v l) (hv l).2 j) hne
    let G : Fin k → Dual ℝ (Eh 2) := Function.update (fun _ => LinearMap.fst ℝ ℝ (Fin 2 → ℝ)) l g
    have G0 : G l = g := Function.update_self ..
    have G1 : ∀ m, m ≠ l → G m = LinearMap.fst ℝ ℝ (Fin 2 → ℝ) := fun m hm => Function.update_of_ne hm ..
    have := glue_face (v := v) G (fun m => by
      by_cases h : m = l
      · subst h; rw [G0]; exact g1
      · rw [G1 m h]; rfl) (fun m i => by
      by_cases h : m = l
      · subst h; rw [G0]; exact g2 i
      · rw [G1 m h]; exact zero_le_one)
    convert this using 1
    ext ⟨m, i⟩
    rw [Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.mk.injEq]
    by_cases h : m = l
    · subst h; rw [G0, g3]; simp
    · rw [G1 m h]; simp [h]

/-- the vertex set of a choice of edges -/
def choice (F : ∀ l, {Z : Set (Fin n) // IsFacet (v l) Z}) : Set (Fin k × Fin n) := {i | i.2 ∈ (F i.1).1}

theorem choice_facet (hk : 1 ≤ k) (hv : ∀ l, IsPolytope (v l)) (h0 : ∀ l, (0 : Fin 2 → ℝ) ∈ interior (convexHull ℝ (Set.range (v l))))
    (F : ∀ l, {Z : Set (Fin n) // IsFacet (v l) Z}) : IsFacet (sumPoint v) (choice F) := by
  choose g g1 g2 g3 using fun l => normal (h0 l) (F l).2.1 (F l).2.2.1
  refine ⟨?_, fun h => ?_, fun Z' hZ' hs => ?_⟩
  · have := glue_face (v := v) g g1 g2
    convert this using 1
    ext i; exact (g3 i.1 i.2).symm
  · refine (F ⟨0, hk⟩).2.2.1 (Set.eq_univ_of_forall fun j => ?_)
    exact Set.eq_univ_iff_forall.1 h (⟨0, hk⟩, j)
  · obtain ⟨H, H1, H2⟩ := (PT4Fin.face_iff _ _).1 hZ'
    have fc : ∀ l, IsFace (v l) {j | (l, j) ∈ Z'} := fun l => (PT4Fin.face_iff _ _).2 ⟨part H l, fun j => H1 (l, j), by rw [H2]; rfl⟩
    by_cases hu : ∃ l, {j | (l, j) ∈ Z'} = Set.univ
    · right
      obtain ⟨l, hl⟩ := hu
      have p0 : part H l = 0 := form_ext (hv l) fun j => by
        have : (l, j) ∈ Z' := Set.eq_univ_iff_forall.1 hl j
        rw [H2] at this; exact this
      have c0 : H (1, 0) = 0 := by
        have := part_apply H l 1 0
        rw [p0, map_zero] at this; exact this.symm
      have H0 : H = 0 := part_zero hk fun m => by
        by_contra hne
        have := centre_pos (h0 m) (g := part H m) (fun j => H1 (m, j)) hne
        rw [part_apply, map_zero, c0] at this
        exact lt_irrefl _ this
      rw [H2, H0]; ext; simp
    · left
      push Not at hu
      ext ⟨l, j⟩
      have := ((F l).2.2.2 _ (fc l) fun j hj => hs (show (l, j) ∈ choice F from hj)).resolve_right (hu l)
      exact Set.ext_iff.1 this j

theorem facet_choice (hk : 1 ≤ k) (hv : ∀ l, IsPolytope (v l)) (h0 : ∀ l, (0 : Fin 2 → ℝ) ∈ interior (convexHull ℝ (Set.range (v l))))
    (S : Set (Fin k × Fin n)) (hS : IsFacet (sumPoint v) S) : ∃ F : ∀ l, {Z : Set (Fin n) // IsFacet (v l) Z}, choice F = S := by
  obtain ⟨a, b, c⟩ := hS
  obtain ⟨H, H1, H2⟩ := (PT4Fin.face_iff _ _).1 a
  have c0 : H (1, 0) ≠ 0 := fun e => b (by
    have H0 : H = 0 := part_zero hk fun m => by
      by_contra hne
      have := centre_pos (h0 m) (g := part H m) (fun j => H1 (m, j)) hne
      rw [part_apply, map_zero, e] at this
      exact lt_irrefl _ this
    rw [H2, H0]; ext; simp)
  have pc : ∀ l, part H l (1, 0) = H (1, 0) := fun l => by rw [part_apply, map_zero]
  have pne : ∀ l, part H l ≠ 0 := fun l h => c0 (by rw [← pc l, h]; rfl)
  have cp : 0 < H (1, 0) := by
    have := centre_pos (h0 ⟨0, hk⟩) (g := part H ⟨0, hk⟩) (fun j => H1 (_, j)) (pne _)
    rwa [pc] at this
  let g : Fin k → Dual ℝ (Eh 2) := fun l => (H (1, 0))⁻¹ • part H l
  have g1 : ∀ l, g l (1, 0) = 1 := fun l => by
    show (H (1, 0))⁻¹ * part H l (1, 0) = 1
    rw [pc, inv_mul_cancel₀ c0]
  have g2 : ∀ l j, 0 ≤ g l (hom (v l) j) := fun l j => mul_nonneg (inv_pos.2 cp).le (H1 (l, j))
  have g3 : ∀ l j, g l (hom (v l) j) = 0 ↔ (l, j) ∈ S := fun l j => by
    show (H (1, 0))⁻¹ * part H l (hom (v l) j) = 0 ↔ _
    rw [mul_eq_zero, or_iff_right (inv_pos.2 cp).ne', H2]; rfl
  refine ⟨fun l => ⟨{j | (l, j) ∈ S}, (PT4Fin.face_iff _ _).2 ⟨g l, g2 l, by ext j; exact (g3 l j).symm⟩, fun e => ?_, fun Z' hZ' hs => ?_⟩, rfl⟩
  · have : g l = 0 := form_ext (hv l) fun j => (g3 l j).2 (Set.eq_univ_iff_forall.1 e j)
    have h1 := g1 l
    rw [this] at h1; exact zero_ne_one h1
  · by_cases hu : Z' = Set.univ
    · exact .inr hu
    left
    obtain ⟨g', a1, a2, a3⟩ := normal (h0 l) hZ' hu
    let G : Fin k → Dual ℝ (Eh 2) := Function.update g l g'
    have G0 : G l = g' := Function.update_self ..
    have G1 : ∀ m, m ≠ l → G m = g m := fun m hm => Function.update_of_ne hm ..
    have fc := glue_face (v := v) G (fun m => by
      by_cases h : m = l
      · subst h; rw [G0]; exact a1
      · rw [G1 m h]; exact g1 m) (fun m i => by
      by_cases h : m = l
      · subst h; rw [G0]; exact a2 i
      · rw [G1 m h]; exact g2 m i)
    have sub : S ⊆ {i | G i.1 (hom (v i.1) i.2) = 0} := by
      rintro ⟨m, i⟩ hi
      rw [Set.mem_ofPred_eq]
      by_cases h : m = l
      · subst h; rw [G0]; exact (a3 i).2 (hs hi)
      · rw [G1 m h]; exact (g3 m i).2 hi
    have at_l : ∀ j, (l, j) ∈ {i : Fin k × Fin n | G i.1 (hom (v i.1) i.2) = 0} ↔ j ∈ Z' := fun j => by
      rw [Set.mem_ofPred_eq]; show G l (hom (v l) j) = 0 ↔ _
      rw [G0]; exact a3 j
    rcases c _ fc sub with e | e
    · ext j; rw [← at_l, e]; rfl
    · exact absurd (Set.eq_univ_of_forall fun j => (at_l j).1 (e ▸ Set.mem_univ _)) hu

/-- the number of facets of a direct sum of polygons is the product of the numbers of their edges -/
theorem sum_facetNumber (hk : 1 ≤ k) (hv : ∀ l, IsPolytope (v l)) (h0 : ∀ l, (0 : Fin 2 → ℝ) ∈ interior (convexHull ℝ (Set.range (v l)))) :
    facetNumber (sumPoint v) = ∏ l, facetNumber (v l) := by
  have hf : Function.Bijective fun F : (∀ l, {Z : Set (Fin n) // IsFacet (v l) Z}) => (⟨choice F, choice_facet hk hv h0 F⟩ : {S // IsFacet (sumPoint v) S}) := by
    refine ⟨fun F F' e => funext fun l => Subtype.ext (Set.ext fun j => ?_), fun S => ?_⟩
    · exact Set.ext_iff.1 (Subtype.mk.inj e) (l, j)
    · obtain ⟨F, hF⟩ := facet_choice hk hv h0 S.1 S.2
      exact ⟨F, Subtype.ext hF⟩
  exact (Nat.card_congr (Equiv.ofBijective _ hf)).symm.trans Nat.card_pi

/-! ## Polygons -/

section
variable {ι : Type} [Fintype ι]

/-- **An edge of a polygon has exactly two vertices.** -/
theorem edge_two {u : ι → Fin 2 → ℝ} (hu : IsPolytope u) (Z : Set ι) (hZ : IsFacet u Z) : Nat.card Z = 2 := by
  classical
  obtain ⟨-, hr⟩ := (PT4Fin.isFacet_iff u hu Z).1 hZ
  have le : 2 ≤ Nat.card Z := by
    have := finrank_range_le_card (R := ℝ) (b := fun i : Z => hom u i)
    rw [show Set.range (fun i : Z => hom u i) = hom u '' Z by rw [Set.image_eq_range]] at this
    rw [Nat.card_eq_fintype_card, ← hr]; exact this
  by_contra hne
  have h3 : 2 < Fintype.card Z := by rw [← Nat.card_eq_fintype_card]; omega
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 h3
  have ne1 : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
  have ne2 : a.1 ≠ c.1 := fun h => hac (Subtype.ext h)
  have ne3 : b.1 ≠ c.1 := fun h => hbc (Subtype.ext h)
  let W := Submodule.span ℝ (hom u '' Z)
  have mem : ∀ i : Z, hom u i.1 ∈ W := fun i => Submodule.subset_span ⟨i.1, i.2, rfl⟩
  have dep : ¬ LinearIndependent ℝ (![⟨hom u a.1, mem a⟩, ⟨hom u b.1, mem b⟩, ⟨hom u c.1, mem c⟩] : Fin 3 → W) := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Fintype.card_fin, hr] at this; omega
  obtain ⟨r, hr0, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 dep
  have rel : r 0 • hom u a.1 + r 1 • hom u b.1 + r 2 • hom u c.1 = 0 := by
    have := congrArg Subtype.val hr0
    simpa [Fin.sum_univ_three] using this
  have vf : ∀ i : ι, ∃ g : Dual ℝ (Eh 2), g (hom u i) = 0 ∧ ∀ j, j ≠ i → 0 < g (hom u j) := fun i => by
    obtain ⟨g, g1, g2⟩ := (PT4Fin.face_iff _ _).1 (PT4Fin.face_vertex u hu.2 i)
    have z : ∀ j, g (hom u j) = 0 ↔ j = i := fun j => by
      have := Set.ext_iff.1 g2 j
      rw [Set.mem_singleton_iff] at this; exact this.symm
    exact ⟨g, (z i).2 rfl, fun j hj => lt_of_le_of_ne (g1 j) fun e => hj ((z j).1 e.symm)⟩
  obtain ⟨p, p0, p1⟩ := vf a.1
  obtain ⟨q, q0, q1⟩ := vf b.1
  obtain ⟨s, s0, s1⟩ := vf c.1
  have ep := congrArg p rel
  have eq := congrArg q rel
  have es := congrArg s rel
  simp only [map_add, map_smul, smul_eq_mul, map_zero, p0, q0, s0, mul_zero, zero_add, add_zero] at ep eq es
  have pb := p1 _ ne1.symm; have pc := p1 _ ne2.symm
  have qa := q1 _ ne1; have qc := q1 _ ne3.symm
  have sa := s1 _ ne2; have sb := s1 _ ne3
  have opp : ∀ {x y A B : ℝ}, 0 < A → 0 < B → x * A + y * B = 0 → (0 < x → y < 0) ∧ (x < 0 → 0 < y) ∧ (x = 0 → y = 0) := by
    intro x y A B hA hB h
    refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
    · by_contra hy; push Not at hy; nlinarith [mul_pos hx hA, mul_nonneg hy hB.le]
    · by_contra hy; push Not at hy; nlinarith [mul_neg_of_neg_of_pos hx hA, mul_nonpos_of_nonpos_of_nonneg hy hB.le]
    · rw [hx, zero_mul, zero_add] at h; exact (mul_eq_zero.1 h).resolve_right hB.ne'
  have o1 := opp pb pc ep
  have o2 := opp qa qc eq
  have o3 := opp sa sb es
  rcases lt_trichotomy (r 0) 0 with h | h | h
  · have := o2.2.1 h; have := o3.2.1 h; have := o1.1 this; linarith
  · have e1 := o3.2.2 h; have e2 := o2.2.2 h
    fin_cases i0
    exacts [hi0 h, hi0 e1, hi0 e2]
  · have := o2.1 h; have := o3.1 h; have := o1.2.1 this; linarith

/-- the number of the incidences of vertices and edges -/
theorem incidences {u : ι → Fin 2 → ℝ} (hu : IsPolytope u) : Nat.card {p : ι × {Z : Set ι // IsFacet u Z} // p.1 ∈ p.2.1} = facetNumber u * 2 := by
  classical
  let e : {p : ι × {Z : Set ι // IsFacet u Z} // p.1 ∈ p.2.1} ≃ Σ Z : {Z : Set ι // IsFacet u Z}, Z.1 :=
    { toFun := fun p => ⟨p.1.2, p.1.1, p.2⟩
      invFun := fun q => ⟨(q.2.1, q.1), q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Fintype {Z : Set ι // IsFacet u Z} := Fintype.ofFinite _
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl fun Z _ => edge_two hu Z.1 Z.2, Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rfl

/-- **A polygon has as many edges as vertices.** -/
theorem polygon_edges {u : ι → Fin 2 → ℝ} (hu : IsPolytope u) : facetNumber u = Nat.card ι := by
  obtain ⟨w, hw, ⟨φ⟩, -⟩ := exists_dual u hu
  let φ' : Faces w ≃o (Faces u)ᵒᵈ := (OrderIso.dualDual (Faces w)).trans φ.symm.dual
  have hφ' : ∀ k, φ (OrderDual.ofDual (φ' (pt hw k))) = OrderDual.toDual (pt hw k) := fun k => φ.apply_symm_apply _
  let f := Equiv.ofBijective _ (facetMap hu φ)
  let f' := Equiv.ofBijective _ (facetMap hw φ')
  -- the dual exchanges the two sides of an incidence
  have inc' : ∀ i k, k ∈ (f i).1 ↔ i ∈ (f' k).1 := fun i k => by
    show k ∈ (OrderDual.ofDual (φ (pt hu i))).1 ↔ i ∈ (OrderDual.ofDual (φ' (pt hw k))).1
    rw [← pt_le hw, ← pt_le hu, ← φ.le_iff_le, hφ']; rfl
  let e : {p : ι × {Z : Set ι // IsFacet u Z} // p.1 ∈ p.2.1} ≃ {p : Fin (facetNumber u) × {Z // IsFacet w Z} // p.1 ∈ p.2.1} :=
    { toFun := fun p => ⟨(f'.symm p.1.2, f p.1.1), by rw [inc', Equiv.apply_symm_apply]; exact p.2⟩
      invFun := fun p => ⟨(f.symm p.1.2, f' p.1.1), by rw [← inc', Equiv.apply_symm_apply]; exact p.2⟩
      left_inv := fun p => Subtype.ext (Prod.ext (f.symm_apply_apply _) (f'.apply_symm_apply _))
      right_inv := fun p => Subtype.ext (Prod.ext (f'.symm_apply_apply _) (f.apply_symm_apply _)) }
  have h := Nat.card_congr e
  rw [incidences hu, incidences hw, facetNumber_dual hu ⟨φ⟩] at h
  omega

end

/-- **Section 3, first paragraph.** The direct sum of `k` polygons with `n` vertices each, with the common interior point 0, is a polytope of dimension `2k` with `kn` vertices
and exactly `n^k` facets. -/
theorem direct_sum (hk : 1 ≤ k) (v : Fin k → Fin n → Fin 2 → ℝ) (hv : ∀ l, IsPolytope (v l)) (h0 : ∀ l, (0 : Fin 2 → ℝ) ∈ interior (convexHull ℝ (Set.range (v l)))) :
    IsPolytope (sumPoint v) ∧ Nat.card (Fin k × Fin n) = k * n ∧ facetNumber (sumPoint v) = n ^ k := by
  refine ⟨sum_polytope hk hv h0, by rw [Nat.card_prod, Nat.card_fin, Nat.card_fin], ?_⟩
  rw [sum_facetNumber hk hv h0, Finset.prod_congr rfl fun l _ => polygon_edges (hv l), Finset.prod_const, Nat.card_fin, Finset.card_univ, Fintype.card_fin]

end CountingPolytopes.DirectSum
