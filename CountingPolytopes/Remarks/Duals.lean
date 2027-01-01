/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Statements
public import Library.Polar.Gen
public import Library.FacetAllDim.Pol

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

"Projective uniqueness and the number of convex polytopes", last paragraph of Section 5.10: the dual of a projectively unique polytope, and Theorems 1.1 and 1.2 with the number of facets.

=== HAND PROOF
E = ℝ × ℝ^d, x_i = (1, v_i), and h_F is a form of the facet F: h_F ≥ 0 at all x_i, with the zeros x_i, i ∈ F.
1. Vertices and facets (`facetMap`). Let φ be an order-reversing bijection from the faces of v to the faces of w. The faces {i} are minimal among the faces that are not empty. So φ{i} is a maximal proper face of w, and each maximal proper face is φ{i} for exactly one i. So w has as many facets as v has vertices.
2. An order isomorphism of the face lattices maps the faces {i} to faces {k}. So it comes from a bijection of the vertices (`comb_of_iso`).
3. The polar polytope (`polar_polytope`). The forms h_F span the dual space of E: at a vector y where all h_F are 0, each valid form is ≥ 0 at y and at -y (`facet_gen`), so y is in the span of the empty face, and y = 0. The form "value at Σ x_i" is positive at each h_F. If F ≠ G, then some i is in F and not in G, and the value at x_i separates h_F from h_G. So the h_F are the vertex vectors of a d-polytope p.
4. Its faces (`polarIso`). The faces of p are the sets {F : h_F(y) = 0} for the y with all h_F(y) ≥ 0. For a face Z of v the set {F : Z ⊆ F} is a face of p: take y = Σ_{i∈Z} x_i. Each face of p has this form: let 𝒵 be the zeros at y, and let Z be the intersection of the F in 𝒵; its form is g = Σ_{F∈𝒵} h_F. If Z ⊆ G, then g - εh_G is valid for a small ε > 0, so 0 ≤ (g - εh_G)(y) = -εh_G(y), and h_G(y) = 0. Finally {F : Z' ⊆ F} ⊆ {F : Z ⊆ F} gives Z ⊆ Z', because each face is the intersection of the facets that contain it (`face_span`). So p is a dual of v.
5. Uniqueness (`dual_unique`). Let v be projectively unique, let w be a dual of v, and let σ be an isomorphism from the face lattice of w to that of u. Let p and p' be the polar polytopes of w and u. By 2 and 4, v is combinatorially equivalent to p, and by σ also to p'. Since v is projectively unique, there is a linear bijection G of the dual space of E and there are numbers c_F > 0 with G(h_F) = c_F h'_{σF}. Let T be the transposed map of G: h_F(Ty) = c_F h'_{σF}(y). For the vertex vector x'_{σi} of u the numbers h_F(Tx'_{σi}) are ≥ 0, and they are 0 exactly for i ∈ F. So Tx'_{σi} is a multiple of the vertex vector x_i of w, with a positive factor, because some facet does not contain i. So T⁻¹ is the projective map that we need.
6. Theorem 1.2: take the polar polytope of a projectively unique d-polytope with N vertices. Theorem 1.1: take the polar polytopes of the polytopes of the theorem. If two of them are combinatorially equivalent, then the face lattices of the first two are isomorphic, and by 2 they are combinatorially equivalent.

=== STATEMENTS AND FIDELITY
Reader verdicts:
- `CountingPolytopes.Duals.dual_unique`: SAME, Section 5.10, the first sentence of the last paragraph: Every combinatorial dual of a projectively unique d-polytope is projectively unique.
- `CountingPolytopes.Duals.exists_dual`: WEAKER, Section 5.10, the first sentence of the last paragraph: Missing: the projective uniqueness of the dual, which `dual_unique` gives. Given: each d-polytope has a dual, with the numbers of vertices and facets exchanged.
- `CountingPolytopes.Duals.theorem_1_2_facets` — WEAKER (second AI reader, 29 December 2026): the statement is the facet form of Theorem 1.2 alone. It does not state the facet form of the counting theorem or the duality of projective uniqueness in general.
- `CountingPolytopes.Duals.theorem_1_1_facets`: SAME, Section 5.10, Theorem 1.1 for facets: The same d, exponent and large N, exactly N facets, pairwise not equivalent.
The three unchanged statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
Printed: "The dual of a projectively unique polytope is projectively unique [McM, Theorem 3.3]. So Theorem 1.1, and also Theorem 1.2, which is proved in Sections 7 to 9, are true with the number of facets in the place of the number of vertices."
* Faces v : the face lattice, that is, the vertex sets of all faces (with the empty face and the polytope), ordered by inclusion.
* IsDual v w : there is an order-reversing bijection from the faces of v to the faces of w.
* facetNumber v : the number of the maximal proper faces.
* dual_unique : if v is a projectively unique d-polytope, then each d-polytope that is dual to v is projectively unique. No cited theorem.
* exists_dual : each d-polytope v has a dual d-polytope; it has as many vertices as v has facets, and as many facets as v has vertices.
* theorem_1_1_facets, theorem_1_2_facets : Theorems 1.1 and 1.2 with "exactly N facets". The numbers of vertices of the K polytopes in the first one can be different, so they are given by a function n.
-/

open Module

namespace CountingPolytopes.Duals

open PT4Fin (Eh hom Fct IsFacet)
open PU6 (IsPolytope IsFace IsCombIso IsProjIso CombEquiv ProjectivelyUnique)

/-! ## Statements -/

/-- The face lattice: the vertex sets of the faces, ordered by inclusion. The empty set and the set of all vertices are faces. -/
abbrev Faces {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Type := {Z : Set ι // IsFace v Z}

/-- `w` is a dual of `v`: there is an order-reversing bijection between the face lattices. -/
def IsDual {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) : Prop := Nonempty (Faces v ≃o (Faces w)ᵒᵈ)

/-- The number of facets: the maximal proper faces. -/
noncomputable def facetNumber {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : ℕ :=
  Nat.card {Z : Set ι // IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ Z', IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ}

/-! ## Faces of a polytope -/

section
variable {ι κ : Type} {d : ℕ}

theorem univ_face (v : ι → Fin d → ℝ) : IsFace v Set.univ := ⟨0, 0, fun i => by simp, by ext i; simp⟩

variable [Finite ι] [Finite κ]

/-- the face of one vertex -/
def pt {v : ι → Fin d → ℝ} (hv : IsPolytope v) (i : ι) : Faces v := ⟨{i}, PT4Fin.face_vertex v hv.2 i⟩

theorem pt_le {v : ι → Fin d → ℝ} (hv : IsPolytope v) (i : ι) (Z : Faces v) : pt hv i ≤ Z ↔ i ∈ Z.1 := Set.singleton_subset_iff

theorem below {v : ι → Fin d → ℝ} (hv : IsPolytope v) (i : ι) (Y : Faces v) (h : Y ≤ pt hv i) : Y = ⟨∅, PT4Fin.face_empty v⟩ ∨ Y = pt hv i := by
  rcases Set.subset_singleton_iff_eq.1 (show Y.1 ⊆ {i} from h) with h | h
  · exact .inl (Subtype.ext h)
  · exact .inr (Subtype.ext h)

variable {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ}

/-- an order-reversing bijection carries the empty face to the polytope -/
theorem anti_empty (φ : Faces v ≃o (Faces w)ᵒᵈ) : (OrderDual.ofDual (φ ⟨∅, PT4Fin.face_empty v⟩)).1 = Set.univ := by
  have h : (⟨∅, PT4Fin.face_empty v⟩ : Faces v) ≤ φ.symm (OrderDual.toDual ⟨Set.univ, univ_face w⟩) := Set.empty_subset _
  have h2 := φ.monotone h
  rw [OrderIso.apply_symm_apply] at h2
  exact Set.univ_subset_iff.1 (show Set.univ ⊆ (OrderDual.ofDual (φ ⟨∅, PT4Fin.face_empty v⟩)).1 from h2)

theorem anti_facet (hv : IsPolytope v) (φ : Faces v ≃o (Faces w)ᵒᵈ) (i : ι) : IsFacet w (OrderDual.ofDual (φ (pt hv i))).1 := by
  refine ⟨(OrderDual.ofDual (φ (pt hv i))).2, fun h => ?_, fun Z' hZ' hs => ?_⟩
  · have : φ (pt hv i) = φ ⟨∅, PT4Fin.face_empty v⟩ := OrderDual.ofDual.injective (Subtype.ext (h.trans (anti_empty φ).symm))
    have := congrArg Subtype.val (φ.injective this)
    exact Set.singleton_ne_empty i this
  · let Y := φ.symm (OrderDual.toDual ⟨Z', hZ'⟩)
    have hY : φ Y = OrderDual.toDual ⟨Z', hZ'⟩ := φ.apply_symm_apply _
    have h1 : φ Y ≤ φ (pt hv i) := by rw [hY]; exact hs
    rcases below hv i Y (φ.le_iff_le.1 h1) with h | h
    · right
      have := anti_empty φ
      rw [← h, hY] at this; exact this
    · left
      rw [← h, hY]; rfl

/-- **Vertices of `v` and facets of a dual.** -/
theorem facetMap (hv : IsPolytope v) (φ : Faces v ≃o (Faces w)ᵒᵈ) :
    Function.Bijective fun i : ι => (⟨(OrderDual.ofDual (φ (pt hv i))).1, anti_facet hv φ i⟩ : {Z : Set κ // IsFacet w Z}) := by
  refine ⟨fun i j h => ?_, fun F => ?_⟩
  · have : φ (pt hv i) = φ (pt hv j) := OrderDual.ofDual.injective (Subtype.ext (Subtype.mk.inj h))
    exact Set.singleton_injective (congrArg Subtype.val (φ.injective this))
  · let Y := φ.symm (OrderDual.toDual ⟨F.1, F.2.1⟩)
    have hY : φ Y = OrderDual.toDual ⟨F.1, F.2.1⟩ := φ.apply_symm_apply _
    have hne : Y.1.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h
      have h1 : Y = ⟨∅, PT4Fin.face_empty v⟩ := Subtype.ext h
      have := anti_empty φ
      rw [← h1, hY] at this
      exact F.2.2.1 this
    obtain ⟨i, hi⟩ := hne
    have h1 : φ (pt hv i) ≤ φ Y := φ.monotone ((pt_le hv i Y).2 hi)
    rw [hY] at h1
    refine ⟨i, Subtype.ext ?_⟩
    rcases F.2.2.2 _ (OrderDual.ofDual (φ (pt hv i))).2 h1 with h | h
    · exact h
    · exact absurd h (anti_facet hv φ i).2.1

theorem facetNumber_dual (hv : IsPolytope v) (h : IsDual v w) : facetNumber w = Nat.card ι := by
  obtain ⟨φ⟩ := h
  exact (Nat.card_congr (Equiv.ofBijective _ (facetMap hv φ))).symm

/-- an order isomorphism of the face lattices carries vertices to vertices -/
theorem iso_pt (hv : IsPolytope v) (hw : IsPolytope w) (ψ : Faces v ≃o Faces w) (i : ι) : ∃ k, ψ (pt hv i) = pt hw k := by
  have hne : (ψ (pt hv i)).1.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    have h1 : ψ (pt hv i) ≤ ψ ⟨∅, PT4Fin.face_empty v⟩ := by
      show (ψ (pt hv i)).1 ⊆ _
      rw [h]; exact Set.empty_subset _
    have := ψ.le_iff_le.1 h1
    exact Set.singleton_ne_empty i (Set.subset_empty_iff.1 this)
  obtain ⟨k, hk⟩ := hne
  refine ⟨k, ?_⟩
  have h1 : ψ.symm (pt hw k) ≤ pt hv i := by rw [OrderIso.symm_apply_le]; exact (pt_le hw k _).2 hk
  rcases below hv i _ h1 with h | h
  · exfalso
    have h2 : pt hw k = ψ ⟨∅, PT4Fin.face_empty v⟩ := by rw [← h, OrderIso.apply_symm_apply]
    have h3 : ψ ⟨∅, PT4Fin.face_empty v⟩ ≤ ⟨∅, PT4Fin.face_empty w⟩ := by
      rw [← OrderIso.le_symm_apply]; exact Set.empty_subset _
    rw [← h2] at h3
    exact Set.singleton_ne_empty k (Set.subset_empty_iff.1 h3)
  · rw [← h, OrderIso.apply_symm_apply]

/-- **An isomorphism of the face lattices comes from a bijection of the vertices.** -/
theorem comb_of_iso (hv : IsPolytope v) (hw : IsPolytope w) (ψ : Faces v ≃o Faces w) : ∃ σ : ι ≃ κ, IsCombIso v w σ ∧ ∀ Z, (ψ Z).1 = σ '' Z.1 := by
  choose s hs using iso_pt hv hw ψ
  choose t ht using iso_pt hw hv ψ.symm
  have st : ∀ k, s (t k) = k := fun k => by
    have := hs (t k)
    rw [← ht k, OrderIso.apply_symm_apply] at this
    exact (Set.singleton_injective (congrArg Subtype.val this)).symm
  have ts : ∀ i, t (s i) = i := fun i => by
    have := ht (s i)
    rw [← hs i, OrderIso.symm_apply_apply] at this
    exact (Set.singleton_injective (congrArg Subtype.val this)).symm
  let σ : ι ≃ κ := ⟨s, t, ts, st⟩
  have im : ∀ Z, (ψ Z).1 = σ '' Z.1 := fun Z => by
    ext k
    rw [Equiv.image_eq_preimage_symm, Set.mem_preimage]
    show k ∈ (ψ Z).1 ↔ t k ∈ Z.1
    rw [← pt_le hw, ← pt_le hv, ← ht k, OrderIso.symm_apply_le]
  refine ⟨σ, fun Z => ⟨fun h => ?_, fun h => ?_⟩, im⟩
  · rw [← im ⟨Z, h⟩]; exact (ψ ⟨Z, h⟩).2
  · have := im (ψ.symm ⟨_, h⟩)
    rw [OrderIso.apply_symm_apply] at this
    rw [σ.injective.image_injective this]; exact (ψ.symm ⟨_, h⟩).2

omit [Finite ι] [Finite κ] in
/-- a combinatorial equivalence gives an isomorphism of the face lattices -/
theorem iso_of_comb {σ : ι ≃ κ} (h : IsCombIso v w σ) : Nonempty (Faces v ≃o Faces w) :=
  ⟨{ toFun := fun Z => ⟨σ '' Z.1, (h Z.1).1 Z.2⟩
     invFun := fun Z => ⟨σ.symm '' Z.1, (h _).2 (by rw [Equiv.image_symm_image]; exact Z.2)⟩
     left_inv := fun Z => Subtype.ext (σ.symm_image_image Z.1)
     right_inv := fun Z => Subtype.ext (σ.image_symm_image Z.1)
     map_rel_iff' := fun {Z Z'} => Set.image_subset_image_iff σ.injective }⟩

end

/-! ## The polar polytope -/

section
variable {ι : Type} [Fintype ι] {d : ℕ}

/-- the forms of the facets, and a polytope with the vertex vectors `h F` in the dual space -/
structure Polar (v : ι → Fin d → ℝ) (p : Fct v → Fin d → ℝ) where
  h : Fct v → Dual ℝ (Eh d)
  h1 : ∀ F i, 0 ≤ h F (hom v i)
  h2 : ∀ F i, h F (hom v i) = 0 ↔ i ∈ F.1
  J : Dual ℝ (Eh d) ≃ₗ[ℝ] Eh d
  k : Fct v → ℝ
  hJ : ∀ F, 0 < k F ∧ J (h F) = k F • ((1 : ℝ), p F)
  poly : IsPolytope p

theorem polar_polytope (v : ι → Fin d → ℝ) (hv : IsPolytope v) : ∃ p : Fct v → Fin d → ℝ, Nonempty (Polar v p) := by
  classical
  have : Fintype (Fct v) := Fintype.ofFinite _
  have hs := PT4Fin.span_of_affine v hv.1
  obtain ⟨h, h1, h2⟩ := PT4.Sm2.forms v
  have zero : ∀ y : Eh d, (∀ F, h F y = 0) → y = 0 := fun y hy => by
    have val : ∀ g : Dual ℝ (Eh d), (∀ i, 0 ≤ g (hom v i)) → g y = 0 := fun g hg => by
      have a := PT4.Sm2.facet_gen v hs h h1 h2 y (fun F => (hy F).ge) g hg
      have b := PT4.Sm2.facet_gen v hs h h1 h2 (-y) (fun F => by rw [map_neg, hy F, neg_zero]) g hg
      rw [map_neg] at b; linarith
    have := PT4.Sm2.span_of_valid v ∅ (PT4Fin.face_empty v) y fun g hg _ => val g hg
    simpa using this
  have span : Submodule.span ℝ (Set.range h) = ⊤ := by
    by_contra hne
    obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    apply f1
    have e : (evalEquiv ℝ (Eh d)) ((evalEquiv ℝ (Eh d)).symm f) = f := LinearEquiv.apply_symm_apply _ _
    rw [← e, zero ((evalEquiv ℝ (Eh d)).symm f) fun F => ?_, map_zero]
    have : f (h F) ∈ (Submodule.span ℝ (Set.range h)).map f := Submodule.mem_map_of_mem (Submodule.subset_span ⟨F, rfl⟩)
    rw [f2] at this
    have h0 := (Submodule.mem_bot ℝ).1 this
    rw [← e] at h0; exact h0
  let O : Dual ℝ (Dual ℝ (Eh d)) := Dual.eval ℝ (Eh d) (∑ i, hom v i)
  have hO : ∀ F, 0 < O (h F) := fun F => by
    show 0 < h F (∑ i, hom v i)
    rw [map_sum]
    obtain ⟨j, hj⟩ := (Set.ne_univ_iff_exists_notMem _).1 (F.ne_univ v hs)
    exact Finset.sum_pos' (fun i _ => h1 F i) ⟨j, Finset.mem_univ _, lt_of_le_of_ne (h1 F j) fun e => hj ((h2 F j).1 e.symm)⟩
  obtain ⟨p, J, k, a, b⟩ := PT4.Dim.polar (d := d) (by rw [Subspace.dual_finrank_eq, PT4Fin.finrank_Eh]) h O hO span fun F G hFG => by
    have : ¬ F.1 ⊆ G.1 := fun hs' => by
      rcases (F.isFacet v hs).2.2 G.1 G.2.1 hs' with e | e
      · exact hFG (Subtype.ext e.symm)
      · exact G.ne_univ v hs e
    obtain ⟨i, hi, hi'⟩ := Set.not_subset.1 this
    exact ⟨Dual.eval ℝ (Eh d) (hom v i), fun G => h1 G i, (h2 F i).2 hi, fun e => hi' ((h2 G i).1 e)⟩
  exact ⟨p, ⟨⟨h, h1, h2, J, k, b, a⟩⟩⟩

variable {v : ι → Fin d → ℝ} {p : Fct v → Fin d → ℝ}

/-- the faces of the polar polytope: the zeros at a vector where all facet forms are nonnegative -/
theorem Polar.face_iff (P : Polar v p) (S : Set (Fct v)) : IsFace p S ↔ ∃ y : Eh d, (∀ F, 0 ≤ P.h F y) ∧ S = {F | P.h F y = 0} := by
  have hp : ∀ F, ((1 : ℝ), p F) = P.J ((P.k F)⁻¹ • P.h F) := fun F => by
    rw [map_smul, (P.hJ F).2, smul_smul, inv_mul_cancel₀ (P.hJ F).1.ne', one_smul]
  rw [PT4Fin.face_iff]
  constructor
  · rintro ⟨f, f1, f2⟩
    let y := (evalEquiv ℝ (Eh d)).symm (f ∘ₗ P.J.toLinearMap)
    have hy : ∀ g : Dual ℝ (Eh d), g y = f (P.J g) := fun g => by
      have : (evalEquiv ℝ (Eh d)) y = f ∘ₗ P.J.toLinearMap := LinearEquiv.apply_symm_apply _ _
      exact LinearMap.congr_fun this g
    have e : ∀ F, P.h F y = P.k F * f (1, p F) := fun F => by rw [hy, (P.hJ F).2, map_smul, smul_eq_mul]
    refine ⟨y, fun F => by rw [e]; exact mul_nonneg (P.hJ F).1.le (f1 F), ?_⟩
    rw [f2]; ext F
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, e, mul_eq_zero, or_iff_right (P.hJ F).1.ne']
  · rintro ⟨y, y1, y2⟩
    have e : ∀ F, (Dual.eval ℝ (Eh d) y ∘ₗ P.J.symm.toLinearMap) (1, p F) = (P.k F)⁻¹ * P.h F y := fun F => by
      show (P.J.symm (1, p F)) y = _
      rw [hp, LinearEquiv.symm_apply_apply]; rfl
    refine ⟨Dual.eval ℝ (Eh d) y ∘ₗ P.J.symm.toLinearMap, fun F => by rw [e]; exact mul_nonneg (inv_pos.2 (P.hJ F).1).le (y1 F), ?_⟩
    rw [y2]; ext F
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, e, mul_eq_zero, or_iff_right (inv_pos.2 (P.hJ F).1).ne']

/-- the facets that contain a face are a face of the polar polytope -/
theorem Polar.face_of (P : Polar v p) (Z : Set ι) : IsFace p {F | Z ⊆ F.1} := by
  classical
  refine (P.face_iff _).2 ⟨∑ i ∈ Finset.univ.filter (fun i => i ∈ Z), hom v i, fun F => ?_, ?_⟩
  · rw [map_sum]; exact Finset.sum_nonneg fun i _ => P.h1 F i
  · ext F
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, map_sum, Finset.sum_eq_zero_iff_of_nonneg fun i _ => P.h1 F i]
    exact ⟨fun h i hi => (P.h2 F i).2 (h (Finset.mem_filter.1 hi).2), fun h i hi => (P.h2 F i).1 (h i (by simp [hi]))⟩

/-- each face of the polar polytope is the set of the facets that contain one face -/
theorem Polar.face_eq (hv : IsPolytope v) (P : Polar v p) (S : Set (Fct v)) (hS : IsFace p S) : ∃ Z : Set ι, IsFace v Z ∧ S = {F | Z ⊆ F.1} := by
  classical
  have : Fintype (Fct v) := Fintype.ofFinite _
  have hs := PT4Fin.span_of_affine v hv.1
  obtain ⟨y, y1, y2⟩ := (P.face_iff S).1 hS
  let g : Dual ℝ (Eh d) := ∑ F ∈ Finset.univ.filter (fun F => F ∈ S), P.h F
  have hg : ∀ z, g z = ∑ F ∈ Finset.univ.filter (fun F => F ∈ S), P.h F z := fun z => by simp [g, LinearMap.sum_apply]
  have g1 : ∀ i, 0 ≤ g (hom v i) := fun i => by rw [hg]; exact Finset.sum_nonneg fun F _ => P.h1 F i
  have g2 : ∀ i, g (hom v i) = 0 ↔ ∀ F ∈ S, i ∈ F.1 := fun i => by
    rw [hg, Finset.sum_eq_zero_iff_of_nonneg fun F _ => P.h1 F i]
    exact ⟨fun h F hF => (P.h2 F i).1 (h F (by simp [hF])), fun h F hF => (P.h2 F i).2 (h F (Finset.mem_filter.1 hF).2)⟩
  have gy : g y = 0 := by
    rw [hg]; exact Finset.sum_eq_zero fun F hF => by have := (Finset.mem_filter.1 hF).2; rw [y2] at this; exact this
  refine ⟨{i | g (hom v i) = 0}, (PT4Fin.face_iff v _).2 ⟨g, g1, rfl⟩, ?_⟩
  ext G
  constructor
  · intro hG i hi; exact (g2 i).1 hi G hG
  · intro hG
    obtain ⟨e, he, h3⟩ := PT4.Sm2.small (fun i => g (hom v i)) (fun i => -P.h G (hom v i)) fun i => ⟨g1 i, fun h0 => by rw [(P.h2 G i).2 (hG h0), neg_zero]⟩
    have := PT4.Sm2.facet_gen v hs P.h P.h1 P.h2 y y1 (g - e • P.h G) fun i => by
      have := h3 i
      rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; linarith
    rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, gy] at this
    rw [y2]
    exact le_antisymm (by nlinarith) (y1 G)

theorem Polar.face_le (hv : IsPolytope v) (P : Polar v p) {Z Z' : Set ι} (hZ' : IsFace v Z') (h : {F : Fct v | Z' ⊆ F.1} ⊆ {F | Z ⊆ F.1}) : Z ⊆ Z' := by
  have hs := PT4Fin.span_of_affine v hv.1
  obtain ⟨g, g1, g2⟩ := (PT4Fin.face_iff v _).1 hZ'
  intro i hi
  have m := PT4.Sm2.face_span v hs P.h P.h1 P.h2 Z' hZ' (hom v i) fun F hF => (P.h2 F i).2 (h hF hi)
  have := PT4Fin.zero_on_span v Z' g (fun j hj => by rw [g2] at hj; exact hj) _ m
  rw [g2]; exact this

/-- **The polar polytope is a dual.** -/
theorem Polar.iso (hv : IsPolytope v) (P : Polar v p) : ∃ φ : Faces v ≃o (Faces p)ᵒᵈ, ∀ Z, (OrderDual.ofDual (φ Z)).1 = {F | Z.1 ⊆ F.1} := by
  let f : Faces v → (Faces p)ᵒᵈ := fun Z => OrderDual.toDual ⟨{F | Z.1 ⊆ F.1}, P.face_of Z.1⟩
  have le : ∀ Z Z' : Faces v, f Z ≤ f Z' ↔ Z ≤ Z' := fun Z Z' =>
    ⟨fun h => P.face_le hv Z'.2 h, fun h F hF => Set.Subset.trans (show Z.1 ⊆ Z'.1 from h) hF⟩
  have inj : Function.Injective f := fun Z Z' h => le_antisymm ((le _ _).1 h.le) ((le _ _).1 h.ge)
  have sur : Function.Surjective f := fun S => by
    obtain ⟨Z, hZ, e⟩ := P.face_eq hv (OrderDual.ofDual S).1 (OrderDual.ofDual S).2
    exact ⟨⟨Z, hZ⟩, OrderDual.ofDual.injective (Subtype.ext e.symm)⟩
  exact ⟨{ toEquiv := Equiv.ofBijective f ⟨inj, sur⟩, map_rel_iff' := fun {Z Z'} => le Z Z' }, fun _ => rfl⟩

/-- **Each polytope has a dual**, with as many vertices as `v` has facets and as many facets as `v` has vertices. -/
theorem exists_dual (v : ι → Fin d → ℝ) (hv : IsPolytope v) :
    ∃ w : Fin (facetNumber v) → Fin d → ℝ, IsPolytope w ∧ IsDual v w ∧ facetNumber w = Nat.card ι := by
  obtain ⟨p, ⟨P⟩⟩ := polar_polytope v hv
  obtain ⟨φ, -⟩ := P.iso hv
  have c : Nat.card (Fct v) = facetNumber v := Nat.card_congr (Equiv.subtypeEquivRight fun Z => (PT4Fin.isFacet_iff v hv Z).symm)
  let s : Fin (facetNumber v) ≃ Fct v := (finCongr c.symm).trans (Finite.equivFin (Fct v)).symm
  have hw : IsPolytope (p ∘ s) := ⟨by rw [s.surjective.range_comp]; exact P.poly.1, P.poly.2.comp_embedding s.toEmbedding⟩
  have hc : IsCombIso (p ∘ s) p s := fun Z => by
    constructor
    · rintro ⟨b, a, h1, h2⟩
      refine ⟨b, a, fun F => by simpa using h1 (s.symm F), ?_⟩
      rw [Equiv.image_eq_preimage_symm, h2]; ext F; simp
    · rintro ⟨b, a, h1, h2⟩
      refine ⟨b, a, fun i => h1 (s i), ?_⟩
      ext i
      have := Set.ext_iff.1 h2 (s i)
      rw [s.injective.mem_set_image] at this
      exact this
  obtain ⟨ψ⟩ := iso_of_comb hc
  have D : IsDual v (p ∘ s) := ⟨φ.trans ψ.symm.dual⟩
  exact ⟨p ∘ s, hw, D, facetNumber_dual hv D⟩

end

/-! ## Uniqueness -/

/-- an isomorphism of the face lattices carries facets to facets -/
theorem facet_image {κ μ : Type} [Fintype κ] [Fintype μ] {d : ℕ} {w : κ → Fin d → ℝ} {u : μ → Fin d → ℝ} (hw : IsPolytope w) (hu : IsPolytope u) {σ : κ ≃ μ} (h : IsCombIso w u σ) (F : Fct w) :
    IsFace u (σ '' F.1) ∧ finrank ℝ (Submodule.span ℝ (hom u '' (σ '' F.1))) = d := by
  rw [← PT4Fin.isFacet_iff u hu]
  obtain ⟨a, b, c⟩ := (PT4Fin.isFacet_iff w hw F.1).2 F.2
  refine ⟨(h _).1 a, fun e => b ?_, fun Z' hZ' hs => ?_⟩
  · have := congrArg (σ.symm '' ·) e
    simpa [Equiv.symm_image_image] using this
  · have e : σ '' (σ.symm '' Z') = Z' := σ.image_symm_image Z'
    have h1 : F.1 ⊆ σ.symm '' Z' := by
      have := Set.image_mono (f := σ.symm) hs
      rwa [Equiv.symm_image_image] at this
    rcases c (σ.symm '' Z') ((h _).2 (by rw [e]; exact hZ')) h1 with k | k
    · left; rw [← k, e]
    · right; rw [← e, k, Set.image_univ, σ.range_eq_univ]

theorem comb_symm {κ μ : Type} {d : ℕ} {w : κ → Fin d → ℝ} {u : μ → Fin d → ℝ} {σ : κ ≃ μ} (h : IsCombIso w u σ) : IsCombIso u w σ.symm := fun Z => by
  rw [h (σ.symm '' Z), Equiv.image_symm_image]

/-- **The dual of a projectively unique polytope is projectively unique.** -/
theorem dual_unique {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ} {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v)
    (hw : IsPolytope w) (h : IsDual v w) : ProjectivelyUnique w := by
  classical
  obtain ⟨φ⟩ := h
  intro μ _ u hu' σ hσ
  have : Fintype (Fct w) := Fintype.ofFinite _
  have : Fintype (Fct u) := Fintype.ofFinite _
  have sw := PT4Fin.span_of_affine w hw.1
  obtain ⟨p, ⟨P⟩⟩ := polar_polytope w hw
  obtain ⟨p', ⟨P'⟩⟩ := polar_polytope u hu'
  obtain ⟨φ1, e1⟩ := P.iso hw
  -- the bijection of the facets
  let s : Fct w ≃ Fct u :=
    { toFun := fun F => ⟨σ '' F.1, facet_image hw hu' hσ F⟩
      invFun := fun F => ⟨σ.symm '' F.1, facet_image hu' hw (comb_symm hσ) F⟩
      left_inv := fun F => Subtype.ext (σ.symm_image_image F.1)
      right_inv := fun F => Subtype.ext (σ.image_symm_image F.1) }
  have hs : ∀ (F : Fct w) i, σ i ∈ (s F).1 ↔ i ∈ F.1 := fun F i => σ.injective.mem_set_image
  have im : ∀ Z : Set κ, s '' {F | Z ⊆ F.1} = {G | σ '' Z ⊆ G.1} := fun Z => by
    ext G
    rw [Equiv.image_eq_preimage_symm]
    show Z ⊆ σ.symm '' G.1 ↔ σ '' Z ⊆ G.1
    rw [Equiv.image_symm_eq_preimage, Set.image_subset_iff]
  have hpp : IsCombIso p p' s := fun S => by
    constructor
    · intro hS
      obtain ⟨Z, -, rfl⟩ := P.face_eq hw S hS
      rw [im]; exact P'.face_of _
    · intro hS
      obtain ⟨Z, -, e⟩ := P'.face_eq hu' _ hS
      have : S = {F | σ.symm '' Z ⊆ F.1} := by
        apply s.injective.image_injective
        rw [e, im, Equiv.image_symm_image]
      rw [this]; exact P.face_of _
  -- `v` is equivalent to both polar polytopes
  obtain ⟨τ, hτ, -⟩ := comb_of_iso hv P.poly (φ.trans (φ1.dual.trans (OrderIso.dualDual _).symm))
  have hτ' : IsCombIso v p' (τ.trans s) := fun S => by
    rw [hτ S, hpp (τ '' S), ← Set.image_comp]; rfl
  obtain ⟨g1, k1, a1⟩ := hu _ p P.poly τ hτ
  obtain ⟨g2, k2, a2⟩ := hu _ p' P'.poly (τ.trans s) hτ'
  -- the linear bijection of the dual space
  let G : Dual ℝ (Eh d) ≃ₗ[ℝ] Dual ℝ (Eh d) := (P.J.trans g1.symm).trans (g2.trans P'.J.symm)
  have hG : ∀ F, ∃ c : ℝ, 0 < c ∧ G (P.h F) = c • P'.h (s F) := fun F => by
    obtain ⟨i, rfl⟩ := τ.surjective F
    have b1 := a1 i
    have b2 := a2 i
    have c1 := P.hJ (τ i)
    have c2 := P'.hJ (s (τ i))
    refine ⟨P.k (τ i) * (k1 i)⁻¹ * k2 i * (P'.k (s (τ i)))⁻¹, by have := b1.1; have := b2.1; have := c1.1; have := c2.1; positivity, ?_⟩
    have d1 : g1.symm ((1 : ℝ), p (τ i)) = (k1 i)⁻¹ • ((1 : ℝ), v i) := by
      rw [LinearEquiv.symm_apply_eq, map_smul, b1.2, smul_smul, inv_mul_cancel₀ b1.1.ne', one_smul]
    have d2 : P'.J.symm ((1 : ℝ), p' (s (τ i))) = (P'.k (s (τ i)))⁻¹ • P'.h (s (τ i)) := by
      rw [LinearEquiv.symm_apply_eq, map_smul, c2.2, smul_smul, inv_mul_cancel₀ c2.1.ne', one_smul]
    have b2' : g2 ((1 : ℝ), v i) = k2 i • ((1 : ℝ), p' (s (τ i))) := b2.2
    show P'.J.symm (g2 (g1.symm (P.J (P.h (τ i))))) = _
    rw [c1.2, map_smul, d1, map_smul, map_smul, map_smul, b2', map_smul, map_smul, d2, smul_smul, smul_smul, smul_smul]
  choose c hc using hG
  -- its transposed map
  let T : Eh d ≃ₗ[ℝ] Eh d := ((evalEquiv ℝ (Eh d)).trans G.dualMap).trans (evalEquiv ℝ (Eh d)).symm
  have hT : ∀ (f : Dual ℝ (Eh d)) y, f (T y) = G f y := fun f y => by
    have : (evalEquiv ℝ (Eh d)) (T y) = G.dualMap ((evalEquiv ℝ (Eh d)) y) := LinearEquiv.apply_symm_apply _ _
    exact LinearMap.congr_fun this f
  have val : ∀ F y, P.h F (T y) = c F * P'.h (s F) y := fun F y => by rw [hT, (hc F).2]; rfl
  have key : ∀ i, ∃ r : ℝ, 0 < r ∧ T (hom u (σ i)) = r • hom w i := fun i => by
    have m := PT4.Sm2.face_span w sw P.h P.h1 P.h2 {i} (PT4Fin.face_vertex w hw.2 i) (T (hom u (σ i))) fun F hF => by
      rw [val, (P'.h2 (s F) (σ i)).2 ((hs F i).2 (hF rfl)), mul_zero]
    rw [Set.image_singleton] at m
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 m
    refine ⟨r, ?_, hr.symm⟩
    obtain ⟨F, hF⟩ : ∃ F : Fct w, i ∉ F.1 := by
      by_contra hc'
      push Not at hc'
      have := PT4.Sm2.face_span w sw P.h P.h1 P.h2 ∅ (PT4Fin.face_empty w) (hom w i) fun F _ => (P.h2 F i).2 (hc' F)
      rw [Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at this
      exact one_ne_zero (congrArg Prod.fst this)
    have p1 : 0 < P.h F (T (hom u (σ i))) := by
      rw [val]
      exact mul_pos (hc F).1 (lt_of_le_of_ne (P'.h1 _ _) fun e => hF ((hs F i).1 ((P'.h2 _ _).1 e.symm)))
    rw [← hr, map_smul, smul_eq_mul] at p1
    exact pos_of_mul_pos_left p1 (P.h1 F i)
  choose r hr using key
  refine ⟨T.symm, fun i => (r i)⁻¹, fun i => ⟨inv_pos.2 (hr i).1, ?_⟩⟩
  rw [LinearEquiv.symm_apply_eq, map_smul]
  show hom w i = (r i)⁻¹ • T (hom u (σ i))
  rw [(hr i).2, smul_smul, inv_mul_cancel₀ (hr i).1.ne', one_smul]

/-- **Theorem 1.2 with facets.** Let `d ≥ 4`. For each `N ≥ d + 15` there is a projectively unique `d`-polytope with exactly `N` facets. -/
theorem theorem_1_2_facets (d : ℕ) (hd : 4 ≤ d) (N : ℕ) (hN : d + 15 ≤ N) :
    ∃ (n : ℕ) (w : Fin n → Fin d → ℝ), IsPolytope w ∧ ProjectivelyUnique w ∧ facetNumber w = N := by
  obtain ⟨v, h1, h2⟩ := CountingPolytopes.thm_every d hd N hN
  obtain ⟨w, a, b, c⟩ := exists_dual v h1
  exact ⟨_, w, a, dual_unique h1 h2 a b, by rw [c, Nat.card_fin]⟩

/-- **Theorem 1.1 with facets.** Let `d ≥ 4` and `ε > 0`. For all sufficiently large `N` there are at least `N ^ ((d (⌊d/2⌋ - 1) - ε) N)` projectively unique `d`-polytopes with
exactly `N` facets, no two of them combinatorially equivalent. -/
theorem theorem_1_1_facets (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (K : ℕ) (n : Fin K → ℕ) (w : ∀ t, Fin (n t) → Fin d → ℝ), (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ K ∧
      (∀ t, IsPolytope (w t) ∧ ProjectivelyUnique (w t) ∧ facetNumber (w t) = N) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (w s) (w t) := by
  obtain ⟨N0, h⟩ := CountingPolytopes.thm_count d hd ε hε
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨K, v, h1, h2, h3⟩ := h N hN
  choose w a b c using fun t => exists_dual (v t) (h2 t).1
  refine ⟨K, fun t => facetNumber (v t), w, h1, fun t => ⟨a t, dual_unique (h2 t).1 (h2 t).2 (a t) (b t), by rw [c, Nat.card_fin]⟩, fun s t hst => ?_⟩
  rintro ⟨σ, hσ⟩
  obtain ⟨χ⟩ := iso_of_comb hσ
  obtain ⟨φs⟩ := b s
  obtain ⟨φt⟩ := b t
  obtain ⟨τ, hτ, -⟩ := comb_of_iso (h2 s).1 (h2 t).1 ((φs.trans χ.dual).trans φt.symm)
  exact h3 s t hst ⟨τ, hτ⟩

end CountingPolytopes.Duals
