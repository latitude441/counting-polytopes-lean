/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AuditExtra.Challenge
public import CountingPolytopes.Solution
public import Library.AlgebraicReal.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The second pair of statements of Theorems 1.1 and 1.2 is proved

`AuditExtra/Challenge.lean` states the two theorems a second time, with other definitions: a polytope is the convex hull of finitely many points with an interior point, a face is an exposed
face, and an isomorphism of face lattices is an order isomorphism. This file proves both statements from the theorems of `CountingPolytopes/Solution.lean`.

HAND PROOF. Let `v` be a finite list of points in convex position that spans `ℝ^d`, and let `P` be its convex hull.

(1) For a face `F` of `P` let `I(F)` be the set of the indices `i` with `v_i ∈ F`. If `F` is not empty, it is the set of the points of `P` where a linear form `l` has its greatest value `m`;
then `m - l` is `≥ 0` at all `v_i` and is `0` exactly for `i ∈ I(F)`. So `I(F)` is a face in the sense of `CountingPolytopes.Challenge` (`isFace_ids`). Conversely, an affine function that is `≥ 0` at all
`v_i` is `≥ 0` on `P`, and the points of `P` where it is `0` are a face `F`, for which `I(F)` is the given set (`exists_face`).
(2) `F` is compact and convex, so by the theorem of Krein and Milman it is the closed convex hull of its extreme points. These are extreme points of `P`, so they are among the `v_i`. Hence `I(F) ⊆ I(G)`
implies `F ⊆ G` (`le_of_ids`). In particular a face that is not empty contains some `v_i` (`exists_mem`).
(3) Each `{v_i}` is a face, because the points are in convex position (`vertexFace`). So the extreme points of `P` are the `v_i` (`extremePoints_hull`).
(4) Let `φ` be an order isomorphism from the faces of `P` to those of `Q`, the hull of a second list `w`. It carries the empty face to the empty face. The face `φ{v_i}` is not empty, so it contains
some `w_j`; then `φ⁻¹{w_j} ⊆ {v_i}` is not empty, so it is `{v_i}`, and `φ{v_i} = {w_j}`. Put `σ(i) = j`. With the same argument for `φ⁻¹`, `σ` is a bijection. We have `w_(σ i) ∈ φ F` if and only if
`{v_i} ⊆ F`, that is, `i ∈ I(F)`. So `I(φ F) = σ(I(F))`, and by (1) `σ` is an isomorphism in the sense of `CountingPolytopes.Challenge` (`exists_equiv`).
(5) A polytope `Q` in the sense of `AuditExtra.Challenge` is the convex hull of the finite set of its extreme points, which are in convex position, and they span `ℝ^d`, because `Q` has an interior point. So (4)
applies to it. If the list `v` is projectively unique, there are a linear bijection `g` and `k_i > 0` with `g(1, v_i) = k_i (1, w_(σ i))`. The numbers `1/k_i` are the numbers `c_v` of the second statement
(`unique_hull`).
(6) Theorem 1.1: take the hulls of the `K` lists. By (4) two of them with isomorphic face lattices belong to equivalent lists, so they are different and pairwise not equivalent. Theorem 1.2: take the hull of the
list; the second printed sentence is the case `d = 4`.

FIDELITY. `theorem_1_1` and `theorem_1_2` have the types `AuditExtra.Challenge.Theorem_1_1` and `AuditExtra.Challenge.Theorem_1_2`, without a change. No theorem of other authors is assumed. Only the
direction from the first pair of statements to the second one is proved here.
-/

namespace AuditExtra.Solution

open CountingPolytopes.Challenge (IsPolytope IsFace IsCombIso CombEquiv)
open AuditExtra.Challenge

variable {ι κ : Type} [Finite ι] [Finite κ] {d : ℕ}

/-- the convex hull of the points of the list -/
abbrev hull (v : ι → Fin d → ℝ) : Set (Fin d → ℝ) := convexHull ℝ (Set.range v)

/-- the indices of the points in the face -/
def ids (v : ι → Fin d → ℝ) (F : Faces (hull v)) : Set ι := {i | v i ∈ F.1}

omit [Finite ι] in
theorem mem_hull (v : ι → Fin d → ℝ) (i : ι) : v i ∈ hull v := subset_convexHull ℝ _ ⟨i, rfl⟩

omit [Finite ι] in
theorem isFace_ids (v : ι → Fin d → ℝ) (F : Faces (hull v)) : IsFace v (ids v F) := by
  rcases F.1.eq_empty_or_nonempty with h | h
  · refine ⟨1, 0, fun i => by simp, ?_⟩
    ext i; simp [ids, h]
  · obtain ⟨l, hl⟩ := F.2 h
    obtain ⟨x, hx⟩ := h
    have hx' := hl ▸ hx
    have e : ∀ y : Fin d → ℝ, ∑ k, -(l (Pi.single k 1)) * y k = -l y := fun y => by
      have h1 : l y = ∑ k, y k * l (Pi.single k 1) := by
        conv_lhs => rw [show y = ∑ k, y k • (Pi.single k 1 : Fin d → ℝ) by ext j; simp [Finset.sum_apply, Pi.single_apply]]
        simp [map_sum]
      rw [h1, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
    refine ⟨l x, fun k => -(l (Pi.single k 1)), fun i => ?_, ?_⟩
    · rw [e]; linarith [hx'.2 _ (mem_hull v i)]
    · ext i
      show v i ∈ F.1 ↔ l x + ∑ k, _ = 0
      rw [e, hl]
      constructor
      · rintro ⟨-, h2⟩; linarith [h2 x hx'.1, hx'.2 _ (mem_hull v i)]
      · intro h2; exact ⟨mem_hull v i, fun y hy => by linarith [hx'.2 y hy]⟩

omit [Finite ι] in
theorem exists_face (v : ι → Fin d → ℝ) {Z : Set ι} (hZ : IsFace v Z) : ∃ F : Faces (hull v), ids v F = Z := by
  obtain ⟨b, a, h0, rfl⟩ := hZ
  let l : (Fin d → ℝ) →ₗ[ℝ] ℝ := ∑ k, a k • LinearMap.proj k
  have hl : ∀ y, l y = ∑ k, a k * y k := fun y => by simp [l]
  have hP : ∀ y ∈ hull v, 0 ≤ b + l y := by
    have : hull v ⊆ {y | -b ≤ l y} := convexHull_min (by rintro _ ⟨i, rfl⟩; have := h0 i; rw [← hl] at this; show -b ≤ _; linarith) (convex_halfSpace_ge l.isLinear _)
    exact fun y hy => by have : -b ≤ l y := this hy; linarith
  refine ⟨⟨{y ∈ hull v | b + l y = 0}, ?_⟩, ?_⟩
  · rintro ⟨x, hx, hx0⟩
    refine ⟨-(LinearMap.toContinuousLinearMap l), ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hy0⟩; exact ⟨hy, fun z hz => by have := hP z hz; show -(l z) ≤ -(l y); linarith⟩
    · rintro ⟨hy, h1⟩
      have h2 : -(l x) ≤ -(l y) := h1 x hx
      exact ⟨hy, by linarith [hP y hy]⟩
  · ext i
    show (v i ∈ hull v ∧ b + l (v i) = 0) ↔ b + ∑ k, a k * v i k = 0
    rw [hl]; exact and_iff_right (mem_hull v i)

theorem isCompact_hull (v : ι → Fin d → ℝ) : IsCompact (hull v) := (Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)

theorem subset_of_ids (v : ι → Fin d → ℝ) (F : Faces (hull v)) {C : Set (Fin d → ℝ)} (hC : Convex ℝ C) (hC' : IsClosed C) (h : ∀ i ∈ ids v F, v i ∈ C) : F.1 ⊆ C := by
  have h1 : IsCompact F.1 := F.2.isCompact (isCompact_hull v)
  rw [← closure_convexHull_extremePoints h1 (F.2.convex (convex_convexHull ℝ _))]
  refine closure_minimal (convexHull_min (fun x hx => ?_) hC) hC'
  obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset (F.2.isExtreme.extremePoints_subset_extremePoints hx)
  have hi : v i ∈ F.1 := extremePoints_subset hx
  exact h i hi

theorem le_of_ids (v : ι → Fin d → ℝ) {F G : Faces (hull v)} (h : ids v F ⊆ ids v G) : F ≤ G :=
  subset_of_ids v F (G.2.convex (convex_convexHull ℝ _)) (G.2.isCompact (isCompact_hull v)).isClosed h

theorem exists_mem (v : ι → Fin d → ℝ) (F : Faces (hull v)) (h : F.1.Nonempty) : ∃ i, v i ∈ F.1 := by
  by_contra h1
  have := subset_of_ids v F convex_empty isClosed_empty fun i hi => h1 ⟨i, hi⟩
  exact h.ne_empty (Set.subset_empty_iff.1 this)

theorem ids_vertex {v : ι → Fin d → ℝ} {i : ι} {F : Faces (hull v)} (h : ids v F = {i}) : F.1 = {v i} := by
  refine Set.Subset.antisymm (subset_of_ids v F (convex_singleton _) isClosed_singleton fun j hj => ?_) ?_
  · rw [h] at hj; rw [Set.mem_singleton_iff.1 hj]; rfl
  · rintro _ rfl; exact (show i ∈ ids v F by rw [h]; rfl)

theorem vertexFace {v : ι → Fin d → ℝ} (hv : IsPolytope v) (i : ι) : IsExposed ℝ (hull v) {v i} := by
  obtain ⟨F, hF⟩ := exists_face v (PT4.Face.point_face hv.2 i)
  exact ids_vertex hF ▸ F.2

/-- the vertex as a face -/
def vert {v : ι → Fin d → ℝ} (hv : IsPolytope v) (i : ι) : Faces (hull v) := ⟨{v i}, vertexFace hv i⟩

theorem vert_le {v : ι → Fin d → ℝ} (hv : IsPolytope v) (i : ι) (F : Faces (hull v)) : vert hv i ≤ F ↔ i ∈ ids v F := Set.singleton_subset_iff

theorem extremePoints_hull {v : ι → Fin d → ℝ} (hv : IsPolytope v) : Set.extremePoints ℝ (hull v) = Set.range v := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨i, rfl⟩
  exact isExtreme_singleton.1 (vertexFace hv i).isExtreme

theorem isDPolytope_hull {v : ι → Fin d → ℝ} (hv : IsPolytope v) : IsDPolytope d (hull v) :=
  ⟨⟨_, Set.finite_range v, rfl⟩, interior_convexHull_nonempty_iff_affineSpan_eq_top.2 hv.1⟩

/-- an order isomorphism of the faces carries a vertex to a vertex -/
theorem vert_map {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ} (hv : IsPolytope v) (hw : IsPolytope w) (φ : Faces (hull v) ≃o Faces (hull w)) (i : ι) :
    ∃ j, φ (vert hv i) = vert hw j := by
  have h0 : (φ (vert hv i)).1.Nonempty := by
    by_contra h
    have h1 : φ (vert hv i) ≤ φ ⟨∅, isExposed_empty⟩ := by
      show (φ (vert hv i)).1 ⊆ _
      rw [Set.not_nonempty_iff_eq_empty.1 h]; exact Set.empty_subset _
    exact (φ.le_iff_le.1 h1 : ({v i} : Set _) ⊆ ∅) rfl
  obtain ⟨j, hj⟩ := exists_mem w _ h0
  refine ⟨j, le_antisymm ?_ ((vert_le hw j _).2 hj)⟩
  have h2 : φ.symm (vert hw j) ≤ vert hv i := by rw [φ.symm_apply_le]; exact (vert_le hw j _).2 hj
  have h3 : (φ.symm (vert hw j)).1.Nonempty := by
    by_contra h
    have h1 : φ.symm (vert hw j) ≤ φ.symm ⟨∅, isExposed_empty⟩ := by
      show (φ.symm (vert hw j)).1 ⊆ _
      rw [Set.not_nonempty_iff_eq_empty.1 h]; exact Set.empty_subset _
    exact (φ.symm.le_iff_le.1 h1 : ({w j} : Set _) ⊆ ∅) rfl
  have h4 : vert hv i ≤ φ.symm (vert hw j) := by
    obtain ⟨x, hx⟩ := h3
    have h5 : x = v i := h2 hx
    exact Set.singleton_subset_iff.2 (h5 ▸ hx)
  rwa [φ.le_symm_apply] at h4

/-- **an order isomorphism of the faces comes from an isomorphism of the lists** -/
theorem exists_equiv {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ} (hv : IsPolytope v) (hw : IsPolytope w) (φ : Faces (hull v) ≃o Faces (hull w)) :
    ∃ σ : ι ≃ κ, IsCombIso v w σ ∧ ∀ i, φ (vert hv i) = vert hw (σ i) := by
  choose s hs using vert_map hv hw φ
  have inj : ∀ {ι : Type} {v : ι → Fin d → ℝ} [Finite ι] (hv : IsPolytope v) {i i' : ι}, vert hv i = vert hv i' → i = i' := fun hv _ _ h =>
    hv.2.injective (Set.singleton_injective (congrArg Subtype.val h))
  have hb : Function.Bijective s := by
    refine ⟨fun i i' h => inj hv (φ.injective (by rw [hs, hs, h])), fun j => ?_⟩
    obtain ⟨i, hi⟩ := vert_map hw hv φ.symm j
    exact ⟨i, inj hw (by rw [← hs, ← hi, φ.apply_symm_apply])⟩
  have key : ∀ F, ids w (φ F) = s '' ids v F := fun F => by
    ext j
    obtain ⟨i, rfl⟩ := hb.2 j
    rw [hb.1.mem_set_image, ← vert_le hw, ← hs, φ.le_iff_le, vert_le]
  refine ⟨Equiv.ofBijective s hb, fun Z => ⟨fun h => ?_, fun h => ?_⟩, hs⟩
  · obtain ⟨F, rfl⟩ := exists_face v h
    exact key F ▸ isFace_ids w (φ F)
  · obtain ⟨G, hG⟩ := exists_face w h
    have h1 := key (φ.symm G)
    rw [φ.apply_symm_apply, hG] at h1
    have h2 : Z = ids v (φ.symm G) := hb.1.image_injective h1
    exact h2 ▸ isFace_ids v _

/-- a polytope in the sense of the second pair of statements is the hull of a list of its vertices -/
theorem exists_list {Q : Set (Fin d → ℝ)} (hQ : IsDPolytope d Q) : ∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin d → ℝ), IsPolytope w ∧ Q = hull w := by
  obtain ⟨⟨S, hS, rfl⟩, hi⟩ := hQ
  have hE : (Set.extremePoints ℝ (convexHull ℝ S)).Finite := hS.subset extremePoints_convexHull_subset
  have hc : convexHull ℝ (Set.extremePoints ℝ (convexHull ℝ S)) = convexHull ℝ S := by
    have := closure_convexHull_extremePoints (hS.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ S)
    rwa [(hE.isClosed_convexHull (𝕜 := ℝ)).closure_eq] at this
  have hr : Set.range (Subtype.val : Set.extremePoints ℝ (convexHull ℝ S) → Fin d → ℝ) = Set.extremePoints ℝ (convexHull ℝ S) := Subtype.range_coe
  refine ⟨_, hE.fintype, Subtype.val, ⟨?_, (convex_convexHull ℝ S).convexIndependent_extremePoints⟩, by rw [hull, hr, hc]⟩
  rw [hr, ← interior_convexHull_nonempty_iff_affineSpan_eq_top, hc]; exact hi

theorem unique_hull {v : ι → Fin d → ℝ} (hv : IsPolytope v) (hu : CountingPolytopes.Challenge.ProjectivelyUnique v) : ProjectivelyUnique d (hull v) := by
  intro Q hQ φ
  obtain ⟨κ, _, w, hw, rfl⟩ := exists_list hQ
  obtain ⟨σ, h1, h2⟩ := exists_equiv hv hw φ
  obtain ⟨g, k, hg⟩ := hu κ w hw σ h1
  refine ⟨g, fun x hx => ?_⟩
  rw [extremePoints_hull hv] at hx
  obtain ⟨i, rfl⟩ := hx
  refine ⟨vert hv i, rfl, w (σ i), congrArg Subtype.val (h2 i), (k i)⁻¹, inv_pos.2 (hg i).1, ?_⟩
  rw [(hg i).2, smul_smul, inv_mul_cancel₀ (hg i).1.ne', one_smul]

theorem isUniqueWith_hull {N : ℕ} {v : Fin N → Fin d → ℝ} (hv : IsPolytope v) (hu : CountingPolytopes.Challenge.ProjectivelyUnique v) : IsUniqueWith d N (hull v) := by
  refine ⟨isDPolytope_hull hv, unique_hull hv hu, ?_⟩
  rw [extremePoints_hull hv, ← Set.image_univ, hv.2.injective.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- **Theorem 1.1** in the second form. -/
theorem theorem_1_1 : Theorem_1_1 := by
  classical
  intro d hd ε hε
  obtain ⟨N₀, h⟩ := CountingPolytopes.Solution.theorem_1_1 d hd ε hε
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨K, v, h1, h2, h3⟩ := h N hN
  have h4 : ∀ s t, SameType (hull (v s)) (hull (v t)) → s = t := fun s t ⟨φ⟩ => by
    by_contra hne
    obtain ⟨σ, h5, -⟩ := exists_equiv (h2 s).1 (h2 t).1 φ
    exact h3 s t hne ⟨σ, h5⟩
  have h5 : Function.Injective fun t => hull (v t) := fun s t h => h4 s t (by
    show Nonempty (Faces (hull (v s)) ≃o Faces (hull (v t)))
    rw [show hull (v s) = hull (v t) from h]; exact ⟨OrderIso.refl _⟩)
  refine ⟨Finset.univ.image fun t => hull (v t), ?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hP
    exact isUniqueWith_hull (h2 t).1 (h2 t).2
  · intro P hP Q hQ hne h
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hQ
    exact hne (by rw [h4 s t h])
  · rw [Finset.card_image_of_injective _ h5, Finset.card_univ, Fintype.card_fin]; exact h1

/-- **Theorem 1.2** in the second form. -/
theorem theorem_1_2 : Theorem_1_2 := by
  have h : ∀ d : ℕ, 4 ≤ d → ∀ N : ℕ, d + 15 ≤ N → ∃ P : Set (Fin d → ℝ), IsUniqueWith d N P := fun d hd N hN => by
    obtain ⟨v, h1, h2⟩ := CountingPolytopes.Solution.theorem_1_2 d hd N hN
    exact ⟨hull v, isUniqueWith_hull h1 h2⟩
  exact ⟨h, fun N hN => h 4 le_rfl N hN⟩

end AuditExtra.Solution
