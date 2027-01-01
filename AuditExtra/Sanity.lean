/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Challenge
public import Library.DimSix.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Boundary examples for the definitions of Theorems 1.1 and 1.2

Each definition of `CountingPolytopes/Challenge.lean` gets an example where it holds and an example where it fails. The last section
shows that the definitions of the library with the prefix `PU6`, which `thm_count` and `thm_every` use, are the same.

The two examples for `ProjectivelyUnique` are on the two sides of a fact that the paper prints in Section 1: a polygon is projectively
unique if and only if it has at most four vertices. The triangle is projectively unique, and one pentagon is not.
-/

namespace AuditExtra.Sanity

open CountingPolytopes.Challenge

/-! ## Tools -/

/-- A family of points is in convex position if each single point is a face. -/
theorem convexIndependent_of_faces {ι : Type} {d : ℕ} {v : ι → Fin d → ℝ} (h : ∀ i, IsFace v {i}) :
    ConvexIndependent ℝ v := by
  intro s x hx
  by_contra hxs
  obtain ⟨b, a, h0, hZ⟩ := h x
  have hval : ∀ i, b + ∑ k, a k * v i k = 0 ↔ i = x := fun i => by
    have := Set.ext_iff.1 hZ i
    simpa using this.symm
  have hlin : IsLinearMap ℝ (fun y : Fin d → ℝ => ∑ k, a k * y k) :=
    ⟨fun y z => by simp [mul_add, Finset.sum_add_distrib], fun c y => by simp [Finset.mul_sum, mul_left_comm]⟩
  have hsub : convexHull ℝ (v '' s) ⊆ {y | -b < ∑ k, a k * y k} := by
    refine convexHull_min ?_ (convex_halfSpace_gt hlin _)
    rintro _ ⟨i, hi, rfl⟩
    have h1 := h0 i
    have h2 : b + ∑ k, a k * v i k ≠ 0 := fun e => hxs ((hval i).1 e ▸ hi)
    have h3 := lt_of_le_of_ne h1 (Ne.symm h2)
    simp only [Set.mem_ofPred_eq]
    linarith
  have h4 := hsub hx
  simp only [Set.mem_ofPred_eq] at h4
  linarith [(hval x).2 rfl]

/-- A family of points of the plane that contains the points `(0,0)`, `(1,0)` and `(0,1)` spans the plane. -/
theorem span_plane {ι : Type} {v : ι → Fin 2 → ℝ} {i j k : ι} (hi : v i = ![0, 0]) (hj : v j = ![1, 0]) (hk : v k = ![0, 1]) :
    affineSpan ℝ (Set.range v) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have mi := mem_affineSpan ℝ (Set.mem_range_self (f := v) i)
  have mj := mem_affineSpan ℝ (Set.mem_range_self (f := v) j)
  have mk := mem_affineSpan ℝ (Set.mem_range_self (f := v) k)
  have h1 := AffineSubspace.smul_vsub_vadd_mem _ (x 0) mj mi mi
  have h2 := AffineSubspace.smul_vsub_vadd_mem _ (x 1) mk mi h1
  convert h2 using 1
  funext t
  fin_cases t <;> simp [hi, hj, hk]

/-! ## The examples as lists of points -/

/-- The triangle `(0,0), (1,0), (0,1)`. -/
def triangle : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 1]]
/-- The unit square, in cyclic order. -/
def square : Fin 4 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]
/-- A pentagon, in cyclic order. -/
def pentagonA : Fin 5 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![2, 1], ![1, 2], ![0, 1]]
/-- The same pentagon with the third vertex moved from `(2,1)` to `(3,1)`. -/
def pentagonB : Fin 5 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![3, 1], ![1, 2], ![0, 1]]
/-- The pyramid over the square. -/
def squarePyramid : Fin 5 → Fin 3 → ℝ := ![![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![0, 0, 1]]
/-- The bipyramid over a triangle; the last two points are the apices. -/
def bipyramid : Fin 5 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![-1, -1, 0], ![0, 0, 1], ![0, 0, -1]]

/-! ## `IsFace` -/

/-- The empty set is a face. -/
theorem isFace_empty {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : IsFace v ∅ :=
  ⟨1, 0, fun i => by simp, by ext i; simp⟩

/-- The whole polytope is a face. -/
theorem isFace_univ {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : IsFace v Set.univ :=
  ⟨0, 0, fun i => by simp, by ext i; simp⟩

/-- A side of the square is a face. -/
theorem isFace_side : IsFace square {1, 2} :=
  ⟨1, ![-1, 0], fun i => by fin_cases i <;> simp [square, Fin.sum_univ_two],
    by ext i; fin_cases i <;> simp [square, Fin.sum_univ_two]⟩

/-- A diagonal of the square is not a face. -/
theorem not_isFace_diagonal : ¬ IsFace square {0, 2} := by
  rintro ⟨b, a, h, hZ⟩
  have h0 := (Set.ext_iff.1 hZ 0).1 (by simp)
  have h2 := (Set.ext_iff.1 hZ 2).1 (by simp)
  have h1 := h 1
  have h3 := h 3
  have hn : ¬ (b + ∑ k, a k * square 1 k = 0) := fun e => by
    have := (Set.ext_iff.1 hZ 1).2 e
    simp at this
  simp [square, Fin.sum_univ_two] at h0 h2 h1 h3 hn
  exact hn (by linarith)

/-! ## `IsPolytope` -/

theorem isFace_triangle (i : Fin 3) : IsFace triangle {i} := by
  fin_cases i
  · exact ⟨0, ![1, 1], fun i => by fin_cases i <;> simp [triangle, Fin.sum_univ_two],
      by ext i; fin_cases i <;> simp [triangle, Fin.sum_univ_two]⟩
  · exact ⟨1, ![-1, 0], fun i => by fin_cases i <;> simp [triangle, Fin.sum_univ_two],
      by ext i; fin_cases i <;> simp [triangle, Fin.sum_univ_two]⟩
  · exact ⟨1, ![0, -1], fun i => by fin_cases i <;> simp [triangle, Fin.sum_univ_two],
      by ext i; fin_cases i <;> simp [triangle, Fin.sum_univ_two]⟩

/-- The triangle is a polytope. -/
theorem isPolytope_triangle : IsPolytope triangle :=
  ⟨span_plane (i := 0) (j := 1) (k := 2) rfl rfl rfl, convexIndependent_of_faces isFace_triangle⟩

/-- Three points on a line, one of them between the two others, are not the vertices of a polytope. -/
theorem not_isPolytope_midpoint : ¬ IsPolytope (![![0], ![1], ![2]] : Fin 3 → Fin 1 → ℝ) := by
  rintro ⟨-, h⟩
  have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := by
    refine h {0, 2} 1 ?_
    refine segment_subset_convexHull (Set.mem_image_of_mem _ (show (0 : Fin 3) ∈ _ by simp))
      (Set.mem_image_of_mem _ (show (2 : Fin 3) ∈ _ by simp)) ?_
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext t
    fin_cases t
    simp
  simp at h1

/-- A polytope does not list a vertex two times. -/
theorem not_isPolytope_repeated : ¬ IsPolytope (![![0], ![1], ![1]] : Fin 3 → Fin 1 → ℝ) := by
  rintro ⟨-, h⟩
  have h1 : (1 : Fin 3) = 2 := h.injective (by simp)
  simp at h1

/-- A segment in the plane is not a `2`-polytope: the points do not span the plane. -/
theorem not_isPolytope_flat : ¬ IsPolytope (![![0, 0], ![1, 0]] : Fin 2 → Fin 2 → ℝ) := by
  rintro ⟨h, -⟩
  have hle : affineSpan ℝ (Set.range (![![0, 0], ![1, 0]] : Fin 2 → Fin 2 → ℝ)) ≤
      (LinearMap.ker (LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)).toAffineSubspace := by
    refine affineSpan_le.2 ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp
  have h1 : (![0, 1] : Fin 2 → ℝ) ∈ (LinearMap.ker (LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)).toAffineSubspace :=
    hle (h ▸ AffineSubspace.mem_top ℝ (Fin 2 → ℝ) _)
  simp at h1

/-! ## `IsCombIso` and `CombEquiv` -/

/-- The identity is a combinatorial isomorphism. -/
theorem isCombIso_refl {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : IsCombIso v v (Equiv.refl ι) := fun Z => by simp

/-- Combinatorial equivalence is reflexive. -/
theorem combEquiv_refl {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : CombEquiv v v := ⟨_, isCombIso_refl v⟩

/-- The exchange of two neighbours of the square is not a combinatorial isomorphism: it carries a side to a diagonal. -/
theorem not_isCombIso_swap : ¬ IsCombIso square square (Equiv.swap 0 1) := fun h => by
  have h1 := (h {1, 2}).1 isFace_side
  have h2 : (Equiv.swap (0 : Fin 4) 1) '' {1, 2} = {0, 2} := by
    rw [Set.image_pair, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  exact not_isFace_diagonal (h2 ▸ h1)

/-- Two `3`-polytopes with five vertices each that are not combinatorially equivalent: only the pyramid has a face with four vertices. -/
theorem not_combEquiv_five : ¬ CombEquiv squarePyramid bipyramid := by
  rintro ⟨σ, h⟩
  have hb : IsFace squarePyramid {4}ᶜ :=
    ⟨0, ![0, 0, 1], fun i => by fin_cases i <;> simp [squarePyramid, Fin.sum_univ_three],
      by ext i; fin_cases i <;> simp [squarePyramid, Fin.sum_univ_three]⟩
  obtain ⟨b, a, -, hZ⟩ := (h _).1 hb
  have hm : ∀ j, j ≠ σ 4 ↔ b + ∑ k, a k * bipyramid j k = 0 := fun j => by
    refine Iff.trans ?_ (Set.ext_iff.1 hZ j)
    constructor
    · intro hj
      exact ⟨σ.symm j, fun e => hj (by rw [← show σ.symm j = 4 from e]; simp), by simp⟩
    · rintro ⟨i, hi, rfl⟩ e
      exact hi (σ.injective e)
  have e0 := hm 0
  have e1 := hm 1
  have e2 := hm 2
  have e3 := hm 3
  have e4 := hm 4
  simp only [bipyramid, Fin.sum_univ_three] at e0 e1 e2 e3 e4
  generalize σ 4 = t at *
  fin_cases t <;> simp at e0 e1 e2 e3 e4
  · exact e0 (by linarith)
  · exact e1 (by linarith)
  · exact e2 (by linarith)
  · exact e3 (by linarith)
  · exact e4 (by linarith)

/-! ## `IsProjIso` -/

/-- The identity map is projective. -/
theorem isProjIso_refl {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : IsProjIso v v (Equiv.refl ι) :=
  ⟨LinearEquiv.refl ℝ _, fun _ => 1, fun i => by simp⟩

/-- A map that is projective and not affine: it carries `0, 1, 2` to `0, 1/2, 2/3`, that is, `x` to `x / (1 + x)`. -/
theorem isProjIso_not_affine :
    IsProjIso (![![0], ![1], ![2]] : Fin 3 → Fin 1 → ℝ) ![![0], ![1 / 2], ![2 / 3]] (Equiv.refl _) := by
  let f : (ℝ × (Fin 1 → ℝ)) →ₗ[ℝ] (ℝ × (Fin 1 → ℝ)) :=
    { toFun := fun p => (p.1 + p.2 0, p.2)
      map_add' := fun p q => by ext <;> simp; ring
      map_smul' := fun c p => by ext <;> simp; ring }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h2 : p.2 = 0 := congrArg Prod.snd hp
    have h1 : p.1 + p.2 0 = 0 := congrArg Prod.fst hp
    rw [h2] at h1
    exact Prod.ext (by simpa using h1) h2
  refine ⟨LinearEquiv.ofInjectiveEndo f hf, ![1, 2, 3], fun i => ?_⟩
  fin_cases i <;> refine ⟨by simp, Prod.ext ?_ (funext fun t => ?_)⟩ <;> simp [f] <;> norm_num

/-- The factors must be positive: the only linear maps that carry the lines of `0, 1, 2` to the lines of `0, 2, 1` need factors of both
signs, so a vertex would pass through infinity. -/
theorem not_isProjIso_sign :
    ¬ IsProjIso (![![0], ![1], ![2]] : Fin 3 → Fin 1 → ℝ) ![![0], ![2], ![1]] (Equiv.refl _) := by
  rintro ⟨g, k, h⟩
  have e : ((1, ![2]) : ℝ × (Fin 1 → ℝ)) = (2 : ℝ) • (1, ![1]) - (1, ![0]) := by
    refine Prod.ext ?_ (funext fun t => ?_)
    · norm_num
    · fin_cases t; simp
  have h0 := (h 0).2
  have h1 := (h 1).2
  have h2 := (h 2).2
  have p0 := (h 0).1
  have p1 := (h 1).1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Equiv.refl_apply] at h0 h1 h2
  rw [e, map_sub, map_smul, h0, h1] at h2
  have a1 := congrArg Prod.fst h2
  have a2 := congrFun (congrArg Prod.snd h2) 0
  simp at a1 a2
  linarith

/-! ## `ProjectivelyUnique` -/

/-- The triangle is projectively unique. -/
theorem projectivelyUnique_triangle : ProjectivelyUnique triangle := by
  intro κ _ w hw σ _
  have hspan : affineSpan ℝ (Set.range (w ∘ σ)) = ⊤ := by rw [σ.surjective.range_comp]; exact hw.1
  have hind : AffineIndependent ℝ (w ∘ σ) :=
    (affineIndependent_iff_finrank_vectorSpan_eq ℝ _ (n := 2) (by simp)).2 (by
      rw [AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) hspan]; simp)
  let u := w ∘ σ
  let f : (ℝ × (Fin 2 → ℝ)) →ₗ[ℝ] (ℝ × (Fin 2 → ℝ)) :=
    { toFun := fun p => (p.1, p.1 • u 0 + p.2 0 • (u 1 - u 0) + p.2 1 • (u 2 - u 0))
      map_add' := fun p q => by
        refine Prod.ext rfl ?_
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        module
      map_smul' := fun c p => by
        refine Prod.ext rfl ?_
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        module }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h1 : p.1 = 0 := congrArg Prod.fst hp
    have h2 : p.1 • u 0 + p.2 0 • (u 1 - u 0) + p.2 1 • (u 2 - u 0) = 0 := congrArg Prod.snd hp
    rw [h1] at h2
    have h3 := (affineIndependent_iff.1 hind) Finset.univ ![-p.2 0 - p.2 1, p.2 0, p.2 1]
      (by simp [Fin.sum_univ_three]; ring) (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [← h2]
        change _ • u 0 + _ • u 1 + _ • u 2 = _
        module)
    refine Prod.ext h1 (funext fun t => ?_)
    fin_cases t
    · simpa using h3 1 (Finset.mem_univ _)
    · simpa using h3 2 (Finset.mem_univ _)
  refine ⟨LinearEquiv.ofInjectiveEndo f hf, fun _ => 1, fun i => ⟨one_pos, ?_⟩⟩
  rw [one_smul]
  change f _ = _
  fin_cases i <;> refine Prod.ext rfl (funext fun t => ?_) <;> simp [f, triangle, u]

/-- What it means that a set of vertices of a pentagon in cyclic order is a face: with two vertices that are not neighbours it
contains all vertices. -/
def PentagonFace (Z : Set (Fin 5)) : Prop :=
  (0 ∈ Z → 2 ∈ Z → 1 ∈ Z ∧ 3 ∈ Z ∧ 4 ∈ Z) ∧ (0 ∈ Z → 3 ∈ Z → 1 ∈ Z ∧ 2 ∈ Z ∧ 4 ∈ Z) ∧
  (1 ∈ Z → 3 ∈ Z → 0 ∈ Z ∧ 2 ∈ Z ∧ 4 ∈ Z) ∧ (1 ∈ Z → 4 ∈ Z → 0 ∈ Z ∧ 2 ∈ Z ∧ 3 ∈ Z) ∧
  (2 ∈ Z → 4 ∈ Z → 0 ∈ Z ∧ 1 ∈ Z ∧ 3 ∈ Z)

theorem weights_zero {P Q S : Prop} [Decidable P] [Decidable Q] [Decidable S] :
    ((if P then (0 : ℝ) else 1) + (if Q then 0 else 1) + (if S then 0 else 1) = 0) ↔ P ∧ Q ∧ S := by
  by_cases P <;> by_cases Q <;> by_cases S <;> simp [*]
  norm_num

theorem weight_nonneg (P : Prop) [Decidable P] : (0 : ℝ) ≤ if P then 0 else 1 := by split_ifs <;> norm_num

theorem pentagon_props {a b c d e : Prop} (h1 : b → d → a) (h2 : b → e → a) (h3 : c → e → a) :
    a ↔ (d ∨ e ∨ a) ∧ (e ∨ a ∨ b) ∧ (a ∨ b ∨ c) := by
  refine ⟨fun x => ⟨.inr (.inr x), .inr (.inl x), .inl x⟩, ?_⟩
  rintro ⟨x | x | x, y | y | y, z | z | z⟩ <;>
    first | assumption | exact h1 ‹_› ‹_› | exact h2 ‹_› ‹_› | exact h3 ‹_› ‹_›

open Classical in
/-- Weights of the five sides: a side gets the weight `1` if it contains all the vertices of `Z`, and else `0`. -/
theorem pentagon_weights {Z : Set (Fin 5)} (h : PentagonFace Z) : ∃ c0 c1 c2 c3 c4 : ℝ,
    0 ≤ c0 ∧ 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧ 0 ≤ c4 ∧
      ((0 : Fin 5) ∈ Z ↔ c1 + c2 + c3 = 0) ∧ ((1 : Fin 5) ∈ Z ↔ c2 + c3 + c4 = 0) ∧ ((2 : Fin 5) ∈ Z ↔ c3 + c4 + c0 = 0) ∧
      ((3 : Fin 5) ∈ Z ↔ c4 + c0 + c1 = 0) ∧ ((4 : Fin 5) ∈ Z ↔ c0 + c1 + c2 = 0) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h
  refine ⟨if 2 ∈ Z ∨ 3 ∈ Z ∨ 4 ∈ Z then 0 else 1, if 3 ∈ Z ∨ 4 ∈ Z ∨ 0 ∈ Z then 0 else 1,
    if 4 ∈ Z ∨ 0 ∈ Z ∨ 1 ∈ Z then 0 else 1, if 0 ∈ Z ∨ 1 ∈ Z ∨ 2 ∈ Z then 0 else 1,
    if 1 ∈ Z ∨ 2 ∈ Z ∨ 3 ∈ Z then 0 else 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 5 exact weight_nonneg _
  · exact (pentagon_props (fun x y => (g3 x y).1) (fun x y => (g4 x y).1) (fun x y => (g5 x y).1)).trans weights_zero.symm
  · exact (pentagon_props (fun x y => (g5 x y).2.1) (fun x y => (g1 y x).1) (fun x y => (g2 y x).1)).trans weights_zero.symm
  · exact (pentagon_props (fun x y => (g2 y x).2.1) (fun x y => (g3 y x).2.1) (fun x y => (g4 y x).2.1)).trans weights_zero.symm
  · exact (pentagon_props (fun x y => (g4 y x).2.2) (fun x y => (g5 y x).2.2) (fun x y => (g1 x y).2.1)).trans weights_zero.symm
  · exact (pentagon_props (fun x y => (g1 x y).2.2) (fun x y => (g2 x y).2.2) (fun x y => (g3 x y).2.2)).trans weights_zero.symm

theorem isFace_pentagonA (Z : Set (Fin 5)) : IsFace pentagonA Z ↔ PentagonFace Z := by
  constructor
  · rintro ⟨b, a, h, rfl⟩
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    simp [pentagonA, Fin.sum_univ_two] at h0 h1 h2 h3 h4
    simp only [PentagonFace, Set.mem_ofPred_eq]
    simp [pentagonA, Fin.sum_univ_two]
    refine ⟨fun _ _ => ⟨?_, ?_, ?_⟩, fun _ _ => ⟨?_, ?_, ?_⟩, fun _ _ => ⟨?_, ?_, ?_⟩, fun _ _ => ⟨?_, ?_, ?_⟩,
      fun _ _ => ⟨?_, ?_, ?_⟩⟩ <;> linarith
  · intro h
    have key : ∀ c0 c1 c2 c3 c4 : ℝ, 0 ≤ c0 → 0 ≤ c1 → 0 ≤ c2 → 0 ≤ c3 → 0 ≤ c4 →
        ((0 : Fin 5) ∈ Z ↔ c1 + c2 + c3 = 0) → ((1 : Fin 5) ∈ Z ↔ c2 + c3 + c4 = 0) → ((2 : Fin 5) ∈ Z ↔ c3 + c4 + c0 = 0) →
        ((3 : Fin 5) ∈ Z ↔ c4 + c0 + c1 = 0) → ((4 : Fin 5) ∈ Z ↔ c0 + c1 + c2 = 0) → IsFace pentagonA Z := by
      intro c0 c1 c2 c3 c4 p0 p1 p2 p3 p4 m0 m1 m2 m3 m4
      refine ⟨c1 + 3 * c2 + c3, ![-c1 - c2 + c3 + c4, c0 + c1 - c2 - c3], fun i => ?_, ?_⟩
      · fin_cases i <;> simp [pentagonA, Fin.sum_univ_two] <;> linarith
      · ext i
        rw [Set.mem_ofPred_eq]
        fin_cases i
        · refine m0.trans ?_
          simp [pentagonA, Fin.sum_univ_two]
          constructor <;> intro e <;> linarith
        · refine m1.trans ?_
          simp [pentagonA, Fin.sum_univ_two]
          constructor <;> intro e <;> linarith
        · refine m2.trans ?_
          simp [pentagonA, Fin.sum_univ_two]
          constructor <;> intro e <;> linarith
        · refine m3.trans ?_
          simp [pentagonA, Fin.sum_univ_two]
          constructor <;> intro e <;> linarith
        · refine m4.trans ?_
          simp [pentagonA, Fin.sum_univ_two]
          constructor <;> intro e <;> linarith
    obtain ⟨c0, c1, c2, c3, c4, p0, p1, p2, p3, p4, m0, m1, m2, m3, m4⟩ := pentagon_weights h
    exact key c0 c1 c2 c3 c4 p0 p1 p2 p3 p4 m0 m1 m2 m3 m4

theorem isFace_pentagonB (Z : Set (Fin 5)) : IsFace pentagonB Z ↔ PentagonFace Z := by
  constructor
  · rintro ⟨b, a, h, rfl⟩
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    simp [pentagonB, Fin.sum_univ_two] at h0 h1 h2 h3 h4
    simp only [PentagonFace, Set.mem_ofPred_eq]
    simp [pentagonB, Fin.sum_univ_two]
    refine ⟨fun _ _ => ⟨?_, ?_, ?_⟩, fun _ _ => ⟨?_, ?_, ?_⟩, fun _ _ => ⟨?_, ?_, ?_⟩, fun _ _ => ⟨?_, ?_, ?_⟩,
      fun _ _ => ⟨?_, ?_, ?_⟩⟩ <;> linarith
  · intro h
    have key : ∀ c0 c1 c2 c3 c4 : ℝ, 0 ≤ c0 → 0 ≤ c1 → 0 ≤ c2 → 0 ≤ c3 → 0 ≤ c4 →
        ((0 : Fin 5) ∈ Z ↔ c1 + c2 + c3 = 0) → ((1 : Fin 5) ∈ Z ↔ c2 + c3 + c4 = 0) → ((2 : Fin 5) ∈ Z ↔ c3 + c4 + c0 = 0) →
        ((3 : Fin 5) ∈ Z ↔ c4 + c0 + c1 = 0) → ((4 : Fin 5) ∈ Z ↔ c0 + c1 + c2 = 0) → IsFace pentagonB Z := by
      intro c0 c1 c2 c3 c4 p0 p1 p2 p3 p4 m0 m1 m2 m3 m4
      refine ⟨c1 + 5 * c2 + c3, ![-c1 - c2 + c3 + c4, c0 + 2 * c1 - 2 * c2 - c3], fun i => ?_, ?_⟩
      · fin_cases i <;> simp [pentagonB, Fin.sum_univ_two] <;> linarith
      · ext i
        rw [Set.mem_ofPred_eq]
        fin_cases i
        · refine m0.trans ?_
          simp [pentagonB, Fin.sum_univ_two]
          constructor <;> intro e <;> linarith
        · refine m1.trans ?_
          simp [pentagonB, Fin.sum_univ_two]
          constructor <;> intro e <;> linarith
        · refine m2.trans ?_
          simp [pentagonB, Fin.sum_univ_two]
          constructor <;> intro e <;> linarith
        · refine m3.trans ?_
          simp [pentagonB, Fin.sum_univ_two]
          constructor <;> intro e <;> linarith
        · refine m4.trans ?_
          simp [pentagonB, Fin.sum_univ_two]
          constructor <;> intro e <;> linarith
    obtain ⟨c0, c1, c2, c3, c4, p0, p1, p2, p3, p4, m0, m1, m2, m3, m4⟩ := pentagon_weights h
    exact key c0 c1 c2 c3 c4 p0 p1 p2 p3 p4 m0 m1 m2 m3 m4

/-- Both pentagons are polytopes. -/
theorem isPolytope_pentagonA : IsPolytope pentagonA :=
  ⟨span_plane (i := 0) (j := 1) (k := 4) rfl rfl rfl,
    convexIndependent_of_faces fun i => (isFace_pentagonA _).2 (by fin_cases i <;> simp [PentagonFace])⟩

theorem isPolytope_pentagonB : IsPolytope pentagonB :=
  ⟨span_plane (i := 0) (j := 1) (k := 4) rfl rfl rfl,
    convexIndependent_of_faces fun i => (isFace_pentagonB _).2 (by fin_cases i <;> simp [PentagonFace])⟩

/-- The two pentagons have the same faces. -/
theorem isCombIso_pentagons : IsCombIso pentagonA pentagonB (Equiv.refl _) := fun Z => by
  rw [isFace_pentagonA, isFace_pentagonB]; simp

/-- No projective map carries the first pentagon to the second one with this order of the vertices. -/
theorem not_isProjIso_pentagons : ¬ IsProjIso pentagonA pentagonB (Equiv.refl _) := by
  rintro ⟨g, k, h⟩
  have r2 : ((1, pentagonA 2) : ℝ × (Fin 2 → ℝ)) =
      (2 : ℝ) • (1, pentagonA 1) + (1, pentagonA 4) - (2 : ℝ) • (1, pentagonA 0) := by
    refine Prod.ext (by norm_num) (funext fun t => ?_)
    fin_cases t <;> simp [pentagonA]
  have r3 : ((1, pentagonA 3) : ℝ × (Fin 2 → ℝ)) =
      (1, pentagonA 1) + (2 : ℝ) • (1, pentagonA 4) - (2 : ℝ) • (1, pentagonA 0) := by
    refine Prod.ext (by norm_num) (funext fun t => ?_)
    fin_cases t <;> simp [pentagonA]
  have h2 := (h 2).2
  have h3 := (h 3).2
  rw [r2, map_sub, map_add, map_smul, map_smul, (h 0).2, (h 1).2, (h 4).2] at h2
  rw [r3, map_sub, map_add, map_smul, map_smul, (h 0).2, (h 1).2, (h 4).2] at h3
  have a0 := congrArg Prod.fst h2
  have a1 := congrFun (congrArg Prod.snd h2) 0
  have a2 := congrFun (congrArg Prod.snd h2) 1
  have b0 := congrArg Prod.fst h3
  have b1 := congrFun (congrArg Prod.snd h3) 0
  have b2 := congrFun (congrArg Prod.snd h3) 1
  have p := (h 0).1
  simp [pentagonB] at a0 a1 a2 b0 b1 b2
  linarith

/-- A pentagon is not projectively unique. -/
theorem not_projectivelyUnique_pentagon : IsPolytope pentagonA ∧ ¬ ProjectivelyUnique pentagonA :=
  ⟨isPolytope_pentagonA, fun h => not_isProjIso_pentagons (h (Fin 5) pentagonB isPolytope_pentagonB _ isCombIso_pentagons)⟩

/-! ## The exponent of Theorem 1.1 -/

/-- The formal constant `d (⌊d/2⌋ - 1)` has the values of Table 1.1: `4, 5, 12, 14, 24, 27, 40, 44` for `d = 4, …, 11`. -/
theorem constant_table :
    (List.range 8).map (fun i => (((i + 4 : ℕ) : ℚ) * ((((i + 4) / 2 : ℕ) : ℚ) - 1))) = [4, 5, 12, 14, 24, 27, 40, 44] := by
  norm_num [List.range_succ]

/-! ## The definitions of the library are the same -/

example : @PU6.IsPolytope = @IsPolytope := rfl
example : @PU6.IsFace = @IsFace := rfl
example : @PU6.IsCombIso = @IsCombIso := rfl
example : @PU6.CombEquiv = @CombEquiv := rfl
example : @PU6.IsProjIso = @IsProjIso := rfl
example : @PU6.ProjectivelyUnique = @ProjectivelyUnique := rfl

end AuditExtra.Sanity
