/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FinitelyManyFacets.Main
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Introduction of "Projective uniqueness and the number of convex polytopes": the vertices of a simplicial polytope move freely, so it is not projectively unique

=== HAND PROOF
Write `x_i = (1, v_i)`. The vectors `x_i` of a proper face `Z` of a simplicial polytope are linearly independent.
(1) Each face of `v` is a face of each `w` near `v`. Let `H ≥ 0` be a form that is 0 exactly on `Z`. Let `φ_i`, `i ∈ Z`, be forms with `φ_i(x_j) = δ_ij`. For `w` near `v` let `G = (φ_i(1, w_j))`. The form
`H_w = det(G) H - ∑_i (h adj(G))_i φ_i` with `h_j = H(1, w_j)` is 0 at `(1, w_j)` for `j ∈ Z`, by `adj(G) G = det(G)`. At `w = v` it is `H`, because `G = 1` and `h = 0`. Its values at the other vertices are continuous in `w`, so they stay positive.
(2) Each subset `Z` of a proper face `Z*` is a face: if `H*` belongs to `Z*` and `K` is a form that is 0 on `Z` and 1 on `Z* \ Z`, then `N H* + K` belongs to `Z` for large `N`.
(3) A set `Z` that is not a face of `v` is not a face of each `w` near `v`. The set of the `w` for which there is a form `p` with `|p| = 1` that is `≥ 0` at all `(1, w_i)` and 0 for `i ∈ Z` is closed, because the unit sphere is compact. If `v` is in this set, then
`Z` is in a proper face of `v`, and by (2) it is a face. So `v` is not in the closed set.
(4) If some of the `x_i` are a basis, then the same `(1, w_i)` are a basis for `w` near `v`. With (1) for the faces `{i}` this says that `w` is a polytope. By (1) and (3) it has the same faces.
(5) Suppose that `v` is projectively unique. By (4) each `w` near `v` is the image of `v` under a projective transformation: `w_i = pr₂(g x_i)/pr₁(g x_i)` for a linear map `g` of `ℝ^(d+1)`. This is a differentiable map from an open subset of a space of dimension
`(d+1)²` to a space of dimension `dN`. For `d ≥ 2` and `N ≥ d + 3` we have `(d+1)² < d(d+3) ≤ dN`, so the image contains no open set. This is a contradiction.

=== FIDELITY
Printed text (Introduction): "A simplicial d-polytope with more than d+2 vertices is never projectively unique: each of its N vertices can move freely in a small open set, so its realizations have dN parameters, and the projective transformations have only d(d+2)."
Lean: `move_freely` is the middle part: all families `w` in a neighbourhood of the family `v` (in the space `(ℝ^d)^N`, so all vertices move at the same time) are polytopes with the same faces, with the same names of the vertices. `not_unique` is the first part, for `d ≥ 2`;
a polytope of dimension 0 or 1 has at most two vertices. `IsSimplicial`: the vertices of each proper face are affinely independent, that is, each proper face is a simplex; the text of this definition is the same as in the module on simplicial types of this paper.
Reader verdicts:
- `CountingPolytopes.MovingVertices.move_freely`: SAME, Section 1, "each of its N vertices can move freely": Every small motion of all vertices together keeps the labelled type. The count of dN parameters is not stated; `ParameterCount.numbers_of_parameters` states it.
- `CountingPolytopes.MovingVertices.not_unique`: SAME, Section 1, "never projectively unique": The labelled notion is the printed definition. The condition d >= 2 loses nothing, because for d <= 1 no polytope has more than d+2 vertices.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

open Module Topology Filter

namespace CountingPolytopes.MovingVertices
open PT4Fin
open PU6 (IsPolytope IsFace IsCombIso ProjectivelyUnique)

/-- a polytope with the vertices `v i` is simplicial: the vertices of each proper face are affinely independent -/
def IsSimplicial {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  ∀ Z : Set ι, IsFace v Z → Z ≠ Set.univ → AffineIndependent ℝ fun i : Z => v i

variable {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ}

omit [Fintype ι] in
theorem cont_hom (i : ι) : Continuous fun w : ι → Fin d → ℝ => ((1, w i) : Eh d) := continuous_const.prodMk (continuous_apply i)

theorem cont_dual (f : Dual ℝ (Eh d)) : Continuous f := LinearMap.continuous_of_finiteDimensional f

/-- the vectors of affinely independent points are linearly independent -/
theorem lift_indep {κ : Type} [Fintype κ] {y : κ → Fin d → ℝ} (h : AffineIndependent ℝ y) : LinearIndependent ℝ fun k => ((1, y k) : Eh d) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 : ∑ k, c k = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst hc
  have h2 : ∑ k, c k • y k = 0 := by simpa [Prod.snd_sum] using congrArg Prod.snd hc
  exact fun k => (affineIndependent_iff.1 h) Finset.univ c h1 h2 k (Finset.mem_univ k)

/-- the dual forms of independent vectors -/
theorem dual_forms {κ : Type} [Fintype κ] [DecidableEq κ] {x : κ → Eh d} (h : LinearIndependent ℝ x) :
    ∃ φ : κ → Dual ℝ (Eh d), ∀ i j, φ i (x j) = if i = j then 1 else 0 := by
  obtain ⟨g, hg⟩ := (Fintype.linearCombination ℝ x).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun c hc => funext (Fintype.linearIndependent_iff.1 h c (by rwa [Fintype.linearCombination_apply] at hc)))
  refine ⟨fun i => (LinearMap.proj i).comp g, fun i j => ?_⟩
  have := LinearMap.congr_fun hg (Pi.single j 1)
  rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul] at this
  show g (x j) i = _
  rw [this]
  simp [Pi.single_apply]

/-- (1): a face with independent vectors stays a face -/
theorem face_stays {Z : Set ι} (hZ : IsFace v Z) (hi : LinearIndependent ℝ fun i : Z => ((1, v i) : Eh d)) : ∀ᶠ w in 𝓝 v, IsFace w Z := by
  classical
  obtain ⟨H, H1, H2⟩ := (face_iff v Z).1 hZ
  obtain ⟨φ, hφ⟩ := dual_forms hi
  let G : (ι → Fin d → ℝ) → Matrix Z Z ℝ := fun w => Matrix.of fun i j => φ i (1, w j)
  let h : (ι → Fin d → ℝ) → Z → ℝ := fun w j => H (1, w j)
  let c : (ι → Fin d → ℝ) → Z → ℝ := fun w => Matrix.vecMul (h w) (G w).adjugate
  let F : (ι → Fin d → ℝ) → Dual ℝ (Eh d) := fun w => (G w).det • H - ∑ i, c w i • φ i
  have Fv : ∀ w y, F w y = (G w).det * H y - ∑ i, c w i * φ i y := fun w y => by
    simp only [F, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  have cG : Continuous G := by
    refine continuous_matrix fun i j => ?_
    exact (cont_dual (φ i)).comp (cont_hom (j : ι))
  have ch : Continuous h := continuous_pi fun j => (cont_dual H).comp (cont_hom (j : ι))
  have cc : Continuous c := Continuous.matrix_vecMul ch cG.matrix_adjugate
  have cF : ∀ i, Continuous fun w => F w (1, w i) := fun i => by
    simp only [Fv]
    refine (cG.matrix_det.mul ((cont_dual H).comp (cont_hom i))).sub (continuous_finsetSum _ fun k _ => ?_)
    exact ((continuous_apply k).comp cc).mul ((cont_dual (φ k)).comp (cont_hom i))
  have z : ∀ w (j : Z), F w (1, w j) = 0 := fun w j => by
    have e : Matrix.vecMul (c w) (G w) j = (G w).det * h w j := by
      rw [Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one]; rfl
    rw [Fv]
    have e' : ∑ i, c w i * φ i (1, w j) = (G w).det * h w j := e
    rw [e', sub_self]
  have Gv : G v = 1 := by
    ext i j
    show φ i (1, v j) = _
    rw [hφ, Matrix.one_apply]
  have hv0 : h v = 0 := by
    funext j
    have : (j : ι) ∈ {i | H (1, v i) = 0} := by rw [← H2]; exact j.2
    exact this
  have F0 : ∀ y, F v y = H y := fun y => by
    rw [Fv, Gv, Matrix.det_one, one_mul]
    simp only [c, hv0, Matrix.zero_vecMul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  have ev : ∀ i : ι, i ∉ Z → ∀ᶠ w in 𝓝 v, 0 < F w (1, w i) := fun i hi => by
    refine ((cF i).tendsto v).eventually (lt_mem_nhds ?_)
    rw [F0]
    refine lt_of_le_of_ne (H1 i) fun e => hi ?_
    rw [H2]; exact e.symm
  have ev' : ∀ᶠ w in 𝓝 v, ∀ i : ι, i ∉ Z → 0 < F w (1, w i) := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∈ Z
    · exact Eventually.of_forall fun w h => absurd hi h
    · exact (ev i hi).mono fun w h _ => h
  refine ev'.mono fun w hw => (face_iff w Z).2 ⟨F w, fun i => ?_, ?_⟩
  · by_cases hi : i ∈ Z
    · exact (z w ⟨i, hi⟩).ge
    · exact (hw i hi).le
  · ext i
    refine ⟨fun hi => z w ⟨i, hi⟩, fun h0 => ?_⟩
    by_contra hi
    exact (hw i hi).ne' h0

/-- (2): a subset of a proper face with independent vectors is a face -/
theorem subface {Z Z' : Set ι} (hZ : IsFace v Z) (hi : LinearIndependent ℝ fun i : Z => ((1, v i) : Eh d)) (hs : Z' ⊆ Z) : IsFace v Z' := by
  classical
  obtain ⟨H, H1, H2⟩ := (face_iff v Z).1 hZ
  obtain ⟨φ, hφ⟩ := dual_forms hi
  let K : Dual ℝ (Eh d) := ∑ i : Z, if (i : ι) ∈ Z' then 0 else φ i
  have K1 : ∀ j : Z, K (1, v j) = if (j : ι) ∈ Z' then 0 else 1 := fun j => by
    rw [LinearMap.sum_apply, Finset.sum_eq_single j]
    · split_ifs
      · rfl
      · rw [hφ, if_pos rfl]
    · intro i _ ne
      split_ifs
      · rfl
      · rw [hφ, if_neg ne]
    · exact fun h => absurd (Finset.mem_univ j) h
  have mem : ∀ i, i ∈ Z ↔ H (1, v i) = 0 := fun i => by
    constructor
    · intro h; rw [H2] at h; exact h
    · intro h; rw [H2]; exact h
  have ev : ∀ᶠ N : ℝ in atTop, ∀ i, i ∉ Z → 0 < N * H (1, v i) + K (1, v i) := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∈ Z
    · exact Eventually.of_forall fun N h => absurd hi h
    · have p : 0 < H (1, v i) := lt_of_le_of_ne (H1 i) fun e => hi ((mem i).2 e.symm)
      exact ((tendsto_atTop_add_const_right atTop (K (1, v i)) (tendsto_id.atTop_mul_const p)).eventually_gt_atTop 0).mono fun N h _ => h
  obtain ⟨N, hN⟩ := ev.exists
  have val : ∀ i, (N • H + K) (1, v i) = N * H (1, v i) + K (1, v i) := fun i => rfl
  have on : ∀ i (hi : i ∈ Z), (N • H + K) (1, v i) = if i ∈ Z' then 0 else 1 := fun i hi => by
    rw [val, (mem i).1 hi, mul_zero, zero_add]; exact K1 ⟨i, hi⟩
  refine (face_iff v Z').2 ⟨N • H + K, fun i => ?_, ?_⟩
  · by_cases hi : i ∈ Z
    · rw [on i hi]; split_ifs <;> norm_num
    · rw [val]; exact (hN i hi).le
  · ext i
    refine ⟨fun h => ?_, fun h => ?_⟩
    · show (N • H + K) (1, v i) = 0
      rw [on i (hs h), if_pos h]
    · by_contra hn
      have h' : (N • H + K) (1, v i) = 0 := h
      by_cases hi : i ∈ Z
      · rw [on i hi, if_neg hn] at h'; exact one_ne_zero h'
      · rw [val] at h'; exact (hN i hi).ne' h'

/-- the value of the form with the coefficients `p` -/
def vl (p : Eh d) (y : Fin d → ℝ) : ℝ := p.1 + ∑ k, p.2 k * y k

theorem vl_smul (r : ℝ) (p : Eh d) (y : Fin d → ℝ) : vl (r • p) y = r * vl p y := by
  simp only [vl, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]

/-- (3): a set that is not a face does not become a face -/
theorem nonface_stays (hv : IsPolytope v) (hsimp : IsSimplicial v) {Z : Set ι} (hZ : ¬ IsFace v Z) : ∀ᶠ w in 𝓝 v, ¬ IsFace w Z := by
  classical
  have hs := span_of_affine v hv.1
  let S := Metric.sphere (0 : Eh d) 1
  have : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let C : Set (S × (ι → Fin d → ℝ)) := {q | ∀ i, 0 ≤ vl q.1.1 (q.2 i) ∧ (i ∈ Z → vl q.1.1 (q.2 i) = 0)}
  have cv : ∀ i, Continuous fun q : S × (ι → Fin d → ℝ) => vl q.1.1 (q.2 i) := fun i => by
    unfold vl
    fun_prop
  have hC : IsClosed C := by
    have : C = ⋂ i, ({q | 0 ≤ vl q.1.1 (q.2 i)} ∩ {q | i ∈ Z → vl q.1.1 (q.2 i) = 0}) := by ext q; simp [C]
    rw [this]
    refine isClosed_iInter fun i => (isClosed_le continuous_const (cv i)).inter ?_
    by_cases hi : i ∈ Z
    · simpa [hi] using isClosed_eq (cv i) continuous_const
    · simp [hi]
  have hB : IsClosed (Prod.snd '' C) := isClosedMap_snd_of_compactSpace _ hC
  have nv : v ∉ Prod.snd '' C := by
    rintro ⟨⟨⟨p, hp⟩, w⟩, hq, rfl⟩
    have hq' : ∀ i, 0 ≤ vl p (w i) ∧ (i ∈ Z → vl p (w i) = 0) := hq
    have p0 : p ≠ 0 := by rintro rfl; simp [S] at hp
    let W : Set ι := {i | vl p (w i) = 0}
    have fW : IsFace w W := ⟨p.1, p.2, fun i => (hq' i).1, rfl⟩
    have nW : W ≠ Set.univ := fun e => p0 (by
      -- a form that is 0 at all vertices is 0
      let f : Dual ℝ (Eh d) := p.1 • LinearMap.fst ℝ ℝ (Fin d → ℝ) + ∑ k, p.2 k • (LinearMap.proj k).comp (LinearMap.snd ℝ ℝ (Fin d → ℝ))
      have fv : ∀ y : Eh d, f y = p.1 * y.1 + ∑ k, p.2 k * y.2 k := fun y => by
        simp [f, LinearMap.sum_apply]
      have f0 : ∀ y, f y = 0 := by
        have : (⊤ : Submodule ℝ (Eh d)) ≤ LinearMap.ker f := by
          rw [← hs, Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          have hi : i ∈ W := by rw [e]; trivial
          have hi' : vl p (w i) = 0 := hi
          show f (1, w i) = 0
          rw [fv, ← hi', vl, mul_one]
        exact fun y => this (Submodule.mem_top (x := y))
      apply Prod.ext
      · have := f0 (1, 0); rw [fv] at this; simpa using this
      · funext k
        have := f0 (0, Pi.single k 1)
        rw [fv] at this
        simpa [Pi.single_apply] using this)
    exact hZ (subface fW (lift_indep (hsimp W fW nW)) fun i hi => (hq' i).2 hi)
  have hne : Z ≠ Set.univ := by
    rintro rfl
    exact hZ ⟨0, 0, fun i => by simp, by ext i; simp⟩
  filter_upwards [hB.isOpen_compl.mem_nhds nv] with w hw
  rintro ⟨b, a, h1, h2⟩
  have q0 : ((b, a) : Eh d) ≠ 0 := fun e => hne (by
    rw [h2]; ext i
    have e1 : b = 0 := congrArg Prod.fst e
    have e2 : a = 0 := congrArg Prod.snd e
    simp [e1, e2])
  have n0 : 0 < ‖((b, a) : Eh d)‖ := norm_pos_iff.2 q0
  refine hw ⟨(⟨‖((b, a) : Eh d)‖⁻¹ • (b, a), ?_⟩, w), fun i => ⟨?_, fun hi => ?_⟩, rfl⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']
  · show 0 ≤ vl (‖((b, a) : Eh d)‖⁻¹ • (b, a)) (w i)
    rw [vl_smul]
    exact mul_nonneg (inv_pos.2 n0).le (h1 i)
  · show vl (‖((b, a) : Eh d)‖⁻¹ • (b, a)) (w i) = 0
    rw [h2] at hi
    rw [vl_smul, show vl (b, a) (w i) = 0 from hi, mul_zero]

omit [Fintype ι] in
/-- the points near `v` span the space -/
theorem span_stays (hv : IsPolytope v) : ∀ᶠ w : ι → Fin d → ℝ in 𝓝 v, Submodule.span ℝ (Set.range fun i => ((1, w i) : Eh d)) = ⊤ := by
  classical
  have hs := span_of_affine v hv.1
  obtain ⟨κ, b, hb, hsp, hli⟩ := exists_linearIndependent' ℝ (fun i => ((1, v i) : Eh d))
  have : Finite κ := hli.finite
  let : Fintype κ := Fintype.ofFinite κ
  have card : Fintype.card κ = finrank ℝ (Eh d) := by
    rw [← finrank_span_eq_card hli, hsp, hs, finrank_top]
  have ct : Continuous fun w : ι → Fin d → ℝ => fun k => ((1, w (b k)) : Eh d) := continuous_pi fun k => cont_hom (b k)
  filter_upwards [(ct.tendsto v).eventually hli.eventually] with w hw
  rw [eq_top_iff, ← hw.span_eq_top_of_card_eq_finrank' card]
  exact Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨b k, rfl⟩)

/-- **The vertices of a simplicial polytope move freely**: each family of points near the vertices is a polytope with the same faces. -/
theorem move_freely (hv : IsPolytope v) (hsimp : IsSimplicial v) : ∀ᶠ w in 𝓝 v, IsPolytope w ∧ IsCombIso v w (Equiv.refl ι) := by
  classical
  have up : ∀ Z, IsFace v Z → ∀ᶠ w in 𝓝 v, IsFace w Z := fun Z hZ => by
    by_cases h : Z = Set.univ
    · subst h
      exact Eventually.of_forall fun w => ⟨0, 0, fun i => by simp, by ext i; simp⟩
    · exact face_stays hZ (lift_indep (hsimp Z hZ h))
  have all : ∀ᶠ w in 𝓝 v, ∀ Z, IsFace v Z ↔ IsFace w Z := by
    rw [eventually_all]
    intro Z
    by_cases h : IsFace v Z
    · exact (up Z h).mono fun w hw => ⟨fun _ => hw, fun _ => h⟩
    · exact (nonface_stays hv hsimp h).mono fun w hw => ⟨fun h' => absurd h' h, fun h' => absurd h' hw⟩
  filter_upwards [all, span_stays hv] with w hw hs
  refine ⟨⟨affine_of_span w hs, convexIndependent_of_faces w fun j => (hw _).1 (face_vertex v hv.2 j)⟩, fun Z => ?_⟩
  rw [Equiv.coe_refl, Set.image_id]
  exact hw Z

/-- **A simplicial `d`-polytope with more than `d + 2` vertices is not projectively unique.** -/
theorem not_unique (hd : 2 ≤ d) (hv : IsPolytope v) (hsimp : IsSimplicial v) (hN : d + 2 < Fintype.card ι) : ¬ ProjectivelyUnique v := by
  classical
  intro hu
  let M := Eh d →L[ℝ] Eh d
  have : FiniteDimensional ℝ M := (LinearMap.toContinuousLinearMap : (Eh d →ₗ[ℝ] Eh d) ≃ₗ[ℝ] M).finiteDimensional
  have dM : finrank ℝ M = (d + 1) * (d + 1) := by
    rw [← (LinearMap.toContinuousLinearMap : (Eh d →ₗ[ℝ] Eh d) ≃ₗ[ℝ] M).finrank_eq, finrank_linearMap, finrank_Eh]
  let f : M → ι → Fin d → ℝ := fun g i => (g (1, v i)).1⁻¹ • (g (1, v i)).2
  let t : Set M := {g | ∀ i, (g (1, v i)).1 ≠ 0}
  have df : DifferentiableOn ℝ f t := by
    intro g hg
    refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.2 fun i => ?_)
    have e : DifferentiableAt ℝ (fun g : M => g (1, v i)) g := (ContinuousLinearMap.apply ℝ (Eh d) ((1, v i) : Eh d)).differentiableAt
    exact (e.fst.inv (hg i)).smul e.snd
  have dn : Dense (f '' t)ᶜ := by
    refine df.dense_compl_image_of_dimH_lt_finrank (lt_of_le_of_lt (dimH_mono (Set.subset_univ t)) ?_)
    rw [Real.dimH_univ_eq_finrank, dM]
    have : finrank ℝ (ι → Fin d → ℝ) = Fintype.card ι * d := by simp [finrank_pi_fintype]
    rw [this]
    have h1 : (d + 3) * d ≤ Fintype.card ι * d := Nat.mul_le_mul_right d hN
    have h2 : (d + 1) * (d + 1) < (d + 3) * d := by nlinarith
    exact_mod_cast h2.trans_le h1
  obtain ⟨w, hw, w1, w2⟩ := (dn.inter_nhds_nonempty (move_freely hv hsimp))
  obtain ⟨g, k, hk⟩ := hu ι w w1 (Equiv.refl ι) w2
  refine hw ⟨LinearMap.toContinuousLinearMap g.toLinearMap, fun i => ?_, ?_⟩
  · show (g (1, v i)).1 ≠ 0
    rw [(hk i).2]
    simpa using (hk i).1.ne'
  · funext i
    show (g (1, v i)).1⁻¹ • (g (1, v i)).2 = w i
    rw [(hk i).2]
    simp [smul_smul, inv_mul_cancel₀ (hk i).1.ne']

end CountingPolytopes.MovingVertices

#print axioms CountingPolytopes.MovingVertices.move_freely
#print axioms CountingPolytopes.MovingVertices.not_unique
