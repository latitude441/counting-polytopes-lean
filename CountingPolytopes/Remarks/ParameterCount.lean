/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.MovingVertices
public import Library.AlgebraicReal.Main
public import Library.PaperForms.ProjectiveImages

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Introduction of "Projective uniqueness and the number of convex polytopes": the two numbers of parameters

SOURCE. Section 1, the paragraph on simplicial polytopes.

=== HAND PROOF
1. `simplicial_of_comb`. Let `w` be a polytope with the same faces as the simplicial polytope `v`, let `Z` be a proper face and `∑ c_j (1, w_j) = 0` with `j ∈ Z`. Let `P` be the set of the `j` with `c_j > 0`. Each subset of `Z` is a face of `v`, because the vertices of `Z` are independent there; so `P` is a face of
`w`. Take a form `f ≥ 0` on `w` that is 0 exactly on `P`. Then `0 = ∑ c_j f(w_j)`, and each term is `≤ 0`: it is 0 on `P`, and outside `P` we have `c_j ≤ 0`. So all terms are 0, and outside `P` the value of `f` is not 0; so `c_j = 0` there. Hence all `c_j ≥ 0`, and their sum is 0. So all `c_j` are 0.
2. `open_realizations`. By 1 each realization `w` is simplicial, and by `MovingVertices.move_freely` all families near `w` are realizations.
3. An open set with a point in a space of dimension `dN` has Hausdorff dimension `dN`.
4. `transformation_parameters`. Divide an invertible matrix by its entry at the place `p`. The other `(d+1)² - 1 = d(d+2)` entries are the parameters. The determinant is a continuous function, so the condition is open; the permutation matrix that exchanges row and column of `p` shows that the set is not empty.
5. `dim_images`. The image of `v` under a matrix does not change if we multiply the matrix by a number that is not 0. So all images are in the union of `(d+1)²` sets, each the image of a subset of a space of dimension `d(d+2)` under a differentiable map. Such a map does not increase the Hausdorff dimension above `d(d+2)`.
6. As `N > d + 2`, `d(d+2) < dN`. So the images are not all realizations.

=== FIDELITY
Printed text: "A simplicial d-polytope with more than d+2 vertices is never projectively unique: each of its N vertices can move freely in a small open set, so its realizations have dN parameters, and the projective transformations have only d(d+2)."
Lean: `Realizations v` is the set of all families `w` of `N` points of `ℝ^d` that are the vertices of a polytope with the same faces as `v`, with the same names (labelled type). "Have `dN` parameters" is stated in the exact form: this set is open and not empty in the space `(ℝ^d)^N` of dimension `dN`, and its Hausdorff
dimension is `dN`. "The projective transformations have `d(d+2)` parameters" is stated for the invertible matrices with `d + 1` rows, up to a factor: each chart is an open set that is not empty in a space of dimension `d(d+2)`, each matrix is in a chart, and its coordinates there are unique. `Images v` is the set of
the images of `v` under admissible projective transformations (`PU6.IsProjIso`, with the same names). The last clause is the conclusion of the count. The first clause of the sentence is `MovingVertices.not_unique`.
Reader verdicts:
- `CountingPolytopes.ParameterCount.transformation_parameters`: SAME, Section 1, "the projective transformations have only d(d+2)" parameters: The invertible (d+1)x(d+1) matrices up to a factor are covered by charts, and each chart is in bijection with a nonempty open set of a space of dimension d(d+2). "Parameters" is an informal word in the paper.
- `CountingPolytopes.ParameterCount.numbers_of_parameters`: SAME, Section 1, simplicial polytopes with more than d+2 vertices, the numbers dN and d(d+2): The realizations are an open set of dimension dN, the projective images have dimension at most d(d+2) < dN, and some realization is not an image. "Never projectively unique" follows in one step, but it is not written as a conclusion; `MovingVertices.not_unique` states it.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

open Module Topology Filter

namespace CountingPolytopes.ParameterCount
open PT4Fin CountingPolytopes.MovingVertices
open PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique)

variable {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ}

/-- the realizations of the labelled type of `v`: the families `w` of points that are the vertices of a polytope with the same faces, with the same names of the vertices -/
def Realizations (v : ι → Fin d → ℝ) : Set (ι → Fin d → ℝ) := {w | IsPolytope w ∧ IsCombIso v w (Equiv.refl ι)}

/-- the images of `v` under the projective transformations that are admissible for `v` -/
def Images (v : ι → Fin d → ℝ) : Set (ι → Fin d → ℝ) := {w | IsProjIso v w (Equiv.refl ι)}

omit [Fintype ι] in
theorem comb_iff {w : ι → Fin d → ℝ} : IsCombIso v w (Equiv.refl ι) ↔ ∀ Z, IsFace v Z ↔ IsFace w Z := by
  unfold PU6.IsCombIso
  simp only [Equiv.coe_refl, Set.image_id]

/-- a polytope with the faces of a simplicial polytope is simplicial -/
theorem simplicial_of_comb {w : ι → Fin d → ℝ} (hs : IsSimplicial v) (h : IsCombIso v w (Equiv.refl ι)) : IsSimplicial w := by
  classical
  rw [comb_iff] at h
  intro Z hZ hne
  have li := lift_indep (hs Z ((h Z).2 hZ) hne)
  rw [affineIndependent_iff_of_fintype]
  intro c hc h0 i
  rw [Finset.weightedVSub_eq_linear_combination _ hc] at h0
  let P : Set ι := {i | ∃ hi : i ∈ Z, 0 < c ⟨i, hi⟩}
  have hP : IsFace w P := (h P).1 (subface ((h Z).2 hZ) li fun i hi => hi.1)
  obtain ⟨f, f1, f2⟩ := (face_iff w P).1 hP
  have memP : ∀ j, j ∈ P ↔ f (1, w j) = 0 := fun j => by
    constructor
    · intro hj; rw [f2] at hj; exact hj
    · intro hj; rw [f2]; exact hj
  have s0 : ∑ j : Z, c j * f (1, w j) = 0 := by
    have : f (∑ j : Z, c j • ((1, w j) : Eh d)) = 0 := by
      rw [show ∑ j : Z, c j • ((1, w j) : Eh d) = 0 from Prod.ext (by simpa [Prod.fst_sum] using hc) (by simpa [Prod.snd_sum] using h0), map_zero]
    rw [map_sum] at this
    simpa only [map_smul, smul_eq_mul] using this
  have le : ∀ j : Z, c j * f (1, w j) ≤ 0 := fun j => by
    by_cases hj : (j : ι) ∈ P
    · rw [(memP j).1 hj, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 fun p => hj ⟨j.2, p⟩) (f1 j)
  have z := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => le j).1 s0
  have nn : ∀ j : Z, 0 ≤ c j := fun j => by
    by_cases hj : (j : ι) ∈ P
    · obtain ⟨_, p⟩ := hj; exact p.le
    · exact ((mul_eq_zero.1 (z j (Finset.mem_univ j))).resolve_right fun e => hj ((memP j).2 e)).ge
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nn j).1 hc i (Finset.mem_univ i)

/-- the realizations of a simplicial type are an open set -/
theorem open_realizations (hs : IsSimplicial v) : IsOpen (Realizations v) := by
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨w1, w2⟩
  filter_upwards [move_freely w1 (simplicial_of_comb hs w2)] with u hu
  exact ⟨hu.1, comb_iff.2 fun Z => (comb_iff.1 w2 Z).trans (comb_iff.1 hu.2 Z)⟩

/-! ### The projective transformations -/

/-- the matrix with the entry 1 at the place `p` and the entries `y` at the other places -/
def chart {n : ℕ} (p : Fin n × Fin n) (y : {q // q ≠ p} → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if h : (i, j) = p then 1 else y ⟨(i, j), h⟩

theorem chart_at {n : ℕ} (p : Fin n × Fin n) (y : {q // q ≠ p} → ℝ) : chart p y p.1 p.2 = 1 := by simp [chart]
theorem chart_ne {n : ℕ} (p : Fin n × Fin n) (y : {q // q ≠ p} → ℝ) (q : {q // q ≠ p}) : chart p y q.1.1 q.1.2 = y q := by
  obtain ⟨⟨i, j⟩, h⟩ := q
  simp [chart, h]

theorem chart_diff {n : ℕ} (p : Fin n × Fin n) (i j : Fin n) : Differentiable ℝ fun y : {q // q ≠ p} → ℝ => chart p y i j := by
  by_cases h : (i, j) = p
  · simp only [chart, Matrix.of_apply, h, dite_true]; exact differentiable_const _
  · simp only [chart, Matrix.of_apply, h, dite_false]; exact differentiable_apply _

theorem scale {n : ℕ} (p : Fin n × Fin n) (g : Matrix (Fin n) (Fin n) ℝ) (h : g p.1 p.2 ≠ 0) : g = g p.1 p.2 • chart p fun q => g q.1.1 q.1.2 / g p.1 p.2 := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hq : (i, j) = p
  · subst hq; rw [chart_at (i, j), mul_one]
  · rw [chart_ne p _ ⟨(i, j), hq⟩]; field_simp

theorem card_places (d : ℕ) (p : Fin (d + 1) × Fin (d + 1)) : finrank ℝ ({q // q ≠ p} → ℝ) = d * (d + 2) := by
  classical
  rw [finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_prod, Fintype.card_fin]
  have : (d + 1) * (d + 1) = d * (d + 2) + 1 := by ring
  omega

/-- **The projective transformations have `d (d + 2)` parameters.** A projective transformation of the projective space of dimension `d` is an invertible matrix with `d + 1` rows and columns, up to a factor that is not 0. For each place `p` the matrices with the
entry 1 at `p` are the points of a space of dimension `d (d + 2)`, the invertible ones are an open subset that is not empty, and each invertible matrix whose entry at `p` is not 0 is a multiple of exactly one of them. Each invertible matrix has such a place `p`. -/
theorem transformation_parameters (d : ℕ) :
    (∀ p : Fin (d + 1) × Fin (d + 1), finrank ℝ ({q // q ≠ p} → ℝ) = d * (d + 2) ∧ IsOpen {y : {q // q ≠ p} → ℝ | (chart p y).det ≠ 0} ∧ {y : {q // q ≠ p} → ℝ | (chart p y).det ≠ 0}.Nonempty ∧
      ∀ g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ, g.det ≠ 0 → g p.1 p.2 ≠ 0 → ∃! y : {q // q ≠ p} → ℝ, (chart p y).det ≠ 0 ∧ ∃ r : ℝ, r ≠ 0 ∧ g = r • chart p y) ∧
    ∀ g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ, g.det ≠ 0 → ∃ p : Fin (d + 1) × Fin (d + 1), g p.1 p.2 ≠ 0 := by
  classical
  have main : ∀ (p : Fin (d + 1) × Fin (d + 1)) (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ), g.det ≠ 0 → g p.1 p.2 ≠ 0 →
      ∃! y : {q // q ≠ p} → ℝ, (chart p y).det ≠ 0 ∧ ∃ r : ℝ, r ≠ 0 ∧ g = r • chart p y := by
    intro p g hg hp
    refine ⟨_, ⟨fun h0 => hg ?_, _, hp, scale p g hp⟩, ?_⟩
    · rw [scale p g hp, Matrix.det_smul, h0, mul_zero]
    · rintro y ⟨-, r, hr, e⟩
      funext q
      have e1 : g p.1 p.2 = r := by rw [e, Matrix.smul_apply, chart_at, smul_eq_mul, mul_one]
      have e2 : g q.1.1 q.1.2 = r * y q := by rw [e, Matrix.smul_apply, chart_ne, smul_eq_mul]
      rw [e1, e2]; field_simp
  refine ⟨fun p => ⟨card_places d p, ?_, ?_, main p⟩, fun g hg => ?_⟩
  · refine isOpen_ne_fun (Continuous.matrix_det (continuous_matrix fun i j => (chart_diff p i j).continuous)) continuous_const
  · -- the matrix of a permutation with the entry 1 at `p`
    let g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (Equiv.swap p.1 p.2).toPEquiv.toMatrix
    have hg : g.det ≠ 0 := by
      show ((Equiv.swap p.1 p.2).toPEquiv.toMatrix : Matrix _ _ ℝ).det ≠ 0
      rw [Matrix.det_permutation]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap p.1 p.2)) with h | h <;> rw [h] <;> simp
    have hp : g p.1 p.2 ≠ 0 := by simp [g, PEquiv.toMatrix_apply]
    obtain ⟨y, ⟨hy, -⟩, -⟩ := main p g hg hp
    exact ⟨y, hy⟩
  · by_contra h
    push Not at h
    refine hg ?_
    rw [show g = 0 from by ext i j; exact h (i, j)]
    simp

/-- the images of `v` are in the images of the charts, so their dimension is at most `d (d + 2)` -/
theorem dim_images : dimH (Images v) ≤ (d * (d + 2) : ℕ) := by
  classical
  let b : Basis (Fin (d + 1)) ℝ (Eh d) := Module.finBasisOfFinrankEq ℝ (Eh d) (finrank_Eh d)
  let L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ → Eh d → Eh d := fun A x => ∑ i, (∑ j, A i j * b.repr x j) • b i
  have hL : ∀ A x, Matrix.toLin b b A x = L A x := fun A x => by rw [Matrix.toLin_apply]; rfl
  let t : Fin (d + 1) × Fin (d + 1) → Set (ι → Fin d → ℝ) := fun p =>
    (fun (y : {q // q ≠ p} → ℝ) (i : ι) => (L (chart p y) (1, v i)).1⁻¹ • (L (chart p y) (1, v i)).2) '' {y | ∀ i, (L (chart p y) (1, v i)).1 ≠ 0}
  have cover : Images v ⊆ ⋃ p, t p := by
    rintro w ⟨g, k, hk⟩
    let A := LinearMap.toMatrix b b g.toLinearMap
    have hA : ∀ x, g x = L A x := fun x => by rw [← hL, Matrix.toLin_toMatrix]; rfl
    obtain ⟨p, hp⟩ : ∃ p : Fin (d + 1) × Fin (d + 1), A p.1 p.2 ≠ 0 := by
      by_contra h
      push Not at h
      have : g (1, 0) = 0 := by rw [hA]; simp only [L]; exact Finset.sum_eq_zero fun i _ => by rw [Finset.sum_eq_zero fun j _ => by rw [h (i, j), zero_mul], zero_smul]
      rw [map_eq_zero_iff g g.injective] at this
      exact one_ne_zero (congrArg Prod.fst this)
    have e : ∀ x, g x = A p.1 p.2 • L (chart p fun q => A q.1.1 q.1.2 / A p.1 p.2) x := fun x => by
      rw [hA, ← hL, ← hL, ← LinearMap.smul_apply, ← map_smul, ← scale p A hp]
    have f : ∀ i, L (chart p fun q => A q.1.1 q.1.2 / A p.1 p.2) (1, v i) = ((A p.1 p.2)⁻¹ * k i) • ((1, w i) : Eh d) := fun i => by
      rw [mul_smul, show k i • ((1, w i) : Eh d) = g (1, v i) from (hk i).2.symm, e, smul_smul, inv_mul_cancel₀ hp, one_smul]
    have nz : ∀ i, (A p.1 p.2)⁻¹ * k i ≠ 0 := fun i => mul_ne_zero (inv_ne_zero hp) (hk i).1.ne'
    refine Set.mem_iUnion.2 ⟨p, fun q => A q.1.1 q.1.2 / A p.1 p.2, fun i => ?_, funext fun i => ?_⟩
    · rw [f]; simpa using nz i
    · show (L _ (1, v i)).1⁻¹ • (L _ (1, v i)).2 = w i
      rw [f]
      simp only [Prod.smul_mk, smul_eq_mul, mul_one]
      rw [smul_smul, inv_mul_cancel₀ (nz i), one_smul]
  refine (dimH_mono cover).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun p => ?_
  have dL : ∀ x, Differentiable ℝ fun y : {q // q ≠ p} → ℝ => L (chart p y) x := fun x => by
    refine Differentiable.fun_sum fun i _ => ?_
    exact (Differentiable.fun_sum fun j _ => (chart_diff p i j).mul_const _).smul_const _
  have df : DifferentiableOn ℝ (fun (y : {q // q ≠ p} → ℝ) (i : ι) => (L (chart p y) (1, v i)).1⁻¹ • (L (chart p y) (1, v i)).2) {y | ∀ i, (L (chart p y) (1, v i)).1 ≠ 0} := by
    intro y hy
    refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.2 fun i => ?_)
    have e := dL (1, v i) y
    exact (e.fst.inv (hy i)).smul e.snd
  refine (df.dimH_image_le).trans ((dimH_mono (Set.subset_univ _)).trans ?_)
  rw [Real.dimH_univ_eq_finrank, card_places]

/-- **The two numbers of parameters.** Let `v` be a simplicial `d`-polytope, `d ≥ 1`, with `N > d + 2` vertices. (1) The realizations of its labelled type are an open subset of the space `(ℝ^d)^N`, and `v` is in it; this space has the dimension `d N`, and the
Hausdorff dimension of the set of the realizations is `d N`. (2) All projective images of `v` are realizations, and the Hausdorff dimension of the set of the projective images is at most `d (d + 2)`. (3) `d (d + 2) < d N`. So some realization is not a projective
image of `v`. -/
theorem numbers_of_parameters (hd : 1 ≤ d) (hv : IsPolytope v) (hs : IsSimplicial v) (hN : d + 2 < Fintype.card ι) :
    (IsOpen (Realizations v) ∧ v ∈ Realizations v ∧ finrank ℝ (ι → Fin d → ℝ) = d * Fintype.card ι ∧ dimH (Realizations v) = (d * Fintype.card ι : ℕ)) ∧
    (Images v ⊆ Realizations v ∧ dimH (Images v) ≤ (d * (d + 2) : ℕ)) ∧ d * (d + 2) < d * Fintype.card ι ∧ (Realizations v \ Images v).Nonempty := by
  have o := open_realizations hs
  have m : v ∈ Realizations v := ⟨hv, comb_iff.2 fun Z => Iff.rfl⟩
  have fr : finrank ℝ (ι → Fin d → ℝ) = d * Fintype.card ι := by simp [finrank_pi_fintype, mul_comm]
  have dm : dimH (Realizations v) = (d * Fintype.card ι : ℕ) := by rw [Real.dimH_of_nonempty_interior ⟨v, by rwa [o.interior_eq]⟩, fr]
  have lt : d * (d + 2) < d * Fintype.card ι := Nat.mul_lt_mul_of_pos_left hN hd
  refine ⟨⟨o, m, fr, dm⟩, ⟨fun w hw => ⟨PT4.Face.proj_polytope hv hw, PL.U3.proj_combIso hw⟩, dim_images⟩, lt, ?_⟩
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
  have := (dimH_mono h).trans (dim_images (v := v))
  rw [dm] at this
  exact absurd (by exact_mod_cast this) (not_le.2 lt)

end CountingPolytopes.ParameterCount

#print axioms CountingPolytopes.ParameterCount.transformation_parameters
#print axioms CountingPolytopes.ParameterCount.numbers_of_parameters
