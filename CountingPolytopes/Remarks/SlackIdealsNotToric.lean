/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.LeastField
public import Library.CompanionPaper.SlackMatrix

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 9 of "Projective uniqueness and the number of convex polytopes": the slack ideals of the types T₂₁ and T₂₂ are not toric

=== HAND PROOF
Let `v` be a polytope of the table `T`, and suppose that its slack ideal is toric, that is, the kernel of a map that sends each variable to a monomial. If all variables of the monomials are 1, then each `X_(F,i)` goes to 1. So the point with all
coordinates 1 is a zero of the ideal. The minors of size `d+2` of the symbolic slack matrix are in the ideal, so the matrix `M` with the entry 0 for `i ∈ F` and the entry 1 for `i ∉ F` has rank at most `d+1` over `ℚ`. So there are vectors
`y_i ∈ ℚ^(d+1)` and linear forms `a_F` with rational coefficients such that `a_F(y_i) = M_(F,i)`. For a row `f` of the table let `h_f` be the sum of the `a_F` of all facets `F` that contain all vertices of the row. The vertices of a row are
the vertices of a face, and for each vertex `i` off a face there is a facet that contains the face and not `i`. So `h_f(y_i) = 0` if `i` is on the row and `h_f(y_i) ≥ 1` if not. Let the table have rows `f₀, …, f_d` and vertices `i₀, …, i_d`
with `i_k` off `f_k` and `i_l` on `f_k` for `k < l`. Then the matrix `h_(f_k)(y_(i_l))` is triangular without a 0 on the diagonal, so the `y_i` span the space. So the rational vectors `y_i` are a realization of the table `T`.
Each realization of `T₂₁` or `T₂₂` whose vectors have coordinates in a field `L` gives that `u ∈ L` (Proposition 9.9), and `u` has the degree 10 over `ℚ`. So there is no rational realization, and the slack ideal is not toric.

=== FIDELITY
Printed text (Section 9, after Proposition 9.9): "In particular, neither of the two types has a realization with rational coordinates. Thus the slack ideals of these two types are not toric, by [GMTW, Corollary 5.1]."
Lean: `slack_not_toric`: for each polytope `v` of the table `T₂₁`, and for each polytope of the table `T₂₂`, the slack ideal is not toric. `slackIdeal v` is the saturation of the ideal of the `(d+2)`-minors of the symbolic slack matrix, over `ℂ`, and `IsToric I` says
that `I` is the kernel of a map that sends each variable to a Laurent monomial; these are the definitions of the paper "Projectively unique polytopes in every dimension at least four: their number and their fields of realization". The cited corollary is not a hypothesis. `rational_realization` is the part of it
that is necessary here: a toric slack ideal gives a realization of the table with rational coordinates, for each dimension.
Reader verdicts:
- `CountingPolytopes.SlackIdealsNotToric.slack_not_toric`: SAME, Section 9, after Proposition 9.9: For every polytope that realizes one of the two tables. That such polytopes exist is not in the theorem.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

open Module MvPolynomial PL.F2 PT4Fin Short.Table CountingPolytopes.PrintedTables
open PU6 (IsPolytope IsFace)
open CountingPolytopes.LeastField

namespace CountingPolytopes.SlackIdealsNotToric

variable {V F : Type} {d : ℕ}

open Classical in
/-- the 0/1 matrix over the rational numbers -/
noncomputable def mat (v : V → Fin d → ℝ) : Matrix (Fct v) V ℚ := fun Z i => if i ∈ Z.1 then 0 else 1

theorem mat_minors {v : V → Fin d → ℝ} (hT : IsToric (slackIdeal v)) (r : Fin (d + 2) → Fct v) (c : Fin (d + 2) → V) : ((mat v).submatrix r c).det = 0 := by
  classical
  obtain ⟨n, A, hker⟩ := hT
  have h : ((symSlack v).submatrix r c).det ∈ slackIdeal v := ⟨0, by rw [pow_zero, one_mul]; exact Ideal.subset_span ⟨r, c, rfl⟩⟩
  rw [hker] at h
  have hdet := UniquePolytopes.Text.kernel_at_one A _ h
  rw [RingHom.map_det] at hdet
  have he : (eval fun _ : NI v => (1 : ℂ)).mapMatrix ((symSlack v).submatrix r c) = (algebraMap ℚ ℂ).mapMatrix ((mat v).submatrix r c) := by
    ext j l
    change eval (fun _ : NI v => (1 : ℂ)) (symSlack v (r j) (c l)) = algebraMap ℚ ℂ (mat v (r j) (c l))
    unfold symSlack mat
    by_cases hj : c l ∈ (r j).1 <;> simp [hj]
  rw [he, ← RingHom.map_det] at hdet
  exact (algebraMap ℚ ℂ).injective (hdet.trans (map_zero _).symm)

/-- the rank of the 0/1 matrix over the rational numbers is at most `d + 1` -/
theorem mat_rank [Finite V] {v : V → Fin d → ℝ} (hT : IsToric (slackIdeal v)) : finrank ℚ (Submodule.span ℚ (Set.range fun i : V => fun Z : Fct v => mat v Z i)) ≤ d + 1 := by
  classical
  obtain ⟨κ, b, hb, hs, hl⟩ := exists_linearIndependent' ℚ (fun i : V => fun Z : Fct v => mat v Z i)
  have : Finite κ := Finite.of_injective b hb
  let : Fintype κ := Fintype.ofFinite κ
  rw [← hs, finrank_span_eq_card hl]
  by_contra! h
  let e : Fin (d + 2) → κ := (Fintype.equivFin κ).symm ∘ Fin.castLE h
  have hei : Function.Injective e := (Fintype.equivFin κ).symm.injective.comp (Fin.castLE_injective h)
  obtain ⟨r, hr⟩ := UniquePolytopes.Text.select_minor _ (hl.comp e hei)
  exact hr (mat_minors hT r (b ∘ e))

/-- rational vectors and forms with the values of the 0/1 matrix -/
theorem factor [Finite V] {v : V → Fin d → ℝ} (hT : IsToric (slackIdeal v)) :
    ∃ (y : V → Fin (d + 1) → ℚ) (a : Fct v → Fin (d + 1) → ℚ), ∀ Z i, ∑ k, a Z k * y i k = mat v Z i := by
  classical
  let S := Submodule.span ℚ (Set.range fun i : V => fun Z : Fct v => mat v Z i)
  have hS : finrank ℚ S ≤ d + 1 := mat_rank hT
  let e1 : S ≃ₗ[ℚ] (Fin (finrank ℚ S) → ℚ) := (finBasis ℚ S).equivFun
  let e2 : (Fin (finrank ℚ S) → ℚ) →ₗ[ℚ] (Fin (d + 1) → ℚ) := LinearMap.pi fun k => if h : k.1 < finrank ℚ S then LinearMap.proj ⟨k.1, h⟩ else 0
  have e2i : Function.Injective e2 := fun x x' h => by
    funext k
    have := congrFun h (Fin.castLE hS k)
    simpa [e2] using this
  let e : S →ₗ[ℚ] (Fin (d + 1) → ℚ) := e2.comp e1.toLinearMap
  obtain ⟨g, hg⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (e2i.comp e1.injective))
  let col : V → S := fun i => ⟨fun Z => mat v Z i, Submodule.subset_span ⟨i, rfl⟩⟩
  refine ⟨fun i => e (col i), fun Z k => (g (Pi.single k 1)).1 Z, fun Z i => ?_⟩
  let L : (Fin (d + 1) → ℚ) →ₗ[ℚ] ℚ := (LinearMap.proj Z).comp (S.subtype.comp g)
  have h1 : L (e (col i)) = mat v Z i := by
    show (g (e (col i))).1 Z = _
    rw [show g (e (col i)) = col i from LinearMap.congr_fun hg (col i)]
  rw [← h1, LinearMap.pi_apply_eq_sum_univ L]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, mul_comm]
  congr 1
  refine congrArg (fun s => (g s).1 Z) (funext fun j => ?_)
  simp [Pi.single_apply, eq_comm]

/-- **A toric slack ideal gives a rational realization of the table.** -/
theorem rational_realization [Finite V] {T : IncidenceTable V F} {v : V → Fin d → ℝ} (hP : IsPolytope v)
    (hv : ∃ x h, Realization T d x h ∧ ∃ (Θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (a : V → ℝ), ∀ i, 0 < a i ∧ x i = a i • Θ (1, v i))
    (tri : ∃ (p : Fin (d + 1) → V) (q : Fin (d + 1) → F), (∀ i, p i ∉ T (q i)) ∧ ∀ i j, i < j → p j ∈ T (q i)) (hT : IsToric (slackIdeal v)) :
    ∃ (y : V → Fin (d + 1) → ℚ) (h : F → Dual ℝ (Fin (d + 1) → ℝ)), Realization T d (fun i k => (y i k : ℝ)) h := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let : Fintype (Fct v) := Fintype.ofFinite _
  obtain ⟨x, h, R, Θ, a, e⟩ := hv
  obtain ⟨y, c, hc⟩ := factor hT
  -- the rows are faces
  have val : ∀ f i, h f (x i) = a i * h f (Θ (1, v i)) := fun f i => by rw [(e i).2, map_smul, smul_eq_mul]
  have fc : ∀ f, IsFace v (T f) := fun f => by
    refine (face_iff v _).2 ⟨(h f).comp Θ.toLinearMap, fun i => ?_, ?_⟩
    · show 0 ≤ h f (Θ (1, v i))
      by_cases hi : i ∈ T f
      · have := R.zero f i hi
        rw [val] at this
        exact ((mul_eq_zero.1 this).resolve_left (e i).1.ne').ge
      · have := R.pos f i hi
        rw [val] at this
        exact (pos_of_mul_pos_right this (e i).1.le).le
    · ext i
      show i ∈ T f ↔ h f (Θ (1, v i)) = 0
      refine ⟨fun hi => ?_, fun h0 => ?_⟩
      · have := R.zero f i hi
        rw [val] at this
        exact (mul_eq_zero.1 this).resolve_left (e i).1.ne'
      · by_contra hi
        have := R.pos f i hi
        rw [val, h0, mul_zero] at this
        exact lt_irrefl _ this
  let A : Fct v → Dual ℝ (Fin (d + 1) → ℝ) := fun Z => ∑ k, (c Z k : ℝ) • LinearMap.proj k
  have hA : ∀ Z i, A Z (fun k => (y i k : ℝ)) = if i ∈ Z.1 then 0 else 1 := fun Z i => by
    have := congrArg (fun q : ℚ => (q : ℝ)) (hc Z i)
    simp only [mat, Rat.cast_sum, Rat.cast_mul] at this
    simp only [A, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, this]
    split_ifs <;> simp
  let h' : F → Dual ℝ (Fin (d + 1) → ℝ) := fun f => ∑ Z : Fct v, if T f ⊆ Z.1 then A Z else 0
  have hh : ∀ f i, h' f (fun k => (y i k : ℝ)) = ∑ Z : Fct v, if T f ⊆ Z.1 then (if i ∈ Z.1 then (0 : ℝ) else 1) else 0 := fun f i => by
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun Z _ => ?_
    by_cases h1 : T f ⊆ Z.1
    · rw [if_pos h1, if_pos h1]; exact hA Z i
    · rw [if_neg h1, if_neg h1]; rfl
  have z0 : ∀ f i, i ∈ T f → h' f (fun k => (y i k : ℝ)) = 0 := fun f i hi => by
    rw [hh]
    refine Finset.sum_eq_zero fun Z _ => ?_
    split_ifs with h1 h2
    · rfl
    · exact absurd (h1 hi) h2
    · rfl
  have ps : ∀ f i, i ∉ T f → 0 < h' f (fun k => (y i k : ℝ)) := fun f i hi => by
    rw [hh]
    obtain ⟨Z, h1, h2⟩ := PT4.GConv.fac_sep v (T f) ((PT4.GConv.isFace_vf _ _).1 (fc f)) i hi
    refine Finset.sum_pos' (fun Z _ => by split_ifs <;> norm_num) ⟨⟨Z.1, (isFacet_iff v hP Z.1).1 Z.2⟩, Finset.mem_univ _, ?_⟩
    rw [if_pos (show T f ⊆ Z.1 from h1), if_neg h2]; exact one_pos
  refine ⟨y, h', ?_, z0, ps⟩
  -- the span
  obtain ⟨p, q, p1, p2⟩ := tri
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun i j => h' (q i) (fun k => (y (p j) k : ℝ))
  have dM : M.det ≠ 0 := by
    rw [Matrix.det_of_lowerTriangular M fun i j hij => z0 _ _ (p2 i j hij)]
    exact Finset.prod_ne_zero_iff.2 fun i _ => (ps _ _ (p1 i)).ne'
  have li : LinearIndependent ℝ fun j => (fun k => (y (p j) k : ℝ) : Fin (d + 1) → ℝ) := by
    rw [Fintype.linearIndependent_iff]
    intro t ht
    refine congrFun (Matrix.eq_zero_of_mulVec_eq_zero dM ?_)
    funext i
    have := congrArg (h' (q i)) ht
    rw [map_sum, map_zero] at this
    simp only [map_smul, smul_eq_mul] at this
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [eq_top_iff, ← li.span_eq_top_of_card_eq_finrank' (by simp)]
  exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨p j, rfl⟩)

open PT4 PT4.T21 in
/-- a realization of one of the two tables has a coordinate that is not rational -/
theorem not_rational {T : List (List ℕ)} {nv : ℕ} {fs : List ℕ} (hr : redOk T nv fs = true) (hn : 21 ≤ nv) (y : {a // a < nv} → Fin 5 → ℚ)
    (h : {f // f ∈ fs} → Dual ℝ (Fin 5 → ℝ)) : ¬ Realization (listTable T nv fs) 4 (fun i k => (y i k : ℝ)) h := by
  intro R
  obtain ⟨X, H, e1, R1⟩ := re_of R
  obtain ⟨u, hu, m⟩ := field_of (L := (algebraMap ℚ ℝ).fieldRange) (geoOf hr R1) fun v hv i => by
    rw [show jn X H v = fun k => (y ⟨v, by omega⟩ k : ℝ) by rw [jn, if_pos (by omega)]; exact e1 ⟨v, by omega⟩]
    exact ⟨y ⟨v, by omega⟩ i, rfl⟩
  obtain ⟨q, rfl⟩ := m
  have h1 := degree hu
  rw [IntermediateField.adjoin_simple_eq_bot_iff.2 (IntermediateField.algebraMap_mem _ q), IntermediateField.finrank_bot] at h1
  exact absurd h1 (by norm_num)

open PT4.T21 in
/-- five rows and five vertices of the tables with a triangular pattern -/
theorem pattern {T : List (List ℕ)} {nv : ℕ} {fs : List ℕ} (p : Fin 5 → {a // a < nv}) (q : Fin 5 → {f // f ∈ fs})
    (h1 : ∀ i, (T.getD (q i).1 []).contains (p i).1 = false) (h2 : ∀ i j, i < j → (T.getD (q i).1 []).contains (p j).1 = true) :
    ∃ (p : Fin 5 → {a // a < nv}) (q : Fin 5 → {f // f ∈ fs}), (∀ i, p i ∉ listTable T nv fs (q i)) ∧ ∀ i j, i < j → p j ∈ listTable T nv fs (q i) :=
  ⟨p, q, fun i hi => by have := h1 i; rw [show (T.getD (q i).1 []).contains (p i).1 = true from hi] at this; exact absurd this (by decide), h2⟩

open PT4.T21 in
/-- **The slack ideals of the two types are not toric.** -/
theorem slack_not_toric : (∀ v, IsPolytopeOf table21 v → ¬ IsToric (slackIdeal v)) ∧ ∀ v, IsPolytopeOf table22 v → ¬ IsToric (slackIdeal v) := by
  refine ⟨fun v hv hT => ?_, fun v hv hT => ?_⟩
  · obtain ⟨y, h, R⟩ := rational_realization hv.1 hv.2 (pattern (T := Tab) (nv := 21) (fs := F21) ![⟨2, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨0, by decide⟩]
      ![⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩] (by decide) (by decide)) hT
    exact not_rational (by decide +kernel) (by norm_num) y h R
  · obtain ⟨y, h, R⟩ := rational_realization hv.1 hv.2 (pattern (T := Tab22) (nv := 22) (fs := F22) ![⟨2, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨0, by decide⟩]
      ![⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩] (by decide) (by decide)) hT
    exact not_rational (by decide +kernel) (by norm_num) y h R

end CountingPolytopes.SlackIdealsNotToric

#print axioms CountingPolytopes.SlackIdealsNotToric.rational_realization
#print axioms CountingPolytopes.SlackIdealsNotToric.slack_not_toric
