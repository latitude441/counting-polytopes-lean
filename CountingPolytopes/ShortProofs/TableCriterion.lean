/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.AlgebraicReal.Main
public import Library.DimSix.Main
public import Library.OneField.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Definition 7.1 and Lemma 7.2 of "Projective uniqueness and the number of convex polytopes": incidence tables, and the polytope of a separating and rigid table

=== HAND PROOF
Printed: Lemma 7.2. Let 𝒯 be separating and rigid, and let it have a realization in ℝ^(d+1), where d ≥ 1. Then there is a projectively unique d-polytope with exactly as many vertices as 𝒯.

1. The polytope. Let (x, h) be a realization, and let H be the sum of all forms h_f. The vectors x_v span a space of dimension d + 1 ≥ 2, so there are at least two vertices. Since the table is separating, each vertex is off some row. So H > 0 at each x_v. We scale the x_v so that H(x_v) = 1. Then they are points of the affine space {H = 1} of dimension d, and they span it. Let P be their convex hull. For a vertex v, the sum of the forms h_f over the rows f that v is on is 0 at x_v. It is positive at x_w for each w ≠ v, because the table is separating. So the points x_v are different, and they are the vertices of P.

2. Uniqueness. Let an isomorphism from the face lattice of P to the face lattice of a polytope Q be given, and let x'_v be the vertex vectors of Q. For each row f, the vertices of P on f are the vertices of a face of P, possibly the empty face, because h_f ≥ 0 on P. The corresponding face of Q has a supporting form h'_f, which is 0 at its vertices and positive at all other vertices of Q. The vectors x'_v span ℝ^(d+1), because Q has dimension d. So (x', h') is a realization of 𝒯. Since 𝒯 is rigid, a linear bijection takes the x_v to positive multiples of the x'_v. So P is projectively unique.

3. In Lean, a linear bijection Θ from ℝ × ℝ^d to ℝ^(d+1) with H(Θ(t, u)) = t is the chart of the space {H = 1} (`chart`), and x_v = H(x_v) Θ(1, p_v) for the points p_v of P. Step 1 is `off_row`, `hpoly` and a library lemma. Step 2 is in `criterion_named`.

=== STATEMENTS
* IncidenceTable, Realization, Separating, Rigid : the printed Definition 7.1. V is the set of the vertices, F is the index set of the rows, and T f is the set of the vertices on the row f. A realization is a family x of vectors of ℝ^(d+1) and a family h of linear forms such that the x_v span the space, h_f(x_v) = 0 if v is on f, and h_f(x_v) > 0 if v is off f.
* lem_criterion : the printed Lemma 7.2. The polytope is a list of points of ℝ^d with the index set {0, ..., N - 1}, where N is the number of the vertices of T.
  Reader verdict: the same as the printed Lemma 7.2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* criterion_named : the same with more information. The vertices of the polytope have the vertices of the table as names, and the polytope is an affine chart of the given realization: x_v = a_v Θ(1, p_v) with a_v > 0.
  Reader verdict: stronger than the printed Lemma 7.2: the given realization itself gives the polytope.
Differences between the statement and the paper: (1) The finite list of rows is a family with a finite index set. Two rows can be equal, as in a list. (2) "A projectively unique d-polytope with N vertices" is written with the two definitions that all statements of this folder use: `PU6.IsPolytope v` says that the points span ℝ^d affinely and are in convex position, so they are different and they are the vertices of their convex hull; `PU6.ProjectivelyUnique v` says that each isomorphism from the face lattice to that of another polytope in ℝ^d comes from a linear bijection of ℝ × ℝ^d with positive factors.
-/

open Module

namespace Short.Table

/-- An incidence table: `V` is the set of the vertices, `F` is the index set of the rows, and `T f` is the set of the vertices on the row `f`. -/
abbrev IncidenceTable (V F : Type) := F → Set V

section
variable {V F : Type}

/-- A realization of the table `T` in `ℝ^(d+1)`: a vector `x v` for each vertex and a linear form `h f` for each row. The vectors span the space,
`h f (x v) = 0` if `v` is on `f`, and `h f (x v) > 0` if `v` is off `f`. -/
structure Realization (T : IncidenceTable V F) (d : ℕ) (x : V → Fin (d + 1) → ℝ) (h : F → Dual ℝ (Fin (d + 1) → ℝ)) : Prop where
  span : Submodule.span ℝ (Set.range x) = ⊤
  zero : ∀ f v, v ∈ T f → h f (x v) = 0
  pos : ∀ f v, v ∉ T f → 0 < h f (x v)

/-- For each two different vertices `v`, `w` there is a row that `v` is on and `w` is off. -/
def Separating (T : IncidenceTable V F) : Prop := ∀ v w, v ≠ w → ∃ f, v ∈ T f ∧ w ∉ T f

/-- For each two realizations in `ℝ^(d+1)` there are a linear bijection `g` and numbers `c v > 0` with `x' v = c v • g (x v)`. -/
def Rigid (T : IncidenceTable V F) (d : ℕ) : Prop :=
  ∀ (x : V → Fin (d + 1) → ℝ) (h : F → Dual ℝ (Fin (d + 1) → ℝ)) (x' : V → Fin (d + 1) → ℝ) (h' : F → Dual ℝ (Fin (d + 1) → ℝ)),
    Realization T d x h → Realization T d x' h' →
      ∃ (g : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (c : V → ℝ), ∀ v, 0 < c v ∧ x' v = c v • g (x v)

/-- each vertex is off some row -/
theorem off_row {T : IncidenceTable V F} {d : ℕ} (hd : 1 ≤ d) (hs : Separating T) {x : V → Fin (d + 1) → ℝ} {h : F → Dual ℝ (Fin (d + 1) → ℝ)}
    (R : Realization T d x h) (v : V) : ∃ f, v ∉ T f := by
  by_contra hn
  push Not at hn
  have h1 : ∀ w, w = v := fun w => by
    by_contra hw
    obtain ⟨f, _, h2⟩ := hs w v hw
    exact h2 (hn f)
  have h2 : Set.range x ⊆ {x v} := by rintro _ ⟨w, rfl⟩; rw [h1 w]; rfl
  have h3 := finrank_span_le_card (R := ℝ) ({x v} : Set (Fin (d + 1) → ℝ))
  have h4 : Submodule.span ℝ ({x v} : Set (Fin (d + 1) → ℝ)) = ⊤ := top_le_iff.mp (R.span ▸ Submodule.span_mono h2)
  rw [h4, finrank_top, finrank_fin_fun] at h3
  simp at h3
  omega

/-- the vectors of a realization of a separating table are the vertex vectors of a polytope -/
theorem hpoly [Finite F] {T : IncidenceTable V F} {d : ℕ} (hd : 1 ≤ d) (hs : Separating T) {x : V → Fin (d + 1) → ℝ} {h : F → Dual ℝ (Fin (d + 1) → ℝ)}
    (R : Realization T d x h) : PU6.HPoly x := by
  classical
  have := Fintype.ofFinite F
  have h0 : ∀ f v, 0 ≤ h f (x v) := fun f v => by
    by_cases hv : v ∈ T f
    · exact (R.zero f v hv).ge
    · exact (R.pos f v hv).le
  refine ⟨R.span, ⟨∑ f, h f, fun v => ?_⟩, fun v => ⟨∑ f ∈ Finset.univ.filter (fun f => v ∈ T f), h f, ?_, fun w hw => ?_⟩⟩
  · obtain ⟨f, hf⟩ := off_row hd hs R v
    rw [LinearMap.sum_apply]
    exact Finset.sum_pos' (fun f _ => h0 f v) ⟨f, Finset.mem_univ f, R.pos f v hf⟩
  · rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun f hf => R.zero f v (Finset.mem_filter.mp hf).2
  · obtain ⟨f, h1, h2⟩ := hs v w (Ne.symm hw)
    rw [LinearMap.sum_apply]
    exact Finset.sum_pos' (fun f _ => h0 f w) ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, h1⟩, R.pos f w h2⟩

/-- a linear form that is not zero is the first coordinate of a chart -/
theorem chart {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {d : ℕ} (hd : finrank ℝ E = d + 1) {l : Dual ℝ E} {e : E} (he : l e = 1) :
    ∃ Θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] E, ∀ p, l (Θ p) = p.1 := by
  have hs : Function.Surjective l := fun t => ⟨t • e, by rw [map_smul, he, smul_eq_mul, mul_one]⟩
  have hk := LinearMap.finrank_range_add_finrank_ker l
  rw [LinearMap.range_eq_top.2 hs, finrank_top, finrank_self, hd] at hk
  let φ : LinearMap.ker l ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fin_fun]; omega)
  let Ψ : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] E := (LinearMap.toSpanSingleton ℝ E e).coprod ((LinearMap.ker l).subtype.comp φ.symm.toLinearMap)
  have hΨ : ∀ t u, Ψ (t, u) = t • e + (φ.symm u : E) := fun t u => by simp [Ψ]
  have hl : ∀ t u, l (Ψ (t, u)) = t := fun t u => by
    rw [hΨ, map_add, map_smul, he, LinearMap.mem_ker.1 (φ.symm u).2]; simp
  have inj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨t, u⟩ h
    have ht : t = 0 := by rw [← hl t u, h, map_zero]
    rw [hΨ, ht, zero_smul, zero_add] at h
    have h2 : φ.symm u = 0 := Subtype.ext h
    rw [LinearEquiv.map_eq_zero_iff] at h2
    rw [ht, h2]; rfl
  have hfr : finrank ℝ (ℝ × (Fin d → ℝ)) = finrank ℝ E := by
    rw [hd, finrank_prod, finrank_self, finrank_fin_fun]; omega
  exact ⟨LinearEquiv.ofBijective Ψ ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 inj⟩, fun p => hl p.1 p.2⟩

/-- an affine function as a linear form -/
def form {d : ℕ} (b : ℝ) (a : Fin d → ℝ) : Dual ℝ (ℝ × (Fin d → ℝ)) := b • LinearMap.fst ℝ ℝ (Fin d → ℝ) + (∑ k, a k • LinearMap.proj k).comp (LinearMap.snd ℝ ℝ (Fin d → ℝ))

theorem form_apply {d : ℕ} (b : ℝ) (a u : Fin d → ℝ) : form b a (1, u) = b + ∑ k, a k * u k := by simp [form]

/-- **Lemma 7.2, with the vertices of the table as names.** A separating and rigid table with a realization in `ℝ^(d+1)`, `d ≥ 1`, gives a projectively unique `d`-polytope whose
vertices have the vertices of the table as names. The polytope is an affine chart of the given realization. -/
theorem criterion_named [Finite V] [Finite F] (T : IncidenceTable V F) {d : ℕ} (hd : 1 ≤ d) (hs : Separating T) (hr : Rigid T d)
    {x : V → Fin (d + 1) → ℝ} {h : F → Dual ℝ (Fin (d + 1) → ℝ)} (R : Realization T d x h) :
    ∃ (v : V → Fin d → ℝ) (Θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (a : V → ℝ), (∀ i, 0 < a i ∧ x i = a i • Θ (1, v i)) ∧
      PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v := by
  have := Fintype.ofFinite V
  have hP := hpoly hd hs R
  obtain ⟨l, hl⟩ := hP.pos
  obtain ⟨i0⟩ : Nonempty V := by
    by_contra hn
    have := not_nonempty_iff.mp hn
    have h1 := R.span
    rw [Set.range_eq_empty, Submodule.span_empty] at h1
    have h2 : finrank ℝ (⊤ : Submodule ℝ (Fin (d + 1) → ℝ)) = 0 := by rw [← h1]; exact finrank_bot ℝ _
    rw [finrank_top, finrank_fin_fun] at h2; omega
  obtain ⟨Θ, hΘ⟩ := chart (E := Fin (d + 1) → ℝ) (d := d) (finrank_fin_fun ℝ) (l := l) (e := (l (x i0))⁻¹ • x i0)
    (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hl i0).ne'])
  obtain ⟨v, hxv⟩ : ∃ v : V → Fin d → ℝ, ∀ i, x i = l (x i) • Θ (1, v i) := by
    refine ⟨fun i => (l (x i))⁻¹ • (Θ.symm (x i)).2, fun i => ?_⟩
    have e : ((1, (l (x i))⁻¹ • (Θ.symm (x i)).2) : ℝ × (Fin d → ℝ)) = (l (x i))⁻¹ • Θ.symm (x i) := by
      refine Prod.ext ?_ rfl
      show (1 : ℝ) = (l (x i))⁻¹ * (Θ.symm (x i)).1
      rw [← hΘ, LinearEquiv.apply_symm_apply, inv_mul_cancel₀ (hl i).ne']
    rw [e, map_smul, LinearEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ (hl i).ne', one_smul]
  refine ⟨v, Θ, fun i => l (x i), fun i => ⟨hl i, hxv i⟩, PT4.Irr.poly_of_chart Θ x hP v _ hl hxv, ?_⟩
  intro κ _ w hw σ hσ
  -- the row `f` is a face of the polytope, so the corresponding set of vertices of `w` has a supporting form
  have hrow : ∀ f, ∃ H : Dual ℝ (ℝ × (Fin d → ℝ)), (∀ i ∈ T f, H (1, w (σ i)) = 0) ∧ ∀ i, i ∉ T f → 0 < H (1, w (σ i)) := by
    intro f
    have hval : ∀ i, h f (x i) = l (x i) * (h f (Θ (1, 0)) + ∑ k, h f (Θ (0, Pi.single k 1)) * v i k) := by
      intro i
      conv_lhs => rw [hxv i]
      rw [map_smul, smul_eq_mul]
      have := PU6.dual_coord ((h f).comp Θ.toLinearMap) 1 (v i)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, one_mul] at this
      rw [this]
    have hface : PU6.IsFace v (T f) := by
      refine ⟨h f (Θ (1, 0)), fun k => h f (Θ (0, Pi.single k 1)), fun i => ?_, ?_⟩
      · by_cases hi : i ∈ T f
        · have h1 := R.zero f i hi
          rw [hval i] at h1
          exact ((mul_eq_zero.mp h1).resolve_left (hl i).ne').ge
        · have h1 := R.pos f i hi
          rw [hval i] at h1
          exact ((mul_pos_iff_of_pos_left (hl i)).mp h1).le
      · ext i
        constructor
        · intro hi
          have h1 := R.zero f i hi
          rw [hval i] at h1
          exact (mul_eq_zero.mp h1).resolve_left (hl i).ne'
        · intro hi
          by_contra hn
          have h1 := R.pos f i hn
          rw [hval i, show h f (Θ (1, 0)) + ∑ k, h f (Θ (0, Pi.single k 1)) * v i k = 0 from hi, mul_zero] at h1
          exact lt_irrefl _ h1
    obtain ⟨b, a, h1, h2⟩ := PT4.Face.form_of_face ((hσ _).1 hface)
    refine ⟨form b a, fun i hi => ?_, fun i hi => ?_⟩
    · rw [form_apply]; exact h1 _ ⟨i, hi, rfl⟩
    · rw [form_apply]; exact h2 _ (by rintro ⟨j, hj, e⟩; exact hi (σ.injective e ▸ hj))
  choose H h0 h1 using hrow
  -- so `w` gives a second realization of the table
  have R' : Realization T d (fun i => Θ (1, w (σ i))) (fun f => (H f).comp Θ.symm.toLinearMap) := by
    refine ⟨?_, fun f i hi => ?_, fun f i hi => ?_⟩
    · have e : Set.range (fun i => Θ (1, w (σ i))) = Θ.toLinearMap '' Set.range (fun j => ((1, w j) : ℝ × (Fin d → ℝ))) := by
        ext y; constructor
        · rintro ⟨i, rfl⟩; exact ⟨_, ⟨σ i, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨σ.symm j, by simp⟩
      rw [e, Submodule.span_image, PT4.Face.hat_span hw.1, Submodule.map_top, LinearEquiv.range]
    · simpa using h0 f i hi
    · simpa using h1 f i hi
  obtain ⟨g, c, hg⟩ := hr _ _ _ _ R R'
  refine ⟨(Θ.trans g).trans Θ.symm, fun i => (c i * l (x i))⁻¹, fun i => ⟨inv_pos.mpr (mul_pos (hg i).1 (hl i)), ?_⟩⟩
  rw [eq_inv_smul_iff₀ (mul_pos (hg i).1 (hl i)).ne']
  apply Θ.injective
  have h2 := (hg i).2
  rw [hxv i, map_smul, smul_smul] at h2
  rw [map_smul]
  simpa using h2.symm

/-- the names of the vertices of a polytope can be changed -/
theorem rename {ι κ : Type} (e : κ ≃ ι) {d : ℕ} {v : ι → Fin d → ℝ} (hv : PU6.IsPolytope v) (hu : PU6.ProjectivelyUnique v) :
    PU6.IsPolytope (v ∘ e) ∧ PU6.ProjectivelyUnique (v ∘ e) := by
  refine ⟨⟨by rw [e.surjective.range_comp]; exact hv.1, hv.2.comp_embedding e.toEmbedding⟩, fun μ _ w hw σ hσ => ?_⟩
  have h1 : PU6.IsCombIso v w (e.symm.trans σ) := by
    intro Z
    have h2 : PU6.IsFace (v ∘ e) (e ⁻¹' Z) ↔ PU6.IsFace v Z := by
      constructor
      · rintro ⟨b, a, h3, h4⟩
        refine ⟨b, a, fun i => by simpa using h3 (e.symm i), ?_⟩
        ext i
        have := Set.ext_iff.mp h4 (e.symm i)
        simpa using this
      · rintro ⟨b, a, h3, h4⟩
        exact ⟨b, a, fun i => h3 (e i), by rw [h4]; rfl⟩
    rw [← h2, hσ]
    have h5 : σ '' (e ⁻¹' Z) = (e.symm.trans σ) '' Z := by
      rw [← e.image_symm_eq_preimage, ← Set.image_comp]; rfl
    rw [h5]
  obtain ⟨g, k, hg⟩ := hu μ w hw _ h1
  exact ⟨g, k ∘ e, fun i => by simpa using hg (e i)⟩

/-- **Lemma 7.2.** Let the table `T` be separating and rigid, and let it have a realization in `ℝ^(d+1)`, where `d ≥ 1`. Then there is a projectively unique `d`-polytope with exactly
as many vertices as `T`. -/
theorem lem_criterion [Finite V] [Finite F] (T : IncidenceTable V F) {d : ℕ} (hd : 1 ≤ d) (hs : Separating T) (hr : Rigid T d)
    (hx : ∃ x h, Realization T d x h) : ∃ v : Fin (Nat.card V) → Fin d → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v := by
  obtain ⟨x, h, R⟩ := hx
  obtain ⟨v, _, _, _, h1, h2⟩ := criterion_named T hd hs hr R
  exact ⟨v ∘ (Finite.equivFin V).symm, rename _ h1 h2⟩

end

end Short.Table
