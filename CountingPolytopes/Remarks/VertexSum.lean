/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.SimplicialBase
public import CountingPolytopes.Remarks.SimplexExcess

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 7 of "Projective uniqueness and the number of convex polytopes": the vertex sum of two projectively unique polytopes is projectively unique

SOURCE. Section 7, "The excess": the definition of the vertex sum and the sentence on it. The paper cites P. McMullen, Constructions for projectively unique polytopes, Discrete Math. 14 (1976), 347-358, Theorem 5.2. Here the theorem is proved; it is not a hypothesis.

=== HAND PROOF
A polytope in `ℝ^d` with the vertices `v_i` is given by the vectors `(1, v_i)`. A face is the set of the names at which a linear form that is nonnegative on all vectors is 0 (`Fc`).
1. Faces of a face (`fc_sub`). Let `T` be a face, with the form `L`. If a form `k` is nonnegative on `T`, then `k + M L` with a large `M` is nonnegative on all vectors, it is positive outside `T`, and it is equal to `k` on `T`. So the faces of the family `T` are the faces of
the whole family that are contained in `T`.
2. Dimension (`facet_step`, `rank_face`, `rank_le`). (a) Let `Z` be a nonempty face, and let `Z'` be a proper subface with the largest number of names. Then `dim Z ≤ dim Z' + 1`, where `dim` is the dimension of the span. If not, take a name `j` in `Z` but not in `Z'`. There is a form `g`
that is 0 on `Z'` and at `j` and negative at some name of `Z`. Let `H ≥ 0` have the zero set `Z'`. Let `t` be the least number at which `H + t g` gets a new zero in `Z`. By 1 the zeros of `H + t g` in `Z` are a face. It contains `Z'` and one more name, and it does not contain `j`. This
contradicts the choice of `Z'`. (b) Let each face of `x` be a face of `y`. Then `dim x(Z) ≤ dim y(Z)` for each face `Z` of `x`, by induction on the number of names: for `Z'` as in (a), `dim x(Z) ≤ dim x(Z') + 1 ≤ dim y(Z') + 1 ≤ dim y(Z)`. The last step is true because a form is 0 on `y(Z')`
but not on `y(Z)`. (c) So two families with the same faces have the same dimension.
3. A face of a realization (`part`). Let `s'` have the same faces as `s`, and let the face `T` of `s` be a copy of a projectively unique family `u`. By 1 the vectors `s'` with the names `T` have the same faces as `u`, and by 2 they span a space of the same dimension. So they are the
images of the vectors `u` under a linear map, up to positive factors.
4. The vertex sum (`Glue`). Let `α` and `β` be the two copy maps on vectors, with the common vector `α x₀ = β y₀`. The two images span the space, and they meet only in the line of the common vector. So linear maps `φ` and `ψ` on the two spaces with `φ x₀ = ψ y₀` have one common extension
(`Glue.ext`). (a) Each listed vector is a vertex (`Glue.hpoly`): take a form of the one polytope that is 0 at the vertex and positive at the others, and a form of the other polytope that is a positive multiple of a positive form, or, at the common vertex, a form of the same kind. (b) Each
copy is a face (`F1`, `F2` in `Glue.hu`): take the form 0 on this copy, and on the other copy a form that is 0 only at the common vertex. (c) Let `s'` be a realization of the vertex sum. By 3 there are linear maps `g`, `g'` and positive factors with `s'_i = k_i g(x_i)` and
`s'_j = k'_j g'(y_j)`. At the common vertex, `k_0 g(x₀) = k'_0 g'(y₀)`. So `k_0 g` and `k'_0 g'` have a common extension `Φ`, and `Φ` maps each vector of the vertex sum to a positive multiple of the vector of `s'`. The vectors `s'` span, and the dimensions are equal, so `Φ` is a bijection
(`Glue.hu`).
5. Points and vectors (`hu_of_pu`, `pu_of_hu`, `lift`, `IsVertexSum.glue`). An affine map `A` gives the linear map `(t, x) ↦ (t, A₀ x + t A(0))`. If `A₀ a = B₀ b`, then `A(v₀ + a) = B(w₀ + b)` is in both images, so it is the common point, and `A₀ a = 0`. So the images of the two linear
maps meet only in the line of the common vector. By dimension they span if `n = d + e`.
6. Dimension and excess (`IsVertexSum.dim`, `vertex_sum`). The differences of the listed points span `im A₀ + im B₀`, and by 5 this sum is direct: the dimension is `d + e`. The number of vertices is `(d + 1 + e₁) + (e + 1 + e₂) - 1 = (d + e) + 1 + (e₁ + e₂)`.

=== FIDELITY
Printed text: "We call the number e=N-d-1 the excess of a d-polytope with N vertices. [...] The vertex sum of P and Q at a vertex of P and a vertex of Q is the convex hull of copies of P and Q whose affine spans meet in exactly one point, and this point is the chosen vertex of both copies.
If P and Q are projectively unique, then so is their vertex sum [McM, Theorem 5.2]; its dimension is the sum of the two dimensions, and its excess is the sum of the two excesses."
Lean: `IsVertexSum v w i₀ j₀ A B u` is the printed definition. A copy is the image under an injective affine map `A` or `B`, so it can also be an affine image that is not congruent. As `P` and `Q` are full-dimensional in `ℝ^d` and `ℝ^e`, the affine span of a copy is the image of the map. The family `u`
lists the vertices of the two copies, the common one once; `IsVertexSum.hull` says that its convex hull is the convex hull of the two copies. `vertex_sum`: (1) each vertex sum in `ℝ^(d+e)` is a polytope with exactly these vertices, and it is projectively unique; (2) a vertex sum exists for each choice
of the two vertices; (3) in each `ℝ^n` its dimension is `d + e`; (4) its excess is `e₁ + e₂`. `IsPolytope` and `ProjectivelyUnique` are the notions of the main theorems: each isomorphism of the face lattices onto a polytope in the same `ℝ^(d+e)` comes from a projective transformation. By 2 (c) above a polytope with
the same face lattice always has the same dimension, so this is the printed notion. `excess_add` is the same statement for `SimplexExcess.HasExcess`. There is no hypothesis beyond the printed ones, and no theorem is cited.
Reader verdicts:
- `CountingPolytopes.VertexSum.vertex_sum`: SAME, Section 7, vertex sum: For every choice of the two vertices the vertex sum is projectively unique, has the dimension d+e and the excess e1+e2, and a vertex sum exists. This is all of the printed sentence.
- `CountingPolytopes.VertexSum.IsVertexSum.hull`: SAME, Section 7, vertex sum: The vertex sum is the convex hull of the two copies, as in the printed definition. The clause that the affine spans meet in one point is in the definition `IsVertexSum`.
- `CountingPolytopes.VertexSum.excess_add`: WEAKER, Section 7, vertex sum: There is a projectively unique polytope with the added dimension and the added excess. Missing: that it is the vertex sum of P and Q; `VertexSum.vertex_sum` gives this.
A separate AI reader read the Lean statements and their definitions alone, without the printed text and the proofs, and then compared them with the printed text.
-/

open Module
open PU6 (HPoly IsPolytope ProjectivelyUnique IsFace IsCombIso)

namespace CountingPolytopes.VertexSum

/-! ## 1. Faces of families of vectors -/

section faces
variable {K T : Type} {E F G U : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G] [AddCommGroup U] [Module ℝ U]

/-- `Z` is a face of the family `x`: the set of the names where a form that is nonnegative on `x` is 0 -/
def Fc (x : K → E) (Z : Set K) : Prop := ∃ H : Dual ℝ E, (∀ i, 0 ≤ H (x i)) ∧ Z = {i | H (x i) = 0}

theorem fc_univ (x : K → E) : Fc x Set.univ := ⟨0, fun _ => le_refl _, by ext; simp⟩

/-- the faces of a face `j(T)` are the faces that it contains -/
theorem fc_sub [Finite K] {s : K → E} {j : T → K} (hj : Function.Injective j) (hT : Fc s (Set.range j)) (Z : Set T) : Fc (fun t => s (j t)) Z ↔ Fc s (j '' Z) := by
  constructor
  · rintro ⟨k, k0, rfl⟩
    obtain ⟨L, L0, hL⟩ := hT
    obtain ⟨M, hM⟩ := Finite.exists_le fun i => -k (s i) / L (s i)
    have inr : ∀ t, L (s (j t)) = 0 := fun t => by
      have : j t ∈ Set.range j := ⟨t, rfl⟩
      rw [hL] at this; exact this
    have out : ∀ i, i ∉ Set.range j → 0 < (k + (M + 1) • L) (s i) := fun i hi => by
      have p : 0 < L (s i) := lt_of_le_of_ne (L0 i) fun e => hi (by rw [hL]; exact e.symm)
      have := (div_le_iff₀ p).1 (hM i)
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; linarith
    have ins : ∀ t, (k + (M + 1) • L) (s (j t)) = k (s (j t)) := fun t => by simp [inr t]
    refine ⟨k + (M + 1) • L, fun i => ?_, ?_⟩
    · by_cases hi : i ∈ Set.range j
      · obtain ⟨t, rfl⟩ := hi; rw [ins]; exact k0 t
      · exact (out i hi).le
    · ext i
      constructor
      · rintro ⟨t, ht, rfl⟩; exact (ins t).trans ht
      · intro h
        by_cases hi : i ∈ Set.range j
        · obtain ⟨t, rfl⟩ := hi; exact ⟨t, (ins t).symm.trans h, rfl⟩
        · exact absurd h (out i hi).ne'
  · rintro ⟨H, H0, h⟩
    refine ⟨H, fun t => H0 _, ?_⟩
    ext t
    have := Set.ext_iff.1 h (j t)
    rwa [hj.mem_set_image] at this

theorem fc_inj {u : T → U} {γ : U →ₗ[ℝ] G} (hγ : Function.Injective γ) (Z : Set T) : Fc (fun t => γ (u t)) Z ↔ Fc u Z := by
  constructor
  · rintro ⟨H, h1, h2⟩; exact ⟨H ∘ₗ γ, h1, h2⟩
  · rintro ⟨H, h1, h2⟩
    obtain ⟨ρ, hρ⟩ := LinearMap.exists_leftInverse_of_injective γ (LinearMap.ker_eq_bot.2 hγ)
    have e : ∀ v, ρ (γ v) = v := fun v => LinearMap.congr_fun hρ v
    exact ⟨H ∘ₗ ρ, fun t => by simpa [e] using h1 t, by rw [h2]; ext t; simp [e]⟩

theorem zero_of_span {S : Set E} {H : Dual ℝ E} (h : ∀ v ∈ S, H v = 0) {v : E} (hv : v ∈ Submodule.span ℝ S) : H v = 0 :=
  (Submodule.span_le.2 (show S ⊆ LinearMap.ker H from fun v hv => h v hv)) hv

theorem line_le (v : E) : finrank ℝ (Submodule.span ℝ {v}) ≤ 1 := (finrank_span_le_card ({v} : Set E)).trans (by simp)

/-- **The step to a facet.** A nonempty face `Z` of a family in an open half-space has a proper subface `Z'` whose vectors span a space of dimension at least `dim Z - 1`. -/
theorem facet_step [Finite K] [FiniteDimensional ℝ E] {x : K → E} (px : ∃ l : Dual ℝ E, ∀ i, 0 < l (x i)) {Z : Set K} (hZ : Fc x Z) (hne : Z.Nonempty) :
    ∃ Z', Fc x Z' ∧ Z' ⊂ Z ∧ finrank ℝ (Submodule.span ℝ (x '' Z)) ≤ finrank ℝ (Submodule.span ℝ (x '' Z')) + 1 := by
  obtain ⟨l, hl⟩ := px
  have f0 : Fc x (∅ : Set K) := ⟨l, fun i => (hl i).le, by ext i; simp [(hl i).ne']⟩
  obtain ⟨Z', ⟨h1, h2⟩, hmax⟩ := Set.exists_max_image {W : Set K | Fc x W ∧ W ⊂ Z} Set.ncard (Set.toFinite _) ⟨∅, f0, Set.empty_ssubset.2 hne⟩
  refine ⟨Z', h1, h2, ?_⟩
  by_contra hr
  obtain ⟨j, jZ, jZ'⟩ := Set.exists_of_ssubset h2
  have h1' := h1
  obtain ⟨H, H0, hH⟩ := h1
  have HZ : ∀ i, i ∈ Z' ↔ H (x i) = 0 := fun i => by rw [hH]; rfl
  -- a form that is 0 on `Z'` and at `j`, but not on `Z`
  have hU : ¬ Submodule.span ℝ (x '' Z) ≤ Submodule.span ℝ (x '' Z') ⊔ Submodule.span ℝ {x j} := fun hle => by
    have a := Submodule.finrank_mono hle
    have b := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span ℝ (x '' Z')) (Submodule.span ℝ {x j})
    have c := line_le (x j)
    omega
  obtain ⟨m, mZ, hm⟩ : ∃ m ∈ Z, x m ∉ Submodule.span ℝ (x '' Z') ⊔ Submodule.span ℝ {x j} := by
    by_contra hc
    push Not at hc
    exact hU (Submodule.span_le.2 (by rintro _ ⟨i, hi, rfl⟩; exact hc i hi))
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hm inferInstance
  have fz : ∀ v ∈ Submodule.span ℝ (x '' Z') ⊔ Submodule.span ℝ {x j}, f v = 0 := fun v hv => by
    have : f v ∈ (Submodule.span ℝ (x '' Z') ⊔ Submodule.span ℝ {x j}).map f := ⟨v, hv, rfl⟩
    rwa [f2, Submodule.mem_bot] at this
  obtain ⟨g, hg⟩ : ∃ g : Dual ℝ E, g = -(f (x m)) • f := ⟨_, rfl⟩
  have g1 : g (x m) < 0 := by rw [hg, LinearMap.smul_apply, smul_eq_mul]; have := mul_self_pos.2 f1; linarith
  have gz : ∀ i ∈ Z', g (x i) = 0 := fun i hi => by
    rw [hg, LinearMap.smul_apply, fz _ (Submodule.mem_sup_left (Submodule.subset_span ⟨i, hi, rfl⟩)), smul_zero]
  have gj : g (x j) = 0 := by rw [hg, LinearMap.smul_apply, fz _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)), smul_zero]
  -- move from `H` in the direction `g` to the first new zero in `Z`
  obtain ⟨i0, ⟨i0Z, i0n⟩, hmin⟩ := Set.exists_min_image {i | i ∈ Z ∧ g (x i) < 0} (fun i => H (x i) / -g (x i)) (Set.toFinite _) ⟨m, mZ, g1⟩
  obtain ⟨t, ht⟩ : ∃ t, t = H (x i0) / -g (x i0) := ⟨_, rfl⟩
  have t0 : 0 ≤ t := ht ▸ div_nonneg (H0 _) (by linarith)
  have P0 : ∀ i ∈ Z, 0 ≤ (H + t • g) (x i) := fun i hi => by
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rcases lt_or_ge (g (x i)) 0 with c | c
    · have := hmin i ⟨hi, c⟩
      simp only [← ht] at this
      rw [le_div_iff₀ (by linarith)] at this
      linarith
    · have := mul_nonneg t0 c; linarith [H0 i]
  have Pi0 : (H + t • g) (x i0) = 0 := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ht, div_mul_eq_mul_div, div_neg, mul_div_cancel_right₀ _ i0n.ne]; ring
  have fW : Fc x ((Subtype.val : Z → K) '' {i | (H + t • g) (x i) = 0}) :=
    (fc_sub Subtype.val_injective (by rw [Subtype.range_coe]; exact hZ) _).1 ⟨H + t • g, fun i => P0 i i.2, rfl⟩
  have sub : (Subtype.val : Z → K) '' {i | (H + t • g) (x i) = 0} ⊂ Z := by
    refine ⟨by rintro _ ⟨i, -, rfl⟩; exact i.2, fun hc => ?_⟩
    obtain ⟨i, hi, e⟩ := hc jZ
    have hi' : (H + t • g) (x i) = 0 := hi
    rw [e, LinearMap.add_apply, LinearMap.smul_apply, gj, smul_zero, add_zero] at hi'
    exact jZ' ((HZ j).2 hi')
  have big : Z' ⊂ (Subtype.val : Z → K) '' {i | (H + t • g) (x i) = 0} := by
    refine ⟨fun i hi => ⟨⟨i, h2.1 hi⟩, ?_, rfl⟩, fun hc => ?_⟩
    · show (H + t • g) (x i) = 0
      rw [LinearMap.add_apply, LinearMap.smul_apply, gz i hi, (HZ i).1 hi, smul_zero, add_zero]
    · have := hc ⟨⟨i0, i0Z⟩, Pi0, rfl⟩
      exact i0n.ne (gz i0 this)
  exact absurd (hmax _ ⟨fW, sub⟩) (not_le.2 (Set.ncard_lt_ncard big (Set.toFinite _)))

theorem rank_face [Finite K] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {x : K → E} {y : K → F} (px : ∃ l : Dual ℝ E, ∀ i, 0 < l (x i)) (h : ∀ Z, Fc x Z → Fc y Z) :
    ∀ (n : ℕ) (Z : Set K), Z.ncard = n → Fc x Z → finrank ℝ (Submodule.span ℝ (x '' Z)) ≤ finrank ℝ (Submodule.span ℝ (y '' Z)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Z hn hZ
    rcases Z.eq_empty_or_nonempty with h0 | hne
    · have e : Submodule.span ℝ (x '' Z) = ⊥ := by rw [h0, Set.image_empty, Submodule.span_empty]
      rw [e, finrank_bot]; exact Nat.zero_le _
    · obtain ⟨Z', f1, f2, f3⟩ := facet_step px hZ hne
      have a := ih Z'.ncard (hn ▸ Set.ncard_lt_ncard f2 (Set.toFinite _)) Z' rfl f1
      obtain ⟨j, jZ, jZ'⟩ := Set.exists_of_ssubset f2
      obtain ⟨L, L0, hL⟩ := h Z' f1
      have b : Submodule.span ℝ (y '' Z') < Submodule.span ℝ (y '' Z) := by
        refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono f2.1)) fun e => jZ' ?_
        have m : y j ∈ Submodule.span ℝ (y '' Z') := e ▸ Submodule.subset_span ⟨j, jZ, rfl⟩
        rw [hL]
        exact zero_of_span (by rintro _ ⟨i, hi, rfl⟩; rw [hL] at hi; exact hi) m
      have c := Submodule.finrank_lt_finrank_of_lt b
      omega

/-- if each face of `x` is a face of `y`, then the space of `x` has at most the dimension of the space of `y` -/
theorem rank_le [Finite K] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {x : K → E} {y : K → F} (hx : HPoly x) (h : ∀ Z, Fc x Z → Fc y Z) : finrank ℝ E ≤ finrank ℝ F := by
  have := rank_face hx.pos h _ Set.univ rfl (fc_univ x)
  rw [Set.image_univ, hx.span, finrank_top] at this
  exact this.trans (Submodule.finrank_le _)

end faces

/-! ## 2. Uniqueness for families of vectors -/

/-- the family `x` is unique: each family with the same faces, in a space of the same dimension, is the image under a linear bijection up to positive factors -/
def HU {K E : Type} [AddCommGroup E] [Module ℝ E] (x : K → E) : Prop :=
  ∀ (E' : Type) [AddCommGroup E'] [Module ℝ E'] [FiniteDimensional ℝ E'], finrank ℝ E' = finrank ℝ E → ∀ x' : K → E', HPoly x' → (∀ Z, Fc x Z ↔ Fc x' Z) →
    ∃ (g : E ≃ₗ[ℝ] E') (k : K → ℝ), ∀ i, 0 < k i ∧ x' i = k i • g (x i)

theorem fc_iff {K : Type} {d : ℕ} (v : K → Fin d → ℝ) (Z : Set K) : IsFace v Z ↔ Fc (fun i => ((1, v i) : ℝ × (Fin d → ℝ))) Z := PT4Fin.face_iff v Z

theorem hpoly_of {K : Type} [Finite K] {d : ℕ} {v : K → Fin d → ℝ} (h : IsPolytope v) : HPoly fun i => ((1, v i) : ℝ × (Fin d → ℝ)) :=
  ⟨PT4Fin.span_of_affine v h.1, ⟨LinearMap.fst ℝ _ _, fun _ => one_pos⟩, fun i => PT4Fin.vertex_form v h.2 i⟩

theorem of_hpoly {K : Type} [Fintype K] {d : ℕ} {v : K → Fin d → ℝ} (h : HPoly fun i => ((1, v i) : ℝ × (Fin d → ℝ))) : IsPolytope v := by
  refine ⟨PT4Fin.affine_of_span v h.span, PT4Fin.convexIndependent_of_faces v fun j => (fc_iff v _).2 ?_⟩
  obtain ⟨H, h1, h2⟩ := h.vert j
  refine ⟨H, fun i => ?_, ?_⟩
  · by_cases e : i = j
    · rw [e, h1]
    · exact (h2 i e).le
  · ext i
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun e => by rw [e, h1], fun e => by by_contra c; exact (h2 i c).ne' e⟩

theorem hu_of_pu {K : Type} [Fintype K] {d : ℕ} {v : K → Fin d → ℝ} (h : ProjectivelyUnique v) : HU fun i => ((1, v i) : ℝ × (Fin d → ℝ)) := by
  intro E' _ _ _ hd x' hx' hc
  have hd' : finrank ℝ E' = d + 1 := by rw [hd, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]; omega
  obtain ⟨w, Θ, t, ht, hw⟩ := Simplicial.affine_of hd' x' hx'
  obtain ⟨g, k, hg⟩ := h K w hw (Equiv.refl K) fun Z => by
    rw [Equiv.coe_refl, Set.image_id, Simplicial.face_iff ht, fc_iff]; exact hc Z
  refine ⟨g.trans Θ, fun i => t i / k i, fun i => ⟨div_pos (ht i).1 (hg i).1, ?_⟩⟩
  rw [LinearEquiv.trans_apply, (hg i).2, map_smul, smul_smul, div_mul_cancel₀ _ (hg i).1.ne', (ht i).2]; rfl

theorem pu_of_hu {K : Type} [Fintype K] {d : ℕ} {v : K → Fin d → ℝ} (h : HU fun i => ((1, v i) : ℝ × (Fin d → ℝ))) : ProjectivelyUnique v := by
  intro κ _ w hw σ hσ
  obtain ⟨g, k, hg⟩ := h (ℝ × (Fin d → ℝ)) rfl (fun i => (1, w (σ i))) (PU6.HPoly_equiv _ σ (hpoly_of hw)) fun Z => by
    rw [← fc_iff, hσ Z, fc_iff]
    exact (fc_sub (s := fun i => ((1, w i) : ℝ × (Fin d → ℝ))) σ.injective (by rw [σ.surjective.range_eq]; exact fc_univ _) Z).symm
  refine ⟨g, fun i => (k i)⁻¹, fun i => ⟨inv_pos.2 (hg i).1, ?_⟩⟩
  have := (hg i).2
  show g (1, v i) = (k i)⁻¹ • ((1, w (σ i)) : ℝ × (Fin d → ℝ))
  rw [this, smul_smul, inv_mul_cancel₀ (hg i).1.ne', one_smul]

/-- a linear map that takes the vectors `s` to positive multiples of the spanning vectors `s'`, in the same dimension, is a bijection -/
theorem of_fwd {K G G' : Type} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G] [AddCommGroup G'] [Module ℝ G'] [FiniteDimensional ℝ G'] (hd : finrank ℝ G' = finrank ℝ G)
    {s : K → G} {s' : K → G'} (hs : Submodule.span ℝ (Set.range s') = ⊤) (Φ : G →ₗ[ℝ] G') (q : K → ℝ) (h : ∀ i, 0 < q i ∧ s' i = q i • Φ (s i)) :
    ∃ (g : G ≃ₗ[ℝ] G') (k : K → ℝ), ∀ i, 0 < k i ∧ s' i = k i • g (s i) := by
  have sur : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨q i • s i, by rw [map_smul]; exact (h i).2.symm⟩
  exact ⟨LinearEquiv.ofBijective Φ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd.symm).2 sur, sur⟩, q, h⟩

/-- a linear map that is 0 on the kernel of a surjection factors through it -/
theorem factor {V G M : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup G] [Module ℝ G] [AddCommGroup M] [Module ℝ M] {π : V →ₗ[ℝ] G} (hπ : Function.Surjective π) (φ : V →ₗ[ℝ] M)
    (h : ∀ v, π v = 0 → φ v = 0) : ∃ k : G →ₗ[ℝ] M, ∀ v, k (π v) = φ v := by
  obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective π (LinearMap.range_eq_top.2 hπ)
  refine ⟨φ ∘ₗ r, fun v => ?_⟩
  have e : π (r (π v)) = π v := LinearMap.congr_fun hr (π v)
  have := h (r (π v) - v) (by rw [map_sub, e, sub_self])
  rw [map_sub, sub_eq_zero] at this
  exact this

/-- **A face of a realization is a realization of the face.** Let `s'` have the same faces as `s`, and let the vectors `s (e t)` of a face be the images of a unique family `u` under an injective linear map. Then the vectors `s' (e t)` are, up to
positive factors, the images of `u` under a linear map. -/
theorem part {K T G G' U : Type} [Finite K] [AddCommGroup G] [Module ℝ G] [AddCommGroup G'] [Module ℝ G'] [FiniteDimensional ℝ G'] [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {s : K → G} {s' : K → G'} (hc : ∀ Z, Fc s Z ↔ Fc s' Z) (hs' : HPoly s') {e : T → K} (he : Function.Injective e) (hT : Fc s (Set.range e))
    {u : T → U} (hu : HPoly u) (hU : HU u) {γ : U →ₗ[ℝ] G} (hγ : Function.Injective γ) (hsu : ∀ t, s (e t) = γ (u t)) :
    ∃ (g : U →ₗ[ℝ] G') (k : T → ℝ), ∀ t, 0 < k t ∧ s' (e t) = k t • g (u t) := by
  have : Finite T := Finite.of_injective e he
  let W := Submodule.span ℝ (Set.range fun t => s' (e t))
  let x' : T → W := fun t => ⟨s' (e t), Submodule.subset_span ⟨t, rfl⟩⟩
  have comb : ∀ Z, Fc u Z ↔ Fc x' Z := fun Z => by
    rw [← fc_inj hγ, ← fc_inj W.injective_subtype]
    have a : (fun t => γ (u t)) = fun t => s (e t) := funext fun t => (hsu t).symm
    rw [a]
    show Fc (fun t => s (e t)) Z ↔ Fc (fun t => s' (e t)) Z
    rw [fc_sub he hT, hc, fc_sub he ((hc _).1 hT)]
  have hx' : HPoly x' := by
    refine ⟨?_, ?_, fun t => ?_⟩
    · have := Submodule.span_span_coe_preimage (R := ℝ) (s := Set.range fun t => s' (e t))
      rw [← this]; congr 1
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨t, ht⟩; exact ⟨t, congrArg Subtype.val ht⟩
      · rintro ⟨t, ht⟩; exact ⟨t, Subtype.ext ht⟩
    · obtain ⟨l, hl⟩ := hs'.pos; exact ⟨l ∘ₗ W.subtype, fun t => hl _⟩
    · obtain ⟨H, h1, h2⟩ := hs'.vert (e t); exact ⟨H ∘ₗ W.subtype, h1, fun j hj => h2 _ fun c => hj (he c)⟩
  have hd : finrank ℝ W = finrank ℝ U := le_antisymm (rank_le hx' fun Z => (comb Z).2) (rank_le hu fun Z => (comb Z).1)
  obtain ⟨g, k, hg⟩ := hU W hd x' hx' comb
  exact ⟨W.subtype ∘ₗ g.toLinearMap, k, fun t => ⟨(hg t).1, congrArg Subtype.val (hg t).2⟩⟩

/-! ## 3. Two families with one common vector -/

section glue
variable {I J E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

/-- two injective copies of the spaces `E` and `F` that together span `G`, that meet in one line, and for which this line is the line of the common vector `α (x i₀) = β (y j₀)` -/
structure Glue (x : I → E) (y : J → F) (i0 : I) (j0 : J) (α : E →ₗ[ℝ] G) (β : F →ₗ[ℝ] G) : Prop where
  ia : Function.Injective α
  ib : Function.Injective β
  sup : LinearMap.range α ⊔ LinearMap.range β = ⊤
  pt : α (x i0) = β (y j0)
  cap : LinearMap.range α ⊓ LinearMap.range β ≤ Submodule.span ℝ {α (x i0)}

variable {x : I → E} {y : J → F} {i0 : I} {j0 : J} {α : E →ₗ[ℝ] G} {β : F →ₗ[ℝ] G}

/-- maps on the two copies that agree at the common vector have a common extension -/
theorem Glue.ext (h : Glue x y i0 j0 α β) {M : Type} [AddCommGroup M] [Module ℝ M] (φ : E →ₗ[ℝ] M) (ψ : F →ₗ[ℝ] M) (e : φ (x i0) = ψ (y j0)) :
    ∃ k : G →ₗ[ℝ] M, (∀ v, k (α v) = φ v) ∧ ∀ v, k (β v) = ψ v := by
  have sur : Function.Surjective (α.coprod β) := by rw [← LinearMap.range_eq_top, LinearMap.range_coprod, h.sup]
  obtain ⟨k, hk⟩ := factor sur (φ.coprod ψ) (by
    rintro ⟨a, b⟩ hab
    rw [LinearMap.coprod_apply] at hab ⊢
    have ab : α a = β (-b) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hab
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h.cap ⟨⟨a, rfl⟩, ⟨-b, ab.symm⟩⟩)
    have a1 : a = c • x i0 := h.ia (by rw [map_smul]; exact hc.symm)
    have b1 : -b = c • y j0 := h.ib (by rw [map_smul, ← h.pt, hc, ab])
    have b2 : b = -(c • y j0) := by rw [← b1, neg_neg]
    show φ a + ψ b = 0
    rw [a1, b2, map_neg, map_smul, map_smul, e, add_neg_cancel])
  exact ⟨k, fun v => by simpa using hk (v, 0), fun v => by simpa using hk (0, v)⟩

/-- the family of the vertex sum: the common vector has the name `inl i₀` -/
def join (x : I → E) (y : J → F) (j0 : J) (α : E →ₗ[ℝ] G) (β : F →ₗ[ℝ] G) : I ⊕ {j // j ≠ j0} → G := Sum.elim (fun i => α (x i)) fun j => β (y j)

open Classical in
/-- the names of the second family in the vertex sum -/
noncomputable def second (i0 : I) (j0 : J) : J → I ⊕ {j // j ≠ j0} := fun j => if h : j = j0 then .inl i0 else .inr ⟨j, h⟩

theorem second_zero : second i0 j0 j0 = .inl i0 := by simp [second]
theorem second_ne {j : J} (h : j ≠ j0) : second i0 j0 j = .inr ⟨j, h⟩ := by simp [second, h]
theorem second_inj : Function.Injective (second i0 j0) := by
  intro a b hab
  by_cases h1 : a = j0 <;> by_cases h2 : b = j0
  · rw [h1, h2]
  · rw [h1, second_zero, second_ne h2] at hab; simp at hab
  · rw [h2, second_zero, second_ne h1] at hab; simp at hab
  · rw [second_ne h1, second_ne h2] at hab; simpa using hab

theorem Glue.join_second (h : Glue x y i0 j0 α β) (j : J) : join x y j0 α β (second i0 j0 j) = β (y j) := by
  by_cases c : j = j0
  · rw [c, second_zero]; exact h.pt
  · rw [second_ne c]; rfl

/-- the vertex sum is a polytope -/
theorem Glue.hpoly (h : Glue x y i0 j0 α β) (hx : HPoly x) (hy : HPoly y) : HPoly (join x y j0 α β) := by
  obtain ⟨lx, px⟩ := hx.pos
  obtain ⟨ly, py⟩ := hy.pos
  refine ⟨?_, ?_, ?_⟩
  · have m : ∀ p, join x y j0 α β p ∈ Submodule.span ℝ (Set.range (join x y j0 α β)) := fun p => Submodule.subset_span ⟨p, rfl⟩
    rw [eq_top_iff, ← h.sup, sup_le_iff, LinearMap.range_eq_map, LinearMap.range_eq_map, ← hx.span, ← hy.span, Submodule.map_span, Submodule.map_span, Submodule.span_le, Submodule.span_le]
    constructor
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact m (.inl i)
    · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; rw [← h.join_second]; exact m _
  · obtain ⟨k, k1, k2⟩ := h.ext (ly (y j0) • lx) (lx (x i0) • ly) (by simp [mul_comm])
    refine ⟨k, ?_⟩
    rintro (i | j)
    · show 0 < k (α (x i)); rw [k1]; exact mul_pos (py _) (px _)
    · show 0 < k (β (y j)); rw [k2]; exact mul_pos (px _) (py _)
  · rintro (i | ⟨j, hj⟩)
    · obtain ⟨f, f1, f2⟩ := hx.vert i
      by_cases c : i = i0
      · subst c
        obtain ⟨g, g1, g2⟩ := hy.vert j0
        obtain ⟨k, k1, k2⟩ := h.ext f g (by rw [f1, g1])
        refine ⟨k, (k1 _).trans f1, ?_⟩
        rintro (i' | j') hne
        · show 0 < k (α (x i')); rw [k1]; exact f2 _ fun e => hne (by rw [e])
        · show 0 < k (β (y j')); rw [k2]; exact g2 _ j'.2
      · have p0 : 0 < f (x i0) := f2 _ fun e => c e.symm
        obtain ⟨k, k1, k2⟩ := h.ext f ((f (x i0) / ly (y j0)) • ly) (by rw [LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (py j0).ne'])
        refine ⟨k, (k1 _).trans f1, ?_⟩
        rintro (i' | j') hne
        · show 0 < k (α (x i')); rw [k1]; exact f2 _ fun e => hne (by rw [e])
        · show 0 < k (β (y j')); rw [k2]; exact mul_pos (div_pos p0 (py _)) (py _)
    · obtain ⟨g, g1, g2⟩ := hy.vert j
      have p0 : 0 < g (y j0) := g2 _ hj.symm
      obtain ⟨k, k1, k2⟩ := h.ext ((g (y j0) / lx (x i0)) • lx) g (by rw [LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (px i0).ne'])
      refine ⟨k, (k2 _).trans g1, ?_⟩
      rintro (i' | j') hne
      · show 0 < k (α (x i')); rw [k1]; exact mul_pos (div_pos p0 (px _)) (px _)
      · show 0 < k (β (y j')); rw [k2]; exact g2 _ fun e => hne (congrArg Sum.inr (Subtype.ext e))

/-- **The vertex sum of two unique families is unique.** -/
theorem Glue.hu [Finite I] [Finite J] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] (h : Glue x y i0 j0 α β) (hx : HPoly x) (hy : HPoly y) (ux : HU x) (uy : HU y) :
    HU (join x y j0 α β) := by
  intro G' _ _ _ hd s' hs' hc
  obtain ⟨f0, f1, f2⟩ := hx.vert i0
  obtain ⟨g0, g1, g2⟩ := hy.vert j0
  -- the two copies are faces
  have F1 : Fc (join x y j0 α β) (Set.range Sum.inl) := by
    obtain ⟨k, k1, k2⟩ := h.ext 0 g0 (by rw [g1]; rfl)
    have a : ∀ i, k (join x y j0 α β (.inl i)) = 0 := fun i => k1 _
    have b : ∀ j, 0 < k (join x y j0 α β (.inr j)) := fun j => by show 0 < k (β (y j)); rw [k2]; exact g2 _ j.2
    refine ⟨k, ?_, ?_⟩
    · rintro (i | j)
      exacts [(a i).ge, (b j).le]
    · ext (i | j)
      · simp [a i]
      · simp [(b j).ne']
  have F2 : Fc (join x y j0 α β) (Set.range (second i0 j0)) := by
    obtain ⟨k, k1, k2⟩ := h.ext f0 0 (by rw [f1]; rfl)
    have a : ∀ j, k (join x y j0 α β (second i0 j0 j)) = 0 := fun j => by rw [h.join_second, k2]; rfl
    have b : ∀ p, p ∉ Set.range (second i0 j0) → 0 < k (join x y j0 α β p) := by
      rintro (i | ⟨j, hj⟩) hp
      · show 0 < k (α (x i)); rw [k1]; exact f2 _ fun e => hp ⟨j0, by rw [second_zero, e]⟩
      · exact absurd ⟨j, second_ne hj⟩ hp
    refine ⟨k, fun p => ?_, ?_⟩
    · by_cases hp : p ∈ Set.range (second i0 j0)
      · obtain ⟨j, rfl⟩ := hp; exact (a j).ge
      · exact (b p hp).le
    · ext p
      constructor
      · rintro ⟨j, rfl⟩; exact a j
      · intro e; by_contra hp; exact (b p hp).ne' e
  obtain ⟨g, k, hg⟩ := part hc hs' Sum.inl_injective F1 hx ux h.ia fun _ => rfl
  obtain ⟨g', k', hg'⟩ := part hc hs' second_inj F2 hy uy h.ib h.join_second
  have e : (k i0 • g) (x i0) = (k' j0 • g') (y j0) := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, ← (hg i0).2, ← (hg' j0).2, second_zero]
  obtain ⟨Φ, h1, h2⟩ := h.ext (k i0 • g) (k' j0 • g') e
  refine of_fwd hd hs'.span Φ (Sum.elim (fun i => k i / k i0) fun j => k' j / k' j0) ?_
  rintro (i | ⟨j, hj⟩)
  · refine ⟨div_pos (hg i).1 (hg i0).1, ?_⟩
    show s' (.inl i) = (k i / k i0) • Φ (α (x i))
    rw [h1, LinearMap.smul_apply, smul_smul, div_mul_cancel₀ _ (hg i0).1.ne', (hg i).2]
  · refine ⟨div_pos (hg' j).1 (hg' j0).1, ?_⟩
    show s' (.inr ⟨j, hj⟩) = (k' j / k' j0) • Φ (β (y j))
    rw [h2, LinearMap.smul_apply, smul_smul, div_mul_cancel₀ _ (hg' j0).1.ne', ← (hg' j).2, second_ne hj]

end glue

/-! ## 4. The vertex sum of polytopes -/

section affine
variable {I J : Type} {d e n : ℕ}

/-- the linear map `(t, x) ↦ (t, A₀ x + t A(0))` that belongs to an affine map `A` with the linear part `A₀` -/
def lift (A : (Fin d → ℝ) →ᵃ[ℝ] (Fin n → ℝ)) : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin n → ℝ)) :=
  (LinearMap.fst ℝ ℝ _).prod (A.linear ∘ₗ LinearMap.snd ℝ ℝ _ + (LinearMap.fst ℝ ℝ _).smulRight (A 0))

theorem lift_apply (A : (Fin d → ℝ) →ᵃ[ℝ] (Fin n → ℝ)) (t : ℝ) (x : Fin d → ℝ) : lift A (t, x) = (t, A.linear x + t • A 0) := by simp [lift]

theorem lift_one (A : (Fin d → ℝ) →ᵃ[ℝ] (Fin n → ℝ)) (x : Fin d → ℝ) : lift A (1, x) = (1, A x) := by
  rw [lift_apply, one_smul]
  have := A.map_vadd 0 x
  simp only [vadd_eq_add, add_zero] at this
  rw [this]

theorem lift_inj {A : (Fin d → ℝ) →ᵃ[ℝ] (Fin n → ℝ)} (hA : Function.Injective A) : Function.Injective (lift A) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨t, x⟩ h0
  rw [lift_apply] at h0
  obtain ⟨t0, x0⟩ := Prod.mk.inj h0
  subst t0
  rw [zero_smul, add_zero] at x0
  have : x = 0 := (A.linear_injective_iff.2 hA) (x0.trans (map_zero _).symm)
  rw [this]; rfl

/-- **The vertex sum** of the polytopes with the vertices `v` and `w`, at the vertices `v i₀` and `w j₀`, in `ℝ^n`, made with the copies `A` and `B`: the affine maps `A` and `B` are injective, their images (the affine spans of the two copies)
meet in exactly one point, and this point is `A (v i₀)` and `B (w j₀)`. The family `u` lists the vertices of the two copies; the common vertex is listed once, with the name `inl i₀`. -/
structure IsVertexSum (v : I → Fin d → ℝ) (w : J → Fin e → ℝ) (i0 : I) (j0 : J) (A : (Fin d → ℝ) →ᵃ[ℝ] (Fin n → ℝ)) (B : (Fin e → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    (u : I ⊕ {j // j ≠ j0} → Fin n → ℝ) : Prop where
  ia : Function.Injective A
  ib : Function.Injective B
  meet : Set.range A ∩ Set.range B = {A (v i0)}
  common : A (v i0) = B (w j0)
  left : ∀ i, u (.inl i) = A (v i)
  right : ∀ j, u (.inr j) = B (w j)

variable {v : I → Fin d → ℝ} {w : J → Fin e → ℝ} {i0 : I} {j0 : J} {A : (Fin d → ℝ) →ᵃ[ℝ] (Fin n → ℝ)} {B : (Fin e → ℝ) →ᵃ[ℝ] (Fin n → ℝ)} {u : I ⊕ {j // j ≠ j0} → Fin n → ℝ}

theorem IsVertexSum.linear (h : IsVertexSum v w i0 j0 A B u) {a : Fin d → ℝ} {b : Fin e → ℝ} (hab : A.linear a = B.linear b) : A.linear a = 0 := by
  have h1 : A (a + v i0) = A.linear a + A (v i0) := A.map_vadd (v i0) a
  have h2 : B (b + w j0) = B.linear b + B (w j0) := B.map_vadd (w j0) b
  have m : A (a + v i0) ∈ Set.range A ∩ Set.range B := ⟨⟨_, rfl⟩, ⟨b + w j0, by rw [h1, h2, hab, h.common]⟩⟩
  rw [h.meet, Set.mem_singleton_iff, h1] at m
  simpa using m

theorem IsVertexSum.cap (h : IsVertexSum v w i0 j0 A B u) : LinearMap.range (lift A) ⊓ LinearMap.range (lift B) ≤ Submodule.span ℝ {lift A (1, v i0)} := by
  rintro p ⟨⟨⟨t, a⟩, rfl⟩, ⟨⟨t', b⟩, hb⟩⟩
  have tt : t' = t := by have := congrArg Prod.fst hb; simpa [lift_apply] using this
  subst tt
  refine Submodule.mem_span_singleton.2 ⟨t', ?_⟩
  have e1 : lift A (t', a) - t' • lift A (1, v i0) = (0, A.linear (a - t' • v i0)) := by
    rw [← map_smul, ← map_sub, show ((t', a) : ℝ × (Fin d → ℝ)) - t' • (1, v i0) = (0, a - t' • v i0) by simp, lift_apply]; simp
  have e2 : lift B (t', b) - t' • lift B (1, w j0) = (0, B.linear (b - t' • w j0)) := by
    rw [← map_smul, ← map_sub, show ((t', b) : ℝ × (Fin e → ℝ)) - t' • (1, w j0) = (0, b - t' • w j0) by simp, lift_apply]; simp
  have e3 : lift A (1, v i0) = lift B (1, w j0) := by rw [lift_one, lift_one, h.common]
  rw [hb, ← e3, e1] at e2
  rw [h.linear (congrArg Prod.snd e2)] at e1
  exact (sub_eq_zero.1 e1).symm

/-- the vertex sum in `ℝ^(d+e)`, with vectors -/
theorem IsVertexSum.glue (h : IsVertexSum v w i0 j0 A B u) (hn : n = d + e) :
    Glue (fun i => ((1, v i) : ℝ × (Fin d → ℝ))) (fun j => ((1, w j) : ℝ × (Fin e → ℝ))) i0 j0 (lift A) (lift B) := by
  refine ⟨lift_inj h.ia, lift_inj h.ib, ?_, by rw [lift_one, lift_one, h.common], h.cap⟩
  apply Submodule.eq_top_of_finrank_eq
  have a := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (lift A)) (LinearMap.range (lift B))
  have b := (Submodule.finrank_mono h.cap).trans (line_le _)
  have c := Submodule.finrank_le (LinearMap.range (lift A) ⊔ LinearMap.range (lift B))
  rw [LinearMap.finrank_range_of_inj (lift_inj h.ia), LinearMap.finrank_range_of_inj (lift_inj h.ib)] at a
  simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at a c ⊢
  omega

theorem IsVertexSum.join (h : IsVertexSum v w i0 j0 A B u) :
    VertexSum.join (fun i => ((1, v i) : ℝ × (Fin d → ℝ))) (fun j => ((1, w j) : ℝ × (Fin e → ℝ))) j0 (lift A) (lift B) = fun p => (1, u p) := by
  funext p
  rcases p with i | j
  · show lift A (1, v i) = _; rw [lift_one, h.left]
  · show lift B (1, w j) = _; rw [lift_one, h.right]

/-- the points of the vertex sum are the convex hull of the two copies -/
theorem IsVertexSum.hull (h : IsVertexSum v w i0 j0 A B u) : convexHull ℝ (Set.range u) = convexHull ℝ (A '' convexHull ℝ (Set.range v) ∪ B '' convexHull ℝ (Set.range w)) := by
  have e : Set.range u = A '' Set.range v ∪ B '' Set.range w := by
    ext p
    constructor
    · rintro ⟨i | j, rfl⟩
      · exact .inl ⟨_, ⟨i, rfl⟩, (h.left i).symm⟩
      · exact .inr ⟨_, ⟨j, rfl⟩, (h.right j).symm⟩
    · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
      · exact ⟨.inl i, h.left i⟩
      · by_cases c : j = j0
        · exact ⟨.inl i0, by rw [h.left, h.common, c]⟩
        · exact ⟨.inr ⟨j, c⟩, h.right _⟩
  rw [AffineMap.image_convexHull, AffineMap.image_convexHull, convexHull_convexHull_union_left, convexHull_convexHull_union_right, e]

/-- the dimension of the vertex sum, in each `ℝ^n` -/
theorem IsVertexSum.dim (h : IsVertexSum v w i0 j0 A B u) (hv : IsPolytope v) (hw : IsPolytope w) : finrank ℝ (vectorSpan ℝ (Set.range u)) = d + e := by
  have tv : vectorSpan ℝ (Set.range v) = ⊤ := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ _ _ hv.1
  have tw : vectorSpan ℝ (Set.range w) = ⊤ := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ _ _ hw.1
  have key : vectorSpan ℝ (Set.range u) = LinearMap.range A.linear ⊔ LinearMap.range B.linear := by
    apply le_antisymm
    · have mem : ∀ p, u p - A (v i0) ∈ LinearMap.range A.linear ⊔ LinearMap.range B.linear := by
        rintro (i | j)
        · refine Submodule.mem_sup_left ⟨v i - v i0, ?_⟩
          rw [h.left]; exact A.linear_apply_vsub _ _
        · refine Submodule.mem_sup_right ⟨w j - w j0, ?_⟩
          rw [h.right, h.common]; exact B.linear_apply_vsub _ _
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
      have := Submodule.sub_mem _ (mem p) (mem q)
      rwa [sub_sub_sub_cancel_right] at this
    · have mv : ∀ p q, u p - u q ∈ vectorSpan ℝ (Set.range u) := fun p q => vsub_mem_vectorSpan ℝ ⟨p, rfl⟩ ⟨q, rfl⟩
      have ex : ∀ j, ∃ p, u p = B (w j) := fun j => by
        by_cases c : j = j0
        · exact ⟨.inl i0, by rw [h.left, h.common, c]⟩
        · exact ⟨.inr ⟨j, c⟩, h.right _⟩
      refine sup_le ?_ ?_
      · rw [LinearMap.range_eq_map, ← tv, vectorSpan_def, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, _, ⟨i', rfl⟩, rfl⟩, rfl⟩
        have := mv (.inl i) (.inl i')
        rw [h.left, h.left] at this
        rw [A.linear_apply_vsub]; exact this
      · rw [LinearMap.range_eq_map, ← tw, vectorSpan_def, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, _, ⟨i', rfl⟩, rfl⟩, rfl⟩
        obtain ⟨p, hp⟩ := ex i
        obtain ⟨q, hq⟩ := ex i'
        have := mv p q
        rw [hp, hq] at this
        rw [B.linear_apply_vsub]; exact this
  have z : LinearMap.range A.linear ⊓ LinearMap.range B.linear = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    exact h.linear hb.symm
  have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A.linear) (LinearMap.range B.linear)
  rw [z, finrank_bot, add_zero, LinearMap.finrank_range_of_inj (A.linear_injective_iff.2 h.ia), LinearMap.finrank_range_of_inj (B.linear_injective_iff.2 h.ib)] at this
  rw [key, this]; simp

/-- a vertex sum in `ℝ^(d+e)` exists for each choice of the two vertices -/
theorem exists_vertexSum (v : I → Fin d → ℝ) (w : J → Fin e → ℝ) (i0 : I) (j0 : J) :
    ∃ (A : (Fin d → ℝ) →ᵃ[ℝ] (Fin (d + e) → ℝ)) (B : (Fin e → ℝ) →ᵃ[ℝ] (Fin (d + e) → ℝ)) (u : I ⊕ {j // j ≠ j0} → Fin (d + e) → ℝ), IsVertexSum v w i0 j0 A B u := by
  let Λ : ((Fin d → ℝ) × (Fin e → ℝ)) ≃ₗ[ℝ] (Fin (d + e) → ℝ) := LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod])
  let L1 : (Fin d → ℝ) →ₗ[ℝ] (Fin (d + e) → ℝ) := Λ.toLinearMap ∘ₗ LinearMap.inl ℝ _ _
  let L2 : (Fin e → ℝ) →ₗ[ℝ] (Fin (d + e) → ℝ) := Λ.toLinearMap ∘ₗ LinearMap.inr ℝ _ _
  let A : (Fin d → ℝ) →ᵃ[ℝ] (Fin (d + e) → ℝ) := L1.toAffineMap - AffineMap.const ℝ _ (L1 (v i0))
  let B : (Fin e → ℝ) →ᵃ[ℝ] (Fin (d + e) → ℝ) := L2.toAffineMap - AffineMap.const ℝ _ (L2 (w j0))
  have hA : ∀ x, A x = Λ (x - v i0, 0) := fun x => by
    show L1 x - L1 (v i0) = _
    rw [← map_sub]; rfl
  have hB : ∀ x, B x = Λ (0, x - w j0) := fun x => by
    show L2 x - L2 (w j0) = _
    rw [← map_sub]; rfl
  refine ⟨A, B, Sum.elim (fun i => A (v i)) fun j => B (w j), ⟨fun a b hab => ?_, fun a b hab => ?_, ?_, ?_, fun _ => rfl, fun _ => rfl⟩⟩
  · rw [hA, hA] at hab
    exact sub_left_injective (congrArg Prod.fst (Λ.injective hab))
  · rw [hB, hB] at hab
    exact sub_left_injective (congrArg Prod.snd (Λ.injective hab))
  · ext p
    rw [Set.mem_singleton_iff, hA, sub_self]
    constructor
    · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
      rw [hA, hB] at hb
      have := congrArg Prod.fst (Λ.injective hb)
      rw [hA]; congr 1
      exact Prod.ext this.symm rfl
    · rintro rfl
      exact ⟨⟨v i0, by rw [hA, sub_self]⟩, ⟨w j0, by rw [hB, sub_self]⟩⟩
  · rw [hA, hB, sub_self, sub_self]

/-- **The vertex sum of two projectively unique polytopes is projectively unique** (McMullen, Theorem 5.2). Let `v` and `w` be the vertices of projectively unique polytopes in `ℝ^d` and `ℝ^e`, and let `i₀, j₀` be the names of a vertex of each.
(1) Each vertex sum in `ℝ^(d+e)` is a polytope with exactly the listed vertices, and it is projectively unique. (2) There is such a vertex sum. (3) In each `ℝ^n` a vertex sum has the dimension `d + e`. (4) If the two polytopes have the excesses `e₁` and `e₂`,
then the vertex sum has `(d + e) + 1 + (e₁ + e₂)` vertices: its excess is `e₁ + e₂`. -/
theorem vertex_sum [Fintype I] [Fintype J] [DecidableEq J] {v : I → Fin d → ℝ} {w : J → Fin e → ℝ} (hv : IsPolytope v) (hw : IsPolytope w) (pv : ProjectivelyUnique v) (pw : ProjectivelyUnique w) (i0 : I) (j0 : J) :
    (∀ A B u, IsVertexSum (n := d + e) v w i0 j0 A B u → IsPolytope u ∧ ProjectivelyUnique u) ∧
    (∃ A B u, IsVertexSum (n := d + e) v w i0 j0 A B u) ∧
    (∀ (n : ℕ) A B u, IsVertexSum (n := n) v w i0 j0 A B u → finrank ℝ (vectorSpan ℝ (Set.range u)) = d + e) ∧
    ∀ e1 e2, Fintype.card I = d + 1 + e1 → Fintype.card J = e + 1 + e2 → Fintype.card (I ⊕ {j // j ≠ j0}) = (d + e) + 1 + (e1 + e2) := by
  refine ⟨fun A B u h => ?_, exists_vertexSum v w i0 j0, fun n A B u h => h.dim hv hw, fun e1 e2 h1 h2 => ?_⟩
  · have g := h.glue rfl
    have a := g.hpoly (hpoly_of hv) (hpoly_of hw)
    have b := g.hu (hpoly_of hv) (hpoly_of hw) (hu_of_pu pv) (hu_of_pu pw)
    rw [h.join] at a b
    exact ⟨of_hpoly a, pu_of_hu b⟩
  · rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_eq, h1, h2]; omega

end affine

/-- the excesses add up -/
theorem excess_add {d e e1 e2 : ℕ} (h1 : SimplexExcess.HasExcess d e1) (h2 : SimplexExcess.HasExcess e e2) : SimplexExcess.HasExcess (d + e) (e1 + e2) := by
  obtain ⟨v, hv, pv⟩ := h1
  obtain ⟨w, hw, pw⟩ := h2
  obtain ⟨a, ⟨A, B, u, hu⟩, -, c⟩ := vertex_sum hv hw pv pw ⟨0, by omega⟩ ⟨0, by omega⟩
  obtain ⟨p, q⟩ := a A B u hu
  have hc := c e1 e2 (by simp) (by simp)
  let s : Fin (d + e + 1 + (e1 + e2)) ≃ (Fin (d + 1 + e1) ⊕ {j : Fin (e + 1 + e2) // j ≠ ⟨0, by omega⟩}) := (finCongr hc.symm).trans (Fintype.equivFin _).symm
  refine ⟨u ∘ s, ⟨by rw [s.surjective.range_comp]; exact p.1, p.2.comp_embedding s.toEmbedding⟩, ?_⟩
  refine PL.U3.proj_unique (σ := s.symm) ⟨LinearEquiv.refl ℝ _, fun _ => 1, fun i => ⟨one_pos, ?_⟩⟩ q
  show ((1, u i) : ℝ × (Fin (d + e) → ℝ)) = (1 : ℝ) • (1, u (s (s.symm i)))
  rw [s.apply_symm_apply, one_smul]

end CountingPolytopes.VertexSum

#print axioms CountingPolytopes.VertexSum.rank_le
#print axioms CountingPolytopes.VertexSum.IsVertexSum.hull
#print axioms CountingPolytopes.VertexSum.vertex_sum
#print axioms CountingPolytopes.VertexSum.excess_add
