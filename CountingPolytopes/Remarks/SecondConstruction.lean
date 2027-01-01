/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.SimplexExcess

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 7 of "Projective uniqueness and the number of convex polytopes": the pyramid, and the second construction is the dual of the printed vertex sum

=== HAND PROOF
A polytope with the vertex vectors `v` is described by the cone of `v`, and its dual by the cone of the forms that are nonnegative on it.
Prism. Let `p = (x, t)` with `x_i ≥ 0`, `t ≥ 0` and `X = ∑ x_i ≥ t`. Then `p = ∑ (x_i - t x_i / X) (e_i, 0) + ∑ (t x_i / X) (e_i, 1)`, and the coefficients are nonnegative (for `X = 0` all numbers are 0). So the `a + 2` forms `x_i`, `t`,
`∑ x_i - t` describe the cone of the prism `Δ_{a-1} × [0,1]` with the vertices `(e_i, 0)`, `(e_i, 1)`. They are the vertices of the dual; `t` and `∑ x_i - t` belong to the two bases.
Vertex sum. Compose the forms of the first prism with `(x,y,t) ↦ (x,t)` and those of the second with `(x,y,t) ↦ (y,t)`. These two maps on forms are injective, they send the form of the base `t = 0` to the same form `t`, and the spans of
the two images meet only in the multiples of `t`: a form in both does not depend on `x` and not on `y`. All forms are positive at one common point. So they are two copies of the duals with one common vertex, in spaces that meet in this
point: this is the vertex sum. Its dual is the cone `x_i ≥ 0`, `y_j ≥ 0`, `t ≥ 0`, `∑ x_i ≥ t`, `∑ y_j ≥ t`. For a point of this cone put `c_ij = t x_i y_j / (X Y)`. Then `∑_j c_ij = t x_i / X ≤ x_i`, `∑_i c_ij = t y_j / Y ≤ y_j` and
`∑ c_ij = t`. So the point is `∑ (x_i - ∑_j c_ij)(e_i,0,0) + ∑ (y_j - ∑_i c_ij)(0,f_j,0) + ∑ c_ij (e_i,f_j,1)`.
Pyramid. Lemma 2.1.

=== FIDELITY
(1) Printed text (Section 7): "For a,b≥2 consider the prisms over simplices of dimensions a-1 and b-1. Take the vertex sum of their duals at the vertices that correspond to a base of each prism, and take its dual. This is a projectively unique
polytope with a+b+ab vertices and dimension a+b [McM, Section 6], so its excess is ab-1." and "The vertex sum of P and Q at a vertex of P and a vertex of Q is the convex hull of copies of P and Q whose affine spans meet in exactly one point,
and this point is the chosen vertex of both copies." Lean: `second_construction`. The polytope with the vertex vectors `SimplexExcess.second a b` is the one of `SimplexExcess.second_excess` (dimension, number of vertices, projective uniqueness).
Polytopes are given by vertex vectors and cones: `Cone v` is the set of the nonnegative combinations, and the dual of the polytope of the forms `f` is the set where all `f` are nonnegative. In this form "affine spans meet in exactly one
point" is "linear spans meet in the line of the common vector".
(2) Printed text (Section 7): "a pyramid over a projectively unique polytope is projectively unique (Lemma 2.1 [...]), and it has the same excess as its base." Lean: `pyramid_excess_printed`, for each pyramid `w` over `v`.
Reader verdicts:
- `CountingPolytopes.SecondConstruction.second_construction`: SAME, Section 7, the second construction: In the language of cones: prisms, duals joined in one common line, the dual cone, projectively unique, dimension a+b, a+b+ab vertices, excess ab-1, for a,b >= 2.
- `CountingPolytopes.SecondConstruction.pyramid_excess_printed`: SAME, Section 7, a pyramid keeps the excess: Each pyramid over a projectively unique polytope is one again and has the same excess; a pyramid exists.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/

open Module CountingPolytopes.SimplexExcess

namespace CountingPolytopes.SecondConstruction

/-- the nonnegative combinations of the vectors `v` -/
def Cone {I E : Type} [Fintype I] [AddCommGroup E] [Module ℝ E] (v : I → E) : Set E := {p | ∃ c : I → ℝ, (∀ i, 0 ≤ c i) ∧ p = ∑ i, c i • v i}

/-- the prism over the simplex of dimension `a - 1`: the vertex vectors `(e_i, 0)` and `(e_i, 1)`; the homogenizing form is `∑ x_i` -/
def prism (a : ℕ) : Fin a × Bool → (Fin a → ℝ) × ℝ := fun p => (Pi.single p.1 1, if p.2 then 1 else 0)

/-- the forms `x_i`, the form `t` of the base `t = 0`, and the form `∑ x_i - t` of the other base -/
def prismForm (a : ℕ) : Fin a ⊕ Bool → Dual ℝ ((Fin a → ℝ) × ℝ)
  | .inl i => LinearMap.proj i ∘ₗ LinearMap.fst ℝ _ _
  | .inr false => LinearMap.snd ℝ _ _
  | .inr true => ∑ i, LinearMap.proj i ∘ₗ LinearMap.fst ℝ _ _ - LinearMap.snd ℝ _ _

/-- the first copy: a form in `(x, t)` as a form in `(x, y, t)` -/
def in1 (a b : ℕ) : Dual ℝ ((Fin a → ℝ) × ℝ) →ₗ[ℝ] Dual ℝ (Sp a b) :=
  Module.Dual.transpose ((LinearMap.fst ℝ _ _).prod (LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _))
/-- the second copy: a form in `(y, t)` as a form in `(x, y, t)` -/
def in2 (a b : ℕ) : Dual ℝ ((Fin b → ℝ) × ℝ) →ₗ[ℝ] Dual ℝ (Sp a b) := Module.Dual.transpose (LinearMap.snd ℝ _ _)

theorem in1_apply {a b : ℕ} (f : Dual ℝ ((Fin a → ℝ) × ℝ)) (p : Sp a b) : in1 a b f p = f (p.1, p.2.2) := rfl
theorem in2_apply {a b : ℕ} (f : Dual ℝ ((Fin b → ℝ) × ℝ)) (p : Sp a b) : in2 a b f p = f p.2 := rfl

/-- the vertices of the vertex sum: those of the two duals of prisms, in the two copies -/
def vsum (a b : ℕ) : (Fin a ⊕ Bool) ⊕ (Fin b ⊕ Bool) → Dual ℝ (Sp a b) := Sum.elim (fun f => in1 a b (prismForm a f)) fun f => in2 a b (prismForm b f)

theorem share {n : ℕ} {x : Fin n → ℝ} {t : ℝ} (hx : ∀ i, 0 ≤ x i) (ht : 0 ≤ t) (h : t ≤ ∑ i, x i) :
    (∀ i, 0 ≤ t * x i / ∑ i, x i) ∧ (∀ i, t * x i / ∑ i, x i ≤ x i) ∧ ∑ i, t * x i / ∑ i, x i = t := by
  have hX : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
  refine ⟨fun i => div_nonneg (mul_nonneg ht (hx i)) hX, fun i => ?_, ?_⟩
  · refine div_le_of_le_mul₀ hX (hx i) ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left h (hx i)
  · rw [← Finset.sum_div, ← Finset.mul_sum]
    rcases hX.eq_or_lt with e | e
    · rw [← e]; simp; linarith
    · exact mul_div_cancel_right₀ _ e.ne'

/-- the forms of `prismForm` describe the prism -/
theorem prism_dual (a : ℕ) (p : (Fin a → ℝ) × ℝ) : (∀ f, 0 ≤ prismForm a f p) ↔ p ∈ Cone (prism a) := by
  constructor
  · intro h
    obtain ⟨x, t⟩ := p
    have hx : ∀ i, 0 ≤ x i := fun i => h (.inl i)
    have ht : 0 ≤ t := h (.inr false)
    have hX : t ≤ ∑ i, x i := by have := h (.inr true); simpa [prismForm, LinearMap.sum_apply] using this
    obtain ⟨s1, s2, s3⟩ := share hx ht hX
    refine ⟨fun q => if q.2 then t * x q.1 / ∑ i, x i else x q.1 - t * x q.1 / ∑ i, x i, ?_, ?_⟩
    · rintro ⟨i, _ | _⟩
      · simpa using s2 i
      · simpa using s1 i
    · rw [Fintype.sum_prod_type]
      refine Prod.ext ?_ ?_
      · funext j
        simp [prism, Prod.fst_sum, Finset.sum_apply, Pi.single_apply, Finset.sum_add_distrib]
      · simp [prism, Prod.snd_sum, s3]
  · rintro ⟨c, hc, rfl⟩ f
    rw [map_sum]
    refine Finset.sum_nonneg fun q _ => ?_
    rw [map_smul, smul_eq_mul]
    refine mul_nonneg (hc q) ?_
    obtain ⟨i, b⟩ := q
    rcases f with j | _ | _ <;> cases b <;> simp [prismForm, prism, LinearMap.sum_apply, Pi.single_apply] <;> split_ifs <;> norm_num

/-- the dual of the vertex sum is the polytope with the vertex vectors `second a b` -/
theorem second_dual (a b : ℕ) (p : Sp a b) : (∀ f, 0 ≤ vsum a b f p) ↔ p ∈ Cone (second a b) := by
  constructor
  · intro h
    obtain ⟨x, y, t⟩ := p
    have hx : ∀ i, 0 ≤ x i := fun i => h (.inl (.inl i))
    have hy : ∀ i, 0 ≤ y i := fun i => h (.inr (.inl i))
    have ht : 0 ≤ t := h (.inl (.inr false))
    have hX : t ≤ ∑ i, x i := by have := h (.inl (.inr true)); simpa [vsum, in1_apply, prismForm, LinearMap.sum_apply] using this
    have hY : t ≤ ∑ i, y i := by have := h (.inr (.inr true)); simpa [vsum, in2_apply, prismForm, LinearMap.sum_apply] using this
    obtain ⟨s1, s2, s3⟩ := share hx ht hX
    obtain ⟨r1, r2, r3⟩ := share hy ht hY
    obtain ⟨u, hu⟩ : ∃ u : Fin a → ℝ, u = fun i => t * x i / ∑ i, x i := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : Fin b → ℝ, w = fun i => t * y i / ∑ i, y i := ⟨_, rfl⟩
    have u1 : ∀ i, 0 ≤ u i := fun i => by rw [hu]; exact s1 i
    have u2 : ∀ i, u i ≤ x i := fun i => by rw [hu]; exact s2 i
    have u3 : ∑ i, u i = t := by rw [hu]; exact s3
    have w1 : ∀ i, 0 ≤ w i := fun i => by rw [hw]; exact r1 i
    have w2 : ∀ i, w i ≤ y i := fun i => by rw [hw]; exact r2 i
    have w3 : ∑ i, w i = t := by rw [hw]; exact r3
    have z1 : ∀ i, u i * t / t = u i := fun i => by
      rcases ht.eq_or_lt with e | e
      · have : u i = 0 := le_antisymm (by have := Finset.single_le_sum (fun j _ => u1 j) (Finset.mem_univ i); linarith) (u1 i)
        rw [this]; simp
      · exact mul_div_cancel_right₀ _ e.ne'
    have z2 : ∀ i, t * w i / t = w i := fun i => by
      rcases ht.eq_or_lt with e | e
      · have : w i = 0 := le_antisymm (by have := Finset.single_le_sum (fun j _ => w1 j) (Finset.mem_univ i); linarith) (w1 i)
        rw [this]; simp
      · exact mul_div_cancel_left₀ _ e.ne'
    refine ⟨Sum.elim (Sum.elim (fun i => x i - u i) fun j => y j - w j) fun q => u q.1 * w q.2 / t, ?_, ?_⟩
    · rintro ((i | j) | ⟨i, j⟩)
      · simpa using u2 i
      · simpa using w2 j
      · exact div_nonneg (mul_nonneg (u1 i) (w1 j)) ht
    · have t1 : ∀ i, ∑ j, u i * w j / t = u i := fun i => by rw [← Finset.sum_div, ← Finset.mul_sum, w3, z1]
      have t2 : ∀ j, ∑ i, u i * w j / t = w j := fun j => by rw [← Finset.sum_div, ← Finset.sum_mul, u3, z2]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext k
        simp only [second, Sum.elim_inl, Sum.elim_inr, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, t1]; ring
      · funext k
        simp only [second, Sum.elim_inl, Sum.elim_inr, Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply, Finset.sum_const_zero, zero_add, t2]; ring
      · simp only [second, Sum.elim_inl, Sum.elim_inr, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_zero, mul_one, Finset.sum_const_zero, zero_add, add_zero, t1, u3]
  · rintro ⟨c, hc, rfl⟩ f
    rw [map_sum]
    refine Finset.sum_nonneg fun q _ => ?_
    rw [map_smul, smul_eq_mul]
    refine mul_nonneg (hc q) ?_
    rcases f with (j | _ | _) | (j | _ | _) <;> rcases q with (i | i) | ⟨i, i'⟩ <;>
      simp [vsum, in1_apply, in2_apply, prismForm, second, LinearMap.sum_apply, Pi.single_apply] <;> split_ifs <;> norm_num

/-- **The second construction.** (1) The forms `prismForm` are the vertices of the dual of the prism. (2) The two copies of the duals: the copy maps are injective, the vertices of the bases `t = 0` go to the same vector, which is not 0,
the spans meet only in its multiples, and there is a common point where all vertices of the copies are positive. (3) The dual of this vertex sum is the polytope `second a b`. (4) It has `a + b + ab` vertices, the dimension `a + b` and the excess
`ab - 1`, and it is projectively unique. -/
theorem second_construction {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (∀ (m : ℕ) (p : (Fin m → ℝ) × ℝ), (∀ f, 0 ≤ prismForm m f p) ↔ p ∈ Cone (prism m)) ∧
    (Function.Injective (in1 a b) ∧ Function.Injective (in2 a b) ∧ in1 a b (prismForm a (.inr false)) = in2 a b (prismForm b (.inr false)) ∧ in1 a b (prismForm a (.inr false)) ≠ 0 ∧
      (LinearMap.range (in1 a b) ⊓ LinearMap.range (in2 a b) = Submodule.span ℝ {in1 a b (prismForm a (.inr false))}) ∧ ∃ p, ∀ f, 0 < vsum a b f p) ∧
    (∀ p : Sp a b, (∀ f, 0 ≤ vsum a b f p) ↔ p ∈ Cone (second a b)) ∧
    PU6.HPoly (second a b) ∧ PU6.HPU (second a b) ∧ finrank ℝ (Sp a b) = a + b + 1 ∧
    Fintype.card ((Fin a ⊕ Fin b) ⊕ (Fin a × Fin b)) = a + b + a * b ∧ HasExcess (a + b) (a * b - 1) := by
  have j1 : Function.Injective (in1 a b) := fun f g h => LinearMap.ext fun p => by have := LinearMap.congr_fun h (p.1, 0, p.2); simpa only [in1_apply] using this
  have j2 : Function.Injective (in2 a b) := fun f g h => LinearMap.ext fun p => by have := LinearMap.congr_fun h (0, p); simpa only [in2_apply] using this
  refine ⟨prism_dual, ⟨j1, j2, rfl, fun h => ?_, ?_, ⟨(1, 1, 1), ?_⟩⟩, second_dual a b, second_hpoly (by omega) (by omega), second_hpu (by omega) (by omega), finrank_Sp a b, second_excess (by omega) (by omega)⟩
  · have := LinearMap.congr_fun h (0, 0, 1)
    simp [in1_apply, prismForm] at this
  · apply le_antisymm
    · rintro φ ⟨⟨f, hf⟩, g, hg⟩
      refine Submodule.mem_span_singleton.2 ⟨φ (0, 0, 1), LinearMap.ext fun p => ?_⟩
      have e1 : φ p = φ (p.1, 0, p.2.2) := by rw [← hf, in1_apply, in1_apply]
      have e2 : φ (p.1, 0, p.2.2) = φ (0, 0, p.2.2) := by rw [← hg, in2_apply, in2_apply]
      rw [e1, e2, show ((0, 0, p.2.2) : Sp a b) = p.2.2 • (0, 0, 1) by simp, map_smul]
      simp [in1_apply, prismForm, mul_comm]
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨⟨_, rfl⟩, ⟨prismForm b (.inr false), rfl⟩⟩
  · have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
    rintro ((j | _ | _) | (j | _ | _)) <;> simp [vsum, in1_apply, in2_apply, prismForm, LinearMap.sum_apply] <;> linarith

/-- **A pyramid keeps the excess**: each pyramid `w` over a projectively unique `d`-polytope `v` with `d + 1 + e` vertices is a projectively unique `(d+1)`-polytope with `(d + 1) + 1 + e` vertices; and there is one. -/
theorem pyramid_excess_printed {I : Type} [Fintype I] {d e : ℕ} {v : I → Fin d → ℝ} (hc : Fintype.card I = d + 1 + e) (h1 : PU6.IsPolytope v) (h2 : PU6.ProjectivelyUnique v) :
    (∀ w : Option I → Fin (d + 1) → ℝ, PL.U1.IsPyramidOver v w → PU6.IsPolytope w ∧ PU6.ProjectivelyUnique w ∧ Fintype.card (Option I) = (d + 1) + 1 + e) ∧ ∃ w, PL.U1.IsPyramidOver v w :=
  ⟨fun _ hw => ⟨(CountingPolytopes.lem_pyr h1 h2 hw).1, (CountingPolytopes.lem_pyr h1 h2 hw).2, by rw [Fintype.card_option, hc]; ring⟩, _, pyramid_over v⟩

end CountingPolytopes.SecondConstruction

#print axioms CountingPolytopes.SecondConstruction.second_construction
#print axioms CountingPolytopes.SecondConstruction.pyramid_excess_printed
