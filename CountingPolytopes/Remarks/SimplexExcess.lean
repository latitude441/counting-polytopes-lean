/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.AllVertexNumbers
public import Library.PaperForms.ProjectiveImages

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

"Projective uniqueness and the number of convex polytopes", Section 7, "The excess": the products of two simplices, the second construction, and the excesses 1 to 12 and 0 to 83.

=== HAND PROOF
The excess of a d-polytope with N vertices is N - d - 1.

Notation. A simplex of dimension a has the vertices 0, e_1, …, e_a in ℝ^a. Let D_0 = 1 - ∑ x_i and D_i = x_i. Then D_o is 1 at the vertex o and 0 at the other vertices.

1. The product (`prod_hpoly`, `prod_hpu`). The vertex vectors are v_(o,p) = (e_o, e_p, 1) in ℝ^a × ℝ^b × ℝ, with e_0 = 0. They span: v_(0,0) = (0, 0, 1), and differences give the other basis vectors. The last coordinate is positive. The form (1 - D_o) + (1 - F_p) is 0 at v_(o,p) and positive at the other vertices, where F_p are the forms of the second factor. So these are the vertex vectors of a polytope, and it is the product of the two simplices.
Let x'_(o,p) be the vertex vectors of a polytope with the same face lattice. There are forms D'_o and F'_p that are nonnegative at all x' and are 0 exactly where D_o and F_p are 0. These are a + b + 2 forms in a space of dimension a + b + 1. So there are numbers, not all 0, with ∑ λ_o D'_o = ∑ μ_p F'_p. At x'_(o,p) this says λ_o D'_o(x'_(o,p)) = μ_p F'_p(x'_(o,p)). So either all numbers are 0, or all numbers are different from 0 and have the same sign. We divide by λ_0 and get positive numbers. Let c_(o,p) = λ_o D'_o(x'_(o,p)) > 0. The linear map L = (λ_1 D'_1, …, λ_a D'_a; μ_1 F'_1, …, μ_b F'_b; ∑ λ_o D'_o) maps x'_(o,p) to c_(o,p) v_(o,p). Its image contains a spanning set, and the two spaces have the same dimension. So L is bijective, and the product is projectively unique. It has (a + 1)(b + 1) = (a + b) + 1 + ab vertices.

2. The second construction (`second_hpoly`, `second_hpu`). Take the vectors A_i = (e_i, 0, 0) for i ≤ a, B_j = (0, f_j, 0) for j ≤ b and C_ij = (e_i, f_j, 1) in ℝ^a × ℝ^b × ℝ. They are the vectors on the extreme rays of the cone x ≥ 0, y ≥ 0, t ≥ 0, ∑ x_i ≥ t, ∑ y_j ≥ t. This is the cone over the polytope of the paper: the cone over the prism over the simplex with a vertices is x ≥ 0, 0 ≤ t ≤ ∑ x_i, the cone over the other prism is y ≥ 0, 0 ≤ t ≤ ∑ y_j, and the dual of the vertex sum is the set of the pairs with the same t. The vectors span, and ∑ x_i + ∑ y_j is positive at them. The form ∑ x - x_i + ∑ y + t is 0 at A_i and positive at the others; B_j is similar; and (∑ x - x_i) + (∑ y - y_j) + (∑ x - t) + (∑ y - t) is 0 at C_ij and positive at the others.
Let A'_i, B'_j, C'_ij be the vertex vectors of a polytope with the same face lattice, and let X'_i, Y'_j, T', S', R' be its forms for x_i, y_j, t, ∑ x - t, ∑ y - t. The a + b + 2 forms X'_i, Y'_j, T', S' are dependent. In a relation the coefficient of Y'_j is 0, by the value at B'_j. If the coefficient of S' is 0, then the values at A'_i and C'_ij show that all are 0. So S' = ∑ λ_i X'_i - τ T'. The values at A'_i give λ_i > 0, and the values at C'_ij give λ_i X'_i(C'_ij) = τ T'(C'_ij), so τ > 0. In the same way R' = ∑ μ_j Y'_j - ρ T' with μ_j, ρ > 0 and μ_j Y'_j(C'_ij) = ρ T'(C'_ij). The linear map (λ_i X'_i; (τ/ρ) μ_j Y'_j; τ T') maps the vectors A'_i, B'_j, C'_ij to positive multiples of A_i, B_j, C_ij. As before it is bijective. So the polytope is projectively unique. It has a + b + ab = (a + b) + 1 + (ab - 1) vertices.

3. Small excesses (`excess_1_to_12`). The products with (a, b) = (1,1), (1,2), (1,3), (2,2), (2,3), (2,4), (3,3), (2,5), (3,4) have the excesses 1, 2, 3, 4, 6, 8, 9, 10, 12. The second construction with (2,3), (2,4), (3,4) gives 5, 7, 11. All dimensions a + b are at most 7.

4. Pyramids (`pyramid_excess`). A pyramid has one more vertex and one more dimension, so it has the same excess, and Lemma 2.1 applies.

5. Excesses 0 to 83 (`excess_0_to_83`). For d ≥ 16 each number N ≥ d + 1 of vertices occurs (`all_vertex_numbers`). So for d ≥ 49 each excess occurs. This does not use vertex sums.

=== STATEMENTS
Printed: "We call the number e=N-d-1 the excess of a d-polytope with N vertices."
* HasExcess d e : there is a projectively unique d-polytope with d + 1 + e vertices.
Printed: "A pyramid is a join with a point. So a pyramid over a projectively unique polytope is projectively unique (…), and it has the same excess as its base."
* pyramid_excess : HasExcess d e implies HasExcess (d + 1) e, for each d.
Printed: "The product of simplices of dimensions a and b is the dual of their direct sum. So it is projectively unique; it has dimension a+b and excess ab."
* product_hpoly_hpu, product_excess : for all natural numbers a, b (also for a = 0 or b = 0, where the product is a simplex). No cited theorem.
Printed: "For a,b≥2 consider the prisms over simplices of dimensions a-1 and b-1. Take the vertex sum of their duals at the vertices that correspond to a base of each prism, and take its dual. This is a projectively unique polytope with a+b+ab vertices and dimension a+b [McM, Section 6], so its excess is ab-1."
* second_hpoly_hpu, second_excess : for a, b ≥ 1 (the paper has a, b ≥ 2). No cited theorem.
Printed: "With (a,b)=(1,1),(1,2),(1,3),(2,2),(2,3),(2,4),(3,3),(2,5),(3,4) for the products and (a,b)=(2,3),(2,4),(3,4) for the second construction we get each excess from 1 to 12 in a dimension at most 7."
* excess_1_to_12 : for each e with 1 ≤ e ≤ 12 there is a dimension d ≤ 7 with HasExcess d e; the proof uses these twelve pairs.
Printed: "Vertex sums of at most seven of these polytopes and pyramids give each excess from 0 to 83 in each dimension d≥49."
* excess_0_to_83 : HasExcess d e for d ≥ 49 and e ≤ 83. The Lean proof uses Theorem 1.2 and prisms, not vertex sums.
Differences: (1) The words "is the dual of their direct sum" and "take the vertex sum of their duals … and take its dual" are not in this file. `ProductDual.product_is_dual` states the first ones, and `SecondConstruction.second_construction` the second ones. Here the second polytope is given by its vertex vectors. (2) The product is given by the vertex vectors (e_o, e_p, 1).
Reader verdicts:
- `CountingPolytopes.SimplexExcess.excess_1_to_12`: SAME, Section 7, excesses 1 to 12 in dimension at most 7: Each excess 1 to 12 in some dimension at most 7.
- `CountingPolytopes.SimplexExcess.product_hpoly_hpu`: STRONGER, Section 7, product of simplices: Product of simplices, all a,b >= 0; uniqueness holds under a one-way face condition, which is weaker than the printed hypothesis.
- `CountingPolytopes.SimplexExcess.second_excess`: STRONGER, Section 7, excess ab-1: Existence with a+b+ab vertices in dimension a+b, also for a=1 or b=1 (printed: a,b >= 2). It does not name the printed construction.
- `CountingPolytopes.SimplexExcess.second_hpoly_hpu`: WEAKER, Section 7, second construction: The explicit points are the vertices of a projectively unique polytope; missing: that this polytope is the printed one (dual of a vertex sum of duals of prisms). `CountingPolytopes.SecondConstruction.second_construction` has this.
- `CountingPolytopes.SimplexExcess.product_excess`: SAME, Section 7, excess ab: Dimension a+b and excess ab. The polytope is named as the product in `SimplexExcess.product_hpoly_hpu`, not here.
- `CountingPolytopes.SimplexExcess.pyramid_excess`: WEAKER, Section 7, a pyramid keeps the excess: Excess e in dimension d gives excess e in dimension d+1; missing: that the new polytope is the pyramid over the given one. `CountingPolytopes.SecondConstruction.pyramid_excess_printed` has this.
- `CountingPolytopes.SimplexExcess.excess_0_to_83`: SAME, Section 7, excesses 0 to 83 for d >= 49: Each excess 0 to 83 in each dimension d >= 49 (another proof than printed).
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/

open Module

namespace CountingPolytopes.SimplexExcess

/-- There is a projectively unique `d`-polytope with `d + 1 + e` vertices, that is, with the excess `e`. -/
def HasExcess (d e : ℕ) : Prop := ∃ v : Fin (d + 1 + e) → Fin d → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v

/-- The space of the vertex vectors in dimension `a + b`. -/
abbrev Sp (a b : ℕ) := (Fin a → ℝ) × (Fin b → ℝ) × ℝ

theorem finrank_Sp (a b : ℕ) : finrank ℝ (Sp a b) = a + b + 1 := by
  simp [Sp, Module.finrank_prod]; ring

/-- A linear map that takes the vectors `x'` to positive multiples of the vectors `x` gives the bijection. -/
theorem of_map {ι E E' : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [AddCommGroup E'] [Module ℝ E'] [FiniteDimensional ℝ E']
    (hd : finrank ℝ E' = finrank ℝ E) {x : ι → E} (hs : Submodule.span ℝ (Set.range x) = ⊤) {x' : ι → E'} (L : E' →ₗ[ℝ] E) (q : ι → ℝ) (hq : ∀ p, 0 < q p)
    (hL : ∀ p, L (x' p) = q p • x p) : ∃ (g : E ≃ₗ[ℝ] E') (k : ι → ℝ), ∀ i, 0 < k i ∧ x' i = k i • g (x i) := by
  have surj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact ⟨(q p)⁻¹ • x' p, by rw [map_smul, hL, smul_smul, inv_mul_cancel₀ (hq p).ne', one_smul]⟩
  let g : E' ≃ₗ[ℝ] E := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 surj, surj⟩
  refine ⟨g.symm, q, fun p => ⟨hq p, ?_⟩⟩
  rw [← map_smul, LinearEquiv.eq_symm_apply]
  exact hL p

/-! ## The forms on the space -/

/-- the coordinate `x_i` -/
def X (a b : ℕ) (i : Fin a) : Dual ℝ (Sp a b) := LinearMap.proj i ∘ₗ LinearMap.fst ℝ _ _
/-- the coordinate `y_j` -/
def Y (a b : ℕ) (j : Fin b) : Dual ℝ (Sp a b) := LinearMap.proj j ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _
/-- the last coordinate -/
def T (a b : ℕ) : Dual ℝ (Sp a b) := LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _

@[simp] theorem X_apply {a b : ℕ} (i : Fin a) (p : Sp a b) : X a b i p = p.1 i := rfl
@[simp] theorem Y_apply {a b : ℕ} (j : Fin b) (p : Sp a b) : Y a b j p = p.2.1 j := rfl
@[simp] theorem T_apply {a b : ℕ} (p : Sp a b) : T a b p = p.2.2 := rfl

theorem span_all {a b : ℕ} {S : Submodule ℝ (Sp a b)} (h1 : ∀ i, ((Pi.single i 1, 0, 0) : Sp a b) ∈ S) (h2 : ∀ j, ((0, Pi.single j 1, 0) : Sp a b) ∈ S)
    (h3 : ((0, 0, 1) : Sp a b) ∈ S) : S = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, y, t⟩ -
  have e : ((x, y, t) : Sp a b) = ∑ i, x i • ((Pi.single i 1, 0, 0) : Sp a b) + ∑ j, y j • ((0, Pi.single j 1, 0) : Sp a b) + t • (0, 0, 1) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext j; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · ext j; simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [e]
  exact S.add_mem (S.add_mem (S.sum_mem fun i _ => S.smul_mem _ (h1 i)) (S.sum_mem fun i _ => S.smul_mem _ (h2 i))) (S.smul_mem _ h3)

/-! ## The product of two simplices -/

/-- The vertices of the simplex of dimension `a`: the origin and the unit vectors. -/
def simplex (a : ℕ) : Option (Fin a) → Fin a → ℝ
  | none => 0
  | some i => Pi.single i 1

/-- The vertex vectors of the product of the simplices of dimensions `a` and `b`. -/
def product (a b : ℕ) : Option (Fin a) × Option (Fin b) → Sp a b := fun p => (simplex a p.1, simplex b p.2, 1)

/-- the form of the facet opposite to the vertex `o` of the first simplex -/
def D (a b : ℕ) : Option (Fin a) → Dual ℝ (Sp a b)
  | none => T a b - ∑ i, X a b i
  | some i => X a b i
/-- the form of the facet opposite to the vertex `p` of the second simplex -/
def F (a b : ℕ) : Option (Fin b) → Dual ℝ (Sp a b)
  | none => T a b - ∑ j, Y a b j
  | some j => Y a b j

theorem sum_simplex {a : ℕ} (o : Option (Fin a)) : ∑ i, simplex a o i = if o = none then 0 else 1 := by
  cases o <;> simp [simplex]

theorem D_product {a b : ℕ} (o : Option (Fin a)) (p : Option (Fin a) × Option (Fin b)) : D a b o (product a b p) = if o = p.1 then 1 else 0 := by
  obtain ⟨o', p'⟩ := p
  cases o with
  | none => simp only [D, LinearMap.sub_apply, LinearMap.sum_apply, X_apply, T_apply, product, sum_simplex]; cases o' <;> simp
  | some i => cases o' <;> simp [D, product, simplex, Pi.single_apply]

theorem F_product {a b : ℕ} (o : Option (Fin b)) (p : Option (Fin a) × Option (Fin b)) : F a b o (product a b p) = if o = p.2 then 1 else 0 := by
  obtain ⟨o', p'⟩ := p
  cases o with
  | none => simp only [F, LinearMap.sub_apply, LinearMap.sum_apply, Y_apply, T_apply, product, sum_simplex]; cases p' <;> simp
  | some i => cases p' <;> simp [F, product, simplex, Pi.single_apply]

theorem T_product {a b : ℕ} (p : Option (Fin a) × Option (Fin b)) : T a b (product a b p) = 1 := rfl

theorem product_hpoly (a b : ℕ) : PU6.HPoly (product a b) := by
  refine ⟨?_, ⟨T a b, fun p => by simp [product]⟩, ?_⟩
  · have m : ∀ p, product a b p ∈ Submodule.span ℝ (Set.range (product a b)) := fun p => Submodule.subset_span ⟨p, rfl⟩
    refine span_all (fun i => ?_) (fun j => ?_) ?_
    · have e : ((Pi.single i 1, 0, 0) : Sp a b) = product a b (some i, none) - product a b (none, none) := Prod.ext (by simp [product, simplex]) (Prod.ext (by simp [product, simplex]) (by simp [product]))
      rw [e]; exact Submodule.sub_mem _ (m _) (m _)
    · have e : ((0, Pi.single j 1, 0) : Sp a b) = product a b (none, some j) - product a b (none, none) := Prod.ext (by simp [product, simplex]) (Prod.ext (by simp [product, simplex]) (by simp [product]))
      rw [e]; exact Submodule.sub_mem _ (m _) (m _)
    · exact m (none, none)
  · intro p
    refine ⟨(T a b - D a b p.1) + (T a b - F a b p.2), ?_, fun q hq => ?_⟩
    · simp only [LinearMap.add_apply, LinearMap.sub_apply, D_product, F_product, T_product]; simp
    · simp only [LinearMap.add_apply, LinearMap.sub_apply, D_product, F_product, T_product]
      by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]
      exact hq (Prod.ext h1.symm h2.symm)

theorem product_hpu (a b : ℕ) : PU6.HPU (product a b) := by
  intro E' _ _ _ hd x' hF
  have hD : ∀ o, ∃ H' : Dual ℝ E', ∀ p, 0 ≤ H' (x' p) ∧ (H' (x' p) = 0 ↔ D a b o (product a b p) = 0) := fun o =>
    hF _ fun p => by rw [D_product]; split_ifs <;> norm_num
  have hG : ∀ o, ∃ H' : Dual ℝ E', ∀ p, 0 ≤ H' (x' p) ∧ (H' (x' p) = 0 ↔ F a b o (product a b p) = 0) := fun o =>
    hF _ fun p => by rw [F_product]; split_ifs <;> norm_num
  choose D' hD using hD
  choose F' hG using hG
  have D0 : ∀ o p, o ≠ p.1 → D' o (x' p) = 0 := fun o p h => (hD o p).2.2 (by rw [D_product, ite_eq_right h])
  have F0 : ∀ o p, o ≠ p.2 → F' o (x' p) = 0 := fun o p h => (hG o p).2.2 (by rw [F_product, ite_eq_right h])
  have D1 : ∀ p, 0 < D' p.1 (x' p) := fun p => lt_of_le_of_ne (hD _ p).1 fun h => by simpa [D_product] using (hD p.1 p).2.1 h.symm
  have F1 : ∀ p, 0 < F' p.2 (x' p) := fun p => lt_of_le_of_ne (hG _ p).1 fun h => by simpa [F_product] using (hG p.2 p).2.1 h.symm
  -- a relation between the forms
  have dep : ¬ LinearIndependent ℝ (Sum.elim D' F') := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Subspace.dual_finrank_eq, hd, finrank_Sp] at this
    simp at this; omega
  obtain ⟨c, hc, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 dep
  have rel : ∀ p, c (.inl p.1) * D' p.1 (x' p) + c (.inr p.2) * F' p.2 (x' p) = 0 := by
    intro p
    have h := congrArg (fun f : Dual ℝ E' => f (x' p)) hc
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h
    rw [Finset.sum_eq_single p.1 (fun o _ ho => by rw [D0 o p ho, mul_zero]) (by simp), Finset.sum_eq_single p.2 (fun o _ ho => by rw [F0 o p ho, mul_zero]) (by simp)] at h
    exact h
  have n0 : c (.inl none) ≠ 0 := by
    intro h
    have h1 : ∀ p, c (.inr p) = 0 := fun p => by
      have := rel (none, p)
      rw [h, zero_mul, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_right (F1 (none, p)).ne'
    have h2 : ∀ o, c (.inl o) = 0 := fun o => by
      have := rel (o, none)
      rw [h1, zero_mul, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_right (D1 (o, none)).ne'
    rcases i0 with o | p
    exacts [hi0 (h2 o), hi0 (h1 p)]
  let l : Option (Fin a) → ℝ := fun o => c (.inl o) / c (.inl none)
  let m : Option (Fin b) → ℝ := fun p => -c (.inr p) / c (.inl none)
  have rel' : ∀ p, l p.1 * D' p.1 (x' p) = m p.2 * F' p.2 (x' p) := fun p => by
    simp only [l, m, div_mul_eq_mul_div]; congr 1; linarith [rel p]
  have m1 : ∀ p, 0 < m p := fun p => by
    have h := rel' (none, p)
    simp only [show l none = 1 from div_self n0, one_mul] at h
    exact pos_of_mul_pos_left (h ▸ D1 (none, p)) (F1 (none, p)).le
  have l1 : ∀ o, 0 < l o := fun o => pos_of_mul_pos_left ((rel' (o, none)).symm ▸ mul_pos (m1 none) (F1 (o, none))) (D1 (o, none)).le
  refine of_map hd (product_hpoly a b).span ((LinearMap.pi fun i => l (some i) • D' (some i)).prod ((LinearMap.pi fun j => m (some j) • F' (some j)).prod (∑ o, l o • D' o)))
    (fun p => l p.1 * D' p.1 (x' p)) (fun p => mul_pos (l1 _) (D1 p)) fun p => ?_
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) ?_)
  · show l (some i) * D' (some i) (x' p) = l p.1 * D' p.1 (x' p) * simplex a p.1 i
    obtain ⟨o, q⟩ := p
    by_cases h : some i = o
    · subst h; simp [simplex]
    · rw [D0 _ (o, q) h]; cases o with
      | none => simp [simplex]
      | some k => simp [simplex, Pi.single_eq_of_ne (show i ≠ k from fun e => h (congrArg some e))]
  · show m (some j) * F' (some j) (x' p) = l p.1 * D' p.1 (x' p) * simplex b p.2 j
    rw [rel']
    obtain ⟨o, q⟩ := p
    by_cases h : some j = q
    · subst h; simp [simplex]
    · rw [F0 _ (o, q) h]; cases q with
      | none => simp [simplex]
      | some k => simp [simplex, Pi.single_eq_of_ne (show j ≠ k from fun e => h (congrArg some e))]
  · show (∑ o, l o • D' o) (x' p) = l p.1 * D' p.1 (x' p) * 1
    rw [LinearMap.sum_apply, Finset.sum_eq_single p.1 (fun o _ ho => by rw [LinearMap.smul_apply, D0 o p ho, smul_zero]) (by simp), mul_one]; rfl

/-- The product of two simplices is a projectively unique polytope. -/
theorem product_hpoly_hpu (a b : ℕ) : PU6.HPoly (product a b) ∧ PU6.HPU (product a b) := ⟨product_hpoly a b, product_hpu a b⟩

theorem hasExcess_of {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {d e : ℕ} (x : ι → E) (h1 : Fintype.card ι = d + 1 + e)
    (h2 : finrank ℝ E = d + 1) (h3 : PU6.HPoly x) (h4 : PU6.HPU x) : HasExcess d e := by
  let s : Fin (d + 1 + e) ≃ ι := (finCongr h1.symm).trans (Fintype.equivFin ι).symm
  exact PU6.affine_of_homog h2 (x ∘ s) (PU6.HPoly_equiv x s h3) (PU6.HPU_equiv x s h4)

/-- The product of the simplices of dimensions `a` and `b` has the dimension `a + b` and the excess `a b`. -/
theorem product_excess (a b : ℕ) : HasExcess (a + b) (a * b) :=
  hasExcess_of (product a b) (by simp; ring) (finrank_Sp a b) (product_hpoly a b) (product_hpu a b)

/-! ## The second construction -/

/-- The vertex vectors of the second polytope: `(e_i, 0, 0)`, `(0, f_j, 0)` and `(e_i, f_j, 1)`. -/
def second (a b : ℕ) : (Fin a ⊕ Fin b) ⊕ (Fin a × Fin b) → Sp a b
  | .inl (.inl i) => (Pi.single i 1, 0, 0)
  | .inl (.inr j) => (0, Pi.single j 1, 0)
  | .inr (i, j) => (Pi.single i 1, Pi.single j 1, 1)

theorem second_hpoly {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : PU6.HPoly (second a b) := by
  have sub1 : ∀ (n : ℕ) (i k : Fin n), 0 ≤ 1 - (Pi.single k (1 : ℝ) : Fin n → ℝ) i := fun n i k => by rw [Pi.single_apply]; split_ifs <;> norm_num
  refine ⟨?_, ⟨∑ i, X a b i + ∑ j, Y a b j, ?_⟩, ?_⟩
  · have m : ∀ p, second a b p ∈ Submodule.span ℝ (Set.range (second a b)) := fun p => Submodule.subset_span ⟨p, rfl⟩
    refine span_all (fun i => m (.inl (.inl i))) (fun j => m (.inl (.inr j))) ?_
    simpa [second] using Submodule.sub_mem _ (Submodule.sub_mem _ (m (.inr (⟨0, ha⟩, ⟨0, hb⟩))) (m (.inl (.inl ⟨0, ha⟩)))) (m (.inl (.inr ⟨0, hb⟩)))
  · rintro ((i | j) | ⟨i, j⟩) <;> simp [second, LinearMap.sum_apply]
  · rintro ((i | j) | ⟨i, j⟩)
    · refine ⟨∑ i, X a b i - X a b i + ∑ j, Y a b j + T a b, by simp [second, LinearMap.sum_apply], ?_⟩
      rintro ((k | l) | ⟨k, l⟩) h
      · have : i ≠ k := fun e => h (by rw [e])
        simp [second, LinearMap.sum_apply, this]
      · simp [second, LinearMap.sum_apply]
      · have := sub1 a i k
        simp [second, LinearMap.sum_apply]; linarith
    · refine ⟨∑ i, X a b i + (∑ j, Y a b j - Y a b j) + T a b, by simp [second, LinearMap.sum_apply], ?_⟩
      rintro ((k | l) | ⟨k, l⟩) h
      · simp [second, LinearMap.sum_apply]
      · have : j ≠ l := fun e => h (by rw [e])
        simp [second, LinearMap.sum_apply, this]
      · have := sub1 b j l
        simp [second, LinearMap.sum_apply]; linarith
    · refine ⟨(∑ i, X a b i - X a b i) + (∑ j, Y a b j - Y a b j) + (∑ i, X a b i - T a b) + (∑ j, Y a b j - T a b), by simp [second, LinearMap.sum_apply], ?_⟩
      rintro ((k | l) | ⟨k, l⟩) h
      · have := sub1 a i k
        simp [second, LinearMap.sum_apply]; linarith
      · have := sub1 b j l
        simp [second, LinearMap.sum_apply]; linarith
      · by_cases e : i = k
        · have : j ≠ l := fun e' => h (by rw [e, e'])
          simp [second, LinearMap.sum_apply, this, e]
        · have := sub1 b j l
          simp [second, LinearMap.sum_apply, e]; linarith

/-- The relation between the forms of one half of the second polytope. -/
theorem half {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] {E' : Type} [AddCommGroup E'] [Module ℝ E'] [FiniteDimensional ℝ E']
    (hd : finrank ℝ E' < Fintype.card I + Fintype.card J + 2) (X' : I → Dual ℝ E') (Y' : J → Dual ℝ E') (T' S' : Dual ℝ E') (A : I → E') (B : J → E') (C : I → J → E')
    (XA : ∀ i, 0 < X' i (A i)) (XA0 : ∀ i k, i ≠ k → X' i (A k) = 0) (XB : ∀ i j, X' i (B j) = 0) (XC : ∀ i j, 0 < X' i (C i j)) (XC0 : ∀ i k j, i ≠ k → X' i (C k j) = 0)
    (YA : ∀ j i, Y' j (A i) = 0) (YB : ∀ j, 0 < Y' j (B j)) (YB0 : ∀ j l, j ≠ l → Y' j (B l) = 0)
    (TA : ∀ i, T' (A i) = 0) (TB : ∀ j, T' (B j) = 0) (TC : ∀ i j, 0 < T' (C i j)) (SA : ∀ i, 0 < S' (A i)) (SB : ∀ j, S' (B j) = 0) (SC : ∀ i j, S' (C i j) = 0) :
    ∃ (l : I → ℝ) (t : ℝ), (∀ i, 0 < l i) ∧ 0 < t ∧ ∀ i j, l i * X' i (C i j) = t * T' (C i j) := by
  classical
  have dep : ¬ LinearIndependent ℝ (Sum.elim (Sum.elim X' Y') ![T', S']) := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Subspace.dual_finrank_eq] at this
    simp at this; omega
  obtain ⟨c, hc, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 dep
  have ev : ∀ v, ∑ i, c (.inl (.inl i)) * X' i v + ∑ j, c (.inl (.inr j)) * Y' j v + (c (.inr 0) * T' v + c (.inr 1) * S' v) = 0 := by
    intro v
    have h := congrArg (fun f : Dual ℝ E' => f v) hc
    simpa [Fintype.sum_sum_type, LinearMap.sum_apply] using h
  have cY : ∀ j, c (.inl (.inr j)) = 0 := fun j => by
    have h := ev (B j)
    rw [Finset.sum_eq_zero (fun i _ => by rw [XB, mul_zero]), Finset.sum_eq_single j (fun l _ hl => by rw [YB0 l j hl, mul_zero]) (by simp), TB, SB] at h
    exact (mul_eq_zero.1 (by linarith)).resolve_right (YB j).ne'
  have eA : ∀ i, c (.inl (.inl i)) * X' i (A i) + c (.inr 1) * S' (A i) = 0 := fun i => by
    have h := ev (A i)
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [XA0 k i hk, mul_zero]) (by simp), Finset.sum_eq_zero (fun j _ => by rw [YA, mul_zero]), TA] at h
    linarith
  have eC : ∀ i j, c (.inl (.inl i)) * X' i (C i j) + c (.inr 0) * T' (C i j) = 0 := fun i j => by
    have h := ev (C i j)
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [XC0 k i j hk, mul_zero]) (by simp), Finset.sum_eq_zero (fun l _ => by rw [cY, zero_mul]), SC] at h
    linarith
  obtain ⟨i1⟩ := ‹Nonempty I›
  obtain ⟨j1⟩ := ‹Nonempty J›
  have s0 : c (.inr 1) ≠ 0 := by
    intro h
    have h1 : ∀ i, c (.inl (.inl i)) = 0 := fun i => by
      have := eA i
      rw [h, zero_mul, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_right (XA i).ne'
    have h2 : c (.inr 0) = 0 := by
      have := eC i1 j1
      rw [h1, zero_mul, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_right (TC i1 j1).ne'
    rcases i0 with (i | j) | k
    · exact hi0 (h1 i)
    · exact hi0 (cY j)
    · fin_cases k
      exacts [hi0 h2, hi0 h]
  have l1 : ∀ i, 0 < -c (.inl (.inl i)) / c (.inr 1) := fun i => by
    refine pos_of_mul_pos_left (b := X' i (A i)) ?_ (XA i).le
    have : -c (.inl (.inl i)) / c (.inr 1) * X' i (A i) = S' (A i) := by
      rw [div_mul_eq_mul_div, div_eq_iff s0]; linarith [eA i]
    rw [this]; exact SA i
  have e : ∀ i j, -c (.inl (.inl i)) / c (.inr 1) * X' i (C i j) = c (.inr 0) / c (.inr 1) * T' (C i j) := fun i j => by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]; congr 1; linarith [eC i j]
  exact ⟨fun i => -c (.inl (.inl i)) / c (.inr 1), c (.inr 0) / c (.inr 1), l1, pos_of_mul_pos_left (e i1 j1 ▸ mul_pos (l1 i1) (XC i1 j1)) (TC i1 j1).le, e⟩

theorem second_hpu {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : PU6.HPU (second a b) := by
  intro E' _ _ _ hd x' hF
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have s1 : ∀ (n : ℕ) (i k : Fin n), 0 ≤ (Pi.single k (1 : ℝ) : Fin n → ℝ) i := fun n i k => by rw [Pi.single_apply]; split_ifs <;> norm_num
  obtain ⟨X', hX⟩ := Classical.axiomOfChoice fun i => hF (X a b i) (by rintro ((k | l) | ⟨k, l⟩) <;> simp [second, s1])
  obtain ⟨Y', hY⟩ := Classical.axiomOfChoice fun j => hF (Y a b j) (by rintro ((k | l) | ⟨k, l⟩) <;> simp [second, s1])
  obtain ⟨T', hT⟩ := hF (T a b) (by rintro ((k | l) | ⟨k, l⟩) <;> simp [second])
  obtain ⟨S', hS⟩ := hF (∑ i, X a b i - T a b) (by rintro ((k | l) | ⟨k, l⟩) <;> simp [second, LinearMap.sum_apply])
  obtain ⟨R', hR⟩ := hF (∑ j, Y a b j - T a b) (by rintro ((k | l) | ⟨k, l⟩) <;> simp [second, LinearMap.sum_apply])
  have pos : ∀ {G : Dual ℝ E'} {H : Dual ℝ (Sp a b)}, (∀ p, 0 ≤ G (x' p) ∧ (G (x' p) = 0 ↔ H (second a b p) = 0)) → ∀ p, H (second a b p) ≠ 0 → 0 < G (x' p) :=
    fun h p hp => lt_of_le_of_ne (h p).1 fun e => hp ((h p).2.1 e.symm)
  have XA := fun i => pos (hX i) (.inl (.inl i)) (by simp [second])
  have XA0 : ∀ i k, i ≠ k → X' i (x' (.inl (.inl k))) = 0 := fun i k h => (hX i _).2.2 (by simp [second, h])
  have XB : ∀ i j, X' i (x' (.inl (.inr j))) = 0 := fun i j => (hX i _).2.2 (by simp [second])
  have XC := fun i j => pos (hX i) (.inr (i, j)) (by simp [second])
  have XC0 : ∀ i k j, i ≠ k → X' i (x' (.inr (k, j))) = 0 := fun i k j h => (hX i _).2.2 (by simp [second, h])
  have YB := fun j => pos (hY j) (.inl (.inr j)) (by simp [second])
  have YB0 : ∀ j l, j ≠ l → Y' j (x' (.inl (.inr l))) = 0 := fun j l h => (hY j _).2.2 (by simp [second, h])
  have YA : ∀ j i, Y' j (x' (.inl (.inl i))) = 0 := fun j i => (hY j _).2.2 (by simp [second])
  have YC := fun j i => pos (hY j) (.inr (i, j)) (by simp [second])
  have YC0 : ∀ j l i, j ≠ l → Y' j (x' (.inr (i, l))) = 0 := fun j l i h => (hY j _).2.2 (by simp [second, h])
  have TA : ∀ i, T' (x' (.inl (.inl i))) = 0 := fun i => (hT _).2.2 (by simp [second])
  have TB : ∀ j, T' (x' (.inl (.inr j))) = 0 := fun j => (hT _).2.2 (by simp [second])
  have TC := fun i j => pos hT (.inr (i, j)) (by simp [second])
  have SA := fun i => pos hS (.inl (.inl i)) (by simp [second, LinearMap.sum_apply])
  have SB : ∀ j, S' (x' (.inl (.inr j))) = 0 := fun j => (hS _).2.2 (by simp [second, LinearMap.sum_apply])
  have SC : ∀ i j, S' (x' (.inr (i, j))) = 0 := fun i j => (hS _).2.2 (by simp [second, LinearMap.sum_apply])
  have RB := fun j => pos hR (.inl (.inr j)) (by simp [second, LinearMap.sum_apply])
  have RA : ∀ i, R' (x' (.inl (.inl i))) = 0 := fun i => (hR _).2.2 (by simp [second, LinearMap.sum_apply])
  have RC : ∀ i j, R' (x' (.inr (i, j))) = 0 := fun i j => (hR _).2.2 (by simp [second, LinearMap.sum_apply])
  have fr : finrank ℝ E' = a + b + 1 := hd.trans (finrank_Sp a b)
  obtain ⟨l, t, l1, t1, el⟩ := half (by simp [fr]) X' Y' T' S' (fun i => x' (.inl (.inl i))) (fun j => x' (.inl (.inr j))) (fun i j => x' (.inr (i, j)))
    XA XA0 XB XC XC0 YA YB YB0 TA TB TC SA SB SC
  obtain ⟨m, r, m1, r1, em⟩ := half (by simp [fr]; omega) Y' X' T' R' (fun j => x' (.inl (.inr j))) (fun i => x' (.inl (.inl i))) (fun j i => x' (.inr (i, j)))
    YB YB0 YA YC YC0 XB XA XA0 TB TA (fun j i => TC i j) RB RA (fun j i => RC i j)
  have em' : ∀ i j, t / r * m j * Y' j (x' (.inr (i, j))) = t * T' (x' (.inr (i, j))) := fun i j => by
    rw [mul_assoc, em j i, ← mul_assoc, div_mul_cancel₀ _ r1.ne']
  have m2 : ∀ j, 0 < t / r * m j := fun j => mul_pos (div_pos t1 r1) (m1 j)
  let q : (Fin a ⊕ Fin b) ⊕ (Fin a × Fin b) → ℝ
    | .inl (.inl i) => l i * X' i (x' (.inl (.inl i)))
    | .inl (.inr j) => t / r * m j * Y' j (x' (.inl (.inr j)))
    | .inr p => t * T' (x' (.inr p))
  refine of_map hd (second_hpoly ha hb).span ((LinearMap.pi fun i => l i • X' i).prod ((LinearMap.pi fun j => (t / r * m j) • Y' j).prod (t • T'))) q ?_ ?_
  · rintro ((i | j) | ⟨i, j⟩)
    exacts [mul_pos (l1 i) (XA i), mul_pos (m2 j) (YB j), mul_pos t1 (TC i j)]
  · rintro ((i | j) | ⟨i, j⟩)
    · refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun k => ?_) ?_)
      · show l k * X' k (x' (.inl (.inl i))) = l i * X' i (x' (.inl (.inl i))) * (Pi.single i (1 : ℝ) : Fin a → ℝ) k
        by_cases h : k = i
        · subst h; simp
        · rw [XA0 k i h, Pi.single_eq_of_ne h, mul_zero, mul_zero]
      · show t / r * m k * Y' k (x' (.inl (.inl i))) = _ * 0
        rw [YA, mul_zero, mul_zero]
      · show t * T' (x' (.inl (.inl i))) = _ * 0
        rw [TA, mul_zero, mul_zero]
    · refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun k => ?_) ?_)
      · show l k * X' k (x' (.inl (.inr j))) = _ * 0
        rw [XB, mul_zero, mul_zero]
      · show t / r * m k * Y' k (x' (.inl (.inr j))) = t / r * m j * Y' j (x' (.inl (.inr j))) * (Pi.single j (1 : ℝ) : Fin b → ℝ) k
        by_cases h : k = j
        · subst h; simp
        · rw [YB0 k j h, Pi.single_eq_of_ne h, mul_zero, mul_zero]
      · show t * T' (x' (.inl (.inr j))) = _ * 0
        rw [TB, mul_zero, mul_zero]
    · refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun k => ?_) ?_)
      · show l k * X' k (x' (.inr (i, j))) = t * T' (x' (.inr (i, j))) * (Pi.single i (1 : ℝ) : Fin a → ℝ) k
        by_cases h : k = i
        · subst h; rw [Pi.single_eq_same, mul_one]; exact el k j
        · rw [XC0 k i j h, Pi.single_eq_of_ne h, mul_zero, mul_zero]
      · show t / r * m k * Y' k (x' (.inr (i, j))) = t * T' (x' (.inr (i, j))) * (Pi.single j (1 : ℝ) : Fin b → ℝ) k
        by_cases h : k = j
        · subst h; rw [Pi.single_eq_same, mul_one]; exact em' i k
        · rw [YC0 k j i h, Pi.single_eq_of_ne h, mul_zero, mul_zero]
      · show t * T' (x' (.inr (i, j))) = t * T' (x' (.inr (i, j))) * 1
        rw [mul_one]

/-- The second construction gives a projectively unique polytope. -/
theorem second_hpoly_hpu {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : PU6.HPoly (second a b) ∧ PU6.HPU (second a b) := ⟨second_hpoly ha hb, second_hpu ha hb⟩

/-- The second polytope has the dimension `a + b`, the number `a + b + a b` of vertices and the excess `a b - 1`. -/
theorem second_excess {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Fintype.card ((Fin a ⊕ Fin b) ⊕ (Fin a × Fin b)) = a + b + a * b ∧ HasExcess (a + b) (a * b - 1) := by
  refine ⟨by simp, hasExcess_of (second a b) ?_ (finrank_Sp a b) (second_hpoly ha hb) (second_hpu ha hb)⟩
  have : 0 < a * b := Nat.mul_pos ha hb
  simp; omega

/-! ## The excesses -/

theorem pyramid_over {I : Type} {d : ℕ} (w : I → Fin d → ℝ) : PL.U1.IsPyramidOver w (PT4.G.pyr w) := by
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    { toFun := fun x => Fin.snoc (α := fun _ => ℝ) x 0
      map_add' := by
        intro x y
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
      map_smul' := by
        intro c x
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j <;> simp }
  refine ⟨L.toAffineMap, fun x y h => ?_, fun _ => rfl, ?_⟩
  · change (Fin.snoc (α := fun _ => ℝ) x 0 : Fin (d + 1) → ℝ) = Fin.snoc (α := fun _ => ℝ) y 0 at h
    funext j
    simpa using congrFun h j.castSucc
  · rintro ⟨x, h⟩
    have h1 : (Fin.snoc (α := fun _ => ℝ) x 0 : Fin (d + 1) → ℝ) (Fin.last d) = (Fin.snoc (α := fun _ => ℝ) 0 1 : Fin (d + 1) → ℝ) (Fin.last d) := congrFun h (Fin.last d)
    simp at h1

/-- A pyramid has the same excess as its base. -/
theorem pyramid_excess {d e : ℕ} (h : HasExcess d e) : HasExcess (d + 1) e := by
  obtain ⟨v, h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := CountingPolytopes.lem_pyr h1 h2 (pyramid_over v)
  let s : Fin (d + 1 + 1 + e) ≃ Option (Fin (d + 1 + e)) := (finCongr (by simp; omega)).trans (Fintype.equivFin (Option (Fin (d + 1 + e)))).symm
  refine ⟨PT4.G.pyr v ∘ s, ⟨by rw [s.surjective.range_comp]; exact h3.1, h3.2.comp_embedding s.toEmbedding⟩, ?_⟩
  exact PL.U3.proj_unique (σ := s.symm) ⟨LinearEquiv.refl ℝ _, fun _ => 1, fun i => ⟨one_pos, by simp⟩⟩ h4

/-- Each excess from 1 to 12 occurs in a dimension at most 7. -/
theorem excess_1_to_12 (e : ℕ) (h1 : 1 ≤ e) (h2 : e ≤ 12) : ∃ d ≤ 7, HasExcess d e := by
  interval_cases e
  · exact ⟨2, by norm_num, product_excess 1 1⟩
  · exact ⟨3, by norm_num, product_excess 1 2⟩
  · exact ⟨4, by norm_num, product_excess 1 3⟩
  · exact ⟨4, by norm_num, product_excess 2 2⟩
  · exact ⟨5, by norm_num, (second_excess (a := 2) (b := 3) (by norm_num) (by norm_num)).2⟩
  · exact ⟨5, by norm_num, product_excess 2 3⟩
  · exact ⟨6, by norm_num, (second_excess (a := 2) (b := 4) (by norm_num) (by norm_num)).2⟩
  · exact ⟨6, by norm_num, product_excess 2 4⟩
  · exact ⟨6, by norm_num, product_excess 3 3⟩
  · exact ⟨7, by norm_num, product_excess 2 5⟩
  · exact ⟨7, by norm_num, (second_excess (a := 3) (b := 4) (by norm_num) (by norm_num)).2⟩
  · exact ⟨7, by norm_num, product_excess 3 4⟩

/-- Each excess from 0 to 83 occurs in each dimension `d ≥ 49`. -/
theorem excess_0_to_83 (d : ℕ) (hd : 49 ≤ d) (e : ℕ) (_he : e ≤ 83) : HasExcess d e :=
  AllVertexNumbers.all_vertex_numbers d (by omega) (d + 1 + e) (by omega)

end CountingPolytopes.SimplexExcess
