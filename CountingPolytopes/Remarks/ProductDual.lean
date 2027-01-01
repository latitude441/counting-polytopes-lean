/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.SecondConstruction

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 7 of "Projective uniqueness and the number of convex polytopes": the product of two simplices is the dual of their direct sum

SOURCE. Section 7, "The excess": "The product of simplices of dimensions a and b is the dual of their direct sum."

=== HAND PROOF
Let `X_o` and `Y_p` be the coordinates of the space `ℝ^a × ℝ^b × ℝ` completed by `X_none = T - ∑X_i` and `Y_none = T - ∑Y_j`; these are the forms `D o` and `F p`. At the vertex `(e_o, e_p, 1)` of the product, `D o'` is 1 for `o' = o` and 0 otherwise, and `F p'` is 1 for `p' = p` and
0 otherwise.
(1) So a combination `∑ c_o D_o` has the value `c_o` at the vertex `(o, p)`. If it is 0, all `c_o` are 0. The same holds for the `F p`.
(2) If `∑ c_o D_o = ∑ d_p F_p`, the values at the vertices give `c_o = d_p` for all `o, p`. So the form is a multiple of `∑ D_o = T = ∑ F_p`.
(3) The forms span the dual space, because the form `f` is `∑_o f(o, none) D_o + ∑_p (f(none, p) - f(none, none)) F_p`. All forms are positive at the sum of the vertices. If we omit one form `D o` (or `F p`), the sum of the vertices with first name not `o` (second name not `p`) is a point at which
this form is 0 and all others are positive. So each form is a vertex of the convex hull.
(4) If all `D_o, F_p` are nonnegative at a point `P`, let `T = T(P)`. For `T > 0` the numbers `D_o(P)F_p(P)/T` are nonnegative coefficients: their sums over `p` and over `o` are `D_o(P)` and `F_p(P)`, and the forms separate points. For `T = 0` all values are 0, so `P = 0`. The other direction is clear.
For a form `f` that is nonnegative at all vertices let `f(o₀, none)` be the least of the values `f(o, none)`. Then `f = ∑_o (f(o, none) - f(o₀, none)) D_o + ∑_p f(o₀, p) F_p` with nonnegative coefficients.
(5) is `SimplexExcess.product_hpoly_hpu` and a count.

=== FIDELITY
Printed text: "The product of simplices of dimensions a and b is the dual of their direct sum. So it is projectively unique; it has dimension a+b and excess ab."
Lean: a polytope of dimension `m` is given by the vectors of its vertices in a space of dimension `m + 1` (`PU6.HPoly`), as in `SecondConstruction.second_construction`. `Cone v` is the set of the nonnegative combinations of the vectors `v`. The dual of the polytope with the vertex vectors `f`
is the set of the points at which all `f` are nonnegative. The direct sum of a simplex of dimension `a` and one of dimension `b` is the convex hull of copies whose affine spans meet in exactly one point that is a relative interior point of both. For vectors: the linear spans meet in the line of the vector
`T`, and `T` is a combination with positive coefficients of the vertex vectors of each simplex. The product has the vertex vectors `(e_o, e_p, 1)`, `SimplexExcess.product a b`. The last clause gives the excess `ab = N - (a + b) - 1`. The projective uniqueness is proved for the product itself, so no theorem
of McMullen is used.
Reader verdicts:
- `CountingPolytopes.ProductDual.product_is_dual`: SAME, Section 7, the product of two simplices is the dual of their direct sum: Duality of the cones both ways, the product is projectively unique, dimension a+b, a+b+1+ab vertices (excess ab), for all a, b >= 1. This is all of the two printed sentences.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

open Module CountingPolytopes.SimplexExcess CountingPolytopes.SecondConstruction

namespace CountingPolytopes.ProductDual

/-- the vertex vectors of the direct sum: the vectors `D o` of a simplex of dimension `a` and the vectors `F p` of a simplex of dimension `b`, in the dual space -/
def dsum (a b : ℕ) : Option (Fin a) ⊕ Option (Fin b) → Dual ℝ (Sp a b) := Sum.elim (D a b) (F a b)

variable {a b : ℕ}

theorem sum_D : ∑ o, D a b o = T a b := by rw [Fintype.sum_option]; simp [D]
theorem sum_F : ∑ o, F a b o = T a b := by rw [Fintype.sum_option]; simp [F]

/-- the forms separate the points of the space -/
theorem ext_forms {p q : Sp a b} (h1 : ∀ o, D a b o p = D a b o q) (h2 : ∀ o, F a b o p = F a b o q) : p = q := by
  refine Prod.ext (funext fun i => h1 (some i)) (Prod.ext (funext fun i => h2 (some i)) ?_)
  have h : ∀ p : Sp a b, p.2.2 = ∑ o, D a b o p := fun p => by rw [← LinearMap.sum_apply, sum_D]; rfl
  rw [h p, h q]
  exact Finset.sum_congr rfl fun o _ => h1 o

theorem D_comb (c : Option (Fin a) × Option (Fin b) → ℝ) (o : Option (Fin a)) : D a b o (∑ q, c q • product a b q) = ∑ p, c (o, p) := by
  rw [map_sum, Fintype.sum_prod_type, Finset.sum_eq_single o]
  · simp [D_product]
  · intro o' _ h
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [map_smul, D_product]; simp [h.symm]
  · simp

theorem F_comb (c : Option (Fin a) × Option (Fin b) → ℝ) (p : Option (Fin b)) : F a b p (∑ q, c q • product a b q) = ∑ o, c (o, p) := by
  rw [map_sum, Fintype.sum_prod_type_right, Finset.sum_eq_single p]
  · simp [F_product]
  · intro p' _ h
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [map_smul, F_product]; simp [h.symm]
  · simp

/-- the forms of the direct sum describe the product -/
theorem dual_sum (p : Sp a b) : (∀ f, 0 ≤ dsum a b f p) ↔ p ∈ Cone (product a b) := by
  constructor
  · intro h
    have hx : ∀ o, 0 ≤ D a b o p := fun o => h (.inl o)
    have hy : ∀ o, 0 ≤ F a b o p := fun o => h (.inr o)
    have sx : ∑ o, D a b o p = p.2.2 := by rw [← LinearMap.sum_apply, sum_D]; rfl
    have sy : ∑ o, F a b o p = p.2.2 := by rw [← LinearMap.sum_apply, sum_F]; rfl
    have ht : 0 ≤ p.2.2 := by rw [← sx]; exact Finset.sum_nonneg fun o _ => hx o
    have z : ∀ u : ℝ, 0 ≤ u → u ≤ p.2.2 → u * p.2.2 / p.2.2 = u := fun u u0 u1 => by
      rcases ht.eq_or_lt with e | e
      · have : u = 0 := le_antisymm (by rw [e]; exact u1) u0
        rw [this]; simp
      · exact mul_div_cancel_right₀ _ e.ne'
    refine ⟨fun q => D a b q.1 p * F a b q.2 p / p.2.2, fun q => div_nonneg (mul_nonneg (hx _) (hy _)) ht, ext_forms (fun o => ?_) fun o => ?_⟩
    · rw [D_comb]
      simp only
      rw [← Finset.sum_div, ← Finset.mul_sum, sy, z _ (hx o) (by rw [← sx]; exact Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ o))]
    · rw [F_comb]
      simp only
      rw [← Finset.sum_div, ← Finset.sum_mul, sx, mul_comm, z _ (hy o) (by rw [← sy]; exact Finset.single_le_sum (fun j _ => hy j) (Finset.mem_univ o))]
  · rintro ⟨c, hc, rfl⟩ (o | o)
    · show 0 ≤ D a b o _
      rw [D_comb]; exact Finset.sum_nonneg fun q _ => hc _
    · show 0 ≤ F a b o _
      rw [F_comb]; exact Finset.sum_nonneg fun q _ => hc _

theorem span_product : Submodule.span ℝ (Set.range (product a b)) = ⊤ := (product_hpoly a b).1

/-- the vertices of the product describe the direct sum -/
theorem dual_product (f : Dual ℝ (Sp a b)) : (∀ q, 0 ≤ f (product a b q)) ↔ f ∈ Cone (dsum a b) := by
  constructor
  · intro h
    obtain ⟨o0, h0⟩ := Finite.exists_min fun o => f (product a b (o, none))
    have add : ∀ o p, f (product a b (o, p)) = f (product a b (o, none)) + (f (product a b (none, p)) - f (product a b (none, none))) := fun o p => by
      rw [← map_sub, ← map_add]; congr 1
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [product, simplex]
    refine ⟨Sum.elim (fun o => f (product a b (o, none)) - f (product a b (o0, none))) fun p => f (product a b (o0, p)), ?_, ?_⟩
    · rintro (o | p)
      · exact sub_nonneg.2 (h0 o)
      · exact h _
    · refine LinearMap.ext_on_range span_product fun q => ?_
      obtain ⟨o, p⟩ := q
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, dsum, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, D_product, F_product, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [add o p, add o0 p]; ring
  · rintro ⟨c, hc, rfl⟩ q
    rw [LinearMap.sum_apply]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [LinearMap.smul_apply, smul_eq_mul]
    refine mul_nonneg (hc i) ?_
    rcases i with o | o
    · show 0 ≤ D a b o _
      rw [D_product]; split_ifs <;> norm_num
    · show 0 ≤ F a b o _
      rw [F_product]; split_ifs <;> norm_num

theorem D_at (c : Option (Fin a) → ℝ) (q : Option (Fin a) × Option (Fin b)) : (∑ o, c o • D a b o) (product a b q) = c q.1 := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, D_product, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
theorem F_at (c : Option (Fin b) → ℝ) (q : Option (Fin a) × Option (Fin b)) : (∑ o, c o • F a b o) (product a b q) = c q.2 := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, F_product, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem T_ne : T a b ≠ 0 := fun h => by have := LinearMap.congr_fun h (product a b (none, none)); rw [T_product] at this; exact one_ne_zero this

/-- the spans of the two simplices meet in the line of `T` -/
theorem spans_meet : Submodule.span ℝ (Set.range (D a b)) ⊓ Submodule.span ℝ (Set.range (F a b)) = Submodule.span ℝ {T a b} := by
  apply le_antisymm
  · rintro f ⟨h1, h2⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h2
    have e : ∀ o p, c o = d p := fun o p => by rw [← D_at c (o, p), ← F_at d (o, p), hc, hd]
    refine Submodule.mem_span_singleton.2 ⟨d none, ?_⟩
    rw [← hc, ← sum_D, Finset.smul_sum]
    exact Finset.sum_congr rfl fun o _ => by rw [e o none]
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨?_, ?_⟩
    · rw [← sum_D]; exact Submodule.sum_mem _ fun o _ => Submodule.subset_span ⟨o, rfl⟩
    · rw [← sum_F]; exact Submodule.sum_mem _ fun o _ => Submodule.subset_span ⟨o, rfl⟩

/-- the vectors of the direct sum are the vertex vectors of a polytope -/
theorem dsum_hpoly (ha : 1 ≤ a) (hb : 1 ≤ b) : PU6.HPoly (dsum a b) := by
  have pos : ∀ (c : Option (Fin a) × Option (Fin b) → ℝ) f, dsum a b f (∑ q, c q • product a b q) = f.elim (fun o => ∑ p, c (o, p)) fun p => ∑ o, c (o, p) := by
    rintro c (o | p)
    · exact D_comb c o
    · exact F_comb c p
  refine ⟨?_, ⟨Dual.eval ℝ _ (∑ q, (1 : ℝ) • product a b q), fun f => ?_⟩, ?_⟩
  · rw [eq_top_iff]
    intro f _
    -- each form is a combination: use the values at the vertices of the product
    have h : f = ∑ o, f (product a b (o, none)) • D a b o + ∑ p, (f (product a b (none, p)) - f (product a b (none, none))) • F a b p := by
      refine LinearMap.ext_on_range span_product fun q => ?_
      rw [LinearMap.add_apply, D_at, F_at, ← map_sub, ← map_add]
      congr 1
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [product, simplex]
    rw [h]
    exact Submodule.add_mem _ (Submodule.sum_mem _ fun o _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl o, rfl⟩))
      (Submodule.sum_mem _ fun o _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr o, rfl⟩))
  · rw [Dual.eval_apply, pos]
    rcases f with o | p <;> simp <;> positivity
  · have : Nontrivial (Option (Fin a)) := ⟨none, some ⟨0, ha⟩, by simp⟩
    have : Nontrivial (Option (Fin b)) := ⟨none, some ⟨0, hb⟩, by simp⟩
    rintro (o0 | p0)
    · obtain ⟨o1, h1⟩ := exists_ne o0
      refine ⟨Dual.eval ℝ _ (∑ q, (if q.1 = o0 then (0 : ℝ) else 1) • product a b q), ?_, fun f hf => ?_⟩
      · rw [Dual.eval_apply, pos]; simp
      · rw [Dual.eval_apply, pos]
        rcases f with o | p
        · have : o ≠ o0 := fun e => hf (by rw [e])
          simp [this]; positivity
        · exact Finset.sum_pos' (fun o _ => by dsimp only; split_ifs <;> norm_num) ⟨o1, Finset.mem_univ _, by simp [h1]⟩
    · obtain ⟨p1, h1⟩ := exists_ne p0
      refine ⟨Dual.eval ℝ _ (∑ q, (if q.2 = p0 then (0 : ℝ) else 1) • product a b q), ?_, fun f hf => ?_⟩
      · rw [Dual.eval_apply, pos]; simp
      · rw [Dual.eval_apply, pos]
        rcases f with o | p
        · exact Finset.sum_pos' (fun o _ => by dsimp only; split_ifs <;> norm_num) ⟨p1, Finset.mem_univ _, by simp [h1]⟩
        · have : p ≠ p0 := fun e => hf (by rw [e])
          simp [this]; positivity

/-- **The product of two simplices is the dual of their direct sum.** Let `a, b ≥ 1`. (1) The `a + 1` vectors `D o` are independent, and so are the `b + 1` vectors `F p`: they are the vertex vectors of a simplex of dimension `a` and of one of dimension `b`.
(2) Their spans meet exactly in the line of the vector `T ≠ 0`, and `T` is the sum of all `D o` and the sum of all `F p`. So the affine spans of the two simplices meet in one point, and it is a relative interior point of both. (3) All these vectors together
are the vertex vectors of a polytope in the space of dimension `a + b + 1`: the direct sum. (4) A point is in the cone of the product if and only if all vectors of the direct sum are nonnegative at it, and a form is in the cone of the direct sum if and only if
it is nonnegative at all vertices of the product. (5) The product is a projectively unique polytope of dimension `a + b` with `(a + 1)(b + 1) = (a + b) + 1 + ab` vertices. -/
theorem product_is_dual (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (LinearIndependent ℝ (D a b) ∧ LinearIndependent ℝ (F a b)) ∧
    (Submodule.span ℝ (Set.range (D a b)) ⊓ Submodule.span ℝ (Set.range (F a b)) = Submodule.span ℝ {T a b} ∧ T a b ≠ 0 ∧ T a b = ∑ o, D a b o ∧ T a b = ∑ p, F a b p) ∧
    (PU6.HPoly (dsum a b) ∧ finrank ℝ (Dual ℝ (Sp a b)) = a + b + 1) ∧
    ((∀ p : Sp a b, p ∈ Cone (product a b) ↔ ∀ f, 0 ≤ dsum a b f p) ∧ ∀ f : Dual ℝ (Sp a b), f ∈ Cone (dsum a b) ↔ ∀ q, 0 ≤ f (product a b q)) ∧
    PU6.HPoly (product a b) ∧ PU6.HPU (product a b) ∧ finrank ℝ (Sp a b) = a + b + 1 ∧ Fintype.card (Option (Fin a) × Option (Fin b)) = (a + b) + 1 + a * b := by
  refine ⟨⟨?_, ?_⟩, ⟨spans_meet, T_ne, sum_D.symm, sum_F.symm⟩, ⟨dsum_hpoly ha hb, by rw [Subspace.dual_finrank_eq, finrank_Sp]⟩, ⟨fun p => (dual_sum p).symm, fun f => (dual_product f).symm⟩,
    product_hpoly a b, product_hpu a b, finrank_Sp a b, by simp; ring⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc o
    rw [← D_at c (o, (none : Option (Fin b))), hc, LinearMap.zero_apply]
  · rw [Fintype.linearIndependent_iff]
    intro c hc o
    rw [← F_at c ((none : Option (Fin a)), o), hc, LinearMap.zero_apply]

end CountingPolytopes.ProductDual

#print axioms CountingPolytopes.ProductDual.product_is_dual
