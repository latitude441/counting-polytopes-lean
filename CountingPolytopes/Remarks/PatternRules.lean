/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Triangular patterns and the span rules, in each dimension

=== HAND PROOF
Let `E` have dimension `d + 1`. Triangular pattern: let `h_i(x_i) ≠ 0` for all `i` and `h_i(x_j) = 0` for `j > i`. If `∑ c_j x_j = 0`, apply `h_1`: only the first term is left, so
`c_1 = 0`. Then apply `h_2`, and so on. So the vectors are independent. For the forms let `∑ c_i h_i = 0`. The value at the last vector `x_m` is `c_m h_m(x_m)`, so `c_m = 0`. Then use
`x_{m-1}`, and so on.
Rule 1. The common kernel of `d` independent forms has dimension `1`. So two vectors in it, the first one not `0`, are proportional.
Rule 2. The forms that are `0` on `d` independent vectors form a space of dimension `1`. So two such forms, the first one not `0`, are proportional.
Rule 3. The common kernel of two independent forms has dimension `d - 1`. It contains the span of `d - 1` independent vectors on which the forms are `0`. So the two spaces are equal, and
each other vector in the kernel is in the span. Rule 4 is the same for forms and two vectors: the forms that are `0` at two independent vectors have dimension `d - 1`.
Sign. If `y = c x` and a form is positive at `x` and at `y`, then `c > 0`.

=== FIDELITY
Printed text (Section 7, "Triangular patterns"): "Let v_1,...,v_m be vertices and f_1,...,f_m rows such that v_i is off f_i and v_j is on f_i for all j>i. Then x_{v_1},...,x_{v_m} are
independent, and h_{f_1},...,h_{f_m} are independent. [...] If only the independence of f_1,...,f_m is needed, then the last vertex v_m can be any vertex off f_m. If a vertex v is on d rows with
independent forms, then these forms determine x_v up to a factor. If d independent vertices are on a row, then they determine the form of the row up to a factor. If two rows with independent forms
contain v and d-1 independent vertices, then x_v is in the span of these d-1 vertices, because both spaces have dimension d-1. The same statement holds with vertices and rows exchanged. In each
case a value that is known to be positive gives the sign of the factor."
Lean: `E` is a real vector space of dimension `d + 1`, `x` the vectors, `h` the forms, for each `d`. "On" is the value 0 and "off" is a value that is not 0 (in a realization it is positive, so
the Lean hypothesis is weaker). `pattern` is the first statement, `pattern_forms` the same for the pattern `f_i / v_i` (the printed "in the other direction"). `vertex_of_rows`, `row_of_vertices`,
`span_of_vertices`, `span_of_rows` are the three rules and the exchanged rule, and `factor_pos` is the sign. In `span_of_vertices` the number `d - 1` is `m` with `d = m + 1`.
Reader verdicts:
- `CountingPolytopes.PatternRules.pattern`: STRONGER, Section 7, triangular pattern v/f: Any real vector space and any vectors and forms with this zero pattern; both independence claims.
- `CountingPolytopes.PatternRules.factor_pos`: SAME, Section 7, sign of the factor: A positive value at both vectors gives a positive factor.
- `CountingPolytopes.PatternRules.span_of_rows`: SAME, Section 7, rule 3 with vertices and rows exchanged: Two independent vertices on d-1 independent rows and on one more row put that row in their span.
- `CountingPolytopes.PatternRules.pattern_forms`: STRONGER, Section 7, triangular pattern f/v: Any real vector space; both independence claims.
- `CountingPolytopes.PatternRules.span_of_vertices`: SAME, Section 7, rule 3: Two independent forms, d-1 independent vertices, dimension d+1: the printed rule.
- `CountingPolytopes.PatternRules.row_of_vertices`: SAME, Section 7, rule 2: d independent vertices on a row fix its form up to a factor.
- `CountingPolytopes.PatternRules.vertex_of_rows`: SAME, Section 7, rule 1: d independent forms fix the vertex vector up to a factor.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/

open Module

namespace CountingPolytopes.PatternRules

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A triangular pattern `v₁/f₁, …, v_m/f_m` gives independent vectors and independent forms. -/
theorem pattern {m : ℕ} (x : Fin m → E) (h : Fin m → Dual ℝ E) (off : ∀ i, h i (x i) ≠ 0) (on : ∀ i j, i < j → h i (x j) = 0) :
    LinearIndependent ℝ x ∧ LinearIndependent ℝ h := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have e := congrArg (h i) hc
      rw [map_sum, map_zero, Finset.sum_eq_single i] at e
      · simpa [off i] using e
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with hj | hj
        · simp [ih j hj]
        · simp [on i j hj]
      · simp
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    induction i using WellFoundedGT.induction with
    | ind i ih =>
      have e := congrArg (fun φ : Dual ℝ E => φ (x i)) hc
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at e
      rw [Finset.sum_eq_single i] at e
      · simpa [off i] using e
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with hj | hj
        · simp [on j i hj]
        · simp [ih j hj]
      · simp

/-- The pattern `f₁/v₁, …, f_m/v_m`: the vertex `v_i` is off `f_i` and on `f_j` for all `j > i`. -/
theorem pattern_forms {m : ℕ} (x : Fin m → E) (h : Fin m → Dual ℝ E) (off : ∀ i, h i (x i) ≠ 0) (on : ∀ i j, i < j → h j (x i) = 0) :
    LinearIndependent ℝ h ∧ LinearIndependent ℝ x := by
  have k := pattern (fun i => x (Fin.rev i)) (fun i => h (Fin.rev i)) (fun i => off _) (fun i j hij => on _ _ (Fin.rev_lt_rev.2 hij))
  exact ⟨(linearIndependent_equiv Fin.revPerm (f := h)).1 k.2, (linearIndependent_equiv Fin.revPerm (f := x)).1 k.1⟩

variable [FiniteDimensional ℝ E]

/-- the common kernel of independent forms -/
theorem kernel_dim {k : ℕ} (h : Fin k → Dual ℝ E) (hi : LinearIndependent ℝ h) : finrank ℝ (Submodule.span ℝ (Set.range h)).dualCoannihilator + k = finrank ℝ E := by
  have e := Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span ℝ (Set.range h))
  rw [finrank_span_eq_card hi, Fintype.card_fin] at e
  omega

theorem mem_kernel {k : ℕ} (h : Fin k → Dual ℝ E) (y : E) : y ∈ (Submodule.span ℝ (Set.range h)).dualCoannihilator ↔ ∀ i, h i y = 0 := by
  rw [Submodule.mem_dualCoannihilator]
  refine ⟨fun a i => a _ (Submodule.subset_span ⟨i, rfl⟩), fun a φ hφ => ?_⟩
  induction hφ using Submodule.span_induction with
  | mem φ hφ => obtain ⟨i, rfl⟩ := hφ; exact a i
  | zero => rfl
  | add φ ψ _ _ h1 h2 => rw [LinearMap.add_apply, h1, h2, add_zero]
  | smul c φ _ h1 => rw [LinearMap.smul_apply, h1, smul_zero]

/-- the general rule: `m` independent vectors and `k` independent forms with `m + k = dim E`, all values 0; then the kernel is the span -/
theorem kernel_eq_span {m k : ℕ} (hd : m + k = finrank ℝ E) (h : Fin k → Dual ℝ E) (hi : LinearIndependent ℝ h) (x : Fin m → E) (xi : LinearIndependent ℝ x)
    (on : ∀ i j, h i (x j) = 0) (y : E) : (∀ i, h i y = 0) ↔ y ∈ Submodule.span ℝ (Set.range x) := by
  rw [← mem_kernel]
  have le : Submodule.span ℝ (Set.range x) ≤ (Submodule.span ℝ (Set.range h)).dualCoannihilator := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact (mem_kernel h _).2 fun i => on i j
  rw [Submodule.eq_of_le_of_finrank_eq le]
  have := kernel_dim h hi
  rw [finrank_span_eq_card xi, Fintype.card_fin]; omega

/-- **Rule 1.** A vertex on `d` rows with independent forms: the forms determine its vector up to a factor. -/
theorem vertex_of_rows {d : ℕ} (hd : finrank ℝ E = d + 1) (h : Fin d → Dual ℝ E) (hi : LinearIndependent ℝ h) {x y : E} (hx : x ≠ 0)
    (x0 : ∀ i, h i x = 0) (y0 : ∀ i, h i y = 0) : ∃ c : ℝ, y = c • x := by
  have := (kernel_eq_span (m := 1) (by omega) h hi (fun _ => x) (LinearIndependent.of_subsingleton 0 hx) (fun i _ => x0 i) y).1 y0
  rw [Set.range_const, Submodule.mem_span_singleton] at this
  obtain ⟨c, hc⟩ := this
  exact ⟨c, hc.symm⟩

/-- **Rule 2.** A row that contains `d` independent vertices: they determine its form up to a factor. -/
theorem row_of_vertices {d : ℕ} (hd : finrank ℝ E = d + 1) (x : Fin d → E) (xi : LinearIndependent ℝ x) {f g : Dual ℝ E} (hf : f ≠ 0)
    (f0 : ∀ i, f (x i) = 0) (g0 : ∀ i, g (x i) = 0) : ∃ c : ℝ, g = c • f := by
  let e : Fin d → Dual ℝ (Dual ℝ E) := fun i => evalEquiv ℝ E (x i)
  have ei : LinearIndependent ℝ e := xi.map' (evalEquiv ℝ E).toLinearMap (LinearMap.ker_eq_bot.2 (evalEquiv ℝ E).injective)
  exact vertex_of_rows (E := Dual ℝ E) (by rw [Subspace.dual_finrank_eq, hd]) e ei hf (fun i => by simpa [e] using f0 i) (fun i => by simpa [e] using g0 i)

/-- **Rule 3.** Two rows with independent forms contain `v` and `d - 1 = m` independent vertices: the vector of `v` is in the span of these vertices. -/
theorem span_of_vertices {m : ℕ} (hd : finrank ℝ E = m + 1 + 1) {f g : Dual ℝ E} (hi : LinearIndependent ℝ ![f, g]) (x : Fin m → E) (xi : LinearIndependent ℝ x)
    (f0 : ∀ i, f (x i) = 0) (g0 : ∀ i, g (x i) = 0) {y : E} (fy : f y = 0) (gy : g y = 0) : y ∈ Submodule.span ℝ (Set.range x) := by
  refine (kernel_eq_span (k := 2) (by omega) ![f, g] hi x xi (fun i j => ?_) y).1 fun i => ?_
  · fin_cases i
    · exact f0 j
    · exact g0 j
  · fin_cases i
    · exact fy
    · exact gy

/-- **Rule 3 with vertices and rows exchanged.** Two independent vertices are on the row of `φ` and on `d - 1 = m` rows with independent forms: `φ` is in the span of these forms. -/
theorem span_of_rows {m : ℕ} (hd : finrank ℝ E = m + 1 + 1) {x y : E} (hi : LinearIndependent ℝ ![x, y]) (h : Fin m → Dual ℝ E) (hh : LinearIndependent ℝ h)
    (x0 : ∀ i, h i x = 0) (y0 : ∀ i, h i y = 0) {φ : Dual ℝ E} (φx : φ x = 0) (φy : φ y = 0) : φ ∈ Submodule.span ℝ (Set.range h) := by
  have ei : LinearIndependent ℝ ![evalEquiv ℝ E x, evalEquiv ℝ E y] := by
    have := hi.map' (evalEquiv ℝ E).toLinearMap (LinearMap.ker_eq_bot.2 (evalEquiv ℝ E).injective)
    convert this using 1
    funext i; fin_cases i <;> rfl
  exact span_of_vertices (E := Dual ℝ E) (by rw [Subspace.dual_finrank_eq, hd]) ei h hh (fun i => by simpa using x0 i) (fun i => by simpa using y0 i)
    (by simpa using φx) (by simpa using φy)

omit [FiniteDimensional ℝ E] in
/-- A value that is known to be positive gives the sign of the factor. -/
theorem factor_pos {f : Dual ℝ E} {x y : E} {c : ℝ} (e : y = c • x) (hx : 0 < f x) (hy : 0 < f y) : 0 < c := by
  rw [e, map_smul, smul_eq_mul] at hy
  exact (pos_iff_pos_of_mul_pos hy).2 hx

end CountingPolytopes.PatternRules

#print axioms CountingPolytopes.PatternRules.pattern
#print axioms CountingPolytopes.PatternRules.pattern_forms
#print axioms CountingPolytopes.PatternRules.vertex_of_rows
#print axioms CountingPolytopes.PatternRules.row_of_vertices
#print axioms CountingPolytopes.PatternRules.span_of_vertices
#print axioms CountingPolytopes.PatternRules.span_of_rows
#print axioms CountingPolytopes.PatternRules.factor_pos
