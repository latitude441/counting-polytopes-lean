/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.TypeBounds

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

"Projective uniqueness and the number of convex polytopes": Table 1.1 and the sentence on one half (Section 1), and the eigenvectors of the path (Sections 4.3 and 10).

=== HAND PROOF
table_1_1. The 24 numbers are computed.

about_one_half. For each d ≥ 4 we have d(d-3)/2 ≤ d(⌊d/2⌋-1) ≤ d(d-2)/2. After division by d²-1 both bounds tend to 1/2.

path_vector. Let n = m + 1 and H(j) = sin(jπ/n)/sin(π/n). Then H(0) = H(n) = 0, H(j) > 0 for 0 < j < n, and H(j-1) + H(j+1) = 2cos(π/n) H(j). The vertex i = 0, …, m-1 of the path has the number j = i + 1. The sum over the neighbours of i is H(j-1) + H(j+1), because the two missing neighbours at the ends have the value 0.

path_unique. Let A be the matrix, let Ah = λh with h > 0, and let Ax = κx with x > 0. A is symmetric, so κ⟨x,h⟩ = ⟨Ax,h⟩ = ⟨x,Ah⟩ = λ⟨x,h⟩, and ⟨x,h⟩ > 0. So κ = λ.

path_largest. Let Ax = κx with x ≠ 0. Let c be the largest of the numbers |x_i|/h_i, and let it be taken at i. Then |κ||x_i| ≤ Σ |x_j| ≤ c Σ h_j = cλh_i = λ|x_i|, where the sums are over the neighbours j of i. Since |x_i| > 0, we get |κ| ≤ λ.

=== STATEMENTS AND FIDELITY
Reader verdicts:
- `CountingPolytopes.SmallRemarks.table_1_1`: WEAKER, Table 1.1: All 24 numbers agree. Missing: the claim of the caption that they are constants in bounds for numbers of types. `CountingPolytopes.TableBounds.table_1_1_bounds` has the bounds.
- `CountingPolytopes.SmallRemarks.about_one_half`: SAME, Section 1, "about one half": The quotient of the two constants tends to 1/2 as d grows, which is the exact form of the printed words.
- `CountingPolytopes.SmallRemarks.path_eigenvector`: SAME, Section 4.3, the proof of Lemma 4.4: h is positive, it has the eigenvalue 2cos(pi/n), this is the largest eigenvalue, and only it has a positive eigenvector.
- `CountingPolytopes.SmallRemarks.path_eigenvector`: WEAKER, Section 10, "positivity selects this eigenvector": Missing: a positive eigenvector is a multiple of h. The theorem fixes only the eigenvalue. `CountingPolytopes.PathVector.positive_eigenvector_iff` has this.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
Printed (Table 1.1): the rows d-3, d(⌊d/2⌋-1) and d²-1 for d = 4, …, 11.
* table_1_1 : the three rows. `TypeBounds.constant d` is d(⌊d/2⌋-1).
Printed (Section 1): "The quotient of the constants in the second and the third row tends to 1/2 as d grows". The two constants are d(⌊d/2⌋-1) and d²-1.
* about_one_half : the quotient of the two constants tends to 1/2 for d → ∞.
Printed (Section 4.3): "In other words, (h(1),…,h(n-1)) is a positive eigenvector of the adjacency matrix of a path with n-1 vertices, and only the largest eigenvalue 2cos(π/n) has such an eigenvector." Printed (Section 10): "the numbers h(1),…,h(n-1) are a positive eigenvector of the adjacency matrix of a path with n-1 vertices."
* path_eigenvector : for m = n - 1 ≥ 1 the vector h(j) = sin(jθ/2)/sin(θ/2), θ = 2π/n, is positive and is an eigenvector with the eigenvalue 2cos(π/n); each eigenvalue is at most 2cos(π/n) in absolute value; an eigenvalue with a positive eigenvector is 2cos(π/n). `SimpleGraph.pathGraph m` is the path with m vertices.
-/

open Filter Topology

namespace CountingPolytopes.SmallRemarks

open TypeBounds

/-- **Table 1.1.** The three rows for `d = 4, …, 11`. -/
theorem table_1_1 :
    (List.map (fun d : ℕ => (d : ℝ) - 3) [4, 5, 6, 7, 8, 9, 10, 11] = [1, 2, 3, 4, 5, 6, 7, 8]) ∧
    (List.map (fun d : ℕ => constant d) [4, 5, 6, 7, 8, 9, 10, 11] = [4, 5, 12, 14, 24, 27, 40, 44]) ∧
    (List.map (fun d : ℕ => (d : ℝ) ^ 2 - 1) [4, 5, 6, 7, 8, 9, 10, 11] = [15, 24, 35, 48, 63, 80, 99, 120]) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [constant]

/-- **"About one half".** The quotient of the constant of Theorem 1.1 and the constant `d² - 1` of the upper bound tends to `1/2`. -/
theorem about_one_half : Tendsto (fun d : ℕ => constant d / ((d : ℝ) ^ 2 - 1)) atTop (𝓝 (1 / 2)) := by
  have hi : Tendsto (fun d : ℕ => ((d : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have lim : ∀ c : ℝ, Tendsto (fun d : ℕ => ((d : ℝ) * (d - c) / 2) / ((d : ℝ) ^ 2 - 1)) atTop (𝓝 (1 / 2)) := by
    intro c
    have h1 : Tendsto (fun d : ℕ => ((1 - c * (d : ℝ)⁻¹) / 2) / (1 - (d : ℝ)⁻¹ * (d : ℝ)⁻¹)) atTop (𝓝 (((1 - c * 0) / 2) / (1 - 0 * 0))) :=
      ((tendsto_const_nhds.sub (hi.const_mul c)).div_const 2).div (tendsto_const_nhds.sub (hi.mul hi)) (by norm_num)
    rw [show ((1 - c * 0) / 2) / (1 - 0 * 0) = (1 / 2 : ℝ) by norm_num] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with d hd
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h3 : (d : ℝ) ≠ 0 := by positivity
    have h4 : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have h5 : 1 - (d : ℝ)⁻¹ * (d : ℝ)⁻¹ ≠ 0 := by
      have : 1 - (d : ℝ)⁻¹ * (d : ℝ)⁻¹ = ((d : ℝ) ^ 2 - 1) / (d : ℝ) ^ 2 := by field_simp
      rw [this]; exact div_ne_zero h4 (by positivity)
    rw [div_eq_div_iff h5 h4]
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim 3) (lim 2) ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 2] with d hd
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h4 : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
    have h5 : (d : ℝ) ≤ 2 * ((d / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : d ≤ 2 * (d / 2) + 1)
    have h6 : 2 * ((d / 2 : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : 2 * (d / 2) ≤ d)
    refine div_le_div_of_nonneg_right ?_ h4.le
    unfold constant
    nlinarith

/-! ## The path -/

/-- `H(j) = sin(jπ/n)/sin(π/n)` with `n = m + 1`: the numbers `h(j) = sin(jθ/2)/sin(θ/2)` for `θ = 2π/n` -/
noncomputable def height (m j : ℕ) : ℝ := Real.sin (j * (Real.pi / (m + 1))) / Real.sin (Real.pi / (m + 1))

/-- The vector `(h(1), …, h(n-1))` on the path with `m = n - 1` vertices. -/
noncomputable def heights (m : ℕ) : Fin m → ℝ := fun i => height m (i + 1)

theorem sin_pos' {m : ℕ} (hm : 1 ≤ m) : 0 < Real.sin (Real.pi / (m + 1)) := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]

theorem heights_pos {m : ℕ} (i : Fin m) : 0 < heights m i := by
  have hm : 1 ≤ m := by have := i.2; omega
  refine div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_) (sin_pos' hm)
  have h1 : ((i + 1 : ℕ) : ℝ) < m + 1 := by exact_mod_cast (by omega : (i : ℕ) + 1 < m + 1)
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

theorem height_rec (m j : ℕ) : height m j + height m (j + 2) = 2 * Real.cos (Real.pi / (m + 1)) * height m (j + 1) := by
  unfold height
  have e1 : ((j : ℕ) : ℝ) * (Real.pi / (m + 1)) = ((j + 1 : ℕ) : ℝ) * (Real.pi / (m + 1)) - Real.pi / (m + 1) := by push_cast; ring
  have e2 : ((j + 2 : ℕ) : ℝ) * (Real.pi / (m + 1)) = ((j + 1 : ℕ) : ℝ) * (Real.pi / (m + 1)) + Real.pi / (m + 1) := by push_cast; ring
  rw [e1, e2, Real.sin_sub, Real.sin_add]; ring

/-- the matrix of the path -/
noncomputable def pathMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := by
  classical exact (SimpleGraph.pathGraph m).adjMatrix ℝ

theorem pathMatrix_apply (m : ℕ) (i j : Fin m) : pathMatrix m i j = (if (j : ℕ) = i + 1 then 1 else 0) + if (i : ℕ) = j + 1 then 1 else 0 := by
  classical
  simp only [pathMatrix, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]
  by_cases h1 : (j : ℕ) = i + 1 <;> by_cases h2 : (i : ℕ) = j + 1
  · omega
  · rw [ite_eq_left (Or.inl h1.symm), ite_eq_left h1, ite_eq_right h2, add_zero]
  · rw [ite_eq_left (Or.inr h2.symm), ite_eq_right h1, ite_eq_left h2, zero_add]
  · rw [ite_eq_right (by rintro (h | h); exacts [h1 h.symm, h2 h.symm]), ite_eq_right h1, ite_eq_right h2, add_zero]

theorem pathMatrix_symm (m : ℕ) (i j : Fin m) : pathMatrix m i j = pathMatrix m j i := by
  rw [pathMatrix_apply, pathMatrix_apply, add_comm]

theorem pathMatrix_nonneg (m : ℕ) (i j : Fin m) : 0 ≤ pathMatrix m i j := by
  rw [pathMatrix_apply]; split_ifs <;> norm_num

theorem heights_eigen (m : ℕ) : (pathMatrix m).mulVec (heights m) = (2 * Real.cos (Real.pi / (m + 1))) • heights m := by
  funext i
  simp only [Matrix.mulVec, dotProduct, pathMatrix_apply, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul]
  have a1 : (∑ j : Fin m, if (j : ℕ) = i + 1 then heights m j else 0) = height m (i + 2) := by
    by_cases h : (i : ℕ) + 1 < m
    · rw [Finset.sum_eq_single (⟨i + 1, h⟩ : Fin m)]
      · simp [heights]
      · intro b _ hb; exact ite_eq_right fun e => hb (Fin.ext e)
      · simp
    · have e : m = i + 1 := by have := i.2; omega
      rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by have := j.2; omega)]
      have : ((i + 2 : ℕ) : ℝ) * (Real.pi / (m + 1)) = Real.pi := by
        have : ((i + 2 : ℕ) : ℝ) = m + 1 := by exact_mod_cast (by omega : (i : ℕ) + 2 = m + 1)
        rw [this]; field_simp
      rw [height, this, Real.sin_pi, zero_div]
  have a2 : (∑ j : Fin m, if (i : ℕ) = j + 1 then heights m j else 0) = height m i := by
    by_cases h : (i : ℕ) = 0
    · rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), h]; simp [height]
    · rw [Finset.sum_eq_single (⟨i - 1, by have := i.2; omega⟩ : Fin m)]
      · rw [ite_eq_left (by simp; omega)]; simp only [heights]; congr 1; omega
      · intro b _ hb; exact ite_eq_right fun e => hb (Fin.ext (by simp; omega))
      · simp
  rw [a1, a2, add_comm, height_rec]; rfl

/-- **The eigenvectors of the path** with `m = n - 1` vertices: `h` is a positive eigenvector with the eigenvalue `2cos(π/n)`, this is the largest eigenvalue, also in absolute
value, and no other eigenvalue has a positive eigenvector. -/
theorem path_eigenvector (m : ℕ) (hm : 1 ≤ m) :
    (∀ i, 0 < heights m i) ∧ (pathMatrix m).mulVec (heights m) = (2 * Real.cos (Real.pi / (m + 1))) • heights m ∧
    (∀ (κ : ℝ) (x : Fin m → ℝ), x ≠ 0 → (pathMatrix m).mulVec x = κ • x → |κ| ≤ 2 * Real.cos (Real.pi / (m + 1))) ∧
    ∀ (κ : ℝ) (x : Fin m → ℝ), (∀ i, 0 < x i) → (pathMatrix m).mulVec x = κ • x → κ = 2 * Real.cos (Real.pi / (m + 1)) := by
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have E := heights_eigen m
  set lam := 2 * Real.cos (Real.pi / (m + 1))
  refine ⟨heights_pos, E, fun κ x hx hκ => ?_, fun κ x hx hκ => ?_⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => |x i| / heights m i
    have hle : ∀ j, |x j| ≤ |x i| / heights m i * heights m j := fun j => (div_le_iff₀ (heights_pos j)).1 (hi j)
    have xi : 0 < |x i| := by
      rw [abs_pos]
      intro h0
      apply hx; funext j
      have := hle j
      rw [h0, abs_zero, zero_div, zero_mul] at this
      exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
    have e1 : ∑ j, pathMatrix m i j * x j = κ * x i := congrFun hκ i
    have e2 : ∑ j, pathMatrix m i j * heights m j = lam * heights m i := congrFun E i
    refine le_of_mul_le_mul_right ?_ xi
    calc |κ| * |x i| = |∑ j, pathMatrix m i j * x j| := by rw [e1, abs_mul]
      _ ≤ ∑ j, |pathMatrix m i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |x i| / heights m i * (pathMatrix m i j * heights m j) := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (pathMatrix_nonneg m i j)]
          have := mul_le_mul_of_nonneg_left (hle j) (pathMatrix_nonneg m i j)
          linarith
      _ = lam * |x i| := by rw [← Finset.mul_sum, e2]; have := (heights_pos i).ne'; field_simp
  · have e1 : ∀ i, ∑ j, pathMatrix m i j * x j = κ * x i := fun i => congrFun hκ i
    have e2 : ∀ i, ∑ j, pathMatrix m i j * heights m j = lam * heights m i := fun i => congrFun E i
    have pos : 0 < ∑ i, x i * heights m i := Finset.sum_pos (fun i _ => mul_pos (hx i) (heights_pos i)) Finset.univ_nonempty
    have s1 : κ * ∑ i, x i * heights m i = ∑ i, ∑ j, pathMatrix m i j * x j * heights m i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, e1]; ring
    have s2 : lam * ∑ i, x i * heights m i = ∑ i, ∑ j, pathMatrix m i j * heights m j * x i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, e2]; ring
    have s3 : ∑ i, ∑ j, pathMatrix m i j * x j * heights m i = ∑ i, ∑ j, pathMatrix m i j * heights m j * x i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [pathMatrix_symm m j i]; ring
    exact mul_right_cancel₀ pos.ne' (by rw [s1, s2, s3])

end CountingPolytopes.SmallRemarks
