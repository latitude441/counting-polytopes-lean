/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.PrintedTables
public import Library.PaperForms.ProjectiveImages

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

The least field of the types with 21 and 22 vertices, Section 9 of "Projective uniqueness and the number of convex polytopes"

=== HAND PROOF
1. The number u. The polynomial (9.5) is negative at 1, positive on [61/50, 5/4] and increasing on [1, 61/50]. So it has exactly one zero u in (1, 5/4) (`existsUnique_u`).
2. The degree. The number 1/u is a zero of the monic polynomial v^10 - 6v^9 + v^8 + 21v^7 + 5v^6 - 23v^5 - 16v^4 + 12v^3 + 9v^2 - 3. Modulo 2 it is v^10 + v^8 + v^7 + v^6 + v^5 + v^2 + 1. This has no monic factor of degree 1, ..., 5: for each degree the ten equations between the coefficients of the two factors have no solution in the field with two elements; Lean checks all cases of this one finite system. So the polynomial is irreducible over ℚ, and ℚ(u) = ℚ(1/u) has degree ten (`degree`).
3. From L to u (`field_of`). Let a realization of 𝒯₂₁ in ℝ⁵ have all its vectors x_v over L. In the frame of Lemma 9.2, x_15 = Σ c_i x_i with i = 1, 7, 14, 3, 0. By Cramer's rule all c_i are in L, and c_i = s_15/s_i for the factors s_i of the frame. The form F_7 is 0 at the independent vectors x_3, x_10, x_15, x_16, and F_5 is 0 at the independent vectors x_0, x_3, x_10, x_17. So F_7 = r w and F_5 = r' w' with w, w' over L (`perp`). In the frame F_7 is (1, -x, 0, 0, x-1) and F_5 begins with -x and has the third entry x(u-x), up to factors. So x = -c_7 w(x_7) / (c_1 w(x_1)) and u - x = -c_14 w'(x_14) / (c_1 w'(x_1)) are in L.
4. From u to L (`overL`, `over22`). Let u be in L. By the equations (9.4), (9.2), (9.3) the numbers x, P, Y are in L; here q_1(u) ≠ 0 and xu ≠ 0. In suitable coordinates each vertex of 𝒯₂₁ and each form but F_21 and F_22 is a multiple of a vector whose coordinates are integer polynomials in x, P, Y, u. For 𝒯₂₂, F_22 is orthogonal to x_4, x_10, x_18, x_20, and x_21 is orthogonal to F_14, F_18, F_22, F_24; both are independent quadruples, so F_22 and x_21 are multiples of vectors over L.
5. The chart (`descend`). Let the vertex vectors be s_i e_i with e_i over L. Some linear form is positive at all of them. The rational forms are dense, so a rational form A is positive at all of them. Some coordinate j of A is not 0. The map y ↦ (A(y), the coordinates of y other than j) is a linear bijection to ℝ × ℝ⁴. So the points with the coordinates e_i,k / A(e_i), k ≠ j, are over L, and they are the vertices of a projective image of the polytope.
6. Conversely, let a polytope w over L be combinatorially equivalent to a polytope of the table. The polytope of the table is projectively unique (Lemma 7.2), so a linear bijection takes the vectors of the table to positive multiples of the vectors (1, w_i). So these are a realization of the table over L. If the table is 𝒯₂₂, its first 21 vectors and its forms satisfy all conditions of 𝒯₂₁ but those of the row F_21, which step 3 does not use. So u is in L by step 3.

=== STATEMENTS AND FIDELITY
AI reader verdicts:
- `CountingPolytopes.LeastField.existsUnique_u`: SAME, the root u of (9.5) in Proposition 9.9: Exactly one root in (1,5/4); the polynomial agrees with (9.5) term by term.
- `CountingPolytopes.LeastField.degree`: SAME, Proposition 9.9, the degree ten: Q(u) has the degree 10 over Q for this root u.
- `CountingPolytopes.LeastField.least_field_21`: STRONGER, Proposition 9.9 for 21 vertices: Q(u) is the least field, with the definition of Section 2 written out, for every polytope of the table. It adds the existence and the projective uniqueness. The degree is in `LeastField.degree`.
- `CountingPolytopes.LeastField.least_field_22`: STRONGER, Proposition 9.9 for 22 vertices: The same for the table with 22 vertices.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
Printed text (Proposition 9.9): "Let $u$ be the zero of the polynomial in (9.5) in the interval $(1,\frac54)$. The field $\mathbb{Q}(u)$ has degree ten over $\mathbb{Q}$. Let $P$ be a $4$-polytope that Lemma 7.2 gives for a realization of $\mathcal T_{21}$ or of $\mathcal T_{22}$. Then $\mathbb{Q}(u)$ is the least field of $P$."
Printed definition (Section 2): "We call a subfield $K$ of $\RR$ the least field of coordinates of a polytope $P$, or its least field, if for each subfield $L$ of $\RR$ the following holds: there is a polytope that is combinatorially equivalent to $P$ and has all its vertex coordinates in $L$ if and only if $K\subseteq L$."
Lean writes this definition out.
Printed equation (9.5): "$0=3u^{10}-9u^8-12u^7+16u^6+23u^5-5u^4-21u^3-u^2+6u-1$."
* IsU u : u is in (1, 5/4) and satisfies (9.5). existsUnique_u : there is exactly one such u.
* degree : ℚ(u) has degree ten over ℚ.
* IsPolytopeOf T v : v is a 4-polytope whose vertices are the points of a realization of the table T in ℝ⁵ in an affine chart (the polytope of Lemma 7.2).
* least_field_21, least_field_22 : the tables table21 and table22 have such polytopes, and each of them is projectively unique. For each such polytope and each subfield L of ℝ: some 4-polytope with all vertex coordinates in L is combinatorially equivalent to it exactly if ℚ(u) ⊆ L.
Differences from the text: (1) The polytopes of one table are all projectively equivalent. (2) "A polytope with all vertex coordinates in L" is the statement that Theorem 1.4 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization" uses in Lean: a polytope of the same combinatorial type with all vertex coordinates in L. (3) The chart uses a rational form and not the sum of the facet forms.
-/

open Module Polynomial

namespace CountingPolytopes.LeastField

/-! ## 1. The number `u` -/

/-- `u` is a zero of the polynomial (9.5) in the interval `(1, 5/4)` -/
def IsU (u : ℝ) : Prop :=
  1 < u ∧ u < 5 / 4 ∧ 3 * u ^ 10 - 9 * u ^ 8 - 12 * u ^ 7 + 16 * u ^ 6 + 23 * u ^ 5 - 5 * u ^ 4 - 21 * u ^ 3 - u ^ 2 + 6 * u - 1 = 0

theorem IsU.small {u : ℝ} (h : IsU u) : u < 61 / 50 ∧ PT4.T21.El.w u = 0 := by
  have e : PT4.T21.El.w u = 0 := by rw [PT4.T21.El.w]; linarith [h.2.2]
  refine ⟨?_, e⟩
  by_contra hn
  push Not at hn
  exact (PT4.T21.El.w_mid hn h.2.1.le).ne' e

theorem IsU.eq {u v : ℝ} (h : IsU u) (h' : IsU v) : u = v := by
  obtain ⟨a, b⟩ := h.small
  obtain ⟨a', b'⟩ := h'.small
  rcases lt_trichotomy u v with c | c | c
  · have := PT4.T21.El.w_mono h.1.le c a'.le; rw [b, b'] at this; exact absurd this (lt_irrefl _)
  · exact c
  · have := PT4.T21.El.w_mono h'.1.le c a.le; rw [b, b'] at this; exact absurd this (lt_irrefl _)

/-- the polynomial (9.5) has exactly one zero in `(1, 5/4)` -/
theorem existsUnique_u : ∃! u, IsU u := by
  have c : ContinuousOn PT4.T21.El.w (Set.Icc 1 (5 / 4)) := by unfold PT4.T21.El.w; fun_prop
  obtain ⟨u, ⟨h1, h2⟩, h3⟩ := intermediate_value_Icc (by norm_num) c (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by norm_num [PT4.T21.El.w], (PT4.T21.El.w_mid (by norm_num) le_rfl).le⟩)
  have n1 : u ≠ 1 := by rintro rfl; norm_num [PT4.T21.El.w] at h3
  have n2 : u ≠ 5 / 4 := by rintro rfl; norm_num [PT4.T21.El.w] at h3
  have hu : IsU u := ⟨lt_of_le_of_ne h1 n1.symm, lt_of_le_of_ne h2 n2, by rw [PT4.T21.El.w] at h3; linarith⟩
  exact ⟨u, hu, fun v hv => hv.eq hu⟩

/-! ## 2. The degree -/

/-- the polynomial of `1/u` modulo 2 -/
private noncomputable def P2 : (ZMod 2)[X] := X ^ 10 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 2 + 1

private theorem cf0 : P2.coeff 0 = 1 := by simp [P2, coeff_X_pow, coeff_one]
private theorem cf1 : P2.coeff 1 = 0 := by simp [P2, coeff_X_pow, coeff_one]
private theorem cf2 : P2.coeff 2 = 1 := by simp [P2, coeff_X_pow, coeff_one]
private theorem cf3 : P2.coeff 3 = 0 := by simp [P2, coeff_X_pow, coeff_one]
private theorem cf4 : P2.coeff 4 = 0 := by simp [P2, coeff_X_pow, coeff_one]
private theorem cf5 : P2.coeff 5 = 1 := by simp [P2, coeff_X_pow, coeff_one]
private theorem cf6 : P2.coeff 6 = 1 := by simp [P2, coeff_X_pow, coeff_one]
private theorem cf7 : P2.coeff 7 = 1 := by simp [P2, coeff_X_pow, coeff_one]
private theorem cf8 : P2.coeff 8 = 1 := by simp [P2, coeff_X_pow, coeff_one]
private theorem cf9 : P2.coeff 9 = 0 := by simp [P2, coeff_X_pow, coeff_one]

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 100000 in
private theorem no1 : ∀ a0 b0 b1 b2 b3 b4 b5 b6 b7 b8 : ZMod 2, (a0 * b0 = 1) → (a0 * b1 + 1 * b0 = 0) → (a0 * b2 + 1 * b1 = 1) → (a0 * b3 + 1 * b2 = 0) → (a0 * b4 + 1 * b3 = 0) → (a0 * b5 + 1 * b4 = 1) → (a0 * b6 + 1 * b5 = 1) → (a0 * b7 + 1 * b6 = 1) → (a0 * b8 + 1 * b7 = 1) → (a0 * 1 + 1 * b8 = 0) → False := by decide +kernel

private theorem deg1 {q r : (ZMod 2)[X]} (hq : q.Monic) (hr : r.Monic) (dq : q.natDegree = 1) (dr : r.natDegree = 9) (h : P2 = q * r) : False := by
  have hq1 : q.coeff 1 = 1 := by have t : q.coeff q.natDegree = 1 := hq; rwa [dq] at t
  have hr1 : r.coeff 9 = 1 := by have t : r.coeff r.natDegree = 1 := hr; rwa [dr] at t
  have hq0 : ∀ i, 1 < i → q.coeff i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)
  have hr0 : ∀ i, 9 < i → r.coeff i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)
  have e : ∀ n, P2.coeff n = ∑ i ∈ Finset.range (n + 1), q.coeff i * r.coeff (n - i) := fun n => by
    rw [h, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine no1 (q.coeff 0) (r.coeff 0) (r.coeff 1) (r.coeff 2) (r.coeff 3) (r.coeff 4) (r.coeff 5) (r.coeff 6) (r.coeff 7) (r.coeff 8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have := e 0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf0] at this
    linear_combination -this
  · have := e 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf1, hq1] at this
    linear_combination -this
  · have := e 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf2, hq1, hq0 2 (by norm_num)] at this
    linear_combination -this
  · have := e 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf3, hq1, hq0 2 (by norm_num), hq0 3 (by norm_num)] at this
    linear_combination -this
  · have := e 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf4, hq1, hq0 2 (by norm_num), hq0 3 (by norm_num), hq0 4 (by norm_num)] at this
    linear_combination -this
  · have := e 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf5, hq1, hq0 2 (by norm_num), hq0 3 (by norm_num), hq0 4 (by norm_num), hq0 5 (by norm_num)] at this
    linear_combination -this
  · have := e 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf6, hq1, hq0 2 (by norm_num), hq0 3 (by norm_num), hq0 4 (by norm_num), hq0 5 (by norm_num), hq0 6 (by norm_num)] at this
    linear_combination -this
  · have := e 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf7, hq1, hq0 2 (by norm_num), hq0 3 (by norm_num), hq0 4 (by norm_num), hq0 5 (by norm_num), hq0 6 (by norm_num), hq0 7 (by norm_num)] at this
    linear_combination -this
  · have := e 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf8, hq1, hq0 2 (by norm_num), hq0 3 (by norm_num), hq0 4 (by norm_num), hq0 5 (by norm_num), hq0 6 (by norm_num), hq0 7 (by norm_num), hq0 8 (by norm_num)] at this
    linear_combination -this
  · have := e 9
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf9, hq1, hr1, hq0 2 (by norm_num), hq0 3 (by norm_num), hq0 4 (by norm_num), hq0 5 (by norm_num), hq0 6 (by norm_num), hq0 7 (by norm_num), hq0 8 (by norm_num), hq0 9 (by norm_num)] at this
    linear_combination -this

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 100000 in
private theorem no2 : ∀ a0 a1 b0 b1 b2 b3 b4 b5 b6 b7 : ZMod 2, (a0 * b0 = 1) → (a0 * b1 + a1 * b0 = 0) → (a0 * b2 + a1 * b1 + 1 * b0 = 1) → (a0 * b3 + a1 * b2 + 1 * b1 = 0) → (a0 * b4 + a1 * b3 + 1 * b2 = 0) → (a0 * b5 + a1 * b4 + 1 * b3 = 1) → (a0 * b6 + a1 * b5 + 1 * b4 = 1) → (a0 * b7 + a1 * b6 + 1 * b5 = 1) → (a0 * 1 + a1 * b7 + 1 * b6 = 1) → (a1 * 1 + 1 * b7 = 0) → False := by decide +kernel

private theorem deg2 {q r : (ZMod 2)[X]} (hq : q.Monic) (hr : r.Monic) (dq : q.natDegree = 2) (dr : r.natDegree = 8) (h : P2 = q * r) : False := by
  have hq1 : q.coeff 2 = 1 := by have t : q.coeff q.natDegree = 1 := hq; rwa [dq] at t
  have hr1 : r.coeff 8 = 1 := by have t : r.coeff r.natDegree = 1 := hr; rwa [dr] at t
  have hq0 : ∀ i, 2 < i → q.coeff i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)
  have hr0 : ∀ i, 8 < i → r.coeff i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)
  have e : ∀ n, P2.coeff n = ∑ i ∈ Finset.range (n + 1), q.coeff i * r.coeff (n - i) := fun n => by
    rw [h, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine no2 (q.coeff 0) (q.coeff 1) (r.coeff 0) (r.coeff 1) (r.coeff 2) (r.coeff 3) (r.coeff 4) (r.coeff 5) (r.coeff 6) (r.coeff 7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have := e 0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf0] at this
    linear_combination -this
  · have := e 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf1] at this
    linear_combination -this
  · have := e 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf2, hq1] at this
    linear_combination -this
  · have := e 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf3, hq1, hq0 3 (by norm_num)] at this
    linear_combination -this
  · have := e 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf4, hq1, hq0 3 (by norm_num), hq0 4 (by norm_num)] at this
    linear_combination -this
  · have := e 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf5, hq1, hq0 3 (by norm_num), hq0 4 (by norm_num), hq0 5 (by norm_num)] at this
    linear_combination -this
  · have := e 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf6, hq1, hq0 3 (by norm_num), hq0 4 (by norm_num), hq0 5 (by norm_num), hq0 6 (by norm_num)] at this
    linear_combination -this
  · have := e 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf7, hq1, hq0 3 (by norm_num), hq0 4 (by norm_num), hq0 5 (by norm_num), hq0 6 (by norm_num), hq0 7 (by norm_num)] at this
    linear_combination -this
  · have := e 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf8, hq1, hr1, hq0 3 (by norm_num), hq0 4 (by norm_num), hq0 5 (by norm_num), hq0 6 (by norm_num), hq0 7 (by norm_num), hq0 8 (by norm_num)] at this
    linear_combination -this
  · have := e 9
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf9, hq1, hr1, hq0 3 (by norm_num), hq0 4 (by norm_num), hq0 5 (by norm_num), hq0 6 (by norm_num), hq0 7 (by norm_num), hq0 8 (by norm_num), hq0 9 (by norm_num), hr0 9 (by norm_num)] at this
    linear_combination -this

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 100000 in
private theorem no3 : ∀ a0 a1 a2 b0 b1 b2 b3 b4 b5 b6 : ZMod 2, (a0 * b0 = 1) → (a0 * b1 + a1 * b0 = 0) → (a0 * b2 + a1 * b1 + a2 * b0 = 1) → (a0 * b3 + a1 * b2 + a2 * b1 + 1 * b0 = 0) → (a0 * b4 + a1 * b3 + a2 * b2 + 1 * b1 = 0) → (a0 * b5 + a1 * b4 + a2 * b3 + 1 * b2 = 1) → (a0 * b6 + a1 * b5 + a2 * b4 + 1 * b3 = 1) → (a0 * 1 + a1 * b6 + a2 * b5 + 1 * b4 = 1) → (a1 * 1 + a2 * b6 + 1 * b5 = 1) → (a2 * 1 + 1 * b6 = 0) → False := by decide +kernel

private theorem deg3 {q r : (ZMod 2)[X]} (hq : q.Monic) (hr : r.Monic) (dq : q.natDegree = 3) (dr : r.natDegree = 7) (h : P2 = q * r) : False := by
  have hq1 : q.coeff 3 = 1 := by have t : q.coeff q.natDegree = 1 := hq; rwa [dq] at t
  have hr1 : r.coeff 7 = 1 := by have t : r.coeff r.natDegree = 1 := hr; rwa [dr] at t
  have hq0 : ∀ i, 3 < i → q.coeff i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)
  have hr0 : ∀ i, 7 < i → r.coeff i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)
  have e : ∀ n, P2.coeff n = ∑ i ∈ Finset.range (n + 1), q.coeff i * r.coeff (n - i) := fun n => by
    rw [h, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine no3 (q.coeff 0) (q.coeff 1) (q.coeff 2) (r.coeff 0) (r.coeff 1) (r.coeff 2) (r.coeff 3) (r.coeff 4) (r.coeff 5) (r.coeff 6) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have := e 0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf0] at this
    linear_combination -this
  · have := e 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf1] at this
    linear_combination -this
  · have := e 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf2] at this
    linear_combination -this
  · have := e 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf3, hq1] at this
    linear_combination -this
  · have := e 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf4, hq1, hq0 4 (by norm_num)] at this
    linear_combination -this
  · have := e 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf5, hq1, hq0 4 (by norm_num), hq0 5 (by norm_num)] at this
    linear_combination -this
  · have := e 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf6, hq1, hq0 4 (by norm_num), hq0 5 (by norm_num), hq0 6 (by norm_num)] at this
    linear_combination -this
  · have := e 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf7, hq1, hr1, hq0 4 (by norm_num), hq0 5 (by norm_num), hq0 6 (by norm_num), hq0 7 (by norm_num)] at this
    linear_combination -this
  · have := e 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf8, hq1, hr1, hq0 4 (by norm_num), hq0 5 (by norm_num), hq0 6 (by norm_num), hq0 7 (by norm_num), hq0 8 (by norm_num), hr0 8 (by norm_num)] at this
    linear_combination -this
  · have := e 9
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf9, hq1, hr1, hq0 4 (by norm_num), hq0 5 (by norm_num), hq0 6 (by norm_num), hq0 7 (by norm_num), hq0 8 (by norm_num), hq0 9 (by norm_num), hr0 8 (by norm_num), hr0 9 (by norm_num)] at this
    linear_combination -this

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 100000 in
private theorem no4 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 b4 b5 : ZMod 2, (a0 * b0 = 1) → (a0 * b1 + a1 * b0 = 0) → (a0 * b2 + a1 * b1 + a2 * b0 = 1) → (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 = 0) → (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + 1 * b0 = 0) → (a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + 1 * b1 = 1) → (a0 * 1 + a1 * b5 + a2 * b4 + a3 * b3 + 1 * b2 = 1) → (a1 * 1 + a2 * b5 + a3 * b4 + 1 * b3 = 1) → (a2 * 1 + a3 * b5 + 1 * b4 = 1) → (a3 * 1 + 1 * b5 = 0) → False := by decide +kernel

private theorem deg4 {q r : (ZMod 2)[X]} (hq : q.Monic) (hr : r.Monic) (dq : q.natDegree = 4) (dr : r.natDegree = 6) (h : P2 = q * r) : False := by
  have hq1 : q.coeff 4 = 1 := by have t : q.coeff q.natDegree = 1 := hq; rwa [dq] at t
  have hr1 : r.coeff 6 = 1 := by have t : r.coeff r.natDegree = 1 := hr; rwa [dr] at t
  have hq0 : ∀ i, 4 < i → q.coeff i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)
  have hr0 : ∀ i, 6 < i → r.coeff i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)
  have e : ∀ n, P2.coeff n = ∑ i ∈ Finset.range (n + 1), q.coeff i * r.coeff (n - i) := fun n => by
    rw [h, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine no4 (q.coeff 0) (q.coeff 1) (q.coeff 2) (q.coeff 3) (r.coeff 0) (r.coeff 1) (r.coeff 2) (r.coeff 3) (r.coeff 4) (r.coeff 5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have := e 0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf0] at this
    linear_combination -this
  · have := e 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf1] at this
    linear_combination -this
  · have := e 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf2] at this
    linear_combination -this
  · have := e 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf3] at this
    linear_combination -this
  · have := e 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf4, hq1] at this
    linear_combination -this
  · have := e 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf5, hq1, hq0 5 (by norm_num)] at this
    linear_combination -this
  · have := e 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf6, hq1, hr1, hq0 5 (by norm_num), hq0 6 (by norm_num)] at this
    linear_combination -this
  · have := e 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf7, hq1, hr1, hq0 5 (by norm_num), hq0 6 (by norm_num), hq0 7 (by norm_num), hr0 7 (by norm_num)] at this
    linear_combination -this
  · have := e 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf8, hq1, hr1, hq0 5 (by norm_num), hq0 6 (by norm_num), hq0 7 (by norm_num), hq0 8 (by norm_num), hr0 7 (by norm_num), hr0 8 (by norm_num)] at this
    linear_combination -this
  · have := e 9
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf9, hq1, hr1, hq0 5 (by norm_num), hq0 6 (by norm_num), hq0 7 (by norm_num), hq0 8 (by norm_num), hq0 9 (by norm_num), hr0 7 (by norm_num), hr0 8 (by norm_num), hr0 9 (by norm_num)] at this
    linear_combination -this

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 100000 in
private theorem no5 : ∀ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ZMod 2, (a0 * b0 = 1) → (a0 * b1 + a1 * b0 = 0) → (a0 * b2 + a1 * b1 + a2 * b0 = 1) → (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 = 0) → (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0 = 0) → (a0 * 1 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + 1 * b0 = 1) → (a1 * 1 + a2 * b4 + a3 * b3 + a4 * b2 + 1 * b1 = 1) → (a2 * 1 + a3 * b4 + a4 * b3 + 1 * b2 = 1) → (a3 * 1 + a4 * b4 + 1 * b3 = 1) → (a4 * 1 + 1 * b4 = 0) → False := by decide +kernel

private theorem deg5 {q r : (ZMod 2)[X]} (hq : q.Monic) (hr : r.Monic) (dq : q.natDegree = 5) (dr : r.natDegree = 5) (h : P2 = q * r) : False := by
  have hq1 : q.coeff 5 = 1 := by have t : q.coeff q.natDegree = 1 := hq; rwa [dq] at t
  have hr1 : r.coeff 5 = 1 := by have t : r.coeff r.natDegree = 1 := hr; rwa [dr] at t
  have hq0 : ∀ i, 5 < i → q.coeff i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)
  have hr0 : ∀ i, 5 < i → r.coeff i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)
  have e : ∀ n, P2.coeff n = ∑ i ∈ Finset.range (n + 1), q.coeff i * r.coeff (n - i) := fun n => by
    rw [h, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine no5 (q.coeff 0) (q.coeff 1) (q.coeff 2) (q.coeff 3) (q.coeff 4) (r.coeff 0) (r.coeff 1) (r.coeff 2) (r.coeff 3) (r.coeff 4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have := e 0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf0] at this
    linear_combination -this
  · have := e 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf1] at this
    linear_combination -this
  · have := e 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf2] at this
    linear_combination -this
  · have := e 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf3] at this
    linear_combination -this
  · have := e 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf4] at this
    linear_combination -this
  · have := e 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf5, hq1, hr1] at this
    linear_combination -this
  · have := e 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf6, hq1, hr1, hq0 6 (by norm_num), hr0 6 (by norm_num)] at this
    linear_combination -this
  · have := e 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf7, hq1, hr1, hq0 6 (by norm_num), hq0 7 (by norm_num), hr0 6 (by norm_num), hr0 7 (by norm_num)] at this
    linear_combination -this
  · have := e 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf8, hq1, hr1, hq0 6 (by norm_num), hq0 7 (by norm_num), hq0 8 (by norm_num), hr0 6 (by norm_num), hr0 7 (by norm_num), hr0 8 (by norm_num)] at this
    linear_combination -this
  · have := e 9
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, cf9, hq1, hr1, hq0 6 (by norm_num), hq0 7 (by norm_num), hq0 8 (by norm_num), hq0 9 (by norm_num), hr0 6 (by norm_num), hr0 7 (by norm_num), hr0 8 (by norm_num), hr0 9 (by norm_num)] at this
    linear_combination -this


private theorem P2_deg : P2.natDegree = 10 := by unfold P2; compute_degree!

private theorem P2_monic : P2.Monic := by unfold P2; monicity!

private theorem P2_irr : Irreducible P2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : P2 ≠ 1 := fun h => by have := P2_deg; rw [h, natDegree_one] at this; omega
  rw [P2_monic.irreducible_iff_lt_natDegree_lt h1, P2_deg]
  rintro q hq hd ⟨r, hr⟩
  have mr : r.Monic := hq.of_mul_monic_left (hr ▸ P2_monic)
  have dr : q.natDegree + r.natDegree = 10 := by rw [← hq.natDegree_mul mr, ← hr, P2_deg]
  obtain ⟨d1, d2⟩ := Finset.mem_Ioc.1 hd
  have hc : q.natDegree = 1 ∨ q.natDegree = 2 ∨ q.natDegree = 3 ∨ q.natDegree = 4 ∨ q.natDegree = 5 := by omega
  rcases hc with h | h | h | h | h
  · exact deg1 hq mr h (by omega) hr
  · exact deg2 hq mr h (by omega) hr
  · exact deg3 hq mr h (by omega) hr
  · exact deg4 hq mr h (by omega) hr
  · exact deg5 hq mr h (by omega) hr

/-- the polynomial of `1/u` -/
private noncomputable def PZ : ℤ[X] := X ^ 10 - 6 * X ^ 9 + X ^ 8 + 21 * X ^ 7 + 5 * X ^ 6 - 23 * X ^ 5 - 16 * X ^ 4 + 12 * X ^ 3 + 9 * X ^ 2 - 3

private theorem PZ_monic : PZ.Monic := by unfold PZ; monicity!

private theorem PZ_deg : PZ.natDegree = 10 := by unfold PZ; compute_degree!

private theorem PZ_irr : Irreducible PZ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine PZ_monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) PZ ?_
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  have : PZ.map (Int.castRingHom (ZMod 2)) = P2 := by
    simp only [PZ, P2, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.map_ofNat]
    linear_combination (-3 * X ^ 9 + 10 * X ^ 7 + 2 * X ^ 6 - 12 * X ^ 5 - 8 * X ^ 4 + 6 * X ^ 3 + 4 * X ^ 2 - 2) * h2
  rw [this]; exact P2_irr

open IntermediateField in
/-- **The field `ℚ(u)` has degree ten.** -/
theorem degree {u : ℝ} (h : IsU u) : finrank ℚ ℚ⟮u⟯ = 10 := by
  have u0 : u ≠ 0 := by have := h.1; intro h0; linarith
  have e : ℚ⟮u⟯ = ℚ⟮u⁻¹⟯ := by
    refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self ℚ u)))
    have := inv_mem (mem_adjoin_simple_self ℚ u⁻¹)
    rwa [inv_inv] at this
  have irr : Irreducible (PZ.map (algebraMap ℤ ℚ)) := (PZ_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 PZ_irr
  have mon : (PZ.map (algebraMap ℤ ℚ)).Monic := PZ_monic.map _
  have root : aeval u⁻¹ (PZ.map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_map_algebraMap]
    simp only [PZ, map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat]
    field_simp
    linear_combination -h.2.2
  rw [e, adjoin.finrank ⟨_, mon, by rw [← aeval_def]; exact root⟩, ← minpoly.eq_of_irreducible_of_monic irr root mon, natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, PZ_deg]

/-! ## 3. Vectors over a subfield -/

section
open PT4 PT4.T21 PT4.T21.H
local notation "E5" => (Fin 5 → ℝ)

/-- `y` is a multiple of a vector with coordinates in `L`, with a factor that is not 0 -/
def Df (L : Subfield ℝ) (y : E5) : Prop := ∃ (s : ℝ) (e : E5), s ≠ 0 ∧ (∀ i, e i ∈ L) ∧ y = s • e

variable {L : Subfield ℝ}

theorem dot_mem {a b : E5} (ha : ∀ i, a i ∈ L) (hb : ∀ i, b i ∈ L) : a ⬝ᵥ b ∈ L := sum_mem fun i _ => mul_mem (ha i) (hb i)

/-- a vector that is orthogonal to four independent directions over `L` has a direction over `L` -/
theorem perp {b1 b2 b3 b4 z : E5} (li : LinearIndependent ℝ ![b1, b2, b3, b4]) (h1 : Df L b1) (h2 : Df L b2) (h3 : Df L b3) (h4 : Df L b4)
    (z1 : b1 ⬝ᵥ z = 0) (z2 : b2 ⬝ᵥ z = 0) (z3 : b3 ⬝ᵥ z = 0) (z4 : b4 ⬝ᵥ z = 0) (hz : z ≠ 0) : Df L z := by
  obtain ⟨s1, a1, n1, m1, rfl⟩ := h1
  obtain ⟨s2, a2, n2, m2, rfl⟩ := h2
  obtain ⟨s3, a3, n3, m3, rfl⟩ := h3
  obtain ⟨s4, a4, n4, m4, rfl⟩ := h4
  let A : Matrix (Fin 4) (Fin 5) L := ![fun j => ⟨a1 j, m1 j⟩, fun j => ⟨a2 j, m2 j⟩, fun j => ⟨a3 j, m3 j⟩, fun j => ⟨a4 j, m4 j⟩]
  have hk : LinearMap.ker A.mulVecLin ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hk
  have hw' : ∀ i, ∑ j, A i j * w j = 0 := fun i => congrFun (LinearMap.mem_ker.1 hw) i
  let y : E5 := fun j => (w j : ℝ)
  have hy : y ≠ 0 := fun h => hw0 (funext fun j => Subtype.ext (congrFun h j))
  have o1 : a1 ⬝ᵥ y = 0 := by have := congrArg Subtype.val (hw' 0); simpa [A, y, dotProduct] using this
  have o2 : a2 ⬝ᵥ y = 0 := by have := congrArg Subtype.val (hw' 1); simpa [A, y, dotProduct] using this
  have o3 : a3 ⬝ᵥ y = 0 := by have := congrArg Subtype.val (hw' 2); simpa [A, y, dotProduct] using this
  have o4 : a4 ⬝ᵥ y = 0 := by have := congrArg Subtype.val (hw' 3); simpa [A, y, dotProduct] using this
  obtain ⟨s, hs, e⟩ := Z.meet_planes li (y := y) (x := z) (by rw [smul_dotProduct, o1, smul_zero]) (by rw [smul_dotProduct, o2, smul_zero])
    (by rw [smul_dotProduct, o3, smul_zero]) (by rw [smul_dotProduct, o4, smul_zero]) z1 z2 z3 z4 hy hz
  exact ⟨s, y, hs, fun j => (w j).2, e⟩

theorem det_mem {A : Matrix (Fin 5) (Fin 5) ℝ} (h : ∀ i j, A i j ∈ L) : A.det ∈ L := by
  rw [Matrix.det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => h _ _)

/-- the coefficients of a vector over `L` in a basis over `L` are in `L` -/
theorem coeff_mem {a : Fin 5 → E5} (ha : ∀ i j, a i j ∈ L) (li : LinearIndependent ℝ a) {b : E5} (hb : ∀ j, b j ∈ L) {c : Fin 5 → ℝ} (h : b = ∑ i, c i • a i) (i : Fin 5) : c i ∈ L := by
  let M : Matrix (Fin 5) (Fin 5) ℝ := fun i j => a j i
  have hM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_col_iff_isUnit.1 li)
  have e : M.mulVec c = b := by
    rw [h]; funext j; simp [Matrix.mulVec, dotProduct, M, mul_comm]
  have k : M.det * c i = (M.updateCol i b).det := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, ← e, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
  have k' : c i = (M.updateCol i b).det / M.det := by rw [← k, mul_div_cancel_left₀ _ hM.ne_zero]
  rw [k']
  refine div_mem (det_mem fun p q => ?_) (det_mem fun p q => ha _ _)
  rw [Matrix.updateCol_apply]
  split_ifs
  · exact hb _
  · exact ha _ _

theorem ev_mem (p : H) : ∀ r : ℕ → ℝ, (∀ i, r i ∈ L) → ev r p ∈ L := by
  induction p with
  | c a => intro r _; exact intCast_mem _ _
  | h a b iha ihb => intro r hr; exact add_mem (iha _ fun i => hr _) (mul_mem (hr 0) (ihb _ hr))

/-! ## 4. The field of a realization of the table -/

/-- the numbers of the normal form, with the root `u` -/
theorem isU_of {X : ℕ → E5} {x q a u k C : ℝ} (R : Raw X x q a u k C) : IsU u := by
  obtain ⟨P, y, K, M⟩ := mid R
  obtain ⟨c, I⟩ := last M
  obtain ⟨r1, r2, r3, r4⟩ := El.rels c (zer_sound M.G I Cc.z0) (zer_sound M.G I Cc.z1) (zer_sound M.G I Cc.z2) (zer_sound M.G I Cc.z3)
  have h1 := c.x1
  have h2 := c.xu
  have hu : u < 61 / 50 := El.root_small h1 h2 r3 (by simpa [El.w] using r4)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **If the vectors of a realization of the table are over `L`, then `u ∈ L`.** -/
theorem field_of {X : ℕ → E5} (G : Geo X) (hL : ∀ v < 21, ∀ i, X v i ∈ L) : ∃ u, IsU u ∧ u ∈ L := by
  obtain ⟨g, x, q, a, u, k, C, R⟩ := raw G
  refine ⟨u, isU_of R, ?_⟩
  obtain ⟨s1, n1, e1⟩ := R.p1
  obtain ⟨s7, n7, e7⟩ := R.p7
  obtain ⟨s14, n14, e14⟩ := R.p14
  obtain ⟨s3, n3, e3⟩ := R.p3
  obtain ⟨s0, n0, e0⟩ := R.p0
  obtain ⟨s15, n15, e15⟩ := R.p15
  have back : ∀ (v : ℕ) (hv : v < 50) (w : E5), pl g X v = w → X v = g w := fun v hv w h => by
    rw [← h, pl, ite_eq_left hv, LinearEquiv.apply_symm_apply]
  -- the five basis vectors, scaled so that their sum is the vertex 15
  have sum : X 15 = ∑ i, (![s15 / s14, s15 / s0, s15 / s3, s15 / s7, s15 / s1] : E5) i • (![X 14, X 0, X 3, X 7, X 1] : Fin 5 → E5) i := by
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [back 15 (by norm_num) _ e15, back 14 (by norm_num) _ e14, back 0 (by norm_num) _ e0, back 3 (by norm_num) _ e3, back 7 (by norm_num) _ e7, back 1 (by norm_num) _ e1]
    simp only [← map_smul, ← map_add]
    congr 1
    refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [*]
  have cm := coeff_mem (L := L) (fun i j => by fin_cases i <;> exact hL _ (by norm_num) j) (indep5 G) (hL 15 (by norm_num)) sum
  have c14 : s15 / s14 ∈ L := cm 0
  have c7 : s15 / s7 ∈ L := cm 3
  have c1 : s15 / s1 ∈ L := cm 4
  have own : ∀ v < 21, Df L (X v) := fun v hv => ⟨1, X v, one_ne_zero, hL v hv, (one_smul _ _).symm⟩
  -- the forms 7 and 5 are over `L` up to factors
  obtain ⟨r7, w7, m7, k7, f7⟩ : Df L (X 57) := by
    refine perp (Z.li4 (a := X 3) (b := X 10) (c := X 15) (d := X 16) (p := X 63) (q := X 54) (r := X 62) (G.p 63 3 rfl).ne' (G.z 63 10 rfl) (G.z 63 15 rfl) (G.z 63 16 rfl)
      (G.p 54 10 rfl).ne' (G.z 54 15 rfl) (G.z 54 16 rfl) (G.p 62 15 rfl).ne' (G.z 62 16 rfl) (Z.ne_of_dot (G.p 50 16 rfl)))
      (own _ (by norm_num)) (own _ (by norm_num)) (own _ (by norm_num)) (own _ (by norm_num)) (G.z 3 57 rfl) (G.z 10 57 rfl) (G.z 15 57 rfl) (G.z 16 57 rfl) (Z.ne_of_dot (G.p 1 57 rfl))
  obtain ⟨r5, w5, m5, k5, f5⟩ : Df L (X 55) := by
    refine perp (Z.li4 (a := X 0) (b := X 3) (c := X 10) (d := X 17) (p := X 57) (q := X 63) (r := X 56) (G.p 57 0 rfl).ne' (G.z 57 3 rfl) (G.z 57 10 rfl) (G.z 57 17 rfl)
      (G.p 63 3 rfl).ne' (G.z 63 10 rfl) (G.z 63 17 rfl) (G.p 56 10 rfl).ne' (G.z 56 17 rfl) (Z.ne_of_dot (G.p 50 17 rfl)))
      (own _ (by norm_num)) (own _ (by norm_num)) (own _ (by norm_num)) (own _ (by norm_num)) (G.z 0 55 rfl) (G.z 3 55 rfl) (G.z 10 55 rfl) (G.z 17 55 rfl) (Z.ne_of_dot (G.p 1 55 rfl))
  obtain ⟨t7, nt7, h7⟩ := R.f7
  obtain ⟨t5, nt5, h5⟩ := R.f5
  have d17 : r7 * (X 1 ⬝ᵥ w7) = s1 * t7 := by
    have := pl_dot g X (a := 1) (b := 57) (Or.inl ⟨by norm_num, by norm_num⟩)
    rw [e1, h7, f7] at this
    simpa [Z.dot5] using this.symm
  have d77 : r7 * (X 7 ⬝ᵥ w7) = -(s7 * t7 * x) := by
    have := pl_dot g X (a := 7) (b := 57) (Or.inl ⟨by norm_num, by norm_num⟩)
    rw [e7, h7, f7] at this
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul] at this
    rw [← this]; simp; ring
  have d15 : r5 * (X 1 ⬝ᵥ w5) = -(s1 * t5 * x) := by
    have := pl_dot g X (a := 1) (b := 55) (Or.inl ⟨by norm_num, by norm_num⟩)
    rw [e1, h5, f5] at this
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul] at this
    rw [← this]; simp; ring
  have d145 : r5 * (X 14 ⬝ᵥ w5) = s14 * t5 * (x * (u - x)) := by
    have := pl_dot g X (a := 14) (b := 55) (Or.inl ⟨by norm_num, by norm_num⟩)
    rw [e14, h5, f5] at this
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul] at this
    rw [← this]; simp; ring
  have x0 : x ≠ 0 := by have := (rawSigns R).1; intro h; linarith
  have z1 : X 1 ⬝ᵥ w7 ≠ 0 := by intro h; rw [h, mul_zero] at d17; exact mul_ne_zero n1 nt7 d17.symm
  have z2 : X 1 ⬝ᵥ w5 ≠ 0 := by intro h; rw [h, mul_zero] at d15; exact mul_ne_zero (mul_ne_zero n1 nt5) x0 (by linarith)
  have hx : x = -((X 7 ⬝ᵥ w7) * (s15 / s7) / ((X 1 ⬝ᵥ w7) * (s15 / s1))) := by
    have e : r7 * ((X 7 ⬝ᵥ w7) * s1 + x * s7 * (X 1 ⬝ᵥ w7)) = 0 := by linear_combination s1 * d77 + x * s7 * d17
    have e := (mul_eq_zero.1 e).resolve_left m7
    field_simp
    linear_combination e
  have hu : u = x - (X 14 ⬝ᵥ w5) * (s15 / s14) / ((X 1 ⬝ᵥ w5) * (s15 / s1)) := by
    have e : r5 * ((X 14 ⬝ᵥ w5) * s1 + (u - x) * s14 * (X 1 ⬝ᵥ w5)) = 0 := by linear_combination s1 * d145 + (u - x) * s14 * d15
    have e := (mul_eq_zero.1 e).resolve_left m5
    field_simp
    linear_combination e
  have xL : x ∈ L := by
    rw [hx]
    exact neg_mem (div_mem (mul_mem (dot_mem (hL 7 (by norm_num)) k7) c7) (mul_mem (dot_mem (hL 1 (by norm_num)) k7) c1))
  rw [hu]
  exact sub_mem xL (div_mem (mul_mem (dot_mem (hL 14 (by norm_num)) k5) c14) (mul_mem (dot_mem (hL 1 (by norm_num)) k5) c1))

/-- **If `u ∈ L`, then in suitable coordinates the vectors and the forms of the normal form are over `L` up to factors.** -/
theorem overL {X : ℕ → E5} (G : Geo X) {u : ℝ} (hu : IsU u) (uL : u ∈ L) : ∃ g : E5 ≃ₗ[ℝ] E5, ∀ a, cov a = true → Df L (pl g X a) := by
  obtain ⟨g, x, P, y, v, c, z0, z1, z2, z3, h⟩ := normal G
  obtain ⟨r1, r2, r3, r4⟩ := El.rels c z0 z1 z2 z3
  have h1 := c.x1
  have h2 := c.xu
  have hv : v < 61 / 50 := El.root_small h1 h2 r3 (by simpa [El.w] using r4)
  have hvu : v = u := IsU.eq ⟨by linarith, by linarith, by linarith⟩ hu
  subst hvu
  have q0 := El.q1_neg (by linarith) hv
  have nat : ∀ n : ℕ, (n : ℝ) ∈ L := fun n => natCast_mem _ _
  have o2 : (2 : ℝ) ∈ L := by exact_mod_cast nat 2
  have o4 : (4 : ℝ) ∈ L := by exact_mod_cast nat 4
  have pw : ∀ n, v ^ n ∈ L := fun n => pow_mem uL n
  have xL : x ∈ L := by
    rw [show x = (-v ^ 6 + 2 * v ^ 5 + v ^ 4 - 2 * v ^ 3 - 2 * v ^ 2 + v) / (2 * v ^ 5 - 4 * v ^ 3 - 2 * v ^ 2 + 4 * v - 1) by rw [eq_div_iff q0.ne]; linarith]
    exact div_mem (add_mem (sub_mem (sub_mem (add_mem (add_mem (neg_mem (pw 6)) (mul_mem o2 (pw 5))) (pw 4)) (mul_mem o2 (pw 3))) (mul_mem o2 (pw 2))) uL)
      (sub_mem (add_mem (sub_mem (sub_mem (mul_mem o2 (pw 5)) (mul_mem o4 (pw 3))) (mul_mem o2 (pw 2))) (mul_mem o4 uL)) (one_mem _))
  have PL : P ∈ L := by
    rw [r1]; exact add_mem (add_mem (sub_mem (sub_mem (mul_mem xL (pw 2)) (pw 3)) (mul_mem xL uL)) xL) uL
  have xv : x * v ≠ 0 := by have : 0 < x * v := mul_pos (by linarith) (by linarith)
                            exact this.ne'
  have yL : y ∈ L := by
    rw [show y = (x * P * v - x ^ 2 + x * P - P * v + v ^ 2 - P) / (x * v) by rw [eq_div_iff xv]; linarith]
    exact div_mem (sub_mem (add_mem (sub_mem (add_mem (sub_mem (mul_mem (mul_mem xL PL) uL) (pow_mem xL 2)) (mul_mem xL PL)) (mul_mem PL uL)) (pw 2)) PL) (mul_mem xL uL)
  have rL : ∀ i, rr x P y v 0 0 i ∈ L := by
    intro i
    match i with
    | 0 => exact xL
    | 1 => exact PL
    | 2 => exact yL
    | 3 => exact uL
    | 4 => exact zero_mem _
    | 5 => exact zero_mem _
    | n + 6 => exact zero_mem _
  refine ⟨g, fun a ha => ?_⟩
  obtain ⟨i, hi, rfl⟩ := cov_ob ha
  obtain ⟨s, hs, e⟩ := h i hi
  refine ⟨s, _, hs, fun j => ?_, e⟩
  fin_cases j <;> exact ev_mem _ _ rL

/-- the vertex 21 of `𝒯₂₂` -/
theorem over22 {x h : ℕ → E5} (R : Re Tab22 22 F22 x h) {g : E5 ≃ₗ[ℝ] E5} (H : ∀ a, cov a = true → Df L (pl g (jn x h) a)) : Df L (g.symm (x 21)) := by
  have cv : ∀ v < 21, cov v = true := by decide
  have hv : ∀ v < 21, Df L (g.symm (x v)) := by
    intro v hv
    have := H v (cv v hv)
    simpa only [pl, jn, show v < 50 by omega, ite_true] using this
  have hf : ∀ f, cov (50 + f) = true → Df L (Z.pull g (h f)) := by
    intro f hf
    have := H _ hf
    simpa only [pl, jn, show ¬ 50 + f < 50 by omega, ite_false, Nat.add_sub_cancel_left] using this
  have q : ∀ (f v : E5), g.symm v ⬝ᵥ Z.pull g f = f ⬝ᵥ v := fun f v => by rw [dotProduct_comm, pd]
  have i1 : LinearIndependent ℝ ![g.symm (x 4), g.symm (x 10), g.symm (x 18), g.symm (x 20)] := by
    refine Z.li4 (p := Z.pull g (h 23)) (q := Z.pull g (h 24)) (r := Z.pull g (h 16)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Z.ne_of_dot (f := Z.pull g (h 0)) ?_)
    · rw [pd]; exact (R.p _ _ (by decide) (by decide) rfl).ne'
    · rw [pd]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [pd]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [pd]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [pd]; exact (R.p _ _ (by decide) (by decide) rfl).ne'
    · rw [pd]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [pd]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [pd]; exact (R.p _ _ (by decide) (by decide) rfl).ne'
    · rw [pd]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [pd]; exact R.p _ _ (by decide) (by decide) rfl
  have h22 : Df L (Z.pull g (h 22)) := by
    refine perp i1 (hv _ (by norm_num)) (hv _ (by norm_num)) (hv _ (by norm_num)) (hv _ (by norm_num)) ?_ ?_ ?_ ?_ (Z.pull_ne (Z.ne_of_dot' (R.p 22 0 (by decide) (by decide) rfl)))
    · rw [q]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [q]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [q]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [q]; exact R.z _ _ (by decide) (by decide) rfl
  have i2 : LinearIndependent ℝ ![Z.pull g (h 14), Z.pull g (h 18), Z.pull g (h 22), Z.pull g (h 24)] := by
    refine Z.li4 (p := g.symm (x 20)) (q := g.symm (x 18)) (r := g.symm (x 6)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Z.ne_of_dot' (x := g.symm (x 0)) ?_)
    · rw [q]; exact (R.p _ _ (by decide) (by decide) rfl).ne'
    · rw [q]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [q]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [q]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [q]; exact (R.p _ _ (by decide) (by decide) rfl).ne'
    · rw [q]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [q]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [q]; exact (R.p _ _ (by decide) (by decide) rfl).ne'
    · rw [q]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [pd]; exact R.p _ _ (by decide) (by decide) rfl
  refine perp i2 (hf 14 (by decide)) (hf 18 (by decide)) h22 (hf 24 (by decide)) ?_ ?_ ?_ ?_ fun h0 => ?_
  · rw [pd]; exact R.z _ _ (by decide) (by decide) rfl
  · rw [pd]; exact R.z _ _ (by decide) (by decide) rfl
  · rw [pd]; exact R.z _ _ (by decide) (by decide) rfl
  · rw [pd]; exact R.z _ _ (by decide) (by decide) rfl
  · have := R.p 0 21 (by decide) (by decide) rfl
    rw [← pd g, h0, dotProduct_zero] at this; exact lt_irrefl _ this

/-! ## 5. An affine chart over the field -/

/-- if in some coordinates all vertex vectors of a polytope are over `L` up to factors, then a projective image of the polytope has all vertices over `L` -/
theorem descend {V : Type} [Fintype V] {v : V → Fin 4 → ℝ} (hv : PU6.IsPolytope v) (T : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] E5) (h : ∀ i, Df L (T (1, v i))) :
    ∃ w : V → Fin 4 → ℝ, (∀ i j, w i j ∈ L) ∧ PU6.IsProjIso v w (Equiv.refl V) := by
  choose s E hs hE e using h
  -- a rational form that is positive at all vertices
  obtain ⟨a, ha⟩ : ∃ a : Fin 5 → ℚ, ∀ i, 0 < ((fun j => (a j : ℝ)) ⬝ᵥ E i) * s i := by
    have dn : DenseRange (Pi.map (fun (_ : Fin 5) (q : ℚ) => (q : ℝ))) := DenseRange.piMap fun _ => Rat.denseRange_cast
    have op : IsOpen {b : E5 | ∀ i, 0 < (b ⬝ᵥ E i) * s i} := by
      simp only [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_
      simp only [dotProduct]; fun_prop
    have ne : {b : E5 | ∀ i, 0 < (b ⬝ᵥ E i) * s i}.Nonempty := by
      refine ⟨fun j => (T.symm (Pi.single j 1)).1, fun i => ?_⟩
      have k : ∀ y : E5, (fun j => (T.symm (Pi.single j 1)).1) ⬝ᵥ y = (T.symm y).1 := by
        intro y
        have := LinearMap.pi_apply_eq_sum_univ ((LinearMap.fst ℝ ℝ (Fin 4 → ℝ)).comp T.symm.toLinearMap) y
        rw [show (T.symm y).1 = ((LinearMap.fst ℝ ℝ (Fin 4 → ℝ)).comp T.symm.toLinearMap) y from rfl, this]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_eq_mul, mul_comm]
        congr 1
        show (T.symm _).1 = (T.symm _).1
        congr 2
        funext k; simp [Pi.single_apply, eq_comm]
      show 0 < _ * s i
      rw [k, mul_comm]
      have := congrArg (fun z => (T.symm z).1) (e i)
      simp only [LinearEquiv.symm_apply_apply, map_smul, Prod.smul_fst, smul_eq_mul] at this
      rw [← this]; exact one_pos
    obtain ⟨a, ha⟩ := dn.exists_mem_open op ne
    exact ⟨a, ha⟩
  set A : E5 := fun j => (a j : ℝ) with hA
  have AL : ∀ j, A j ∈ L := fun j => SubfieldClass.ratCast_mem _ _
  obtain ⟨i0⟩ : Nonempty V := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have := hv.1
    rw [Set.range_eq_empty, AffineSubspace.span_empty] at this
    exact bot_ne_top this
  obtain ⟨j, hj⟩ : ∃ j, A j ≠ 0 := by
    by_contra hn
    push Not at hn
    have := ha i0
    rw [show A = 0 from funext hn, zero_dotProduct, zero_mul] at this
    exact lt_irrefl _ this
  let M0 : E5 →ₗ[ℝ] ℝ × (Fin 4 → ℝ) :=
    { toFun := fun y => (A ⬝ᵥ y, fun k => y (j.succAbove k))
      map_add' := fun y z => by ext <;> simp [dotProduct_add]
      map_smul' := fun c y => by ext <;> simp [dotProduct_smul] }
  have inj : Function.Injective M0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h1 : A ⬝ᵥ y = 0 := congrArg Prod.fst hy
    have h2 : ∀ k, y (j.succAbove k) = 0 := fun k => congrFun (congrArg Prod.snd hy) k
    rw [dotProduct, Fin.sum_univ_succAbove _ j] at h1
    simp only [h2, mul_zero, Finset.sum_const_zero, add_zero] at h1
    have h3 := (mul_eq_zero.1 h1).resolve_left hj
    funext k
    rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨k, rfl⟩
    · exact h3
    · exact h2 k
  let M := LinearMap.linearEquivOfInjective M0 inj (by simp [finrank_prod])
  have nz : ∀ i, A ⬝ᵥ E i ≠ 0 := fun i h => by have := ha i; rw [h, zero_mul] at this; exact lt_irrefl _ this
  refine ⟨fun i k => E i (j.succAbove k) / (A ⬝ᵥ E i), fun i k => div_mem (hE i _) (dot_mem AL (hE i)), T.trans M, fun i => (A ⬝ᵥ E i) * s i, fun i => ⟨ha i, ?_⟩⟩
  rw [LinearEquiv.trans_apply, e i, map_smul]
  show s i • M0 (E i) = _
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp [M0, mul_comm]
  · simp [M0]; field_simp [nz i]

/-! ## 6. The two polytopes -/

open Short.Table PrintedTables

/-- `v` is a polytope of the table `T`: its vertices are the points of a realization of `T` in an affine chart -/
def IsPolytopeOf {V F : Type} (T : IncidenceTable V F) (v : V → Fin 4 → ℝ) : Prop :=
  PU6.IsPolytope v ∧ ∃ x h, Realization T 4 x h ∧ ∃ (Θ : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] E5) (a : V → ℝ), ∀ i, 0 < a i ∧ x i = a i • Θ (1, v i)

theorem projUnique {V F : Type} [Finite V] [Finite F] {T : IncidenceTable V F} (hs : Separating T) (hr : Rigid T 4) {v : V → Fin 4 → ℝ} (hv : IsPolytopeOf T v) :
    PU6.ProjectivelyUnique v := by
  obtain ⟨-, x, h, R, Θ, a, e⟩ := hv
  obtain ⟨v0, Θ0, a0, e0, -, u0⟩ := criterion_named T (by norm_num) hs hr R
  refine PL.U3.proj_unique (v := v0) (σ := Equiv.refl V) ⟨Θ0.trans Θ.symm, fun i => a i / a0 i, fun i => ⟨div_pos (e i).1 (e0 i).1, ?_⟩⟩ u0
  have : Θ0 (1, v0 i) = (a i / a0 i) • Θ (1, v i) := by
    rw [div_eq_inv_mul, mul_smul, ← (e i).2, (e0 i).2, smul_smul, inv_mul_cancel₀ (e0 i).1.ne', one_smul]
  rw [LinearEquiv.trans_apply, this, map_smul, LinearEquiv.symm_apply_apply]; rfl

/-- a realization of a table that is given by a list, as two families that are indexed by the natural numbers -/
theorem re_of {T : List (List ℕ)} {nv : ℕ} {fs : List ℕ} {x : {v // v < nv} → E5} {h : {f // f ∈ fs} → Dual ℝ E5} (R : Realization (listTable T nv fs) 4 x h) :
    ∃ X H : ℕ → E5, (∀ v : {v // v < nv}, X v.1 = x v) ∧ Re T nv fs X H := by
  classical
  choose u hu using dl_surj
  let x1 : ℕ → E5 := fun a => if ha : a < nv then x ⟨a, ha⟩ else 0
  let h1 : ℕ → E5 := fun b => if hb : b ∈ fs then u (h ⟨b, hb⟩) else 0
  have e1 : ∀ a : {a // a < nv}, x1 a.1 = x a := fun a => dite_eq_left a.2
  have e2 : ∀ b : {b // b ∈ fs}, PT4.HubN.dl (h1 b.1) = h b := fun b => by
    rw [show h1 b.1 = u (h b) from dite_eq_left b.2, hu]
  refine ⟨x1, h1, e1, (list_satisfies _ _ _ _ _).1 ((realization_iff x1 h1).1 ?_).2⟩
  rw [show (fun a : {a // a < nv} => x1 a.1) = x from funext e1, show (fun b : {b // b ∈ fs} => PT4.HubN.dl (h1 b.1)) = h from funext e2]
  exact R

theorem least {T : List (List ℕ)} {nv : ℕ} {fs : List ℕ} (hr : redOk T nv fs = true) (hn : 21 ≤ nv) (hn' : nv ≤ 50) (hs : Separating (listTable T nv fs)) (hR : Rigid (listTable T nv fs) 4)
    {u : ℝ} (hu : IsU u) (more : ∀ {L : Subfield ℝ} {X H : ℕ → E5} {g : E5 ≃ₗ[ℝ] E5}, Re T nv fs X H → (∀ a, cov a = true → Df L (pl g (jn X H) a)) → ∀ v < nv, Df L (g.symm (X v)))
    {v : {a // a < nv} → Fin 4 → ℝ} (hv : IsPolytopeOf (listTable T nv fs) v) (L : Subfield ℝ) :
    (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ), PU6.IsPolytope w ∧ PU6.CombEquiv v w ∧ ∀ i j, w i j ∈ L) ↔ u ∈ L := by
  have fin1 : Fintype {a // a < nv} := Fintype.ofFinite _
  have fin2 : Finite {f // f ∈ fs} := inferInstance
  have pu := projUnique hs hR hv
  obtain ⟨hP, x, h, R, Θ, a, e⟩ := hv
  constructor
  · rintro ⟨κ, _, w, h1, ⟨σ, h2⟩, h3⟩
    obtain ⟨g0, k, hk⟩ := pu κ w h1 σ h2
    let J : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] E5 := Fin.consLinearEquiv ℝ fun _ : Fin 5 => ℝ
    let Φ : E5 ≃ₗ[ℝ] E5 := (Θ.symm.trans g0).trans J
    let x' : {a // a < nv} → E5 := fun i => Fin.cons 1 (w (σ i))
    have ex : ∀ i, 0 < a i * k i ∧ Φ (x i) = (a i * k i) • x' i := fun i => by
      refine ⟨mul_pos (e i).1 (hk i).1, ?_⟩
      show J (g0 (Θ.symm (x i))) = _
      rw [(e i).2, map_smul, LinearEquiv.symm_apply_apply, map_smul, (hk i).2, map_smul, map_smul, smul_smul]; rfl
    have val : ∀ f i, h f (Φ.symm (x' i)) = (a i * k i)⁻¹ * h f (x i) := fun f i => by
      have : Φ.symm (x' i) = (a i * k i)⁻¹ • x i := by
        rw [LinearEquiv.symm_apply_eq, map_smul, (ex i).2, smul_smul, inv_mul_cancel₀ (ex i).1.ne', one_smul]
      rw [this, map_smul, smul_eq_mul]
    have R' : Realization (listTable T nv fs) 4 x' fun f => (h f).comp Φ.symm.toLinearMap := by
      refine ⟨?_, fun f i hi => ?_, fun f i hi => ?_⟩
      · have h4 : (Submodule.span ℝ (Set.range x)).map Φ.toLinearMap = ⊤ := by
          rw [R.span, Submodule.map_top, LinearEquiv.range]
        rw [eq_top_iff, ← h4, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        show Φ (x i) ∈ _
        rw [(ex i).2]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · show h f (Φ.symm (x' i)) = 0
        rw [val, R.zero f i hi, mul_zero]
      · show 0 < h f (Φ.symm (x' i))
        rw [val]; exact mul_pos (inv_pos.2 (ex i).1) (R.pos f i hi)
    obtain ⟨X, H, e1, R1⟩ := re_of R'
    obtain ⟨u', hu', m⟩ := field_of (L := L) (geoOf hr R1) fun v hv i => by
      rw [show jn X H v = x' ⟨v, by omega⟩ by rw [jn, ite_eq_left (by omega)]; exact e1 ⟨v, by omega⟩]
      refine Fin.cases (one_mem _) (fun j => ?_) i
      exact h3 _ j
    rw [hu.eq hu']; exact m
  · intro uL
    obtain ⟨X, H, e1, R1⟩ := re_of R
    obtain ⟨g, hg⟩ := overL (geoOf hr R1) hu uL
    obtain ⟨w, w1, w2⟩ := descend (L := L) hP (Θ.trans g.symm) fun i => by
      obtain ⟨s, E, s0, sE, h1⟩ := more R1 hg i.1 i.2
      refine ⟨(a i)⁻¹ * s, E, mul_ne_zero (inv_ne_zero (e i).1.ne') s0, sE, ?_⟩
      have : Θ (1, v i) = (a i)⁻¹ • x i := by rw [(e i).2, smul_smul, inv_mul_cancel₀ (e i).1.ne', one_smul]
      rw [LinearEquiv.trans_apply, this, map_smul, ← e1 i, h1, smul_smul]
    exact ⟨_, fin1, w, PT4.Face.proj_polytope hP w2, ⟨Equiv.refl _, PL.U3.proj_combIso w2⟩, w1⟩

theorem more21 {L : Subfield ℝ} {X H : ℕ → E5} {g : E5 ≃ₗ[ℝ] E5} (h : ∀ a, cov a = true → Df L (pl g (jn X H) a)) : ∀ v < 21, Df L (g.symm (X v)) := by
  have cv : ∀ v < 21, cov v = true := by decide
  intro v hv
  have := h v (cv v hv)
  simpa only [pl, jn, show v < 50 by omega, ite_true] using this

theorem exists_polytope {V F : Type} [Finite V] [Finite F] {T : IncidenceTable V F} (h : Separating T ∧ Rigid T 4 ∧ ∃ x h, Realization T 4 x h) : ∃ v, IsPolytopeOf T v := by
  obtain ⟨hs, hr, x, h, R⟩ := h
  obtain ⟨v, Θ, a, e, hp, -⟩ := criterion_named T (by norm_num) hs hr R
  exact ⟨v, hp, x, h, R, Θ, a, e⟩

open IntermediateField in
theorem field_le {u : ℝ} {L : Subfield ℝ} : (ℚ⟮u⟯).toSubfield ≤ L ↔ u ∈ L := by
  refine ⟨fun h => h (mem_adjoin_simple_self ℚ u), fun h => ?_⟩
  have : ℚ⟮u⟯ ≤ L.toIntermediateField fun q => by simp := adjoin_simple_le_iff.2 h
  exact this

open IntermediateField in
/-- **The least field of the type with 21 vertices.** The table `𝒯₂₁` has a polytope, and each polytope of the table is projectively unique. For each subfield `L` of `ℝ`, the type of the
polytope has a realization with all vertices over `L` if and only if `ℚ(u) ⊆ L`. -/
theorem least_field_21 {u : ℝ} (hu : IsU u) : (∃ v, IsPolytopeOf table21 v) ∧ ∀ v, IsPolytopeOf table21 v → PU6.ProjectivelyUnique v ∧
    ∀ L : Subfield ℝ, (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ), PU6.IsPolytope w ∧ PU6.CombEquiv v w ∧ ∀ i j, w i j ∈ L) ↔ (ℚ⟮u⟯).toSubfield ≤ L := by
  obtain ⟨hs, hr, hR⟩ := table21_properties
  exact ⟨exists_polytope ⟨hs, hr, hR⟩, fun v hv => ⟨projUnique hs hr hv, fun L =>
    (least (by decide +kernel) (by norm_num) (by norm_num) hs hr hu (fun _ h => more21 h) hv L).trans field_le.symm⟩⟩

open IntermediateField in
/-- **The least field of the type with 22 vertices.** The same for the table `𝒯₂₂`. -/
theorem least_field_22 {u : ℝ} (hu : IsU u) : (∃ v, IsPolytopeOf table22 v) ∧ ∀ v, IsPolytopeOf table22 v → PU6.ProjectivelyUnique v ∧
    ∀ L : Subfield ℝ, (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ), PU6.IsPolytope w ∧ PU6.CombEquiv v w ∧ ∀ i j, w i j ∈ L) ↔ (ℚ⟮u⟯).toSubfield ≤ L := by
  obtain ⟨hs, hr, hR⟩ := table22_properties
  refine ⟨exists_polytope ⟨hs, hr, hR⟩, fun v hv => ⟨projUnique hs hr hv, fun L =>
    (least (by decide +kernel) (by norm_num) (by norm_num) hs hr hu (fun R h v hv => ?_) hv L).trans field_le.symm⟩⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h' | rfl
  · exact more21 h v h'
  · exact over22 R h

end

end CountingPolytopes.LeastField
