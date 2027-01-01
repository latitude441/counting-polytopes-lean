/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Remark 1.3 of "Projective uniqueness and the number of convex polytopes": in high dimensions each vertex number occurs

=== HAND PROOF
Printed: Remark 1.3. Let d ≥ 76. Then for each N ≥ d + 1 there is a projectively unique d-polytope with exactly N vertices.

The paper derives the remark from a theorem of Adiprasito and Ziegler and from constructions of McMullen. The proof here uses neither. It uses Theorem 1.2 and prisms over simplices, and it gives the claim for each d ≥ 16.

1. The prism over a simplex with m ≥ 1 vertices has dimension m and 2m vertices. Its vertex vectors in ℝ^m × ℝ are (e_i, 0) and (e_i, 1). They span the space. The sum of the coordinates of the first factor is 1 at all of them. Let y be the point of ℝ^m and t the last coordinate. The form (∑ y_j) - y_i + t is 0 at (e_i, 0) and positive at the other vertices, and 2(∑ y_j) - y_i - t is 0 at (e_i, 1) and positive at the other vertices. So these are the vertex vectors of a polytope (`prism_hpoly`).

2. The prism is projectively unique (`prism_hpu`). Let x'_(i,0) and x'_(i,1) be the vertex vectors of a polytope Q with the same face lattice. The forms y_i and t define faces of the prism. So there are forms D_i and B of Q such that D_i is positive at x'_(i,0) and x'_(i,1) and 0 at the other vertices, and B is 0 at all x'_(i,0) and positive at all x'_(i,1). Let c_i = B(x'_(i,1))/D_i(x'_(i,1)) > 0. The linear map L = (c_1 D_1, …, c_m D_m, B) takes x'_(i,1) to B(x'_(i,1)) · (e_i, 1) and x'_(i,0) to c_i D_i(x'_(i,0)) · (e_i, 0). So L takes the vertex vectors of Q to positive multiples of those of the prism. These span the space, so L is surjective. The two spaces have the same dimension, so L is bijective.

3. A pyramid over a projectively unique polytope is projectively unique (Lemma 2.1). It has one more vertex and one more dimension. The r-fold pyramid over the prism of step 1 has dimension m + r and 2m + r vertices (`pyramids`). Let d + 1 ≤ N ≤ 2d. Take m = N - d and r = 2d - N. This gives a projectively unique d-polytope with N vertices (`few_vertices`).

4. Let d ≥ 16. If N ≥ d + 15, use Theorem 1.2. If d + 1 ≤ N ≤ d + 14, then N ≤ 2d, and step 3 applies (`all_vertex_numbers`). For d ≥ 76 this is the remark.

=== STATEMENTS
* remark_1_3 : the printed statement. The polytope is a list of N points of ℝ^d.
  Reader verdict: SAME as the printed Remark 1.3; the attribution is not a mathematical claim. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* all_vertex_numbers : the same for each d ≥ 16.
  Reader verdict: STRONGER than the printed Remark 1.3: the same sentence for each d ≥ 16.
* few_vertices : for each d and each N with d + 1 ≤ N ≤ 2d.
  Reader verdict: WEAKER than the printed Remark 1.3: it has only the numbers N ≤ 2d. It is a step of the proof, and the paper does not state it.
Differences between the statement and the paper: (1) The statement is the printed one. The proof is not the printed proof, and it needs no cited theorem. (2) The attribution in the remark ("This follows from …") is not a mathematical claim, and it is not stated.
-/

open Module

namespace CountingPolytopes.AllVertexNumbers

/-! ## The prism over a simplex -/

/-- The vectors `(e_i, 0)` and `(e_i, 1)` in `ℝ^m × ℝ`: the vertex vectors of the prism over the simplex with `m` vertices. -/
def prism (m : ℕ) : Fin m ⊕ Fin m → (Fin m → ℝ) × ℝ
  | .inl i => (Pi.single i 1, 0)
  | .inr i => (Pi.single i 1, 1)

/-- The sum of the coordinates. -/
noncomputable def total (m : ℕ) : Dual ℝ ((Fin m → ℝ) × ℝ) := (∑ j, LinearMap.proj j) ∘ₗ LinearMap.fst ℝ _ _

theorem total_apply {m : ℕ} (p : (Fin m → ℝ) × ℝ) : total m p = ∑ j, p.1 j := by simp [total]

theorem prism_span {m : ℕ} (hm : 0 < m) : Submodule.span ℝ (Set.range (prism m)) = ⊤ := by
  rw [eq_top_iff]
  have h0 : ∀ i, ((Pi.single i 1, 0) : (Fin m → ℝ) × ℝ) ∈ Submodule.span ℝ (Set.range (prism m)) := fun i => Submodule.subset_span ⟨.inl i, rfl⟩
  have h1 : ((0, 1) : (Fin m → ℝ) × ℝ) ∈ Submodule.span ℝ (Set.range (prism m)) := by
    have := Submodule.sub_mem _ (Submodule.subset_span (s := Set.range (prism m)) ⟨.inr ⟨0, hm⟩, rfl⟩) (h0 ⟨0, hm⟩)
    simpa [prism] using this
  rintro ⟨y, t⟩ -
  have e : ((y, t) : (Fin m → ℝ) × ℝ) = ∑ i, y i • ((Pi.single i 1, 0) : (Fin m → ℝ) × ℝ) + t • (0, 1) := by
    refine Prod.ext ?_ (by simp [Prod.snd_sum])
    ext j
    simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h0 i)) (Submodule.smul_mem _ _ h1)

theorem prism_hpoly {m : ℕ} (hm : 0 < m) : PU6.HPoly (prism m) := by
  refine ⟨prism_span hm, ⟨total m, ?_⟩, ?_⟩
  · rintro (i | i) <;> simp [total_apply, prism]
  · rintro (i | i)
    · refine ⟨total m - LinearMap.proj i ∘ₗ LinearMap.fst ℝ _ _ + LinearMap.snd ℝ _ _, by simp [total_apply, prism], ?_⟩
      rintro (j | j) hj
      · have : j ≠ i := fun h => hj (by rw [h])
        simp [total_apply, prism, this.symm]
      · by_cases h : j = i
        · subst h; simp [total_apply, prism]
        · simp only [LinearMap.add_apply, LinearMap.sub_apply, total_apply, prism, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply]
          rw [Pi.single_eq_of_ne (Ne.symm h)]; simp
    · refine ⟨(2 : ℝ) • total m - LinearMap.proj i ∘ₗ LinearMap.fst ℝ _ _ - LinearMap.snd ℝ _ _, by simp [total_apply, prism]; norm_num, ?_⟩
      rintro (j | j) hj
      · simp only [LinearMap.smul_apply, LinearMap.sub_apply, total_apply, prism, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply]
        by_cases h : j = i
        · subst h; simp
        · rw [Pi.single_eq_of_ne (Ne.symm h)]; simp
      · have h : j ≠ i := fun h => hj (by rw [h])
        simp only [LinearMap.smul_apply, LinearMap.sub_apply, total_apply, prism, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply]
        rw [Pi.single_eq_of_ne (Ne.symm h)]; simp

/-- The prism over a simplex is projectively unique. -/
theorem prism_hpu {m : ℕ} (hm : 0 < m) : PU6.HPU (prism m) := by
  intro E' _ _ _ hd x' hF
  -- the forms of the vertical edges and of the bottom
  have hD : ∀ i, ∃ H' : Dual ℝ E', ∀ p, 0 ≤ H' (x' p) ∧ (H' (x' p) = 0 ↔ (LinearMap.proj i ∘ₗ LinearMap.fst ℝ (Fin m → ℝ) ℝ : Dual ℝ _) (prism m p) = 0) := fun i =>
    hF _ (by
      rintro (j | j) <;>
      · simp only [prism, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.proj_apply, Pi.single_apply]
        split_ifs <;> norm_num)
  choose D hD using hD
  obtain ⟨B, hB⟩ := hF (LinearMap.snd ℝ _ _) (by rintro (j | j) <;> simp [prism])
  have D0 : ∀ i j, j ≠ i → D i (x' (.inl j)) = 0 ∧ D i (x' (.inr j)) = 0 := fun i j h =>
    ⟨(hD i (.inl j)).2.2 (by simp [prism, h.symm]), (hD i (.inr j)).2.2 (by simp [prism, h.symm])⟩
  have D1 : ∀ i, 0 < D i (x' (.inl i)) ∧ 0 < D i (x' (.inr i)) := fun i =>
    ⟨lt_of_le_of_ne (hD i _).1 fun h => by simpa [prism] using (hD i (.inl i)).2.1 h.symm,
     lt_of_le_of_ne (hD i _).1 fun h => by simpa [prism] using (hD i (.inr i)).2.1 h.symm⟩
  have B0 : ∀ i, B (x' (.inl i)) = 0 := fun i => (hB (.inl i)).2.2 (by simp [prism])
  have B1 : ∀ i, 0 < B (x' (.inr i)) := fun i => lt_of_le_of_ne (hB _).1 fun h => by simpa [prism] using (hB (.inr i)).2.1 h.symm
  let c : Fin m → ℝ := fun i => B (x' (.inr i)) / D i (x' (.inr i))
  have hc : ∀ i, 0 < c i := fun i => div_pos (B1 i) (D1 i).2
  let L : E' →ₗ[ℝ] (Fin m → ℝ) × ℝ := (LinearMap.pi fun i => c i • D i).prod B
  let q : Fin m ⊕ Fin m → ℝ := Sum.elim (fun i => c i * D i (x' (.inl i))) fun i => B (x' (.inr i))
  have hq : ∀ p, 0 < q p := by
    rintro (i | i)
    exacts [mul_pos (hc i) (D1 i).1, B1 i]
  have hL : ∀ p, L (x' p) = q p • prism m p := by
    rintro (i | i)
    · refine Prod.ext (funext fun j => ?_) ?_
      · show c j * D j (x' (.inl i)) = q (.inl i) * (Pi.single i (1 : ℝ) : Fin m → ℝ) j
        by_cases h : i = j
        · subst h; simp [q]
        · rw [(D0 j i h).1, Pi.single_eq_of_ne (Ne.symm h)]; simp
      · show B (x' (.inl i)) = q (.inl i) * 0
        rw [B0, mul_zero]
    · refine Prod.ext (funext fun j => ?_) ?_
      · show c j * D j (x' (.inr i)) = q (.inr i) * (Pi.single i (1 : ℝ) : Fin m → ℝ) j
        by_cases h : i = j
        · subst h
          rw [Pi.single_eq_same, mul_one]
          exact div_mul_cancel₀ _ (D1 i).2.ne'
        · rw [(D0 j i h).2, Pi.single_eq_of_ne (Ne.symm h)]; simp
      · show B (x' (.inr i)) = q (.inr i) * 1
        rw [mul_one]; rfl
  have surj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← prism_span hm, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact ⟨(q p)⁻¹ • x' p, by rw [map_smul, hL, smul_smul, inv_mul_cancel₀ (hq p).ne', one_smul]⟩
  let g : E' ≃ₗ[ℝ] (Fin m → ℝ) × ℝ := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 surj, surj⟩
  refine ⟨g.symm, q, fun p => ⟨hq p, ?_⟩⟩
  rw [← map_smul, LinearEquiv.eq_symm_apply]
  exact hL p

/-! ## Pyramids -/

/-- The `r`-fold pyramid over the prism over the simplex with `m` vertices: `2 m + r` vertices in dimension `m + r`. -/
theorem pyramids {m : ℕ} (hm : 0 < m) (r : ℕ) : ∃ (ι E : Type) (_ : Fintype ι) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : FiniteDimensional ℝ E)
    (x : ι → E), Fintype.card ι = 2 * m + r ∧ finrank ℝ E = m + r + 1 ∧ PU6.HPoly x ∧ PU6.HPU x := by
  induction r with
  | zero => exact ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, prism m, by simp; ring, by simp, prism_hpoly hm, prism_hpu hm⟩
  | succ r ih =>
    obtain ⟨ι, E, i1, i2, i3, i4, x, k1, k2, k3, k4⟩ := ih
    refine ⟨Option ι, E × ℝ, inferInstance, inferInstance, inferInstance, inferInstance, PU6.pyr x, ?_, ?_, PU6.HPoly_pyr x k3, PU6.HPU_pyr x k4⟩
    · rw [Fintype.card_option, k1]; ring
    · rw [Module.finrank_prod, Module.finrank_self, k2]; ring

/-- For `d + 1 ≤ N ≤ 2 d` there is a projectively unique `d`-polytope with exactly `N` vertices. -/
theorem few_vertices (d N : ℕ) (h1 : d + 1 ≤ N) (h2 : N ≤ 2 * d) : ∃ v : Fin N → Fin d → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v := by
  obtain ⟨ι, E, i1, i2, i3, i4, x, k1, k2, k3, k4⟩ := pyramids (m := N - d) (by omega) (2 * d - N)
  let s : Fin N ≃ ι := (finCongr (by rw [k1]; omega)).trans (Fintype.equivFin ι).symm
  exact PU6.affine_of_homog (by rw [k2]; omega) (x ∘ s) (PU6.HPoly_equiv x s k3) (PU6.HPU_equiv x s k4)

/-- For `d ≥ 16` and each `N ≥ d + 1` there is a projectively unique `d`-polytope with exactly `N` vertices. -/
theorem all_vertex_numbers (d : ℕ) (hd : 16 ≤ d) (N : ℕ) (hN : d + 1 ≤ N) : ∃ v : Fin N → Fin d → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v := by
  rcases Nat.lt_or_ge N (d + 15) with h | h
  · exact few_vertices d N hN (by omega)
  · exact CountingPolytopes.thm_every d (by omega) N h

/-- **Remark 1.3.** Let `d ≥ 76`. Then for each `N ≥ d + 1` there is a projectively unique `d`-polytope with exactly `N` vertices. -/
theorem remark_1_3 (d : ℕ) (hd : 76 ≤ d) (N : ℕ) (hN : d + 1 ≤ N) : ∃ v : Fin N → Fin d → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v :=
  all_vertex_numbers d (by omega) N hN

end CountingPolytopes.AllVertexNumbers
