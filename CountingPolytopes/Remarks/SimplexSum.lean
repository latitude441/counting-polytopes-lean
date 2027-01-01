/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.VertexSum
public import Mathlib.Analysis.Convex.Intrinsic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 7 of "Projective uniqueness and the number of convex polytopes": the direct sum of two simplices is projectively unique

SOURCE. Section 7, "The excess": "the direct sum of two simplices is projectively unique". The paper cites P. McMullen, Constructions for projectively unique polytopes, Discrete Math. 14 (1976), 347-358, Theorem 5.1. Here the statement is proved; it is not a hypothesis.

=== HAND PROOF
Let `p_o` (`a + 1` points) and `q_r` (`b + 1` points) be the vertices, and let `c = ∑ λ_o p_o = ∑ μ_r q_r` be the common point, with positive coefficients that have the sum 1. The vectors are `(1, p_o)` and `(1, q_r)`.
1. One relation (`IsDirectSum.relation`). `∑ λ_o (1, p_o) - ∑ μ_r (1, q_r) = 0`. Let `∑ f_o (1, p_o) + ∑ g_r (1, q_r) = 0`, and let `C = ∑ f_o`. Then `∑ (λ_o + f_o - C λ_o) p_o = ∑ (μ_r - g_r - C μ_r) q_r`, and on both sides the coefficients have the sum 1. So this point is in both
affine spans, and it is `c`. So `∑ (f_o - C λ_o) p_o = 0` with coefficients of the sum 0, and `f_o = C λ_o`, because the points `p_o` are affinely independent. In the same way `g_r = -C μ_r`. So all relations are multiples of the relation `ρ = (λ, -μ)`.
2. Values (`circuit_sur`, `circuit_ext`). There are `a + b + 2` vectors in a space of dimension `a + b + 1`, and the relations have dimension at most 1. So the vectors span. Values `z_k` in a vector space with `∑ ρ_k z_k = 0` are the values of a linear map.
3. Vertices (`circuit_hpoly`). For the vertex `p_o` take the values 0 at `p_o`, `1/λ_o'` at the other `p_o'` and `a / ((b + 1) μ_r)` at `q_r`. By 2 this is a linear form. It is 0 at `p_o` and positive at the others, because `a ≥ 1`. For `q_r` exchange the two simplices and use `b ≥ 1`.
4. Uniqueness (`circuit_hu`). Let `s'` be a realization. The values `1/λ_o` at `p_o`, `1/μ_r` at `q_r` and 0 at all other vertices are a linear form by 2. So the set of all names without `o` and `r` is a face, for each `o` and each `r`. The `a + b + 2` vectors `s'` are in a space of dimension
`a + b + 1`, so they have a relation `∑ c_k s'_k = 0` that is not 0. The form of the face for `o, r` gives `c_o x + c_r y = 0` with `x, y > 0`. So `c_o` and `c_r` have opposite signs, or both are 0, for all `o` and `r`. As `c ≠ 0`, no `c_k` is 0, and after a change of the sign of `c` all `c_o` are positive
and all `c_r` are negative. So `c_k / ρ_k > 0`, and `∑ ρ_k (c_k / ρ_k) s'_k = 0`. By 2 there is a linear map that takes the vector `k` to `(c_k / ρ_k) s'_k`. The vectors `s'` span and the dimensions are equal, so the map is a bijection.
5. Existence (`exists_directSum`). The points `-(1, …, 1), e_1, …, e_m` are affinely independent, and 0 is their centre. Put one such simplex into each factor of `ℝ^a × ℝ^b`.
6. Relative interior (`inner_of_intrinsic`). Let `c` be in the relative interior of the simplex. If its coordinate at `p_j` is 0, then a point `p_j + t (c - p_j)` with `t > 1` near 1 is in the simplex, but its coordinate at `p_j` is `1 - t < 0`. This is a contradiction. So all coordinates are positive.

=== FIDELITY
Printed text: "the direct sum of two simplices is projectively unique [McM, Theorem 5.1]."
Lean: `direct_sum`, for simplices of dimensions `a ≥ 1` and `b ≥ 1`. The paper does not print a definition of the direct sum. Here it is the usual one (the free sum, as in `ProductDual`): the convex hull of two simplices whose affine spans meet in exactly one point, and this point is in the relative
interior of both (`IsDirectSum`; `Inner` says that all barycentric coordinates are positive). `IsDirectSum.of_intrinsic` gives this from the relative interior of Mathlib (`intrinsicInterior`), and `IsDirectSum.hull` says that the points are the vertices of the convex hull of the two simplices.
For `a = 0` the only point of the first simplex is the common point, which is not a vertex of the convex hull; so `a, b ≥ 1` is part of the notion. (1) Each direct sum in `ℝ^(a+b)` is a polytope with exactly the listed vertices, and it is projectively unique; (2) a direct sum exists; (3) it has the excess 1.
`ProjectivelyUnique` is the notion of the main theorems. There is no hypothesis beyond the notion of the direct sum, and no theorem is cited.
Reader verdicts:
- `CountingPolytopes.SimplexSum.direct_sum`: SAME, Section 7, direct sum of two simplices: Each direct sum of a simplex of dimension a and one of dimension b is projectively unique, and one exists, for a, b >= 1. For a = 0 or b = 0 the direct sum is only a simplex. The paper prints no definition and no range.
- `CountingPolytopes.SimplexSum.IsDirectSum.of_intrinsic`: SAME, Section 7, direct sum of two simplices: The link to the usual meaning: the affine spans meet in one point, and it is in the relative interior of both simplices. It has one direction only, and this is the one that is needed. The paper prints no definition.
- `CountingPolytopes.SimplexSum.IsDirectSum.hull`: SAME, Section 7, direct sum of two simplices: The direct sum is the convex hull of the two simplices. The hypothesis is not used, so this theorem alone says nothing about direct sums.
A separate AI reader read the Lean statements and their definitions alone, without the printed text and the proofs, and then compared them with the printed text.
-/

open Module
open PU6 (HPoly IsPolytope ProjectivelyUnique)
open CountingPolytopes.VertexSum

namespace CountingPolytopes.SimplexSum

/-! ## 1. Families with one relation -/

section circuit
variable {K G : Type} [Fintype K] [AddCommGroup G] [Module ℝ G] {s : K → G} {ρ : K → ℝ}

theorem comb_single [DecidableEq K] (s : K → G) (k : K) : Fintype.linearCombination ℝ s (Pi.single k 1) = s k := by
  simp [Fintype.linearCombination_apply, Pi.single_apply]

/-- if all relations are multiples of one relation and there is one vector more than the dimension, then the vectors span -/
theorem circuit_sur [FiniteDimensional ℝ G] (rel : ∀ c : K → ℝ, ∑ k, c k • s k = 0 → ∃ t : ℝ, ∀ k, c k = t * ρ k) (hK : Fintype.card K = finrank ℝ G + 1) :
    Function.Surjective (Fintype.linearCombination ℝ s) := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have a := LinearMap.finrank_range_add_finrank_ker (Fintype.linearCombination ℝ s)
  have b : LinearMap.ker (Fintype.linearCombination ℝ s) ≤ Submodule.span ℝ {ρ} := fun c hc => by
    obtain ⟨t, ht⟩ := rel c (by rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hc; exact hc)
    exact Submodule.mem_span_singleton.2 ⟨t, funext fun k => (ht k).symm⟩
  have c := (Submodule.finrank_mono b).trans (line_le ρ)
  have d := Submodule.finrank_le (LinearMap.range (Fintype.linearCombination ℝ s))
  rw [Module.finrank_pi] at a
  omega

/-- values that respect the one relation come from a linear map -/
theorem circuit_ext [FiniteDimensional ℝ G] (rel : ∀ c : K → ℝ, ∑ k, c k • s k = 0 → ∃ t : ℝ, ∀ k, c k = t * ρ k) (hK : Fintype.card K = finrank ℝ G + 1)
    {M : Type} [AddCommGroup M] [Module ℝ M] (z : K → M) (hz : ∑ k, ρ k • z k = 0) : ∃ Φ : G →ₗ[ℝ] M, ∀ k, Φ (s k) = z k := by
  classical
  obtain ⟨Φ, hΦ⟩ := factor (circuit_sur rel hK) (Fintype.linearCombination ℝ z) fun c hc => by
    rw [Fintype.linearCombination_apply] at hc ⊢
    obtain ⟨t, ht⟩ := rel c hc
    have : ∑ k, c k • z k = t • ∑ k, ρ k • z k := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [ht k, mul_smul]
    rw [this, hz, smul_zero]
  exact ⟨Φ, fun k => by have := hΦ (Pi.single k 1); rwa [comb_single, comb_single] at this⟩

end circuit

section two
variable {O R G : Type} [Fintype O] [Fintype R] [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G] {s : O ⊕ R → G} {ρ : O ⊕ R → ℝ}

/-- the family is a polytope: `O` and `R` have at least two names -/
theorem circuit_hpoly [Nontrivial O] [Nontrivial R] (rel : ∀ c : O ⊕ R → ℝ, ∑ k, c k • s k = 0 → ∃ t : ℝ, ∀ k, c k = t * ρ k) (hK : Fintype.card (O ⊕ R) = finrank ℝ G + 1)
    (h1 : ∀ o, 0 < ρ (.inl o)) (h2 : ∀ r, ρ (.inr r) < 0) (pos : ∃ l : Dual ℝ G, ∀ k, 0 < l (s k)) : HPoly s := by
  classical
  have cO : (1 : ℝ) < Fintype.card O := by exact_mod_cast Fintype.one_lt_card
  have cR : (1 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.one_lt_card
  refine ⟨?_, pos, ?_⟩
  · have := LinearMap.range_eq_top.2 (circuit_sur rel hK)
    rwa [Fintype.range_linearCombination] at this
  · rintro (o | r)
    · obtain ⟨H, hH⟩ := circuit_ext rel hK (Sum.elim (fun o' => if o' = o then (0 : ℝ) else (ρ (.inl o'))⁻¹) fun r => -(((Fintype.card O : ℝ) - 1) / Fintype.card R) * (ρ (.inr r))⁻¹) (by
        rw [Fintype.sum_sum_type]
        have e1 : ∑ o', ρ (.inl o') • (if o' = o then (0 : ℝ) else (ρ (.inl o'))⁻¹) = (Fintype.card O : ℝ) - 1 := by
          have : ∀ o', ρ (.inl o') • (if o' = o then (0 : ℝ) else (ρ (.inl o'))⁻¹) = 1 - if o' = o then 1 else 0 := fun o' => by
            split_ifs
            · simp
            · rw [smul_eq_mul, mul_inv_cancel₀ (h1 o').ne', sub_zero]
          rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_sub_distrib]; simp
        have e2 : ∑ r, ρ (.inr r) • (-(((Fintype.card O : ℝ) - 1) / Fintype.card R) * (ρ (.inr r))⁻¹) = -((Fintype.card O : ℝ) - 1) := by
          have : ∀ r, ρ (.inr r) • (-(((Fintype.card O : ℝ) - 1) / Fintype.card R) * (ρ (.inr r))⁻¹) = -(((Fintype.card O : ℝ) - 1) / Fintype.card R) := fun r => by
            rw [smul_eq_mul]; have := (h2 r).ne; field_simp
          rw [Finset.sum_congr rfl fun r _ => this r, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [e1, e2]; ring)
      refine ⟨H, by rw [hH]; simp, ?_⟩
      rintro (o' | r) hne
      · have : o' ≠ o := fun e => hne (by rw [e])
        rw [hH]; simpa [this] using h1 o'
      · rw [hH]; exact mul_pos_of_neg_of_neg (neg_neg_of_pos (div_pos (by linarith) (by linarith))) (inv_lt_zero.2 (h2 r))
    · obtain ⟨H, hH⟩ := circuit_ext rel hK (Sum.elim (fun o => (((Fintype.card R : ℝ) - 1) / Fintype.card O) * (ρ (.inl o))⁻¹) fun r' => if r' = r then (0 : ℝ) else -(ρ (.inr r'))⁻¹) (by
        rw [Fintype.sum_sum_type]
        have e1 : ∑ r', ρ (.inr r') • (if r' = r then (0 : ℝ) else -(ρ (.inr r'))⁻¹) = 1 - (Fintype.card R : ℝ) := by
          have : ∀ r', ρ (.inr r') • (if r' = r then (0 : ℝ) else -(ρ (.inr r'))⁻¹) = (if r' = r then 1 else 0) - 1 := fun r' => by
            split_ifs
            · simp
            · rw [smul_eq_mul, mul_neg, mul_inv_cancel₀ (h2 r').ne, zero_sub]
          rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_sub_distrib]; simp
        have e2 : ∑ o, ρ (.inl o) • ((((Fintype.card R : ℝ) - 1) / Fintype.card O) * (ρ (.inl o))⁻¹) = (Fintype.card R : ℝ) - 1 := by
          have : ∀ o, ρ (.inl o) • ((((Fintype.card R : ℝ) - 1) / Fintype.card O) * (ρ (.inl o))⁻¹) = ((Fintype.card R : ℝ) - 1) / Fintype.card O := fun o => by
            rw [smul_eq_mul]; have := (h1 o).ne'; field_simp
          rw [Finset.sum_congr rfl fun r _ => this r, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [e1, e2]; ring)
      refine ⟨H, by rw [hH]; simp, ?_⟩
      rintro (o | r') hne
      · rw [hH]; exact mul_pos (div_pos (by linarith) (by linarith)) (inv_pos.2 (h1 o))
      · have : r' ≠ r := fun e => hne (by rw [e])
        rw [hH]; simpa [this] using h2 r'

/-- **A family with one relation is unique.** All linear relations of the vectors `s` are multiples of one relation, which is positive on the names `O` and negative on the names `R`. -/
theorem circuit_hu [Nonempty O] [Nonempty R] (rel : ∀ c : O ⊕ R → ℝ, ∑ k, c k • s k = 0 → ∃ t : ℝ, ∀ k, c k = t * ρ k) (hK : Fintype.card (O ⊕ R) = finrank ℝ G + 1)
    (h1 : ∀ o, 0 < ρ (.inl o)) (h2 : ∀ r, ρ (.inr r) < 0) : HU s := by
  classical
  intro G' _ _ _ hd s' hs' hc
  -- a relation of the vectors `s'`
  have dep : ¬ LinearIndependent ℝ s' := fun h => by
    have := h.fintype_card_le_finrank
    omega
  obtain ⟨c, c0, k0, hk0⟩ := Fintype.not_linearIndependent_iff.1 dep
  -- the names without one name of `O` and one name of `R` are a face
  have facet : ∀ o r, ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ c (.inl o) * x + c (.inr r) * y = 0 := fun o r => by
    obtain ⟨z, hz⟩ : ∃ z : O ⊕ R → ℝ, z = Sum.elim (fun o' => if o' = o then (ρ (.inl o))⁻¹ else 0) fun r' => if r' = r then -(ρ (.inr r))⁻¹ else 0 := ⟨_, rfl⟩
    have zo : z (.inl o) = (ρ (.inl o))⁻¹ := by simp [hz]
    have zr : z (.inr r) = -(ρ (.inr r))⁻¹ := by simp [hz]
    have zo' : ∀ o', o' ≠ o → z (.inl o') = 0 := fun o' h => by simp [hz, h]
    have zr' : ∀ r', r' ≠ r → z (.inr r') = 0 := fun r' h => by simp [hz, h]
    have po : 0 < z (.inl o) := zo ▸ inv_pos.2 (h1 o)
    have pr : 0 < z (.inr r) := by rw [zr]; have := inv_lt_zero.2 (h2 r); linarith
    obtain ⟨H, hH⟩ := circuit_ext rel hK z (by
      rw [Fintype.sum_sum_type, Finset.sum_eq_single o (fun o' _ h => by rw [zo' o' h, smul_zero]) (by simp), Finset.sum_eq_single r (fun r' _ h => by rw [zr' r' h, smul_zero]) (by simp),
        zo, zr, smul_eq_mul, smul_eq_mul, mul_neg, mul_inv_cancel₀ (h1 o).ne', mul_inv_cancel₀ (h2 r).ne]
      ring)
    have z0 : ∀ k, 0 ≤ z k := by
      rintro (o' | r')
      · by_cases e : o' = o
        · rw [e]; exact po.le
        · rw [zo' o' e]
      · by_cases e : r' = r
        · rw [e]; exact pr.le
        · rw [zr' r' e]
    obtain ⟨H', H0, hZ⟩ := (hc _).1 ⟨H, fun k => by rw [hH]; exact z0 k, rfl⟩
    have iff : ∀ k, H' (s' k) = 0 ↔ z k = 0 := fun k => by
      have := Set.ext_iff.1 hZ k
      simp only [Set.mem_ofPred_eq, hH] at this
      exact this.symm
    refine ⟨H' (s' (.inl o)), H' (s' (.inr r)), lt_of_le_of_ne (H0 _) fun e => po.ne' ((iff _).1 e.symm), lt_of_le_of_ne (H0 _) fun e => pr.ne' ((iff _).1 e.symm), ?_⟩
    have := congrArg H' c0
    rw [map_sum, map_zero, Fintype.sum_sum_type, Finset.sum_eq_single o (fun o' _ h => by rw [map_smul, (iff _).2 (zo' o' h), smul_zero]) (by simp),
      Finset.sum_eq_single r (fun r' _ h => by rw [map_smul, (iff _).2 (zr' r' h), smul_zero]) (by simp), map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    exact this
  -- the relation with one sign on `O` and the other sign on `R` gives the map
  have fin : ∀ c : O ⊕ R → ℝ, ∑ k, c k • s' k = 0 → (∀ o, 0 < c (.inl o)) → (∀ r, c (.inr r) < 0) → ∃ (g : G ≃ₗ[ℝ] G') (k : O ⊕ R → ℝ), ∀ i, 0 < k i ∧ s' i = k i • g (s i) := by
    intro c c0 co cr
    have q : ∀ k, 0 < c k / ρ k := by
      rintro (o | r)
      · exact div_pos (co o) (h1 o)
      · exact div_pos_of_neg_of_neg (cr r) (h2 r)
    have r0 : ∀ k, ρ k ≠ 0 := by
      rintro (o | r)
      exacts [(h1 o).ne', (h2 r).ne]
    obtain ⟨Φ, hΦ⟩ := circuit_ext rel hK (fun k => (c k / ρ k) • s' k) (by
      rw [← c0]; exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, mul_div_cancel₀ _ (r0 k)])
    exact of_fwd hd hs'.span Φ (fun k => (c k / ρ k)⁻¹) fun k => ⟨inv_pos.2 (q k), by rw [hΦ, smul_smul, inv_mul_cancel₀ (q k).ne', one_smul]⟩
  obtain ⟨o0⟩ := ‹Nonempty O›
  obtain ⟨r0⟩ := ‹Nonempty R›
  rcases lt_trichotomy (c (.inl o0)) 0 with h | h | h
  · have cr : ∀ r, 0 < c (.inr r) := fun r => by
      obtain ⟨x, y, x0, y0, e⟩ := facet o0 r
      by_contra n
      have := mul_neg_of_neg_of_pos h x0
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 n) y0.le
      linarith
    have co : ∀ o, c (.inl o) < 0 := fun o => by
      obtain ⟨x, y, x0, y0, e⟩ := facet o r0
      by_contra n
      have := mul_pos (cr r0) y0
      have := mul_nonneg (not_lt.1 n) x0.le
      linarith
    exact fin (fun k => -c k) (by simp [c0]) (fun o => neg_pos.2 (co o)) fun r => neg_lt_zero.2 (cr r)
  · exfalso
    have cr : ∀ r, c (.inr r) = 0 := fun r => by
      obtain ⟨x, y, x0, y0, e⟩ := facet o0 r
      rw [h, zero_mul, zero_add] at e
      exact (mul_eq_zero.1 e).resolve_right y0.ne'
    have co : ∀ o, c (.inl o) = 0 := fun o => by
      obtain ⟨x, y, x0, y0, e⟩ := facet o r0
      rw [cr, zero_mul, add_zero] at e
      exact (mul_eq_zero.1 e).resolve_right x0.ne'
    rcases k0 with o | r
    exacts [hk0 (co o), hk0 (cr r)]
  · have cr : ∀ r, c (.inr r) < 0 := fun r => by
      obtain ⟨x, y, x0, y0, e⟩ := facet o0 r
      by_contra n
      have := mul_pos h x0
      have := mul_nonneg (not_lt.1 n) y0.le
      linarith
    have co : ∀ o, 0 < c (.inl o) := fun o => by
      obtain ⟨x, y, x0, y0, e⟩ := facet o r0
      by_contra n
      have := mul_neg_of_neg_of_pos (cr r0) y0
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 n) x0.le
      linarith
    exact fin c c0 co cr

end two

/-! ## 2. The direct sum of two simplices -/

section simplices
variable {a b n m : ℕ}

/-- `c` is a point in the relative interior of the simplex with the vertices `p i`: all its barycentric coordinates are positive -/
def Inner (p : Fin (m + 1) → Fin n → ℝ) (c : Fin n → ℝ) : Prop := ∃ l : Fin (m + 1) → ℝ, (∀ i, 0 < l i) ∧ ∑ i, l i = 1 ∧ ∑ i, l i • p i = c

theorem indep {p : Fin (m + 1) → Fin n → ℝ} (h : AffineIndependent ℝ p) {f : Fin (m + 1) → ℝ} (f0 : ∑ i, f i = 0) (f1 : ∑ i, f i • p i = 0) (i : Fin (m + 1)) : f i = 0 :=
  affineIndependent_iff.1 h Finset.univ f f0 f1 i (Finset.mem_univ i)

theorem mem_aff {p : Fin (m + 1) → Fin n → ℝ} {f : Fin (m + 1) → ℝ} (f1 : ∑ i, f i = 1) : ∑ i, f i • p i ∈ affineSpan ℝ (Set.range p) := by
  rw [← Finset.affineCombination_eq_linear_combination _ _ _ f1]
  exact affineCombination_mem_affineSpan f1 p

theorem hull_weights {p : Fin (m + 1) → Fin n → ℝ} {x : Fin n → ℝ} (h : x ∈ convexHull ℝ (Set.range p)) : ∃ l : Fin (m + 1) → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧ ∑ i, l i • p i = x := by
  have key : convexHull ℝ (Set.range p) ⊆ {x | ∃ l : Fin (m + 1) → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧ ∑ i, l i • p i = x} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨j, rfl⟩
      exact ⟨Pi.single j 1, fun i => by rw [Pi.single_apply]; split_ifs <;> norm_num, by simp, by simp [Pi.single_apply]⟩
    · rintro _ ⟨l, l0, l1, rfl⟩ _ ⟨l', l0', l1', rfl⟩ s t hs ht hst
      refine ⟨fun i => s * l i + t * l' i, fun i => add_nonneg (mul_nonneg hs (l0 i)) (mul_nonneg ht (l0' i)), ?_, ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, l1, l1']; linarith
      · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [add_smul, mul_smul, mul_smul]
  exact key h

/-- a point of the relative interior (in the sense of Mathlib) of the simplex has positive barycentric coordinates -/
theorem inner_of_intrinsic {p : Fin (m + 1) → Fin n → ℝ} (hp : AffineIndependent ℝ p) {c : Fin n → ℝ} (h : c ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range p))) : Inner p c := by
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.1 h
  have hy' : (y : Fin n → ℝ) ∈ convexHull ℝ (Set.range p) := interior_subset (s := (Subtype.val ⁻¹' convexHull ℝ (Set.range p) : Set (affineSpan ℝ (convexHull ℝ (Set.range p))))) hy
  obtain ⟨l, l0, l1, lc⟩ := hull_weights hy'
  refine ⟨l, fun j => lt_of_le_of_ne (l0 j) fun hj => ?_, l1, lc⟩
  have pj : p j ∈ affineSpan ℝ (convexHull ℝ (Set.range p)) := subset_affineSpan ℝ _ (subset_convexHull ℝ _ ⟨j, rfl⟩)
  let γ : ℝ → affineSpan ℝ (convexHull ℝ (Set.range p)) := fun t => ⟨AffineMap.lineMap (p j) (y : Fin n → ℝ) t, AffineMap.lineMap_mem t pj y.2⟩
  have γc : Continuous γ := Continuous.subtype_mk AffineMap.lineMap_continuous _
  have γ1 : γ 1 = y := Subtype.ext (AffineMap.lineMap_apply_one _ _)
  have nb : ∀ᶠ t in nhds (1 : ℝ), γ t ∈ interior ((↑) ⁻¹' convexHull ℝ (Set.range p) : Set (affineSpan ℝ (convexHull ℝ (Set.range p)))) :=
    γc.continuousAt.eventually_mem (isOpen_interior.mem_nhds (by rw [γ1]; exact hy))
  obtain ⟨t, ht, t1⟩ := ((nb.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (1 : ℝ)))).exists
  have t1' : 1 < t := t1
  obtain ⟨k, k0, k1, kc⟩ := hull_weights (show (γ t : Fin n → ℝ) ∈ convexHull ℝ (Set.range p) from interior_subset (s := (Subtype.val ⁻¹' convexHull ℝ (Set.range p) : Set (affineSpan ℝ (convexHull ℝ (Set.range p))))) ht)
  have kc' : ∑ i, k i • p i = (1 - t) • p j + t • ∑ i, l i • p i := by rw [kc, lc]; exact AffineMap.lineMap_apply_module _ _ _
  have := indep hp (f := fun i => k i - (t * l i + (1 - t) * (Pi.single j 1 : Fin (m + 1) → ℝ) i)) (by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, k1, l1]; simp) (by
      simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, kc']
      simp [Pi.single_apply]; abel) j
  rw [Pi.single_eq_same, ← hj] at this
  have := k0 j
  linarith

/-- **The direct sum of two simplices**, given by the vertices `p` of a simplex of dimension `a` and `q` of a simplex of dimension `b` in `ℝ^n`: the affine spans of the two simplices meet in exactly one point `c`, and `c` is in the relative interior of both. The
direct sum is the convex hull of the two simplices. -/
structure IsDirectSum (p : Fin (a + 1) → Fin n → ℝ) (q : Fin (b + 1) → Fin n → ℝ) (c : Fin n → ℝ) : Prop where
  ip : AffineIndependent ℝ p
  iq : AffineIndependent ℝ q
  meet : (affineSpan ℝ (Set.range p) : Set (Fin n → ℝ)) ∩ affineSpan ℝ (Set.range q) = {c}
  pc : Inner p c
  qc : Inner q c

variable {p : Fin (a + 1) → Fin n → ℝ} {q : Fin (b + 1) → Fin n → ℝ} {c : Fin n → ℝ}

/-- the definition with the relative interior in the sense of Mathlib -/
theorem IsDirectSum.of_intrinsic (ip : AffineIndependent ℝ p) (iq : AffineIndependent ℝ q) (meet : (affineSpan ℝ (Set.range p) : Set (Fin n → ℝ)) ∩ affineSpan ℝ (Set.range q) = {c})
    (pc : c ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range p))) (qc : c ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range q))) : IsDirectSum p q c :=
  ⟨ip, iq, meet, inner_of_intrinsic ip pc, inner_of_intrinsic iq qc⟩

/-- the listed points span the convex hull of the two simplices -/
theorem IsDirectSum.hull (_ : IsDirectSum p q c) : convexHull ℝ (Set.range (Sum.elim p q)) = convexHull ℝ (convexHull ℝ (Set.range p) ∪ convexHull ℝ (Set.range q)) := by
  rw [convexHull_convexHull_union_left, convexHull_convexHull_union_right, Set.Sum.elim_range]

/-- the vectors of the vertices have one relation up to a factor -/
theorem IsDirectSum.relation (h : IsDirectSum p q c) : ∃ ρ : Fin (a + 1) ⊕ Fin (b + 1) → ℝ, (∀ o, 0 < ρ (.inl o)) ∧ (∀ r, ρ (.inr r) < 0) ∧
    ∀ f : Fin (a + 1) ⊕ Fin (b + 1) → ℝ, ∑ k, f k • ((1, Sum.elim p q k) : ℝ × (Fin n → ℝ)) = 0 → ∃ t : ℝ, ∀ k, f k = t * ρ k := by
  obtain ⟨l, l0, l1, lc⟩ := h.pc
  obtain ⟨u, u0, u1, uc⟩ := h.qc
  refine ⟨Sum.elim l fun r => -u r, l0, fun r => neg_lt_zero.2 (u0 r), fun f hf => ?_⟩
  have s1 : ∑ o, f (.inl o) + ∑ r, f (.inr r) = 0 := by
    have := congrArg Prod.fst hf
    simpa [Prod.fst_sum, Fintype.sum_sum_type] using this
  have s2 : ∑ o, f (.inl o) • p o + ∑ r, f (.inr r) • q r = 0 := by
    have := congrArg Prod.snd hf
    simpa [Prod.snd_sum, Fintype.sum_sum_type] using this
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ o, f (.inl o) := ⟨_, rfl⟩
  have wP : ∑ o, (l o + (f (.inl o) - C * l o)) = 1 := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, l1, ← hC]; ring
  have wQ : ∑ r, (u r - (f (.inr r) + C * u r)) = 1 := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, u1]; linarith
  have eP : ∑ o, (l o + (f (.inl o) - C * l o)) • p o = c + (∑ o, f (.inl o) • p o - C • c) := by
    simp only [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, lc]
  have eQ : ∑ r, (u r - (f (.inr r) + C * u r)) • q r = c - (∑ r, f (.inr r) • q r + C • c) := by
    simp only [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, uc]
  have e : c + (∑ o, f (.inl o) • p o - C • c) = c - (∑ r, f (.inr r) • q r + C • c) := by
    rw [eq_neg_of_add_eq_zero_left s2]; abel
  have m : c + (∑ o, f (.inl o) • p o - C • c) = c := by
    have : c + (∑ o, f (.inl o) • p o - C • c) ∈ (affineSpan ℝ (Set.range p) : Set (Fin n → ℝ)) ∩ affineSpan ℝ (Set.range q) :=
      ⟨by rw [← eP]; exact mem_aff wP, by rw [e, ← eQ]; exact mem_aff wQ⟩
    rwa [h.meet] at this
  have zP : ∑ o, f (.inl o) • p o - C • c = 0 := by simpa using m
  have zQ : ∑ r, f (.inr r) • q r + C • c = 0 := by rw [e] at m; simpa using m
  have F : ∀ o, f (.inl o) - C * l o = 0 := indep h.ip (by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, l1, ← hC]; ring)
    (by simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, lc]; exact zP)
  have H : ∀ r, f (.inr r) + C * u r = 0 := indep h.iq (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, u1]; linarith)
    (by simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, uc]; exact zQ)
  refine ⟨C, ?_⟩
  rintro (o | r)
  · have := F o; simp only [Sum.elim_inl]; linarith
  · have := H r; simp only [Sum.elim_inr]; linarith

/-! ### A direct sum exists -/

/-- the simplex with the vertices `-(1, …, 1), e_1, …, e_m`, with the centre 0 -/
def P (m : ℕ) : Fin (m + 1) → Fin m → ℝ := Fin.cons (fun _ => -1) fun i => Pi.single i 1

theorem P_sum (f : Fin (m + 1) → ℝ) : ∑ i, f i • P m i = fun j => f j.succ - f 0 := by
  funext j
  rw [Fin.sum_univ_succ]
  simp [P, Finset.sum_apply, Pi.single_apply]; ring

theorem P_indep {L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)} (hL : Function.Injective L) : AffineIndependent ℝ fun i => L (P m i) := by
  rw [affineIndependent_iff_of_fintype]
  intro f f0 f1
  rw [Finset.weightedVSub_eq_linear_combination _ f0] at f1
  have e : ∑ i, f i • P m i = 0 := hL (by rw [map_sum, map_zero, ← f1]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _)
  rw [P_sum] at e
  have h : ∀ j : Fin m, f j.succ = f 0 := fun j => sub_eq_zero.1 (congrFun e j)
  have z : f 0 = 0 := by
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun j _ => h j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at f0
    have : (1 + (m : ℝ)) * f 0 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  intro i
  refine Fin.cases z (fun j => ?_) i
  rw [h, z]

theorem P_inner (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) : Inner (fun i => L (P m i)) 0 := by
  have q : (m : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨fun _ => ((m : ℝ) + 1)⁻¹, fun _ => by positivity, by simp [q], ?_⟩
  have e : ∑ i, ((m : ℝ) + 1)⁻¹ • P m i = 0 := by rw [P_sum (fun _ => ((m : ℝ) + 1)⁻¹)]; funext j; simp
  rw [← map_zero L, ← e, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm

theorem exists_directSum (a b : ℕ) : ∃ (p : Fin (a + 1) → Fin (a + b) → ℝ) (q : Fin (b + 1) → Fin (a + b) → ℝ) (c : Fin (a + b) → ℝ), IsDirectSum p q c := by
  let Λ : ((Fin a → ℝ) × (Fin b → ℝ)) ≃ₗ[ℝ] (Fin (a + b) → ℝ) := LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod])
  let L1 : (Fin a → ℝ) →ₗ[ℝ] (Fin (a + b) → ℝ) := Λ.toLinearMap ∘ₗ LinearMap.inl ℝ _ _
  let L2 : (Fin b → ℝ) →ₗ[ℝ] (Fin (a + b) → ℝ) := Λ.toLinearMap ∘ₗ LinearMap.inr ℝ _ _
  have i1 : Function.Injective L1 := Λ.injective.comp LinearMap.inl_injective
  have i2 : Function.Injective L2 := Λ.injective.comp LinearMap.inr_injective
  have sub : ∀ {m : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] (Fin (a + b) → ℝ)) (x), x ∈ affineSpan ℝ (Set.range fun i => L (P m i)) → x ∈ LinearMap.range L := fun L x hx => by
    have : affineSpan ℝ (Set.range fun i => L (P _ i)) ≤ (LinearMap.range L).toAffineSubspace := affineSpan_le.2 (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)
    exact this hx
  have zero : ∀ {m : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] (Fin (a + b) → ℝ)), (0 : Fin (a + b) → ℝ) ∈ affineSpan ℝ (Set.range fun i => L (P m i)) := fun L => by
    obtain ⟨l, -, l1, l2⟩ := P_inner L
    rw [← l2]; exact mem_aff l1
  refine ⟨fun i => L1 (P a i), fun i => L2 (P b i), 0, P_indep i1, P_indep i2, ?_, P_inner L1, P_inner L2⟩
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨y, rfl⟩ := sub L1 x h1
    obtain ⟨z, hz⟩ := sub L2 _ h2
    have := congrArg Prod.fst (Λ.injective (show Λ (0, z) = Λ (y, 0) from hz))
    have y0 : y = 0 := this.symm
    rw [y0, map_zero]
  · rintro rfl
    exact ⟨zero L1, zero L2⟩

/-- **The direct sum of two simplices is projectively unique** (McMullen, Theorem 5.1). Let `a, b ≥ 1`. (1) Each direct sum of a simplex of dimension `a` and a simplex of dimension `b` in `ℝ^(a+b)` is a polytope whose vertices are the vertices of the two simplices, and it is
projectively unique. (2) There is such a direct sum. (3) It has `(a + b) + 1 + 1` vertices: its excess is 1. -/
theorem direct_sum (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∀ (p : Fin (a + 1) → Fin (a + b) → ℝ) (q : Fin (b + 1) → Fin (a + b) → ℝ) (c : Fin (a + b) → ℝ), IsDirectSum p q c → IsPolytope (Sum.elim p q) ∧ ProjectivelyUnique (Sum.elim p q)) ∧
    (∃ (p : Fin (a + 1) → Fin (a + b) → ℝ) (q : Fin (b + 1) → Fin (a + b) → ℝ) (c : Fin (a + b) → ℝ), IsDirectSum p q c) ∧
    Fintype.card (Fin (a + 1) ⊕ Fin (b + 1)) = (a + b) + 1 + 1 := by
  refine ⟨fun p q c h => ?_, exists_directSum a b, by simp; ring⟩
  obtain ⟨ρ, h1, h2, rel⟩ := h.relation
  have : Nontrivial (Fin (a + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  have : Nontrivial (Fin (b + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hK : Fintype.card (Fin (a + 1) ⊕ Fin (b + 1)) = finrank ℝ (ℝ × (Fin (a + b) → ℝ)) + 1 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]; omega
  exact ⟨of_hpoly (circuit_hpoly rel hK h1 h2 ⟨LinearMap.fst ℝ _ _, fun _ => one_pos⟩), pu_of_hu (circuit_hu rel hK h1 h2)⟩

end simplices

end CountingPolytopes.SimplexSum

#print axioms CountingPolytopes.SimplexSum.inner_of_intrinsic
#print axioms CountingPolytopes.SimplexSum.IsDirectSum.of_intrinsic
#print axioms CountingPolytopes.SimplexSum.IsDirectSum.hull
#print axioms CountingPolytopes.SimplexSum.direct_sum
