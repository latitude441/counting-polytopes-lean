/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.NotInscribed
public import CountingPolytopes.Remarks.SameFlags

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Many projectively unique polytopes over large fields, and with one flag vector

=== HAND PROOF
1. Take the polytopes of `count_dim'`: each has the forced vectors for a prime n ≥ 200 with N < P n. Let w be combinatorially equivalent to one of them. By LargeFields w has the forced vectors, so by NotInscribed its vertices are not on a sphere. If its coordinates are in a number field L, then cos (2π/n) is in L and n ≤ 2 [L : ℚ] + 1 ≤ 3 [L : ℚ]. So N ≤ 3 P [L : ℚ], and c = 1/(3P).
2. Take the K polytopes of Theorem 1.1 for ε/2. By SameFlags at least K / N^e of them have the same flag vector, where e depends only on d. For large N we have N^e ≤ N^(εN/2).

=== STATEMENTS AND FIDELITY
Reader verdicts:
- `CountingPolytopes.CountLaws.count_large_fields`: SAME, Theorem 5.7: c is chosen after d and epsilon and before N; the count, the degree >= cN and "not on a sphere" hold for every equivalent polytope.
- `CountingPolytopes.CountLaws.count_same_flags`: SAME, Proposition 5.8: The same count, one flag vector for all listed polytopes, all sets S of dimensions.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
Printed text (Theorem 5.7): "Let $d\ge4$ and $\varepsilon>0$. There is a number $c>0$ with the following property. For all sufficiently large $N$ there are at least $N^{(d(\lfloor d/2\rfloor-1)-\varepsilon)N}$ combinatorial types of projectively unique $d$-polytopes with exactly $N$ vertices such that for each polytope $Q$ of one of these types (a) each number field $L\subset\RR$ that contains all vertex coordinates of $Q$ has degree at least $cN$ over $\mathbb Q$; (b) the vertices of $Q$ do not lie on a sphere."
Printed text (Proposition 5.8): "Let $d\ge4$ and $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(d(\lfloor d/2\rfloor-1)-\varepsilon)N}$ projectively unique $d$-polytopes with exactly $N$ vertices and with one and the same flag vector, no two of them combinatorially equivalent."
The two sentences after the proof, on rational coordinates and on slack ideals, are in `LargeFieldTypes.large_field_types`.
* count_large_fields : for d ≥ 4 and ε > 0 there are c > 0 and N0 so that for all N ≥ N0 there are K ≥ N^((d(⌊d/2⌋-1)-ε)N) projectively unique d-polytopes with exactly N vertices, pairwise not combinatorially equivalent, such that for each polytope w that is combinatorially equivalent to one of them: the vertices of w are on no sphere; and each number field L ⊂ ℝ that contains all coordinates of the vertices of w has [L : ℚ] ≥ c N. The constant c depends on d and ε.
* count_same_flags : for d ≥ 4 and ε > 0 there is N0 so that for all N ≥ N0 there are K ≥ N^((d(⌊d/2⌋-1)-ε)N) projectively unique d-polytopes with exactly N vertices, pairwise not combinatorially equivalent, all with the same flag vector.
No hypothesis in both.
-/

open Module

namespace CountingPolytopes.CountLaws
open PT4.Cap PT4.Dim CountingPolytopes.LargeFields CountingPolytopes.NotInscribed CountingPolytopes.SameFlags

/-- **Large fields, no sphere.** For `d ≥ 4` and `ε > 0` there is `c > 0` so that for all large `N` there are at least `N ^ ((d (⌊d/2⌋ - 1) - ε) N)` projectively unique `d`-polytopes with exactly `N` vertices,
no two of them combinatorially equivalent, for which no combinatorially equivalent polytope has its vertices on a sphere, or has all its vertex coordinates in a number field of degree less than `c N`. -/
theorem count_large_fields (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ K ∧
      (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧
      ∀ t, ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ), PU6.IsPolytope w → PU6.CombEquiv (v t) w →
        (∀ (z : Fin d → ℝ) (R : ℝ), ¬ ∀ i, ∑ j, (w i j - z j) ^ 2 = R) ∧
        ∀ (L : IntermediateField ℚ ℝ) [FiniteDimensional ℚ L], (∀ i j, w i j ∈ L) → c * N ≤ finrank ℚ L := by
  obtain ⟨P, hP, N0, h⟩ := count_dim' d hd ε hε
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  refine ⟨1 / (3 * P), by positivity, N0, fun N hN => ?_⟩
  obtain ⟨n, K, v, hp, hn, hnP, h1, h2, h3, h4⟩ := h N hN
  refine ⟨K, v, h1, h2, h3, fun t κ _ w hw e => ?_⟩
  have hh := Has.transport (h4 t) (h2 t).2 hw e
  refine ⟨fun z R => Has.not_inscribed (by omega) (by omega) hh z R, fun L _ hL => ?_⟩
  have g1 := degree_ge hp L (Has.cos_mem (by omega) hh L.toSubfield hL)
  have g2 : 1 ≤ finrank ℚ L := Module.finrank_pos
  have g3 : (N : ℝ) ≤ P * (3 * finrank ℚ L) := by
    have : N ≤ P * (3 * finrank ℚ L) := hnP.le.trans (Nat.mul_le_mul_left _ (by omega))
    exact_mod_cast this
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- **One flag vector.** For `d ≥ 4` and `ε > 0` there are for all large `N` at least `N ^ ((d (⌊d/2⌋ - 1) - ε) N)` projectively unique `d`-polytopes with exactly `N` vertices and with one and the same flag vector,
no two of them combinatorially equivalent. -/
theorem count_same_flags (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ K ∧
      (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧ ∀ t t', flagVector (v t) = flagVector (v t') := by
  obtain ⟨N0, h⟩ := thm_count d hd (ε / 2) (by positivity)
  obtain ⟨e, he⟩ : ∃ e, e = (2 * ((d + 1) * d) + 1) * 2 ^ d := ⟨_, rfl⟩
  obtain ⟨N1, hN1⟩ := exists_nat_ge ((e : ℝ) / (ε / 2))
  refine ⟨max N0 (max N1 2), fun N hN => ?_⟩
  have m1 : N0 ≤ N := le_trans (le_max_left _ _) hN
  have m2 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have m3 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨K, v, h1, h2, h3⟩ := h N m1
  have N0' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hK : 0 < K := by
    have : (0 : ℝ) < K := lt_of_lt_of_le (Real.rpow_pos_of_pos N0' _) h1
    exact_mod_cast this
  obtain ⟨K', φ, inj, hc, hf⟩ := same_flags hK v
  refine ⟨K', fun t => v (φ t), ?_, fun t => h2 _, fun t t' ht => h3 _ _ fun e => ht (inj e), hf⟩
  -- the bound of the number of flag vectors
  have b1 : (((N + 1) ^ (d + 1)) ^ d + 1) ^ 2 ^ d ≤ N ^ e := by
    rw [he, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have a1 : N + 1 ≤ N ^ 2 := by nlinarith
    calc ((N + 1) ^ (d + 1)) ^ d + 1 ≤ ((N ^ 2) ^ (d + 1)) ^ d + 1 := Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.pow_le_pow_left a1 _) _) 1
      _ = N ^ (2 * ((d + 1) * d)) + 1 := by rw [← pow_mul, ← pow_mul]
      _ ≤ N ^ (2 * ((d + 1) * d)) * N := by
        have : 1 ≤ N ^ (2 * ((d + 1) * d)) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      _ = _ := (pow_succ _ _).symm
  have b2 : (K : ℝ) ≤ (N : ℝ) ^ (e : ℝ) * K' := by
    rw [Real.rpow_natCast]
    exact_mod_cast hc.trans (Nat.mul_le_mul_right _ b1)
  have b3 : (e : ℝ) ≤ ε / 2 * N := by
    have : (e : ℝ) / (ε / 2) ≤ N := hN1.trans (by exact_mod_cast m2)
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have b4 : (N : ℝ) ^ (e : ℝ) * (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε / 2) * N) := by
    rw [← Real.rpow_add N0']
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) ?_
    linarith
  exact le_of_mul_le_mul_left ((b4.trans h1).trans b2) (Real.rpow_pos_of_pos N0' _)

end CountingPolytopes.CountLaws

#print axioms CountingPolytopes.CountLaws.count_large_fields
#print axioms CountingPolytopes.CountLaws.count_same_flags
