/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.ShortPaper.Definitions
public import CountingPolytopes.Remarks.SimplicialTypes
public import CountingPolytopes.Remarks.SecondOrder
public import Library.CapsAllDims.Main

@[expose] public section

/-!
# The proofs of the theorems of `Challenge.lean`

The names and the statements are those of `Challenge.lean`. The definitions there and those of the library unfold to the same terms, so each theorem is
a theorem of the library: `count_simplicial_eps` and `count_simplicial` (`CountingPolytopes/Remarks/SimplicialTypes.lean`), `count_dim`
(`Library/CapsAllDims/Main.lean`; also `CountingPolytopes.thm_count`) and `count_second_order` (`CountingPolytopes/Remarks/SecondOrder.lean`). The
proofs in words are in the comments of those files and in the paper. One file in their imports, `Library/Caps/Combinatorics.lean`, checks a
small table of eight shapes by evaluation in the kernel (`decide +kernel`). No file uses `native_decide`.
-/

namespace PolytopeCounts

/-- **Theorem 1.1, first bound.** Let `d ≥ 4` and `k = ⌊d/2⌋`. For each `ε > 0` and all sufficiently large `N` there are at least
`N ^ ((d (k - 1) - ε) N)` combinatorial types of simplicial `d`-polytopes with exactly `N` vertices. In Lean: there is a list of `K` such
polytopes, no two of them combinatorially equivalent, and `K` is at least this number. -/
theorem theorem_1_1 (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
      (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ IsSimplicial (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t) :=
  CountingPolytopes.Simplicial.count_simplicial_eps d hd ε hε

/-- **Theorem 1.1, second bound.** Let `d ≥ 4` and `k = ⌊d/2⌋`. There is a constant `c` that depends only on `d` such that for all sufficiently
large `N` there are at least `exp (d (k - 1) N log N - d k N log log N - c N)` combinatorial types of simplicial `d`-polytopes with exactly
`N` vertices. In Lean: there is a list of `K` such polytopes, no two of them combinatorially equivalent, and `K` is at least this number. -/
theorem theorem_1_1_precise (d : ℕ) (hd : 4 ≤ d) :
    ∃ c : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
      Real.exp ((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) * N * Real.log N - (d : ℝ) * ((d / 2 : ℕ) : ℝ) * N * Real.log (Real.log N) - c * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ IsSimplicial (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t) :=
  CountingPolytopes.Simplicial.count_simplicial d hd

/-- **Theorem 1.2.** Let `d ≥ 4` and `ε > 0`. For all sufficiently large `N` there are at least `N ^ ((d (⌊d/2⌋ - 1) - ε) N)` projectively
unique `d`-polytopes with exactly `N` vertices, no two of them combinatorially equivalent. In Lean: there is a list of `K` such polytopes, and
`K` is at least this number. -/
theorem theorem_1_2 (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
      (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t) :=
  PT4.Dim.count_dim d hd ε hε

/-- **Theorem 7.3.** Let `d ≥ 4`, `k = ⌊d/2⌋`, and let `u(d,N)` be the number of combinatorial types of projectively unique `d`-polytopes with
`N` vertices. There is a constant `c` that depends only on `d` such that for all sufficiently large `N`
`log u(d,N) ≥ d (k - 1) N log N - d k N log log N - c N`. In Lean: there is a list of `K` such polytopes, no two of them combinatorially
equivalent, and `K` is at least the exponential of the right side. This contains Theorem 1.2. -/
theorem theorem_7_3 (d : ℕ) (hd : 4 ≤ d) :
    ∃ c : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
      Real.exp ((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) * N * Real.log N - (d : ℝ) * ((d / 2 : ℕ) : ℝ) * N * Real.log (Real.log N) - c * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t) :=
  CountingPolytopes.SecondOrder.count_second_order d hd

end PolytopeCounts
