/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.ShortProofs.BoxCaps
public import CountingPolytopes.ShortProofs.BoxFamilies
public import CountingPolytopes.ShortProofs.FiveSpace
public import CountingPolytopes.ShortProofs.GlueMap
public import CountingPolytopes.ShortProofs.LinkingCaps
public import CountingPolytopes.ShortProofs.PairCaps
public import CountingPolytopes.ShortProofs.SixNumbers
public import CountingPolytopes.ShortProofs.StandardForm
public import CountingPolytopes.ShortProofs.TableCriterion
public import CountingPolytopes.VertexNumbers
public import Library.CapsAllDims.Main
public import Library.PaperForms.Pyramids
public import Library.TwentyOne.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Projective uniqueness and the number of convex polytopes: the statements that have a Lean proof

The theorems are in the order of the proofs: first Section 1, then the tables and the numbers of vertices (Lemma 2.1 and Sections 8 and 9), then the caps and the number of types
(Sections 3 to 5). Each proof is a use of theorems of `Library/` or, for Lemmas 3.1, 4.3, 4.5, 4.6 and 5.1 to 5.5, of `ShortProofs/`.
Lemma 7.2 is `Short.Table.lem_criterion` in `ShortProofs/TableCriterion.lean`. The full statements of Lemmas 9.2, 9.3 and 9.4 are `Short.Six.lem_frame21`, `Short.Six.lem_steps21` and
`Short.Six.lem_two21` in `ShortProofs/SixNumbers.lean`; the theorems with these names in this file are the forms that the library uses.
Remark 1.3 is `CountingPolytopes.AllVertexNumbers.remark_1_3` in `AllVertexNumbers.lean`, which imports this file.
`CLAIMS.tsv` lists the printed numbers, and `CORRESPONDENCE.md` gives the differences between each statement and the printed text.

The comment of each theorem has a hand proof and a note on the statement: what the printed text says, and how the Lean statement differs. The hand proofs follow the paper. The Lean
proof of a theorem can take a step from another statement of this list or from `Library/`, and the first comment of the file that it comes from describes that proof.

Conventions. In Sections 3 to 5 the number `k ≥ 2` of the polygons is `m + 1` with `m ≥ 1`. `Sp k` is `(ℝ²)^k × ℝ`, with the vectors `(y; h)`. `Ce k n` is the set of the
`t` in `(ℤ/n)^k`, and `TT t` is the form of the cell `t`. For odd `d` the space is `Sp k × ℝ` with the coordinates `((y; h - u), 2u)`, a cell is a pair of `t` and a sign, the
sign `+` is `false`, and `TO` is the form of the cell. `FB s` says that `s` is a rim pair. `Vl w t` and `Vlo w s` say that a cell is valid for the general caps `w`.
`AdmE` and `AdmO` are Definition 3.2 for even and for odd `d`, written with kernels; `AdmissibleCaps.lean` has the printed form and proves that the two are equivalent, and `ShortProofs/Admissible.lean`
does this in the coordinates of the proofs. `PU6.HPoly` says of a family of vectors that it is the family of the vertex vectors of a polytope, and `PU6.HPU`
is projective uniqueness in the vector form of Section 2.
-/

namespace CountingPolytopes

open Module

/-! ## Section 1 -/

/-- **Theorem 1.2.** For each `d ≥ 4` and each `N ≥ d + 15` there is a projectively unique `d`-polytope with exactly `N` vertices.

HAND PROOF. Let N' = N - (d - 4). Then N' ≥ 19. For N' = 19 or 20 use `VertexNumbers.nineteen` or `VertexNumbers.twenty`. For N' = 21 or 22 use
`prop_21` or `prop_22`. For N' ≥ 23 use `prop_hub` with n = N' - 17 ≥ 6. Put this 4-polytope in a hyperplane of ℝ⁵ and add a point outside the hyperplane. This
is a pyramid. By Lemma 2.1 (`lem_pyr`) it is a projectively unique 5-polytope, and it has one vertex more. After d - 4 such steps we have a projectively unique d-polytope
with N' + (d - 4) = N vertices.

STATEMENT. The printed theorem. The list `v` has exactly `N` points; `PU6.IsPolytope v` says that they are the vertices of a `d`-polytope, and `PU6.ProjectivelyUnique v` is the
definition of Section 2. For `d = 4` the bound is `N ≥ 19`. -/
theorem thm_every (d : ℕ) (hd : 4 ≤ d) (N : ℕ) (hN : d + 15 ≤ N) : ∃ v : Fin N → Fin d → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v :=
  VertexNumbers.every_number d hd N hN

/-- **Theorem 1.1.** For each `d ≥ 4` and each `ε > 0` there are, for all large `N`, at least `N ^ ((d (⌊d/2⌋ - 1) - ε) N)` projectively unique `d`-polytopes with exactly
`N` vertices, no two of them combinatorially equivalent.

HAND PROOF. Let k = ⌊d/2⌋, δ = d - 2k, κ = d(k - 1) and C₀ = 9k - 8. Fix an integer K ≥ 1, and let N be large.
1. The polytopes. Take a prime number n with N/(2(K + C₀)) ≤ n ≤ N/(K + C₀), and M = N - C₀n - 2δ. So M is at least Kn - 2 and at most 2(K + C₀)n. Take R of the order n /
M^(1/k), so R ≥ c₁ n^(1-1/k), such that the set Ω₀ of Section 5 has at least M disjoint boxes of the size R and R·2π/n ≤ 1/(10k). In each box choose a cap as in Lemma 5.1
or 5.2; for odd d put linking caps in the first two boxes. By Lemma 5.5 these M vectors are admissible. By Proposition 3.5 and Theorem 4.1 they give a projectively unique
d-polytope with C₀n + 2δ + M = N vertices.
2. The choices. By Lemma 5.4 each box without a linking cap has at least c₂ (n^(1-1/k))^(kd) = c₂ n^κ different caps. So there are at least (c₂ n^κ)^(M-2) choices.
3. Equivalent choices. All vertices of all these polytopes are on at most n^(c₃) rays: the fixed ones, the linking caps, and common kernels of d independent forms of
cells. If two choices give combinatorially equivalent polytopes, then by Theorem 4.1 a linear bijection γ takes the rays of one to the rays of the other. The map γ is
determined up to a positive factor by the images of the at most 3k + 2 rays of the vertices 0, 1, 2 of each polygon and, for odd d, of the two apexes: these vectors span
the space, and each relation v^l_0 - 2cosθ v^l_1 + v^l_2 = v^1_0 - 2cosθ v^1_1 + v^1_2 (and a_+ + a_- = 2o) forces equal factors. So at most n^(c₄) choices are equivalent
to a given one.
4. The limit. The logarithm of the number of types is at least (M - 2)(κ log n - c₅) - c₄ log n, where log n ≥ log N - c₆ and M/N ≥ K/(K + C₀) - 2/N. So it is at least
(κK/(K + C₀) - o(1)) N log N. Choose K with κK/(K + C₀) > κ - ε. Then for all large N the number of types is at least N^((κ-ε)N). The library makes the same count with
other constants.

STATEMENT. The printed theorem. "At least" is a list of `K` polytopes, no two of them combinatorially equivalent, where the natural number `K` is at least the printed real power; `d
/ 2` on natural numbers is ⌊d/2⌋. The names of the vertices play no role in `PU6.CombEquiv`, so types are counted without labels, as in the paper. "For all sufficiently
large N" is the number `N0`, which can depend on `d` and `ε`. -/
theorem thm_count (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ K ∧
      (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ ∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t') :=
  PT4.Dim.count_dim d hd ε hε

/-! ## Section 2 -/

/-- **Lemma 2.1.** The pyramid over a projectively unique `d`-polytope is a projectively unique `(d+1)`-polytope.

HAND PROOF. Let R be a polytope whose face lattice is that of the pyramid Q over P. Let a be the vertex of R that corresponds to the apex of Q, and F the facet of R that corresponds
to P. All vertices of R but a are in F, so R is the pyramid over F with the apex a. The isomorphism of the face lattices gives one between those of P and F. Since P is
projectively unique, a linear bijection from the span of the vectors (1, p), p a vertex of P, to the span of the vectors of F takes vertex vectors to positive multiples
of the corresponding ones. Extend it by the map that takes the vector of the apex of Q to that of a. Neither of these two vectors is in the span of its base, so this is a
linear bijection of the whole spaces. So Q is projectively unique. It is a polytope: the base spans a hyperplane and the apex is not in it, so the points span the space,
and none of them is in the convex hull of the others.

STATEMENT. The printed lemma, for each pyramid `w` over `v`. `PL.U1.IsPyramidOver v w` says that an injective affine map takes the vertices of `v` to the vertices `some i` of `w`,
and that the vertex `none`, the apex, is not in its image. Lean also says that `w` is a polytope of dimension `d + 1`; in the paper this is a part of the word "pyramid". -/
theorem lem_pyr {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} (hv : PU6.IsPolytope v) (hu : PU6.ProjectivelyUnique v)
    {w : Option V → Fin (d + 1) → ℝ} (h : PL.U1.IsPyramidOver v w) : PU6.IsPolytope w ∧ PU6.ProjectivelyUnique w :=
  PL.U1.lem_pyramid_a hv hu h

/-! ## Section 8 -/

/-- **Proposition 8.1.** For each `n ≥ 6` there is a projectively unique 4-polytope with `n + 17` vertices.

HAND PROOF. Let ℋ_n be the table of Section 8.1, with 15 fixed vertices and the n + 2 vertices of the two chains A_k, Z_k. By Lemma 7.2 it is sufficient that ℋ_n is separating, is
rigid and has a realization in ℝ⁵.
1. It is separating by Lemma 8.2 (`lem_hubsep`).
2. It is rigid. In each realization the rows with the hubs show that Z_k - A_k is in the span of k₁, k₂ and that A_(k+1) - Z_k is in the span of h₁, h₂. The rows A, A',
Z, Z' put each chain in a space of dimension three. So in a suitable basis A_k = (1; σ_k; σ_k) and Z_k = (1; σ_(k+1); σ_k), where σ₀ = (0, 0) and σ_(k+1) = (1 - Db, a +
Tb) for σ_k = (a, b). Steps 1 to 14 of Section 8.3 (`HubStepsTogether.steps_1_to_14` in the folder `Remarks/`, with a proof at the head of its file) find the fixed
vertices one after the other. They give T = H + D, and each vertex is a positive multiple of a vector that depends only on three numbers H, D, s with H > 1, D > 0, Θ > 0
and e₁ = e₂ = e₃ = 0. By Lemma 8.3 (`lem_state`) there is at most one such triple.
3. It has a realization. Take the triple of Lemma 8.4 (`lem_box`) and the vectors and forms of step 2. The incidences are identities in H, D, s or follow from e₁ = e₂ =
e₃ = 0. The values off the table that belong to finitely many chain vertices are positive by interval arithmetic. Along the chains the values satisfy the recursions of
Lemma 8.5, which carries the sign to all larger indices. So the number n does not occur in the computations. The vectors A₀, Z₀, A₁, Z₁, A₂ span ℝ⁵.

STATEMENT. The printed proposition. The list `v` has exactly `n + 17` points. There is no difference. The Lean proof takes the statement from the theorem on all numbers of vertices
of the library, whose case `N ≥ 23`, `d = 4` is the proof above. -/
theorem prop_hub (n : ℕ) (hn : 6 ≤ n) : ∃ v : Fin (n + 17) → Fin 4 → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v :=
  PT4.HubS.every_vertex_number_all_dim 4 (le_refl 4) (n + 17) (by omega)

/-- **Lemma 8.2.** The table `ℋ_n` is separating: for each two different vertices `v`, `w` there is a row that `v` is on and `w` is off.

HAND PROOF. Call the 15 fixed vertices and the A_k, Z_k with k ≤ 3 small. They exist for each n ≥ 6.
1. Two small vertices. A finite check of the table of the 21 fixed rows gives a row for each ordered pair, with one exception: no fixed row contains A₃ and not A₂. The
row L₂ does.
2. Let v = A_k with k ≥ 4. It is on A, A', L_(k-2), and on L_(k-1) or, if this row does not exist, on U. A vertex on A and A' that is not an A_j is y₃ or y₅, and these
are not on the rows L_j. The rows L_(k-2) and L_(k-1) (or U) have only A_k in common among the A_j. So v is the only common vertex of the four rows, and each w ≠ v is off
one of them. Let v = Z_k with k ≥ 4. It is on Z, Z', L_(k-1), and on L_k or, if this row does not exist, on J. In the same way it is the only common vertex of these four
rows.
3. Let v be small and w not small. By the table v is on a fixed row different from A, A', Z, Z', E₃. This row contains only small vertices, so w is off it.

STATEMENT. The printed lemma. `Ok n v` and `OkF n f` say that the vertex and the row are present for `n`, and `Inc n f v = true` that `v` is on `f`. The vertices h₁, h₂, k₁, k₂, y₂,
…, y₁₂ have the numbers 0 to 14, and the fixed rows the numbers 0 to 20 in the order of the printed table. The ordered pair `v, w` is the one of Definition 7.1: `v` is on
the row and `w` is off it. -/
theorem lem_hubsep {n : ℕ} (hn : 6 ≤ n) (v w : PT4.HubN.V) (hv : PT4.HubN.Ok n v) (hw : PT4.HubN.Ok n w) (ne : v ≠ w) :
    ∃ f, PT4.HubN.OkF n f ∧ PT4.HubS.Inc n f v = true ∧ PT4.HubS.Inc n f w = false :=
  PT4.HubS.sep hn v w hv hw ne

open PT4.HubN in
/-- **Lemma 8.3.** There is at most one triple `(H, D, s)` with `H > 1`, `D > 0`, `Θ > 0` and `e₁ = e₂ = e₃ = 0`.

HAND PROOF. Put ω = H - 1 > 0, T = H + D and write eᵢ = aᵢs - bᵢ for i = 1, 2 and e₃ = c₂s² - c₁s - c₀. Here a₁ = D⁴(T² + H + 1) > 0.
1. Expansion gives a₂b₁ - a₁b₂ = D² Φ(ω, D) and c₂b₁² - c₁a₁b₁ - c₀a₁² = D³ Θ Ψ(ω, D) for two polynomials Φ, Ψ with integer coefficients. At s = b₁/a₁ the left sides are
a₁e₂ and a₁²e₃. So the three equations say that s = b₁/a₁ and Φ = Ψ = 0.
2. A polynomial p has property (S) if its coefficients in ascending order are first positive (m ≥ 1 of them) and then not positive. Then p(t)/t^m decreases strictly for t
> 0. So a positive zero of p separates positive values from negative ones.
3. The coefficients of Φ and Ψ as polynomials in D, and those of Φ and -Ψ as polynomials in ω on the ray D = c(2ω + 1), are polynomials in ω or in c with integer
coefficients. In four finite lists of such rows each row of a certain block has one change of sign, so by the rule of Descartes it has one positive zero, and printed
rational numbers separate the zeros of adjacent rows. So a row that is not positive at a point makes all later rows negative there. This gives (S) in all four cases,
except that on some rays all coefficients of -Ψ are not positive; then Ψ > 0 on the whole ray.
4. Let (ω₁, D₁) and (ω, D₂) be common zeros of Φ and Ψ with ω > ω₁. On the ray with c = D₁/(2ω₁ + 1) part 3 gives Φ < 0 < Ψ at ω. But for this fixed ω, (S) in D says that
Φ and Ψ both have the zero D₂, are both positive before it and both negative after it, so they never have opposite signs. This is a contradiction. So ω is unique, then D
is unique by (S) for Φ, and s = b₁/a₁. The file `ShortProofs/UniqueState.lean` has this proof in Lean, with the lists.

STATEMENT. The printed lemma, for two triples `(H, D, s)` and `(H', D', s')` with the printed conditions. `Θ = HT² - 2HD - D²` with `T = H + D` is written out, and `E1`, `E2`, `E3`
are the printed polynomials `e₁`, `e₂`, `e₃`. There is no difference. -/
theorem lem_state {H D s H' D' s' : ℝ} (h1 : 1 < H) (h2 : 0 < D) (h3 : 0 < H * (H + D) ^ 2 - 2 * H * D - D ^ 2)
    (h1' : 1 < H') (h2' : 0 < D') (h3' : 0 < H' * (H' + D') ^ 2 - 2 * H' * D' - D' ^ 2)
    (e1 : E1 H D s = 0) (e2 : E2 H D s = 0) (e3 : E3 H D s = 0) (e1' : E1 H' D' s' = 0) (e2' : E2 H' D' s' = 0) (e3' : E3 H' D' s' = 0) :
    H = H' ∧ D = D' ∧ s = s' :=
  one_state h1 h2 h3 h1' h2' h3' e1 e2 e3 e1' e2' e3'

open PT4.HubN in
/-- **Lemma 8.4.** There is a common zero of `e₁`, `e₂`, `e₃` in the printed box.

HAND PROOF. Let Φ, Ψ, ω = H - 1, a₁, b₁ be as in the proof of Lemma 8.3, and let I × I' be the rectangle of the box in the (ω, D)-plane.
1. Interval arithmetic gives Φ > 0 on the side of the rectangle with the least D and Φ < 0 on the side with the largest D. By property (S) the polynomial Φ(ω, ·) has at
most one positive zero. So for each ω in I it has exactly one zero δ(ω) in I'.
2. Let Γ = 10⁶ Ψ - 19387763042 Φ. Its mean value form in D and interval arithmetic give Γ < 0 on the side with the least ω and Γ > 0 on the side with the largest ω.
3. The set of the ω in I with Γ(ω, δ(ω)) ≤ 0 and the set of those with Γ(ω, δ(ω)) ≥ 0 are projections of compact sets, so they are closed. They are not empty and cover
the interval I. So they have a common point ω. For D = δ(ω) we have Φ = Γ = 0, so Ψ = 0.
4. Put H = ω + 1 and s = b₁/a₁. Then e₁ = 0, and the two identities in the proof of Lemma 8.3 give e₂ = e₃ = 0. An interval computation of b₁ and a₁ gives the bounds for
s. The interval computations are finite computations with integers, and the kernel of Lean does them.

STATEMENT. The printed lemma with the printed numbers. The box is written with absolute values, as in the paper. There is no difference. -/
theorem lem_box : ∃ H D s : ℝ, |H - 1.942419299156577680341142159189528980| ≤ 1 / 10 ^ 24 ∧ |D - 4.204526622318936838237428782330401619| ≤ 1 / 10 ^ 18 ∧
    |s - 0.049204835667406831726009447094337453| ≤ 1 / 10 ^ 17 ∧ E1 H D s = 0 ∧ E2 H D s = 0 ∧ E3 H D s = 0 := by
  obtain ⟨H, D, s, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, e⟩ := sol
  norm_num [IH, ID, IS, Qz] at a1 a2 b1 b2 c1 c2
  refine ⟨H, D, s, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, e⟩ <;> norm_num <;> linarith

/-- **Lemma 8.5 (a).** `ω` is `T - D - 1`.

HAND PROOF. Let ω = T - D - 1. For j ≥ i the recursion gives f_(j+2) - f_(j+1) = (ω f_(j+1) + y) + D(f_(j+1) - f_j). Suppose that f_(j+1) > 0, f_j ≤ f_(j+1) and ω f_(j+1) + y ≥ 0.
For j = i these are the hypotheses. Then both summands are ≥ 0, so f_(j+2) ≥ f_(j+1) > 0, and ω f_(j+2) + y ≥ ω f_(j+1) + y ≥ 0. So the three conditions hold for j + 1.
By induction f_j > 0 for all j > i.

STATEMENT. The printed part (a), with `ω` written as `T - D - 1`. The sequence is a function on the natural numbers, and the recursion is asked only for `j ≥ i`. Difference: Lean
needs only `D > 0` and `ω ≥ 0`; in the paper `D > 0` and `ω > 0`. -/
theorem lem_growth_a {T D y : ℝ} {f : ℕ → ℝ} (hD : 0 < D) (hw : 0 ≤ T - D - 1) (i : ℕ) (r : ∀ j, i ≤ j → f (j + 2) = T * f (j + 1) - D * f j + y)
    (p : 0 < f (i + 1)) (q : f i ≤ f (i + 1)) (s : 0 ≤ (T - D - 1) * f (i + 1) + y) : ∀ j, i < j → 0 < f j := by
  intro j hj
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hj
  exact PT4.HubN.grow (f := fun j => f (i + j)) hD hw (fun j => r (i + j) (by omega)) 0 p q s (l + 1) (by omega)

/-- **Lemma 8.5 (b).**

HAND PROOF. Let ω = T - D - 1, so T = ω + 1 + D. For j ≥ i the recursion gives f_(j+2) - D f_(j+1) = (ω f_(j+1) + y D^(j+1)) + (f_(j+1) - D f_j). Suppose that f_(j+1) > 0, D f_j ≤
f_(j+1) and ω f_(j+1) + y D^(j+1) ≥ 0. For j = i these are the hypotheses. Then f_(j+2) ≥ D f_(j+1) > 0, and ω f_(j+2) + y D^(j+2) ≥ D (ω f_(j+1) + y D^(j+1)) ≥ 0. So the
three conditions hold for j + 1. By induction f_j > 0 for all j > i.

STATEMENT. The printed part (b), with `ω` written as `T - D - 1`. Difference: Lean needs only `D > 0` and `ω ≥ 0`; in the paper `D > 0` and `ω > 0`. -/
theorem lem_growth_b {T D y : ℝ} {f : ℕ → ℝ} (hD : 0 < D) (hw : 0 ≤ T - D - 1) (i : ℕ) (r : ∀ j, i ≤ j → f (j + 2) = T * f (j + 1) - D * f j + y * D ^ (j + 1))
    (p : 0 < f (i + 1)) (q : D * f i ≤ f (i + 1)) (s : 0 ≤ (T - D - 1) * f (i + 1) + y * D ^ (i + 1)) : ∀ j, i < j → 0 < f j := by
  intro j hj
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hj
  refine PT4.HubN.growD (f := fun j => f (i + j)) (y := y * D ^ i) hD hw (fun j => ?_) 0 p q ?_ (l + 1) (by omega)
  · have h := r (i + j) (by omega)
    show f (i + (j + 2)) = T * f (i + (j + 1)) - D * f (i + j) + y * D ^ i * D ^ (j + 1)
    rw [← add_assoc, h, ← add_assoc]; ring
  · show 0 ≤ (T - D - 1) * f (i + 1) + y * D ^ i * D ^ (0 + 1)
    calc 0 ≤ _ := s
      _ = _ := by ring

/-- **Lemma 8.5 (c).** `ck T D k` is the vector `Δ_k`.

HAND PROOF. Let ω = T - D - 1 and β_k = (Δ_k)₂. By Δ₀ = (1, 0) and Δ_(k+1) = (-D (Δ_k)₂, (Δ_k)₁ + T (Δ_k)₂) we have β₀ = 0, β₁ = 1, β_(k+2) = T β_(k+1) - D β_k, and (Δ_k)₁ = -D
β_(k-1) for k ≥ 1.
1. By induction β_(k+1) ≥ β_k ≥ 0: we have β_(k+1) = (ω + 1) β_k + D(β_k - β_(k-1)). So β_k ≥ β₁ = 1 > 0 for k ≥ 1.
2. By induction β_(k+1) - D β_k > 0: it is 1 for k = 0, and it is ω β_k + (β_k - D β_(k-1)) for k ≥ 1.
3. Let 0 < a ≤ b. For k = 0 the value a(Δ₀)₁ + b(Δ₀)₂ is a > 0. For k ≥ 1 it is b β_k - a D β_(k-1) ≥ a (β_k - D β_(k-1)) > 0 by part 2.

STATEMENT. The printed part (c). `ck T D k` is the vector `Δ_k`, given by its recurrence, and `.1`, `.2` are its two coordinates. The first clause is for `k ≥ 1` and the second one
for all `k ≥ 0`, as printed. Difference: Lean needs only `D > 0` and `ω = T - D - 1 ≥ 0`; in the paper `D > 0` and `ω > 0`. -/
theorem lem_growth_c {T D : ℝ} (hD : 0 < D) (hw : 0 ≤ T - D - 1) : (∀ k, 1 ≤ k → 0 < (PT4.HubN.ck T D k).2) ∧
    ∀ a b : ℝ, 0 < a → a ≤ b → ∀ k, 0 < a * (PT4.HubN.ck T D k).1 + b * (PT4.HubN.ck T D k).2 := by
  refine ⟨fun k hk => ?_, fun a b ha hb k => PT4.HubN.ck_comb hD hw a b ha hb k⟩
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact PT4.HubN.ck2_pos hD hw l

/-! ## Section 9 -/

/-- **Proposition 9.1.** There is a projectively unique 4-polytope with 21 vertices.

HAND PROOF. By Lemma 7.2 it is sufficient that the table 𝒯₂₁ is separating, is rigid and has a realization in ℝ⁵.
1. Separating: a finite check of the 25 rows.
2. Rigid. By Lemmas 9.2 to 9.7 each realization has coordinates in which its vectors and forms are multiples s_v V_v and t_j F_j of the same vectors and forms, with
factors different from 0. Let a second realization have the factors s'_v, t'_j. If v is off the row j, then s_v t_j F_j(V_v) and s'_v t'_j F_j(V_v) are positive, so
s_v/s'_v and t_j/t'_j have the same sign. Each vertex is on at most 10 of the 25 rows, so each two vertices are off a common row. So all s_v/s'_v have the same sign. If
it is negative, compose the linear map between the coordinates with -id. The result takes each vector to a positive multiple of the corresponding one.
3. A realization. Let u be the zero of the polynomial in the fourth equation of Lemma 9.6 in (1, 5/4), and define x, P, Y by the other three equations. Then the four
polynomials R₀, …, R₃ are 0, and all 160 values at the incidences are 0. By interval arithmetic with a short interval for u, the other 365 values are positive after a
suitable choice of the signs of the vectors and forms. The vectors contain multiples of a basis. The folder has 2. and 3. also as the theorems `T21_rigid` and
`T21_realization` in `ShortProofs/SixNumbers.lean`.

STATEMENT. The printed proposition. The list `v` has exactly 21 points. There is no difference. The Lean proof here takes the statement from the theorem on all numbers of vertices
of the library. -/
theorem prop_21 : ∃ v : Fin 21 → Fin 4 → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v :=
  PT4.T21.every_vertex_number_all_dim 4 (le_refl 4) 21 (by norm_num)

section
local notation "E5" => (Fin 5 → ℝ)
open PT4.T21 PT4.T21.H

/-- **Lemma 9.2**, the existence of the six numbers. In a frame `g` a realization `X` of the table `𝒯₂₁` has the printed coordinates; the fields of `Raw` are the printed formulas.

HAND PROOF. 1. The basis. The vertices 14, 7, 1, 3, 0 have the triangular pattern 14/F₀, 7/F₁₆, 1/F₁, 3/F₂, 0/F₃: each one is off its row, and the later ones are on it. So their
vectors are a basis. Let v₁₅ = c₁v₁ + c₇v₇ + c₁₄v₁₄ + c₃v₃ + c₀v₀. The values of F₀, F₃, F₁₀ at v₁₅ and at the basis give c₁₄ > 0, c₀ < 0, c₃ > 0. The form F₄ is 0 at
v₁₄, v₃, v₀, v₁₅ and positive at v₁, v₇, so c₁ = 0 exactly if c₇ = 0. If both are 0, then 0 = F₇(v₁₅) = c₀F₇(v₀) with F₇(v₀) > 0, a contradiction. So we can scale the
basis such that v₁₅ = (1,1,1,1,1).
2. The shapes. F₇ is 0 at v₁₄, v₃, v₁₅ and not at v₁, v₇, v₀: this gives (1, -x, 0, 0, x-1). F₁₀ is 0 at v₁, v₇, v₁₄ and not at v₃, v₀: this gives (0, 0, 0, -q, 1). The
vertex 16 is on F₄, a multiple of (1, -1, 0, 0, 0), and on F₇, and off F₀, a multiple of the third coordinate: this gives v₁₆ = (a, a, 1, k, a). F₅ is 0 at v₃, v₀ and not
at v₁. Scale its first coordinate to -x; then the third coordinate defines u and the second one defines C.

STATEMENT. This is the existence part of the printed lemma. Printed: "After a linear change of coordinates and positive or negative factors for the vectors, v₁ = e₁, v₇ = e₂, v₁₄ =
e₃, v₃ = e₄, v₀ = e₅, v₁₅ = (1,1,1,1,1). There are unique numbers x, q, a, u, k, C such that, up to factors, F₇ = (1,-x,0,0,x-1), F₁₀ = (0,0,0,-q,1), v₁₆ = (a,a,1,k,a),
F₅ = (-x, x²-xu+x+C, x(u-x), 0, 0)." `Geo X` says that `X` has the zeros and signs of the table; `X i` is the vector of the vertex `i` and `X (50 + j)` the form of the
row `F_j`. The row `F₂₁` is not used, so the hypothesis is weaker. Missing here: that the numbers are unique. `Short.Six.lem_frame21` in `ShortProofs/SixNumbers.lean` has
the whole lemma. -/
theorem lem_frame21 {X : ℕ → E5} (G : Geo X) : ∃ (g : E5 ≃ₗ[ℝ] E5) (x q a u k C : ℝ), Raw (pl g X) x q a u k C :=
  raw G

/-- **Lemma 9.3**, explicit formulas for 44 of the 46 objects. In a suitable frame there are numbers `x`, `P`, `Y`, `u` such that each of the 44 objects (21 vertices and 23 rows) is a multiple, not 0, of a
vector whose coordinates are listed polynomials in these numbers.

HAND PROOF. Start with the coordinates of Lemma 9.2. In each step a new vector or form is found: it is 0 with four known objects that are independent by a triangular pattern of the
table, so it is determined up to a factor, and its coordinates are determinants, that is, polynomials in the numbers, after division by common factors. Some coordinate or
value of the result is a product of factors that divide values off the table; so the result is not 0. After the first steps the equation F₂₀(v₉) = 0 gives k, and then
F₁₅(v₁₂) = 0 gives C = u (Lemma 9.4). Put P = xu(q - 1) and Y = (u - 1)/(1 - a). Then the steps give all 21 vertices and the 23 forms different from F₂₁ and F₂₂ as
polynomial vectors in x, P, Y, u. The signs of products of values off the table give 1 < x < u, P > 0, Y > u - 1 and xu + P < x + u, which is `Cell`. The table B.1 of the
paper lists steps of this kind with their patterns.

STATEMENT. Printed: "The numbers x, q, a, u, k, C determine all vectors v_i and all forms F_j up to factors." This theorem gives the formulas for 44 of the 46 objects after the two
eliminations of Lemma 9.4, in the numbers `x`, `P`, `Y`, `u`; `ob` is the number of an object, `vc` its list of coordinates as polynomials, and `evV (rr x P Y u 0 0)` the
value of the list. Missing here: the forms `F₂₁` and `F₂₂`, and the statement in the six numbers. `Short.Six.lem_steps21` in `ShortProofs/SixNumbers.lean` has the whole
lemma, for all 21 vectors and all 25 forms. -/
theorem lem_steps21 {X : ℕ → E5} (G : Geo X) : ∃ (g : E5 ≃ₗ[ℝ] E5) (x P Y u : ℝ), Cell x P Y u ∧
    ∀ i < 44, ∃ s : ℝ, s ≠ 0 ∧ pl g X (ob Cc.KN i) = s • evV (rr x P Y u 0 0) (vc Cc.KN i) := by
  obtain ⟨g, x, P, Y, u, c, -, -, -, -, h⟩ := normal G
  exact ⟨g, x, P, Y, u, c, h⟩

/-- **Lemma 9.4**, the equation `C = u`.

HAND PROOF. With the first steps of Lemma 9.3 the equation F₂₀(v₉) = 0 is linear in k, up to factors that divide values off the table, and the coefficient of k is -C(u-1)qx. None of
these factors is 0, because F₄(v₁₀), F₁₀(v₁₁), F₁₀(v₃), F₇(v₇) are not 0. So k is determined. Insert it. The value F₁₅(v₁₂) = 0 is then
(u-C)(u-C-1)(a-1)qx(x-1)(xqC+xu-xC-x-C)(x-u)²(xu-x-C)² S with a polynomial S. Each factor but u - C divides a value F_j(v) with v off F_j; for example, u-C-1 divides
F₂(v₁), a-1 divides F₃(v₁₆) and S divides F₁₀(v₁₆). So C = u.

STATEMENT. Printed: "We have C = u, and k is a rational function of x, q, a, u." This theorem is the first half, for numbers with the data `Raw` of Lemma 9.2. Missing here: the
rational function for `k`. `Short.Six.lem_two21` in `ShortProofs/SixNumbers.lean` has the whole lemma, with the formula and with the proof that its denominator is not 0. -/
theorem lem_two21 {Y : ℕ → E5} {x q a u k C : ℝ} (R : Raw Y x q a u k C) : C = u := by
  obtain ⟨P, y, K, M⟩ := mid R
  exact eqC M

/-- **Lemmas 9.5, 9.6 and 9.7** for a realization `X` of `𝒯₂₁`: the signs, the four equations, and the bounds of `u`.

HAND PROOF. 1. The signs (Lemma 9.5). The coordinates of the objects of Lemma 9.3 are known only up to factors that can be negative. But for v, w off the rows F, F' the product
F(v)F(w)F'(w)F'(v) does not change with these factors, and it is positive. With m = xu - x - u, twelve such products, in the order of Table 9.2, give x > 0, m < 0, m + P
< 0, x + u > 0, x > 1, u > 1, u > x, P > 0, x > P, Y > 0, an auxiliary inequality, and Y > u - 1.
2. The equations (Lemma 9.6). Four incidences that Lemma 9.3 does not use give R₀ = R₁ = R₂ = R₃ = 0. There is a list of 165 polynomials Q_j in x, P, Y, u that begins
with these four, and for each later one an identity D·Φ·Q_j = Σ_(i<j) C_i Q_i with an integer D ≠ 0 and a product Φ of 16 given factors. By part 1 the factors are not 0:
fifteen of them are x, u, P, Y, x-1, u-1, x-u, x+u, x-P, u-P, x+u-P, Y-u+1, x-Y-1, m, m+P, and the last one is a sum of products of positive quantities with positive
coefficients. So all Q_j are 0 by induction. Four of them are the four equations. Each identity is a finite computation with integers.
3. The bounds (Lemma 9.7). Let u ≥ 5/4 and q₁(u) = 2u⁵ - 4u³ - 2u² + 4u - 1. The third equation gives q₁(u)(u-x) = u(3u⁵-2u⁴-5u³+6u-2) and q₁(u)(x-1) = -(u⁶-u⁴-2u³+3u-1).
In t = u - 5/4 ≥ 0 the two polynomials in brackets have positive coefficients. So q₁(u) > 0 by the first and q₁(u) < 0 by the second equation, a contradiction. The
library gets the smaller bound 61/50 with the fourth equation.

STATEMENT. One theorem for Lemmas 9.5 and 9.6 and for the bounds in Lemma 9.7, for the four numbers of one realization in one choice of coordinates. The conclusion has, in this
order, the six inequalities of the printed Lemma 9.5, the four printed equations (9.2) to (9.5), and `1 < u < 5/4`. The last part says that the numbers belong to the
realization. Missing here: that this holds for each choice of the coordinates of Lemma 9.2. `SixNumbersPrinted.lem_chain21` and `SixNumbersPrinted.lem_end21` in the
folder `Remarks/` have this. -/
theorem lem_chain21 {X : ℕ → E5} (G : Geo X) : ∃ (g : E5 ≃ₗ[ℝ] E5) (x P Y u : ℝ),
    (1 < x ∧ x < u ∧ 0 < P ∧ P < x ∧ 0 < Y ∧ u - 1 < Y) ∧
    (P = x * u ^ 2 - u ^ 3 - x * u + x + u ∧ x * u * Y = x * u * P - x ^ 2 + x * P - u * P + u ^ 2 - P ∧
      (2 * u ^ 5 - 4 * u ^ 3 - 2 * u ^ 2 + 4 * u - 1) * x = -u ^ 6 + 2 * u ^ 5 + u ^ 4 - 2 * u ^ 3 - 2 * u ^ 2 + u ∧
      0 = 3 * u ^ 10 - 9 * u ^ 8 - 12 * u ^ 7 + 16 * u ^ 6 + 23 * u ^ 5 - 5 * u ^ 4 - 21 * u ^ 3 - u ^ 2 + 6 * u - 1) ∧
    (1 < u ∧ u < 5 / 4) ∧ ∀ i < 44, ∃ s : ℝ, s ≠ 0 ∧ pl g X (ob Cc.KN i) = s • evV (rr x P Y u 0 0) (vc Cc.KN i) := by
  obtain ⟨g, x, P, Y, u, c, z0, z1, z2, z3, h⟩ := normal G
  obtain ⟨r1, r2, r3, r4⟩ := El.rels c z0 z1 z2 z3
  have h1 := c.x1; have h2 := c.xu; have h3 := c.P0; have h4 := c.Yu; have h5 := c.s
  have h6 : 0 < u * (x - 1) := mul_pos (by linarith) (by linarith)
  have hu : u < 61 / 50 := El.root_small h1 h2 r3 (by simpa [El.w] using r4)
  exact ⟨g, x, P, Y, u, ⟨h1, h2, h3, by linarith, by linarith, h4⟩, ⟨r1, by linarith, r3, by linarith⟩, ⟨by linarith, by linarith⟩, h⟩

/-- **Lemma 9.7**, uniqueness: two realizations of `𝒯₂₁` have the same numbers `x`, `P`, `Y`, `u`, so all their objects are multiples of the same vectors.

HAND PROOF. By `lem_chain21` the numbers of each realization satisfy 1 < x < u < 5/4 and the four equations of Lemma 9.6. Let w be the polynomial of the fourth equation. For u = (1 +
5t/4)/(1 + t), t > 0, which runs through (1, 5/4), the polynomial (1+t)¹⁰ w(u) in t has one change of sign in its coefficients. So by the rule of Descartes w has exactly
one zero in (1, 5/4), and u is the same for both realizations. The polynomial (1+t)⁵ q₁(u) has only negative coefficients, so q₁(u) ≠ 0, and the third equation gives x.
The first equation gives P, and the second one gives Y, because xu > 0. By Lemma 9.3 the 44 objects are multiples of vectors that depend only on these four numbers. (The
library uses that w increases on [1, 61/50] and is positive on [61/50, 5/4] in the place of the rule of Descartes.)

STATEMENT. Printed: "The numbers x, u, P, Y are the same in all realizations of 𝒯₂₁, and 1 < u < 5/4." This theorem gives one quadruple for two realizations, in suitable
coordinates. Missing here: the bounds of `u`, which are in `lem_chain21`, and the statement for each choice of the coordinates. `SixNumbersPrinted.lem_end21` in the
folder `Remarks/` has the whole lemma. -/
theorem lem_end21 {X X' : ℕ → E5} (G : Geo X) (G' : Geo X') : ∃ (g g' : E5 ≃ₗ[ℝ] E5) (x P Y u : ℝ), ∀ i < 44,
    (∃ s : ℝ, s ≠ 0 ∧ pl g X (ob Cc.KN i) = s • evV (rr x P Y u 0 0) (vc Cc.KN i)) ∧
      ∃ s : ℝ, s ≠ 0 ∧ pl g' X' (ob Cc.KN i) = s • evV (rr x P Y u 0 0) (vc Cc.KN i) := by
  obtain ⟨g, x, P, Y, u, c, z0, z1, z2, z3, h⟩ := normal G
  obtain ⟨g', x', P', Y', u', c', z0', z1', z2', z3', h'⟩ := normal G'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := El.one_state c c' z0 z1 z2 z3 z0' z1' z2' z3'
  exact ⟨g, g', x, P, Y, u, fun i hi => ⟨h i hi, h' i hi⟩⟩

end

/-- **Proposition 9.8.** There is a projectively unique 4-polytope with 22 vertices.

HAND PROOF. The table 𝒯₂₂ comes from 𝒯₂₁: remove the row F₂₁ = {4, 6, 18, 20} and add a vertex 21 on the rows F₁₄, F₁₈, F₂₂, F₂₄. It is separating by a finite check. By Lemma 7.2 we
need rigidity and a realization.
1. A realization (x, h) of 𝒯₂₂ contains one of 𝒯₂₁. Let z be the vector of the vertex 21. Each of 4, 6, 18, 20 is on exactly three of the four rows that contain 21. So z,
x₄, x₆, x₁₈, x₂₀ is a basis. Let h₂₁ be the form that is 0 at x₄, x₆, x₁₈, x₂₀ and -1 at z. Let v be another vertex and x_v = μz + Σ β_i x_i. The four forms show β_i ≥ 0.
If μ ≥ 0, then some coefficient is positive, and each row that contains v also contains the vertex of this coefficient; this is false in a separating table. So μ < 0 and
h₂₁(x_v) = -μ > 0.
2. Rigid. By Proposition 9.1 a linear bijection g takes x₀, …, x₂₀ to positive multiples of the vectors of a second realization. Each of the rows F₀, F₁₄, F₁₈, F₂₂, F₂₄
contains four independent old vertices, so g takes the forms of these rows to positive multiples of the forms of the second realization. The vector z spans the common
kernel of the last four forms, and F₀ is positive at it. So g takes z to a positive multiple of its partner.
3. A realization. Take that of 𝒯₂₁ and a vector z ≠ 0 in the common kernel of the four forms. Interval arithmetic shows, for the correct sign of z, that the form of F₂₁
is negative at z and the forms of the other 20 rows are positive at z.

STATEMENT. The printed proposition. The list `v` has exactly 22 points. There is no difference. The Lean proof here takes the statement from the theorem on all numbers of vertices
of the library. -/
theorem prop_22 : ∃ v : Fin 22 → Fin 4 → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v :=
  PT4.T21.every_vertex_number_all_dim 4 (le_refl 4) 22 (by norm_num)

/-! ## Section 3 -/

section
open PT4.Cap PT4.Dim

/-- **Lemma 3.1.** The signs of the forms at the four caps, and the common kernel of the forms of the rim.

HAND PROOF. Let θ = 2π/n, p = 1 - cosθ, q = cosθ - cos2θ, A(s) = cos(θ/2) - cos((s - 1/2)θ), ϱ = A(2) and A₀(s) = cosθ - cos(sθ). Then A₀(0) = -p, A₀(±1) = 0, A₀(±2) = q > p, and A₀
is larger at the other residues. A is 0 at 0 and 1, ϱ at -1 and 2, and larger than ϱ at the others. Take the centre as origin. The form of the cell (a, b) has the value
pA(a) + ϱA₀(b) at D and pA₀(a) + qA₀(b) at X.
1. D, b = 0: the value is p(A(a) - ϱ), negative for a = 0, 1, zero for a = -1, 2, positive for the others. D, b ≠ 0: both summands are ≥ 0, and both are 0 only for a = 0,
1 and b = ±1. X, b = 0: the value is p(A₀(a) - q), negative for a = 0, ±1, zero for a = ±2, positive for the others. X, a = 0: it is -p² for b = ±1 and at least q² - p² >
0 for the others with b ≠ 0. X, a, b ≠ 0: both summands are ≥ 0, and both are 0 only for a, b = ±1. For D' and X' exchange the two factors.
2. The kernel. Let the forms of the rim of D be 0 at (y, z, h). The cells (0, ±1), (1, ±1) show that y is orthogonal to a_(i+1) - a_i and z to a_(j+1) - a_(j-1). So y =
λa_(i+1/2) and z = μa_j. The cells (0, 1) and (-1, 0) give two independent equations for (λ, μ, h). So the kernel is a line, and it contains the cap. For X the cells (±1,
±1) give y = λa_i, z = μa_j, h = (λ + μ)cosθ, and (2, 0) gives h = λcos2θ + μ. The other two caps are similar.

STATEMENT. The printed lemma. `cap k c` is the cap of the kind `k` with the centre `c`; `InHole k c s` and `InBd k c s` are the two columns of the printed table. The three clauses
give the sign at each cell, and the last clause says that the common kernel of the forms of the rim is the line of the cap. Differences: the library has a fifth kind `O`,
which the hypothesis `k ≠ .O` excludes, and Lean needs only `n ≥ 7`; the paper has `n ≥ 55` prime to 3. -/
theorem lem_holes {n : ℕ} [NeZero n] (hn : 7 ≤ n) (k : Kind) (hk : k ≠ .O) (c : Cl n) :
    (∀ s : Cl n, (InHole k c s → T s (cap k c) < 0) ∧ (InBd k c s → T s (cap k c) = 0) ∧ (¬ InHole k c s → ¬ InBd k c s → 0 < T s (cap k c))) ∧
    ∀ x : E5, (∀ s : Cl n, InBd k c s → T s x = 0) ↔ ∃ r : ℝ, x = r • cap k c :=
  Short.Cap.holes_short hn k hk c

/-- the third coordinate of a cross: the pairs `(t, c)`, `(t, c + 1)` and `(t, c - 1)` with `t - 3c = 16` are rim pairs -/
theorem cross_col {n : ℕ} (t c : ZMod n) (hc : t - 3 * c = 16) : FB (t, c) ∧ FB (t, c + 1) ∧ FB (t, c - 1) := by
  have hc : t = 3 * c + 16 := by linear_combination hc
  refine ⟨⟨(3, c - 1), (1, 1), by simp [fam, Kind.bd], ?_⟩, ⟨(2, c + 2), (0, -1), by simp [fam, Kind.bd], ?_⟩, ⟨(3, c - 1), (1, 0), by simp [fam, Kind.bd], ?_⟩⟩
  · refine Prod.ext ?_ ?_
    · simp [shift, fce, fam, hc]; ring
    · simp [shift, fce]
  · refine Prod.ext ?_ ?_
    · simp [shift, fce, fam, hc]; ring
    · simp [shift, fce]; ring
  · refine Prod.ext ?_ ?_
    · simp [shift, fce, fam, hc]; ring
    · simp [shift, fce]

/-- **Lemma 3.3**, even `d`. `crs l t r c e` is the cell with the first coordinate `t`, the coordinate `r` at the place `l`, and `c + e_j` at each other place. In a cross at most one
`e_j` is not 0; the theorem allows more.

HAND PROOF. Let t be the first coordinate of the cell. The class of a pair (t, s) is t - 3s. At the place l the pair is (t, r), and it is a rim pair by hypothesis. At each other
place the second index is c, c + 1 or c - 1 with t - 3c = 16, so the class is 16, 13 or 19. All three are classes of rim pairs (`cross_col`). So each pair (first place,
other place) of the cell has its class in the set 𝖡 of the rims. The set 𝖡 has no class in common with the set 𝖧 of the holes, so the cell is in no hole of a pair cap. It
also has no class in common with {52, …, n-5}, so the cell is not in the free region. The holes of the general caps are in the free region, so the cell is in none of
them. So the cell is valid.

STATEMENT. Printed: "All cells of a cross are valid." `crs l t r c e` is the cell of the cross, and `Vl w` is "valid". `hw` says that the general caps are admissible. Difference: in
a cross at most one other place has c ± 1; Lean allows a step at each place, so the statement is more general. "Hole of a pair cap" is the list of Lemma 3.1. -/
theorem lem_cross_even {n m : ℕ} [NeZero n] (hn : 55 ≤ n) (hm : 1 ≤ m) {κ : Type} {w : κ → Sp (m + 1)} (hw : AdmE n w) (l : Fin m) {t r c : ZMod n} (h : FB (t, r))
    (hc : t - 3 * c = 16) {e : Fin m → ZMod n} (he : ∀ j, e j = 0 ∨ e j = 1 ∨ e j = -1) : Vl w (crs l t r c e) :=
  BC.vl hn hm hw (crs_BC h (cross_col t c hc) he)

/-- **Lemma 3.3**, odd `d`, for each sign `b`.

HAND PROOF. The proof of the even case. The holes of the pair caps and the free region depend only on the t of a cell (t, σ) and not on its sign, because the pair caps have u = 0. So
the cell is valid for each sign.

STATEMENT. The printed lemma for odd `d` and each sign `b`. The differences are those of the even case. -/
theorem lem_cross_odd {n m : ℕ} [NeZero n] (hn : 55 ≤ n) (hm : 1 ≤ m) {κ : Type} {w : κ → Sp (m + 1) × ℝ} (hw : AdmO n w) (l : Fin m) {t r c : ZMod n} (h : FB (t, r))
    (hc : t - 3 * c = 16) {e : Fin m → ZMod n} (he : ∀ j, e j = 0 ∨ e j = 1 ∨ e j = -1) (b : Bool) : Vlo w (crs l t r c e, b) :=
  BC.vlo hn hm hw (crs_BC h (cross_col t c hc) he) b

/-- **Lemma 3.4**, even `d`.

HAND PROOF. Let x be the listed vector and y = (y₁, …, y_k; h) a vector at which all valid forms that are 0 at x are 0.
0. Let all forms of one cross of a pair (t, r) at the places 1 and l be 0 at y. The differences of the forms give (a_(c±1) - a_c)·y_m = 0 for each other place m. Three
points of a circle are not on a line, so y_m = 0. Then h = a_t·y₁ + a_r·y_l.
1. x is a pair cap for the places 1 and l. For each cell of its rim the forms of the cross are 0 at x, and they are valid by Lemma 3.3. By 0 only y₁, y_l, h can be
different from 0, and all forms of the rim are 0 at (y₁, y_l, h). By Lemma 3.1 this is a multiple of the cap.
2. x is the vertex j of the first polygon. Use the crosses of the rim pairs (t, r) at the places 1 and 2 with t = j, j + 1. By 0, y_m = 0 for m ≥ 3 and h = a_t·y₁ +
a_r·y₂ for all r such that (t, r) is a rim pair. There are at least three such r, and three points of a circle are affinely independent, so y₂ = 0. The two equations h =
a_j·y₁ = a_(j+1)·y₁ leave the line of x. For another polygon l use the rim pairs (t, r) with r = j, j + 1 at the places 1 and l in the same way.
3. x is a general cap. Definition 3.2 (ii) gives d independent valid forms that are 0 at x. Their common kernel is a line.

STATEMENT. The printed lemma for even `d`: "Let x be a listed vector. If x* satisfies T_s(x*) = 0 for all valid cells s with T_s(x) = 0, then x* is a multiple of x." `gd n w` is the
family of the listed vectors, and `a` is the name of one of them. "3 does not divide n" is the hypothesis that 3 is invertible in ℤ/n, and `k = m + 1`. There is no other
difference. -/
theorem lem_kernel_even {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1)} (hw : AdmE n w) (a : Vd m n κ) (y : Sp (m + 1))
    (h : ∀ t : Ce (m + 1) n, Vl w t → TT t (gd n w a) = 0 → TT t y = 0) : ∃ r : ℝ, y = r • gd n w a :=
  kernel_even hn h3 hm hw a y h

/-- **Lemma 3.4**, odd `d`.

HAND PROOF. The proof of the even case, with these additions. Let x* = (y; u; h).
1. In step 0 the cross has cells with both signs. If both forms T_(t,±1) are 0 at x*, then their difference 2u is 0. For the pair caps and the vertices of the polygons
both signs occur, because these vectors have u = 0. So u = 0, and the proof goes on as before.
2. One more kind of listed vectors: the apex a_σ. Use only the cells with the sign σ of all crosses at the places 1 and 2. As before y_m = 0 for m ≥ 3, and h - σu =
a_t·y₁ + a_r·y₂ for all rim pairs (t, r). For fixed t there are three values of r, so y₂ = 0; then for three values of t, y₁ = 0. So h = σu, and x* is a multiple of a_σ.

STATEMENT. The printed lemma for odd `d`. For odd `d` a vector (y; u; h) has the coordinates `((y; h - u), 2u)`, the sign + is `false` and the sign - is `true`. `go n w` is the
family of the listed vectors, with multiples of the two apexes. -/
theorem lem_kernel_odd {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1) × ℝ} (hw : AdmO n w) (a : Vo m n κ) (y : Sp (m + 1) × ℝ)
    (h : ∀ s : Ce (m + 1) n × Bool, Vlo w s → TO s (go n w a) = 0 → TO s y = 0) : ∃ r : ℝ, y = r • go n w a :=
  kernel_odd hn h3 hm hw a y h

/-- **Proposition 3.5**, even `d`: the listed vectors are the vertex vectors of a polytope of dimension `d`.

HAND PROOF. 1. The listed vectors span the space. For each polygon v^l_0 - 2cosθ v^l_1 + v^l_2 is a positive multiple of o = (0; 1), and three consecutive vertex vectors of one
polygon span the space of the vectors (y_l; h).
2. Let x be a listed vector, and let G be the sum of the forms of the valid cells that are 0 at x. Valid forms are ≥ 0 at all listed vectors, so G ≥ 0 there, and G(x) =
0. Let G(x*) = 0 for a listed vector x*. Then all valid forms that are 0 at x are 0 at x*. By Lemma 3.4 x* = λx, and λ > 0, because h > 0 at both.
3. Then x and x* have the same name. Their signs at all cells agree. A general cap is negative at a cell of the free region, and no other listed vector is, except general
caps; the holes of two general caps are not empty and disjoint. A vertex of the polygon l has only y_l different from 0, and a pair cap has y₁ and y_l. Vertices of one
polygon have different directions, and different pair caps for the same l have disjoint holes that are not empty.
4. So G is 0 at x and positive at all other listed vectors: x is a vertex. The form h is positive at all of them. So the listed points are different, and they are the
vertices of a polytope of full dimension d.

STATEMENT. The first and a part of the second sentence of the printed proposition, for even `d`: "𝒫 is a d-polytope. Its vertices are the kn+2δ+8(k-1)n+M listed points, and these
are different." `PU6.HPoly` is the vector form of this: the vectors span the space, one form is positive at all of them, and for each of them there is a form that is 0 at
it and positive at all others. The number of the points is `prop_vertices_number`. -/
theorem prop_vertices_even {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1)} (hw : AdmE n w) : PU6.HPoly (gd n w) :=
  hpoly_even hn h3 hm hw

/-- **Proposition 3.5**, odd `d`.

HAND PROOF. The proof of the even case with Lemma 3.4 for odd d. The apex a_+ gives the coordinate u, so the listed vectors span the space. In step 3 there is one more kind: the
apexes have all y_l = 0, no other listed vector has this, and a_+ and a_- have different signs of u.

STATEMENT. The same sentences of the printed proposition for odd `d`. For odd `d` a vector (y; u; h) has the coordinates `((y; h - u), 2u)`, the sign + is `false` and the sign - is
`true`. -/
theorem prop_vertices_odd {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1) × ℝ} (hw : AdmO n w) : PU6.HPoly (go n w) :=
  hpoly_odd hn h3 hm hw

/-- **Proposition 3.5**, the number of the listed vectors: `kn + 2δ + 8(k-1)n + M` with `k = m + 1`.

HAND PROOF. The names are: a polygon and one of its n vertices, that is kn = (m+1)n names; for each of the m = k - 1 other places and each of the n values of j one of the eight cap
families, that is 8mn names; the M general caps; and for odd d the two apexes. The sum is kn + 2δ + 8(k-1)n + M.

STATEMENT. The number in the printed proposition, with `k = m + 1` and `δ = 0` in the first line and `δ = 1` in the second line. Lean counts the names of the listed vectors. By
`prop_vertices_even` and `prop_vertices_odd` different names have different points. -/
theorem prop_vertices_number {n m M : ℕ} [NeZero n] : Fintype.card (Vd m n (Fin M)) = (m + 1) * n + 8 * m * n + M ∧
    Fintype.card (Vo m n (Fin M)) = (m + 1) * n + 2 + 8 * m * n + M := by
  constructor
  · rw [Fintype.card_sum, CoreG.card_Bs, Fintype.card_fin]; ring
  · rw [Fintype.card_sum, Fintype.card_sum, CoreG.card_Bs, Fintype.card_fin, Fintype.card_bool]; ring

/-! ## Section 4 -/

/-- **Theorem 4.1**, even `d`.

HAND PROOF. The first part is Proposition 3.5. For the second part let vectors X_a of a space E* of dimension d + 1 have the same faces as the listed vectors x_a. For each valid cell
s the zeros of T_s among the listed vectors are a face. So there is a form F_s on E* that is ≥ 0 at all X_a and 0 at X_a exactly if T_s(x_a) = 0. Only this is used.
1. Fix a place l ≥ 2. By Lemma 4.2 the common kernel of the forms of a cross has dimension at most 4. By Lemma 4.3 the vectors of the polygons 1 and l and of their pair
caps span a space of dimension 5. By Lemmas 4.4 and 4.5 a linear injective map g_l takes the standard vectors to positive multiples of these vectors.
2. The maps g_l can be scaled so that they agree on the vectors (y, 0, h) of the first polygon: they keep the rays of four vertex vectors, any three of which are
independent. Together they give one linear map g on ℝ^(2k+1), and F_s ∘ g is a positive multiple of T_s for each valid cell s, and g is injective (Lemma 4.6).
3. For even d the two spaces have the same dimension, so g is a bijection. Let x be a listed vector and X its partner. If T_s(x) = 0 for a valid s, then F_s(X) = 0, so
T_s is 0 at g⁻¹(X). By Lemma 3.4 g⁻¹(X) = λx. Some valid T_s is not 0 at x, and the signs of T_s(x) and F_s(X) show that λ > 0. So g takes each listed vector to a
positive multiple of its partner. The file `ShortProofs/Rigidity.lean` has this proof in Lean.

STATEMENT. Printed: "Let w_1, …, w_M be admissible vectors. Then 𝒫(w_1, …, w_M) is projectively unique." This is the case of even `d = 2(m + 1)`. `AdmE` is Definition 3.2 in the
form with kernels, `gd n w` the family of the listed vectors, and `PU6.HPU` projective uniqueness for families of vectors, as in Section 2. The general conditions of
Section 3 on `n` are the hypotheses `hn` and `h3`. Difference: the statement also contains Proposition 3.5, and the set of the general caps can be any set `κ`. -/
theorem thm_rigid_even {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) (w : κ → Sp (m + 1)) (hw : AdmE n w) :
    PU6.HPoly (gd n w) ∧ PU6.HPU (gd n w) :=
  even_poly hn h3 hm w hw

/-- **Theorem 4.1**, odd `d`.

HAND PROOF. Steps 1 and 2 of the even case give an injective linear map g on ℝ^(2k+1) with F_(t,σ) ∘ g = T_t for each valid cell (t, σ), after a scaling of the forms. The space E*
has dimension 2k + 2.
1. Take r such that (r, 1) and (r, -1) are valid (Lemma 3.3), and scale the vectors A_± of the apexes so that F_(r,-1)(A_+) = F_(r,1)(A_-) = 2. The form F_(r,-1) -
F_(r,1) is 2 and -2 at them, and its kernel is the image of g by dimension. So A_+ + A_- = g(z) with T_r(z) = 2. For valid cells F_(t,1)(A_+) = 0 and F_(t,-1)(A_+) =
T_t(z).
2. Let (y; u; h) be a linking cap and B = g(x) + βA_+ its partner. Then F_(t,1)(B) = T_t(x) and F_(t,-1)(B) = T_t(x + βz). By Definition 3.2 (iii) the valid forms with
the sign σ that are 0 at the cap have rank 2k, and they are 0 at (y; h - σu). So x is a multiple of (y; h - u) and x + βz one of (y; h + u). These lines are different,
because y and u are not 0. So β ≠ 0, because else x = 0 and B = 0. So z is in the plane of (y; 0) and o. The second linking cap gives another such plane, and the two
planes meet in the line of o, because y and y' are independent. T_r(z) = 2 gives z = 2o.
3. Extend g by a_+ ↦ A_+. Since a_- = 2o - a_+, this map takes a_- to A_-. It is a bijection, and F_s composed with it is T_s for each valid cell s. Step 3 of the even
case ends the proof. The file `ShortProofs/Rigidity.lean` has this proof in Lean.

STATEMENT. The printed theorem for odd `d = 2(m + 1) + 1`. For odd `d` a vector (y; u; h) has the coordinates `((y; h - u), 2u)`, the sign + is `false` and the sign - is `true`. The
other remarks are those of the even case. -/
theorem thm_rigid_odd {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) (w : κ → Sp (m + 1) × ℝ) (hw : AdmO n w) :
    PU6.HPoly (go n w) ∧ PU6.HPU (go n w) :=
  odd_poly hn h3 hm w hw

open PT4.Dim.Cross in
/-- **Lemma 4.2**, even `d`. `x` is the family of the vectors of a realization and `F t` the form of the cell `t`. `off n j b` is the step `+1` or `-1` at the place `j`. A space
on which all forms of the cross are 0 has dimension at most 4.

HAND PROOF. Let c be the index of the cross, with t - 3c = 16. Take the cell s₀ of the cross with the index c at all places different from 1 and l, and for each such place j the two
cells s_(j,±) with c ± 1 at the place j and c at the others. These are 2(k - 2) + 1 cells. Their forms are independent: let a linear relation between them be given. At
the vector of the vertex c of the polygon j, all forms with c or c + 1 at the place j are 0, that is, all but that of s_(j,-). So the coefficient of s_(j,-) is 0. At the
vertex c - 1 of the polygon j all forms are 0 but that of s_(j,+). So its coefficient is 0. The form of s₀ is not 0, so the last coefficient is 0. The forms are 0 on Z.
So dim Z ≤ (2k + 1) - (2k - 3) = 4.

STATEMENT. Printed: "dim Z(t₁, r) ≤ 4", where Z(t₁, r) is the common kernel of the forms of the cross in the space of a realization. Here `k = m + 1`. Differences: Lean states the
bound for each subspace `Z` on which these forms are 0, and the common kernel is the largest one; the hypothesis `H` is the property (4.1) of the forms, only at the cells
of the crosses and only at the polygon vertices and pair caps, which is all that the proof uses. `n` prime to 3 is not needed. -/
theorem lem_dim4_even {n m : ℕ} [NeZero n] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (hn : 55 ≤ n) (hd : finrank ℝ E = 2 * (m + 1) + 1) (x : Bs m n → E)
    (F : Ce (m + 1) n → Dual ℝ E) (H : ∀ t : Ce (m + 1) n, (∀ l : Fin m, FB (t 0, t l.succ)) → ∀ a, 0 ≤ F t (x a) ∧ (F t (x a) = 0 ↔ TT t (bs a) = 0))
    (l : Fin m) {t r c : ZMod n} (hs : FB (t, r)) (hc : t - 3 * c = 16) (Z : Submodule ℝ E)
    (hZ : ∀ z ∈ Z, F (crs l t r c 0) z = 0 ∧ ∀ j : Fin m, j ≠ l → ∀ b, F (crs l t r c (off n j b)) z = 0) : finrank ℝ Z ≤ 4 := by
  have hc := cross_col t c hc
  have b0 : BC (crs l t r c 0) := crs_BC hs hc fun _ => .inl rfl
  have b1 : ∀ (j : Fin m) (b : Bool), BC (crs l t r c (off n j b)) := fun j b => crs_BC hs hc (off_step j b)
  obtain ⟨Z', h', mZ⟩ := ker_dim (J := {j : Fin m // j ≠ l} × Bool) (F (crs l t r c 0)) (fun i => F (crs l t r c (off n i.1.1 i.2))) (fun j => x (.inl (j.1.1.succ, nb c j.2)))
    (x (pr l (.inl (.inl (t + 1)))))
    (fun h => by
      have h' := (on_pair hn b0 _).1 ((H _ b0 _).2.1 h)
      obtain ⟨o1, o2⟩ := small hn
      rcases h' with h' | h'
      · exact o1 (add_eq_left.1 h'.symm)
      · exact o2 (by have h'' : t = t + 1 + 1 := h'; linear_combination -h''))
    (fun j => (H _ b0 _).2.2 ((vert hn b0 j.1.1 j.1.2 j.2).2 (.inl rfl)))
    (fun i j hij => (H _ (b1 _ _) _).2.2 ((vert hn (b1 _ _) j.1.1 j.1.2 j.2).2 (off_other i.1.1 j.1.1 i.2 j.2 (ne_val hij))))
    (fun j h => off_self hn j.1.1 j.2 ((vert hn (b1 _ _) j.1.1 j.1.2 j.2).1 ((H _ (b1 _ _) _).2.1 h)))
  have hle : Z ≤ Z' := fun z hz => mZ z (hZ z hz).1 fun j => (hZ z hz).2 j.1.1 j.1.2 j.2
  have := Submodule.finrank_mono hle
  rw [card_J, hd] at h'
  have := l.pos
  omega

open PT4.Dim.Cross in
/-- **Lemma 4.2**, odd `d`. `A` is the vector of the apex at which the forms with the sign `+` are 0 and the forms with the sign `-` are positive.

HAND PROOF. The proof of the even case with one more cell: s₋, which is s₀ with the sign -. These are 2(k - 2) + 2 cells. At the apex A all forms with the sign + are 0 and the form
of s₋ is positive. So the coefficient of s₋ in a relation is 0, and the others are 0 as before. So dim Z ≤ (2k + 2) - (2k - 2) = 4.

STATEMENT. The printed lemma for odd `d`. The hypothesis `hA` is the property (4.1) for one apex. The other differences are those of the even case. -/
theorem lem_dim4_odd {n m : ℕ} [NeZero n] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (hn : 55 ≤ n) (hd : finrank ℝ E = 2 * (m + 1) + 2) (x : Bs m n → E)
    (F : Ce (m + 1) n × Bool → Dual ℝ E) (A : E)
    (H : ∀ t : Ce (m + 1) n, (∀ l : Fin m, FB (t 0, t l.succ)) → ∀ b a, 0 ≤ F (t, b) (x a) ∧ (F (t, b) (x a) = 0 ↔ TT t (bs a) = 0))
    (hA : ∀ t : Ce (m + 1) n, (∀ l : Fin m, FB (t 0, t l.succ)) → F (t, false) A = 0 ∧ 0 < F (t, true) A)
    (l : Fin m) {t r c : ZMod n} (hs : FB (t, r)) (hc : t - 3 * c = 16) (Z : Submodule ℝ E)
    (hZ : ∀ z ∈ Z, (∀ s, F (crs l t r c 0, s) z = 0) ∧ ∀ j : Fin m, j ≠ l → ∀ b s, F (crs l t r c (off n j b), s) z = 0) : finrank ℝ Z ≤ 4 := by
  have hc := cross_col t c hc
  have b0 : BC (crs l t r c 0) := crs_BC hs hc fun _ => .inl rfl
  have b1 : ∀ (j : Fin m) (b : Bool), BC (crs l t r c (off n j b)) := fun j b => crs_BC hs hc (off_step j b)
  obtain ⟨Z', h', mZ⟩ := ker_dim (J := Option ({j : Fin m // j ≠ l} × Bool)) (F (crs l t r c 0, false))
    (fun i => i.elim (F (crs l t r c 0, true)) fun i => F (crs l t r c (off n i.1.1 i.2), false)) (fun j => j.elim A fun j => x (.inl (j.1.1.succ, nb c j.2)))
    (x (pr l (.inl (.inl (t + 1)))))
    (fun h => by
      have h' := (on_pair hn b0 _).1 ((H _ b0 _ _).2.1 h)
      obtain ⟨o1, o2⟩ := small hn
      rcases h' with h' | h'
      · exact o1 (add_eq_left.1 h'.symm)
      · exact o2 (by have h'' : t = t + 1 + 1 := h'; linear_combination -h''))
    (by
      rintro (_ | j)
      · exact (hA _ b0).1
      · exact (H _ b0 _ _).2.2 ((vert hn b0 j.1.1 j.1.2 j.2).2 (.inl rfl)))
    (by
      rintro (_ | i) (_ | j) hij
      · exact absurd rfl hij
      · exact (H _ b0 _ _).2.2 ((vert hn b0 j.1.1 j.1.2 j.2).2 (.inl rfl))
      · exact (hA _ (b1 _ _)).1
      · exact (H _ (b1 _ _) _ _).2.2 ((vert hn (b1 _ _) j.1.1 j.1.2 j.2).2 (off_other i.1.1 j.1.1 i.2 j.2 (ne_val fun e => hij (congrArg some e)))))
    (by
      rintro (_ | j)
      · exact (hA _ b0).2.ne'
      · exact fun h => off_self hn j.1.1 j.2 ((vert hn (b1 _ _) j.1.1 j.1.2 j.2).1 ((H _ (b1 _ _) _ _).2.1 h)))
  have hle : Z ≤ Z' := fun z hz => mZ z ((hZ z hz).1 false) (by
    rintro (_ | j)
    · exact (hZ z hz).1 true
    · exact (hZ z hz).2 j.1.1 j.1.2 j.2 false)
  have := Submodule.finrank_mono hle
  rw [Fintype.card_option, card_J, hd] at h'
  have := l.pos
  omega

/-- **Lemma 4.3.** `x` is the family of the vectors `V_i`, `U_j`, `W_w` of one pair, `F s` the form of the rim pair `s`, and `Z s` the space of Lemma 4.2.

HAND PROOF. Write V_i, U_j, W_w for the vectors, E_t = span(V_(t-1), V_t), G_r = span(U_(r-1), U_r).
(a) On V_(t-1), V_t, V_(t+1) a form with the first index t is positive only at the last vector, and one with t + 1 only at the first one. So three consecutive V_i are
independent, and so are three consecutive U_j. No V_i is in a G_r, and no U_j is in an E_t.
(b) Let w be the cap D(i, j) and r = j ± 1. The pairs (i, r), (i+1, r) are in its rim. So W_w is in Z(i, r) ∩ ker F_(i+1,r). This space has dimension at most 3 and
contains the independent vectors V_i, U_(r-1), U_r. So W_w is in span(V_i) + G_r.
(c) Fix j and take the three caps D(i, j) of the set; their indices i differ by 5 or 10. The matrix of the values F_(i,j-1)(V_i') has the diagonal 0 and positive entries
off it, so its determinant is positive, and the three V_i are independent modulo G_(j-1). Suppose G_(j-1) ∩ G_(j+1) = 0. By (b) each W_w is a multiple of V_i plus a
vector of G_(j-1), and also a multiple of V_i plus a vector of G_(j+1). The two multiples are different, because else W_w would be a multiple of V_i, but F_(i-1,j) is 0
at W_w and positive at V_i. So all three V_i are in G_(j-1) + G_(j+1), which has dimension at most 2 modulo G_(j-1), a contradiction. So dim(G_(j-1) + G_(j+1)) = 3.
(d) So all consecutive triples of the U_j span one space 𝒰 of dimension 3. The caps D' give in the same way the space 𝒱 of the V_i.
(e) By (c) 𝒱 ∩ G_r = 0 for each r, so dim(𝒱 ∩ 𝒰) ≤ 1, and Z(t, r) = E_t ⊕ G_r. If 𝒱 + 𝒰 were direct, then (b) and the rim pair (i-1, j) of D(i, j) would put the
components of W_w in span(V_i) ∩ E_(i-1) = 0 and G_(j-1) ∩ G_j ∩ G_(j+1) = 0, so W_w = 0, a contradiction. So 𝒱 ∩ 𝒰 is a line span(o), and 𝒱 + 𝒰 has dimension 5.
(f) Two forms with the same first index are positive multiples of each other on 𝒱, and two with the same second index on 𝒰. So they have the same sign at o, and it is not
0 by (e). For 3r = t - 2 both (t, r) and (t+1, r) are rim pairs. So all signs at o are equal; choose the sign of o.
(g) Each cap has a rim pair (t, r), so W_w is in Z(t, r), which is in 𝒱 + 𝒰.

STATEMENT. The printed lemma, for vectors and forms in any real vector space of finite dimension. The conclusion has all printed clauses: the dimension 5; 𝒱 and 𝒰 of dimension 3
with all V_i and all U_j; three consecutive vectors are a basis; the intersection is the line of `o`; all `F s o` are positive for rim pairs `s`. Differences: the spaces
`Z s` are data with the two properties that Lemma 4.2 and the sentence after it give; Lean also says that 𝒱 + 𝒰 is the span of all vectors. -/
theorem lem_five {n : ℕ} [NeZero n] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (x : V4 n → E)
    (F : Cl n → Dual ℝ E) (Z : Cl n → Submodule ℝ E)
    (H : ∀ s, FB s → ∀ a, 0 ≤ F s (x a) ∧ (F s (x a) = 0 ↔ I4 s a)) (hZ : ∀ s, FB s → finrank ℝ (Z s) ≤ 4) (hx : ∀ s, FB s → ∀ a, I4 s a → x a ∈ Z s) :
    finrank ℝ (Submodule.span ℝ (Set.range x)) = 5 ∧
    ∃ (𝒱 𝒰 : Submodule ℝ E) (o : E), finrank ℝ 𝒱 = 3 ∧ finrank ℝ 𝒰 = 3 ∧ (∀ i, x (.inl (.inl i)) ∈ 𝒱) ∧ (∀ j, x (.inl (.inr j)) ∈ 𝒰) ∧
      (∀ i, LinearIndependent ℝ ![x (.inl (.inl (i - 1))), x (.inl (.inl i)), x (.inl (.inl (i + 1)))] ∧
        Submodule.span ℝ {x (.inl (.inl (i - 1))), x (.inl (.inl i)), x (.inl (.inl (i + 1)))} = 𝒱) ∧
      (∀ j, LinearIndependent ℝ ![x (.inl (.inr (j - 1))), x (.inl (.inr j)), x (.inl (.inr (j + 1)))] ∧
        Submodule.span ℝ {x (.inl (.inr (j - 1))), x (.inl (.inr j)), x (.inl (.inr (j + 1)))} = 𝒰) ∧
      o ≠ 0 ∧ 𝒱 ⊓ 𝒰 = Submodule.span ℝ {o} ∧ 𝒱 ⊔ 𝒰 = Submodule.span ℝ (Set.range x) ∧ ∀ s, FB s → 0 < F s o :=
  Short.Cap.five_short hn h3 x F Z H hZ hx

/-- **Lemma 4.4.** `V` and `U` are the vectors of the two polygons, `F t r` the form of the pair `(t, r)`, `ok t r` says that `(t, r)` is a rim pair, and `Side` has the zeros and
signs of these forms and the caps that the proof uses. The factor `F t r o` is 1 after the scaling in the paper.

HAND PROOF. On span(V) the forms F_(t,r) with a fixed t, divided by their values at o, are one form ℓ_t; on span(U) those with a fixed r are one form m_r. So F_(t,r)(Y + Z) =
F_(t,r)(o)(ℓ_t(Y) + m_r(Z)). Let 𝒮 be the space of the functions t ↦ ℓ_t(Y), and L_i(t) = ℓ_t(V_i). L_i ≥ 0, with zeros only at i and i + 1. The functions 1, L_(i-1), L_i
span 𝒮.
(a) If f in 𝒮 is not constant and f(i) = f(i+1), then f = α + βL_i with β ≠ 0, because L_(i-1)(i) = 0 < L_(i-1)(i+1).
(b) L_i(i-1) = L_i(i+2): take a cap D(i, j) and write it as Y + Z, f(t) = ℓ_t(Y), g(r) = m_r(Z). The rim gives f(i) = f(i+1) = -g(j+1) and f(i-1) = f(i+2) = -g(j). There
is a rim pair (t, j) that is not in the rim of the cap, so f is not constant. Use (a).
(c) So f(i+2) - f(i-1) = λ_i(f(i+1) - f(i)) for all f in 𝒮, with a number λ_i > 0: both sides are 0 for 1 and L_i, and L_(i-1) defines λ_i.
(d) λ_i = λ_(i-1): take a cap X(i, j) and f, g as in (b), and ε(t) = f(t+1) - f(t). The rim gives ε(i-1) + ε(i) = 0 and ε(i-2) + ε(i+1) = 0. By (c) ε(i+1) = λ_iε(i) and
ε(i-2) = -λ_(i-1)ε(i). The sum gives (λ_i - λ_(i-1))ε(i) = 0. If ε(i) = 0, then two neighbours are 0, and (c) makes all ε(t) = 0, so f would be constant, a contradiction.
(e) Let λ be the common value, κ = √(λ+1), h(0) = 0, h(1) = 1, h(j+1) = κh(j) - h(j-1). Then L_i(i+j) = L_i(i+2)h(j)h(j-1)/κ for j ≥ 1: both sides satisfy the recursion
(c) and agree for j = 0, 1, 2. So h(1), …, h(n-1) > 0 and h(n) = 0. If κ', h' is another such pair, then the numbers ω(j) = h'(j+1)h(j) - h'(j)h(j+1) satisfy ω(j) -
ω(j-1) = (κ' - κ)h(j)h'(j), ω(0) = ω(n-1) = 0, so κ' = κ. The pair κ = 2cos(θ/2), h(j) = sin(jθ/2)/sin(θ/2) has these properties. So L_i(i+j) is a positive multiple of
2sin(jθ/2)sin((j-1)θ/2) = A(j).

STATEMENT. Printed: "There are numbers ς_i > 0 with ℓ_t(V_i) = ς_i A(t - i) for all t, i. In the same way m_r(U_j) = ς'_j A(r - j) with ς'_j > 0." Differences: the forms are not
scaled, so the formula has the factor `F t r o`, which is 1 in the paper; it is stated for each pair `(t, r)` with `ok t r`, and each `t` has such a pair. The second
formula is the same theorem with `V` and `U` exchanged. The hypotheses `pU`, `pV`, `o1` to `o4` are Lemma 4.3, and `Side` has the caps D and X for both sides. Lean needs
only `n ≥ 10`. -/
theorem lem_level {n : ℕ} [NeZero n] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {V U : ZMod n → E} {F : ZMod n → ZMod n → Dual ℝ E}
    {ok : ZMod n → ZMod n → Prop} (hn : 10 ≤ n) (hd : finrank ℝ E = 5) (h : Side V U F ok) (h' : Side U V (fun r t => F t r) (fun r t => ok t r))
    (pU : ∀ j k : ZMod n, ∃ a b c : ℝ, U k = a • U (j - 1) + b • U j + c • U (j + 1))
    (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1))
    (o : E) (o1 : o ∈ Submodule.span ℝ (Set.range V)) (o2 : o ∈ Submodule.span ℝ (Set.range U)) (o3 : ∀ t r, ok t r → 0 < F t r o)
    (o4 : ∀ x : E, ∃ y ∈ Submodule.span ℝ (Set.range V), ∃ w ∈ Submodule.span ℝ (Set.range U), x = y + w) :
    ∀ i, ∃ s : ℝ, 0 < s ∧ ∀ t r, ok t r → F t r (V i) = F t r o * (s * A (t - i)) :=
  PT4.Cap.levels hn hd h h' pU pV o o1 o2 o3 o4

/-- **Lemma 4.5.** `ctr` is the vector `(0, 0, 1)`, `T s` the form of the pair `s` on `ℝ⁵`, and `g4 n a` the standard vector with the name `a`.

HAND PROOF. Let o, 𝒱, 𝒰 be as in Lemma 4.3, and scale the forms so that F_s(o) = 1. Let T take a vector of ℝ⁵ to the list of its values T_s for all rim pairs s, and let F take a
vector of 𝒱 + 𝒰 to the list of its values F_s.
1. T is injective: a vector at which all T_s are 0 is a multiple of the caps D(0, 0) and D(5, 0) by Lemma 3.1, so it is 0.
2. By Lemma 4.4 T has at (0, 0, 1) and at the standard vectors of the two polygons the same lists as F at o and at positive multiples of the V_i and U_j. These standard
vectors span ℝ⁵. So the image of T is in the image of F. Both spaces have dimension 5, so the images are equal and F is injective. Put g = F⁻¹T.
3. Let w be a cap. The forms of its rim are 0 at W_w, so by Lemma 3.1 g⁻¹(W_w) is a multiple of w. A rim pair that is not in the rim of w has positive values at both, so
the factor is positive.

STATEMENT. The printed lemma. `g` is an injective linear map from ℝ⁵ whose image is the span of all vectors, that is 𝒱 + 𝒰 by Lemma 4.3; so it is a bijection onto 𝒱 + 𝒰.
Differences: the forms are not scaled, so the formula has the factor `F s o`; with `F s o = 1` it is the printed one. The vector `o` is a part of the conclusion. The
hypotheses are those of Lemma 4.3. -/
theorem lem_standard {n : ℕ} [NeZero n] (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (x : V4 n → E)
    (F : Cl n → Dual ℝ E) (Z : Cl n → Submodule ℝ E)
    (H : ∀ s, FB s → ∀ a, 0 ≤ F s (x a) ∧ (F s (x a) = 0 ↔ I4 s a)) (hZ : ∀ s, FB s → finrank ℝ (Z s) ≤ 4) (hx : ∀ s, FB s → ∀ a, I4 s a → x a ∈ Z s) :
    ∃ (o : E) (g : E5 →ₗ[ℝ] E), Function.Injective g ∧ LinearMap.range g = Submodule.span ℝ (Set.range x) ∧ g ctr = o ∧
      (∀ s, FB s → 0 < F s o ∧ ∀ y, F s (g y) = F s o * T s y) ∧ ∀ a, ∃ c : ℝ, 0 < c ∧ x a = c • g (g4 n a) :=
  Short.Cap.standard_short hn h3 x F Z H hZ hx

section
open Short.Box Short.Rays Short.Adm Short.Fam
open Short.Glue (glueMap)

/-- **Lemma 4.6**, the maps `g_l` exist, even `d`: they take the standard vectors to positive multiples of the vectors of the realization, and they agree on the vectors `(y, 0, h)`.

HAND PROOF. For each place l ≥ 2 the family of the vectors of the polygons 1 and l and of their pair caps, with the forms of the valid cells, satisfies the hypotheses of Lemma 4.5;
the spaces Z are the common kernels of the crosses, by Lemmas 3.3 and 4.2. So there is a linear injective map g_l that takes the standard vectors to positive multiples of
the X_a. Let v₀, v₁, v₂, v₃ be four consecutive vertex vectors of the first polygon. Any three of them are a basis of the space of the vectors (y, 0, h). The map g_l
takes each of them to a positive multiple of the same vector as g_2. Since v₃ is a combination of v₀, v₁, v₂ with three coefficients different from 0, the four factors of
g_l relative to g_2 are equal. So g_l is a positive multiple of g_2 on this space. Divide g_l by this number.

STATEMENT. The text between Lemmas 4.5 and 4.6: "We replace g_l by a positive multiple, so that g_l = g_2 on this space for all l." The theorem shows that the hypotheses `hg` and
`hc` of `lem_glue_even` can be satisfied. `X` and `F` are the vectors of a realization and the forms of the valid cells with the property (4.1). `pr l a` is the name of
the vector `a` of the pair `(1, l + 2)`. -/
theorem lem_glue_maps_even {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1)} (hw : AdmE n w)
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (hd : finrank ℝ E = 2 * (m + 1) + 1) (X : Vd m n κ → E) (F : Ce (m + 1) n → Dual ℝ E)
    (hF : ∀ t, Vl w t → ∀ a, 0 ≤ F t (X a) ∧ (F t (X a) = 0 ↔ TT t (gd n w a) = 0)) :
    ∃ g : Fin m → E5 →ₗ[ℝ] E, (∀ l a, ∃ c : ℝ, 0 < c ∧ g l (g4 n a) = c • X (.inl (pr l a))) ∧ ∀ l l' (y : E5), y 2 = 0 → y 3 = 0 → g l y = g l' y :=
  Short.Glue.maps_even hn h3 hm hw hd X F hF

/-- **Lemma 4.6**, the maps `g_l` exist, odd `d`.

HAND PROOF. The proof of the even case. The crosses have cells with both signs, and Lemma 4.2 for odd d gives the bound 4 in the space of dimension 2k + 2.

STATEMENT. The same text for odd `d`. For odd `d` a vector (y; u; h) has the coordinates `((y; h - u), 2u)`, the sign + is `false` and the sign - is `true`. -/
theorem lem_glue_maps_odd {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1) × ℝ} (hw : AdmO n w)
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (hd : finrank ℝ E = 2 * (m + 1) + 2) (X : Vo m n κ → E) (F : Ce (m + 1) n × Bool → Dual ℝ E)
    (hF : ∀ s, Vlo w s → ∀ a, 0 ≤ F s (X a) ∧ (F s (X a) = 0 ↔ TO s (go n w a) = 0)) :
    ∃ g : Fin m → E5 →ₗ[ℝ] E, (∀ l a, ∃ c : ℝ, 0 < c ∧ g l (g4 n a) = c • X (.inl (.inr (pr l a)))) ∧ ∀ l l' (y : E5), y 2 = 0 → y 3 = 0 → g l y = g l' y :=
  Short.Glue.maps_odd hn h3 hm hw hd X F hF

/-- **Lemma 4.6**, even `d`: (a), (b), and `g` is injective. `X` is the family of the vectors of a realization, `F t` the form of the cell `t`, and `glueMap hm g` the map `g` of the paper.

HAND PROOF. The map is g(y₁, …, y_k; h) = g_2(y₁, 0, h) + Σ_(l≥2) g_l(0, y_l, 0). Since the g_l agree on the vectors (y, 0, h), g is g_l on the space of the places 1 and l.
(a) Let t be a valid cell. The forms F_t ∘ g and T_t are both 0 at the 2k independent vectors v^l_(t_l - 1), v^l_(t_l) of ℝ^(2k+1), and T_t ≠ 0. So F_t ∘ g = μT_t for a
number μ. Both forms are positive at the vertex t₁ + 1 of the first polygon, so μ > 0.
(b) Let all valid forms be 0 at x. By Lemma 3.4 x is a multiple of the vertex vector 0 of the first polygon and of the vertex vector 1. These are independent, so x = 0.
Let g(x) = 0. By (a) all valid T_t are 0 at x, so x = 0 by (b). So g is injective.

STATEMENT. The printed lemma for even `d`: "(a) For each valid cell (t,σ) there is a number μ > 0 with F_(t,σ) ∘ g = μ T_t. (b) If x ∈ 𝓔 and T_s(x) = 0 for all valid cells s, then x
= 0. In particular, g is injective." The three parts of the conclusion are (a), (b) and the last sentence. Difference: Lean has each family of vectors and forms with the
property (4.1), and any maps `g l` with the two properties that `lem_glue_maps_even` gives. -/
theorem lem_glue_even {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1)} (hw : AdmE n w)
    {E : Type} [AddCommGroup E] [Module ℝ E] (X : Vd m n κ → E) (F : Ce (m + 1) n → Dual ℝ E)
    (hF : ∀ t, Vl w t → ∀ a, 0 ≤ F t (X a) ∧ (F t (X a) = 0 ↔ TT t (gd n w a) = 0))
    (g : Fin m → E5 →ₗ[ℝ] E) (hg : ∀ l a, ∃ c : ℝ, 0 < c ∧ g l (g4 n a) = c • X (.inl (pr l a)))
    (hc : ∀ l l' (y : E5), y 2 = 0 → y 3 = 0 → g l y = g l' y) :
    (∀ t, Vl w t → ∃ μ : ℝ, 0 < μ ∧ (F t).comp (glueMap hm g) = μ • TT t) ∧
    (∀ x : Sp (m + 1), (∀ t : Ce (m + 1) n, Vl w t → TT t x = 0) → x = 0) ∧
    Function.Injective (glueMap hm g) :=
  Short.Glue.glue_even_paper hn h3 hm hw X F hF g hg hc

/-- **Lemma 4.6**, odd `d`.

HAND PROOF. The proof of the even case. In (a) the form F_(t,σ) ∘ g is a form on ℝ^(2k+1), where there is no u, so for both signs it is a positive multiple of T_t. (b) is Lemma 3.4
for odd d. For the last sentence let g(y; h) = 0. By (a) T_t(y; h) = 0 for each valid (t, σ), so all valid forms are 0 at (y; 0; h), and (y; h) = 0 by (b).

STATEMENT. The printed lemma for odd `d`. For odd `d` a vector (y; u; h) has the coordinates `((y; h - u), 2u)`, the sign + is `false` and the sign - is `true`. The other
differences are those of the even case. -/
theorem lem_glue_odd {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1) × ℝ} (hw : AdmO n w)
    {E : Type} [AddCommGroup E] [Module ℝ E] (X : Vo m n κ → E) (F : Ce (m + 1) n × Bool → Dual ℝ E)
    (hF : ∀ s, Vlo w s → ∀ a, 0 ≤ F s (X a) ∧ (F s (X a) = 0 ↔ TO s (go n w a) = 0))
    (g : Fin m → E5 →ₗ[ℝ] E) (hg : ∀ l a, ∃ c : ℝ, 0 < c ∧ g l (g4 n a) = c • X (.inl (.inr (pr l a))))
    (hc : ∀ l l' (y : E5), y 2 = 0 → y 3 = 0 → g l y = g l' y) :
    (∀ t σ, Vlo w (t, σ) → ∃ μ : ℝ, 0 < μ ∧ (F (t, σ)).comp (glueMap hm g) = μ • TT t) ∧
    (∀ x : Sp (m + 1) × ℝ, (∀ s : Ce (m + 1) n × Bool, Vlo w s → TO s x = 0) → x = 0) ∧
    Function.Injective (glueMap hm g) :=
  Short.Glue.glue_odd_paper hn h3 hm hw X F hF g hg hc

end

/-! ## Section 5 -/

/-- **Lemma 5.1.** `pt R c e l b` is the point `p_(l,±)` with the offsets `e`, `InBox R c t` says that `t` is in the box `Q(c)`, and `dt` is the scalar product with `a_(t_i)`.

HAND PROOF. Put ρ = Rθ, η = 1/(100k), X_m = (t_m - c_m)/R, C(x) = 4sin²(ρx/2)/ρ² and S(x) = sin(ρx)/ρ. In each plane use the direction a_(c_m) and its rotation by a right angle. With
λ = -T_c(w) and suitable multiples α_m, β_m of the components of y_m,
    a_(t_m)·y_m = (2α_m/ρ²)cos(ρX_m) - β_m S(X_m),   T_t(w) = Σ C(X_m)α_m + Σ S(X_m)β_m - λ.
1. The 2k equations at the points p_(m,±) are α_m ± β_m = λ - E·α - F·β, where the vectors E, F are small: |E|₁ ≤ 2.1η and |F|₁ ≤ 0.012, by Taylor bounds and |S| ≤ √C ≤
|x|. Half sums and half differences give μ ≤ 2.1η(|λ| + μ) + 0.012μ for the largest μ of the numbers |α_m - λ|, |β_m|. So μ ≤ |λ|/(40k).
2. If λ = 0, then w = 0. So λ is injective on the common kernel of the 2k forms in the space of dimension 2k + 1. So the kernel is a line, the forms are independent, and
there is exactly one w in it with λ = 1. A vector of the kernel with T_c < 0 is a positive multiple of it.
3. Let λ = 1 and D = Σ C(X_m). Then |T_t(w) + 1 - D| ≤ μ(k + 2D) ≤ (1 + 2D)/40. Outside the box some |X_m| ≥ 3/2, so D > 2 and T_t(w) > 0: this is (a). If all |X_m| ≤ η,
then D ≤ kη² < 1/2 and T_t(w) < 0: this is (c).
4. In the box |ρX_m| ≤ 3ρ/2 ≤ 0.15. So a_(t_m)·y_m ≥ 1.95cos(0.15)/ρ² - (3/2)/40 > 1: this is (b). For t = c, h = Σ a_(c_m)·y_m - 1 > 0: this is (d).

STATEMENT. The printed lemma, with the vector `w` of the ray with `T_c(w) = -1`. The clauses are, in this order: the 2k forms are independent; there is such a `w`; each common zero
is a multiple of it, and each one with `T_c < 0` a positive multiple ("exactly one ray"); (a), (b), (c), (d). A cell is `c` plus an integer vector modulo `n`.
Differences: Lean allows `k = 1`, and it does not need that `n` is prime to 3. -/
theorem lem_box4 {k n R : ℕ} [NeZero n] (hk : 1 ≤ k) (hR : 1 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * k)) (c : Ce k n) (e : Of k)
    (he : ∀ l b i, |(e l b i : ℝ)| ≤ 1 / (100 * k) * R) :
    LinearIndependent ℝ (fun p : Fin k × Bool => TT (Short.Box.pt R c e p.1 p.2)) ∧
    ∃ w : Sp k, TT c w = -1 ∧ (∀ l b, TT (Short.Box.pt R c e l b) w = 0) ∧
      (∀ x : Sp k, (∀ l b, TT (Short.Box.pt R c e l b) x = 0) → ∃ r : ℝ, x = r • w) ∧
      (∀ x : Sp k, (∀ l b, TT (Short.Box.pt R c e l b) x = 0) → TT c x < 0 → ∃ r : ℝ, 0 < r ∧ x = r • w) ∧
      (∀ t : Ce k n, ¬ Short.Box.InBox R c t → 0 < TT t w) ∧
      (∀ t : Ce k n, Short.Box.InBox R c t → ∀ i, 0 < dt (t i) (w.1 i)) ∧
      (∀ a : Fin k → ℤ, (∀ i, |(a i : ℝ)| ≤ 1 / (100 * k) * R) → TT (fun i => c i + (a i : ZMod n)) w < 0) ∧
      0 < w.2 :=
  Short.Box.box_lemma_paper hk hR hr c e he

section
open Short.Box Short.Rays Short.Adm Short.Fam
open Short.Glue (glueMap)

/-- **Lemma 5.2.** `ptO R c e e'` gives the `d` signed cells, and `capRay R c e` is the ray of Lemma 5.1.

HAND PROOF. We have T_(t,1)(y; u; h) = T_t(y; h - u) and T_(t,-1)(y; u; h) = T_t(y; h - u) + 2u.
1. The conditions at the 2k points and at c say that (y; h - u) is on the ray of Lemma 5.1. Scale it to the vector w₀ with T_c(w₀) = -1. The last condition says 2u =
-T_(p')(w₀), and this is positive by Lemma 5.1 (c). So w is determined, and u > 0. A common zero of all d forms has (y; h - u) = rw₀ and 2u = -rT_(p')(w₀), so it is rw,
and r > 0 if T_(c,1) < 0 at it.
2. The forms are independent: evaluate a relation at y = 0, h - u = 0, 2u = 1. Only the form of (p', -1) is not 0 there. So its coefficient is 0, and the others are 0 by
Lemma 5.1.
3. T_(t,σ)(w) ≥ T_t(w₀) for both signs, because u > 0. So T_(t,σ)(w) ≤ 0 gives T_t(w₀) ≤ 0, and t is in the box by Lemma 5.1 (a).
4. h = h(w₀) + u > 0 by Lemma 5.1 (d), and y is the y of w₀.

STATEMENT. The printed lemma. The clauses are: the `d = 2k + 1` forms are independent; there is `w` with `T_(c,1)(w) = -1` at which they are 0; "exactly one ray" as in Lemma 5.1;
each cell with a value ≤ 0 is over the box; `2u > 0`; `2h > 0`; y is a positive multiple of the y of Lemma 5.1. For odd `d` a vector (y; u; h) has the coordinates `((y; h
- u), 2u)`, the sign + is `false` and the sign - is `true`. So `w.2` is 2u and `2 * w.1.2 + w.2` is 2h. Differences: Lean also states u > 0, which is in the printed
proof, and it allows `k = 1`. -/
theorem lem_box5 {n k R : ℕ} [NeZero n] (hk : 1 ≤ k) (hR : 1 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * k)) (c : Ce k n) (e : Of k)
    (he : ∀ l b i, |(e l b i : ℝ)| ≤ 1 / (100 * k) * R) (e' : Fin k → ℤ) (he' : ∀ i, |(e' i : ℝ)| ≤ 1 / (100 * k) * R) :
    LinearIndependent ℝ (fun o : Option (Fin k × Bool) => TO (ptO R c e e' o)) ∧
    ∃ w : Sp k × ℝ, TO (c, false) w = -1 ∧ (∀ o, TO (ptO R c e e' o) w = 0) ∧
      (∀ x : Sp k × ℝ, (∀ o, TO (ptO R c e e' o) x = 0) → ∃ r : ℝ, x = r • w) ∧
      (∀ x : Sp k × ℝ, (∀ o, TO (ptO R c e e' o) x = 0) → TO (c, false) x < 0 → ∃ r : ℝ, 0 < r ∧ x = r • w) ∧
      (∀ s : Ce k n × Bool, TO s w ≤ 0 → InBox R c s.1) ∧
      0 < w.2 ∧ 0 < 2 * w.1.2 + w.2 ∧
      ∀ w0 : Sp k, w0 ∈ capRay R c e → ∃ r : ℝ, 0 < r ∧ w.1.1 = r • w0.1 :=
  Short.Box.box_odd_paper hk hR hr c e he e' he'

end

open PT4.Dim.DLk in
/-- **Lemma 5.3.** `Short.Link.cap c` is the vector `b_c`, `V n j` is `1 - cos(jθ)`, and `cu c m a` is the cell `c + a e_m`.

HAND PROOF. Let B₀(j) = 1 - cos(jθ).
1. a_(t_m)·a_(c_m) = 1 - B₀(t_m - c_m). Insert this in the forms: T_(t,1)(b_c) = Σ B₀(t_m - c_m) - B₀(2) and T_(t,-1)(b_c) = Σ B₀(t_m - c_m) - B₀(1). B₀ increases
strictly with the distance from 0 modulo n, and 0 < B₀(1) < B₀(2) < 1. So u > 0 and h > 0, both forms are negative at t = c, a value ≤ 0 needs |t_m - c_m| ≤ 2 for all m,
and the forms are 0 at (c ± 2e_m, 1) and (c ± e_m, -1).
2. Let x_m, z_m be the coordinates of y_m in the direction of a_(c_m) and of its rotation by a right angle. For t = c ± je_m, j = 1, 2, T_t = T_c + B₀(j)x_m ∓ sin(jθ)z_m.
On the space T_c = 0, where h = Σ x_m, each pair of forms determines x_m and z_m. So the 2k forms have rank 2k for each j.
3. The forms of the cells (c ± 2e_m, 1) are independent by 2. They are 0 at a_+, and the form of (c + e₁, -1) has the value 2 there. So these d forms are independent.
4. Let c ≠ c'. At some place the unit vectors a_(c_m) and a_(c'_m) are different, and they are not opposite, because n is odd. So they are independent, and so are the two
vectors y.

STATEMENT. The printed lemma, in the printed order: 2u > 0, 2h > 0, the two formulas (5.4), the hole contains (c, ±1), the bound 2, the two families of 2k independent forms ("rank
2k"), the zeros of the forms at b_c, the d independent forms, and the independence of the vectors y for c ≠ c'. For odd `d` a vector (y; u; h) has the coordinates `((y; h
- u), 2u)`, the sign + is `false` and the sign - is `true`. Differences: Lean names the d cells, and it allows `k = 1`. -/
theorem lem_link {k n : ℕ} [NeZero n] (hk : 1 ≤ k) (hn : 55 ≤ n) (ho : Odd n) :
    (∀ c : Ce k n,
      0 < (Short.Link.cap c).2 ∧ 0 < 2 * (Short.Link.cap c).1.2 + (Short.Link.cap c).2 ∧
      (∀ t : Ce k n, TO (t, false) (Short.Link.cap c) = ∑ m, V n (t m - c m).valMinAbs - V n 2 ∧
        TO (t, true) (Short.Link.cap c) = ∑ m, V n (t m - c m).valMinAbs - V n 1) ∧
      (∀ s : Bool, TO (c, s) (Short.Link.cap c) < 0) ∧
      (∀ (t : Ce k n) (s : Bool), TO (t, s) (Short.Link.cap c) ≤ 0 → ∀ m, |(t m - c m).valMinAbs| ≤ 2) ∧
      LinearIndependent ℝ (fun p : Fin k × Bool => TT (cu c p.1 (if p.2 then 2 else -2))) ∧
      LinearIndependent ℝ (fun p : Fin k × Bool => TT (cu c p.1 (if p.2 then 1 else -1))) ∧
      (∀ (m : Fin k) (b : Bool), TO (cu c m (if b then 2 else -2), false) (Short.Link.cap c) = 0 ∧ TO (cu c m (if b then 1 else -1), true) (Short.Link.cap c) = 0) ∧
      LinearIndependent ℝ (fun p : Option (Fin k × Bool) =>
        p.elim (TO (cu c ⟨0, hk⟩ 1, true)) fun p => TO (cu c p.1 (if p.2 then 2 else -2), false))) ∧
    ∀ c c' : Ce k n, c ≠ c' → ∀ r s : ℝ, r • (Short.Link.cap c).1.1 = s • (Short.Link.cap c').1.1 → r = 0 ∧ s = 0 :=
  Short.Link.linking_caps_paper hk hn ho

section
open Short.Box Short.Rays Short.Adm Short.Fam
open Short.Glue (glueMap)

/-- **Lemma 5.4**, even `d = 2k`. `Ch k R` is the set of the choices, `qb k R` the number `q̄`, `capRay R c e` the ray of the choice `e`, and `Cd d` the number `C_d`.

HAND PROOF. 1. An integer has absolute value at most ηR exactly if it has absolute value at most q̄ = ⌊ηR⌋. So there are 2q̄ + 1 such integers, and a choice of 2k vectors with k
entries has (2q̄+1)^(k·2k) possibilities. Each choice gives one ray by Lemma 5.1. Since 2q̄ < n, different choices give different tuples of cells.
2. Few cells on one ray. Let w be on the ray of the cells s_1, …, s_d, and let s be a cell over the box with T_s(w) = 0. Let ξ = e^(iθ). The matrix of the rows (1,
ξ^(t_1), ξ^(-t_1), …, ξ^(t_k), ξ^(-t_k)) of s_1, …, s_d, s has a vector different from 0 in its kernel, so its determinant is 0. It is a sum of (d+1)! < n terms ±ξ^e.
Since n is prime, the only integer relations between the powers of ξ are the multiples of the sum of all of them. So the terms with equal exponent e cancel.
3. Let D₀ = {0}, and let D_(i+1) be D_i with all ±(±x + E' - E''), where x is in D_i and E', E'' are exponents that belong to s_1, …, s_d. Let Λ_i be the set of the
places m with t_m in D_i. For some i ≤ k, Λ_i = Λ_(i+1). Let Γ be the set of the other places. A term whose last row meets a place of Γ never has the same exponent as one
where it does not, because else this place would be in Λ_(i+1). So the terms of Γ have the sum 0. This sum is a multiple, not 0, of Σ_(m in Γ) a_(t_m)·y_m, and each
summand is positive by Lemma 5.1 (b). So Γ is empty, and all t_m are in D_k, a set that depends only on s_1, …, s_d and has at most (5((d+1)!)²)^k elements.
4. So at most C_d choices give the ray of w, where C_d is this number to the power kd. So there are at least (2q̄+1)^(kd)/C_d rays.

STATEMENT. The printed lemma for even `d = 2k`: "The (2q̄+1)^(kd) choices […] give at least (2q̄+1)^(kd)/C_d different rays. The number C_d depends only on d." The three clauses are
the number of the choices, "each choice gives a ray", and the bound, as an inequality of real numbers. `Cd d` is an explicit function of `d`. Difference: the printed
proof has a larger C_d, because it counts the cells with their signs. Lean allows `k = 1`. -/
theorem lem_rays_even {n k R : ℕ} [Fact n.Prime] (hk : 1 ≤ k) (hn : (2 * k + 1).factorial < n) (hR : 1 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * k)) (c : Ce k n) :
    (Ch k R).ncard = (2 * qb k R + 1) ^ (k * (2 * k)) ∧
    (∀ e ∈ Ch k R, ∃ w, capRay R c e = {x | ∃ r : ℝ, 0 < r ∧ x = r • w}) ∧
    ((2 * qb k R + 1 : ℕ) : ℝ) ^ (k * (2 * k)) / Cd (2 * k) ≤ (((fun e => capRay R c e) '' Ch k R).ncard : ℝ) :=
  Short.Rays.rays_even_paper hk hn hR hr c

/-- **Lemma 5.4**, odd `d = 2k + 1`.

HAND PROOF. The proof of the even case, with d = 2k + 1 vectors in a choice: the 2k vectors a_(m,±) and a'. The rows of the matrix have one more entry, the sign σ of the cell, which
belongs to no place. The rays are those of Lemma 5.2; the numbers a_(t_m)·y_m are positive, because y is a positive multiple of the y of Lemma 5.1. The sign of each of
the d cells is given.

STATEMENT. The printed lemma for odd `d = 2k + 1`. A choice is a pair of the offsets of the 2k points and of the offset `a'` of p'. The other remarks are those of the even case. -/
theorem lem_rays_odd {n k R : ℕ} [Fact n.Prime] (hk : 1 ≤ k) (hn : (2 * k + 2).factorial < n) (hR : 1 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * k)) (c : Ce k n) :
    (ChO k R).ncard = (2 * qb k R + 1) ^ (k * (2 * k + 1)) ∧
    (∀ e ∈ ChO k R, ∃ w, capRayO R c e.1 e.2 = {x | ∃ r : ℝ, 0 < r ∧ x = r • w}) ∧
    ((2 * qb k R + 1 : ℕ) : ℝ) ^ (k * (2 * k + 1)) / Cd (2 * k + 1) ≤ (((fun e : Of k × (Fin k → ℤ) => capRayO R c e.1 e.2) '' ChO k R).ncard : ℝ) :=
  Short.Rays.rays_odd_paper hk hn hR hr c

/-- **Lemma 5.5**, even `d = 2k`, `k = m + 1`. `AdmPE` is Definition 3.2 as it is printed, and `AdmE` its kernel form.

HAND PROOF. Let L = ⌊n/16⌋ and j₀ = (n+1)/2 (the integer part for even n).
1. The boxes. Divide {0, …, L-1} into ⌊L/(3R)⌋ blocks of length 3R and take the number ⌊3R/2⌋ in a block as a centre; add j₀ at the first place. An integer a with |a| <
3R/2 satisfies 0 ≤ ⌊3R/2⌋ + a < 3R. So the box of such a centre is in Ω₀, and different centres have disjoint boxes. There are ⌊L/(3R)⌋^k of them.
2. Ω₀ is in the free region: for t in Ω₀ and l ≥ 2 the class t₁ - 3t_l is between j₀ - 3(L-1) ≥ 52 and j₀ + L - 1 ≤ n - 5, because n ≥ 200.
3. The vectors have h > 0. By Lemma 5.1 the hole of each vector contains its centre and is in its box. So the holes are not empty, are in the free region and are
disjoint. This is (i) of Definition 3.2.
4. By Lemma 5.1 there are d cells with independent forms that are 0 at the vector, and they are in its box. They are not in its hole, because the forms are 0 there, not
in the hole of another vector, because the boxes are disjoint, and in no hole of a pair cap, because they are in the free region. So they are valid. This is (ii).

STATEMENT. The printed lemma for even `d`. "These boxes" are the boxes with the centres `c i`; the injective map `σ` is the choice of `M` of them, and it exists exactly if `M ≤
⌊L/(3R)⌋^k`. The conclusion is Definition 3.2 in the printed form (`AdmPE`) and in the form with kernels (`AdmE`). Differences: the paper fixes the boxes, and Lean says
that such boxes exist and proves the lemma for each choice from them; the paper has `n` prime, and Lean needs only `n ≥ 200`. -/
theorem lem_families_even {n m : ℕ} [NeZero n] (hn : 200 ≤ n) {R : ℕ} (hR : 1 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * ((m + 1 : ℕ) : ℝ))) :
    ∃ c : Fin ((n / 16 / (3 * R)) ^ (m + 1)) → Ce (m + 1) n,
      (∀ i t, InBox R (c i) t → Om0 t) ∧ (∀ i j t, InBox R (c i) t → InBox R (c j) t → i = j) ∧
      ∀ (M : ℕ) (σ : Fin M → Fin ((n / 16 / (3 * R)) ^ (m + 1))), Function.Injective σ → ∀ w : Fin M → Sp (m + 1),
        (∀ i, ∃ e ∈ Ch (m + 1) R, w i ∈ capRay R (c (σ i)) e) → AdmPE n w ∧ AdmE n w :=
  Short.Fam.families_even_paper hn hR hr

/-- **Lemma 5.5**, odd `d = 2k + 1`. The first two boxes get their linking caps `Short.Link.cap`.

HAND PROOF. Steps 1 and 2 are those of the even case. In 3 and 4 use Lemma 5.2 for the vectors in the boxes from the third one on, and Lemma 5.3 for the two linking caps: a cell with
a value ≤ 0 at b_c has |t_m - c_m| ≤ 2 < 3R/2, because R ≥ 2, so it is over the box. This gives (i) and (ii) of Definition 3.2. For (iii) take the two linking caps. They
have u > 0, and their vectors y are independent, because the centres are different. For each sign the 2k cells of Lemma 5.3 are valid as in step 4, and their forms T_t
have rank 2k. The rank is not larger, because these forms are 0 at (y; h - σu) ≠ 0.

STATEMENT. The printed lemma for odd `d`, with the hypotheses R ≥ 2 and M ≥ 2 as printed. The first two boxes have the numbers 0 and 1. Differences: `n` is odd in the place of
prime; the others are those of the even case. -/
theorem lem_families_odd {n m : ℕ} [NeZero n] (hn : 200 ≤ n) (ho : Odd n) {R : ℕ} (hR : 2 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * ((m + 1 : ℕ) : ℝ))) :
    ∃ c : Fin ((n / 16 / (3 * R)) ^ (m + 1)) → Ce (m + 1) n,
      (∀ i t, InBox R (c i) t → Om0 t) ∧ (∀ i j t, InBox R (c i) t → InBox R (c j) t → i = j) ∧
      ∀ (M : ℕ) (hM : 2 ≤ M) (σ : Fin M → Fin ((n / 16 / (3 * R)) ^ (m + 1))), Function.Injective σ → ∀ w : Fin M → Sp (m + 1) × ℝ,
        w ⟨0, by omega⟩ = Short.Link.cap (c (σ ⟨0, by omega⟩)) → w ⟨1, by omega⟩ = Short.Link.cap (c (σ ⟨1, by omega⟩)) →
        (∀ i : Fin M, 2 ≤ (i : ℕ) → ∃ e ∈ ChO (m + 1) R, w i ∈ capRayO R (c (σ i)) e.1 e.2) → AdmPO n w ∧ AdmO n w :=
  Short.Fam.families_odd_paper hn ho hR hr

end

end

end CountingPolytopes
