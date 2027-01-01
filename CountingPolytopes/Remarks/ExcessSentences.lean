/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.VertexSum
public import CountingPolytopes.AllVertexNumbers
public import Library.Caps.CountCore

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 7 of "Projective uniqueness and the number of convex polytopes", "The excess": vertex sums and pyramids

SOURCE. The printed sentences "Vertex sums of at most seven of these polytopes and pyramids give each excess from 0 to 83 in each dimension d≥49." and "The polytopes in [Adiprasito and Ziegler, Theorem II] for the dimension 69 have the excesses 83,95,107,….
Their vertex sums with a polytope of excess at most 11 and dimension at most 7 have each excess from 83 on in a dimension at most 76."

=== HAND PROOF
The hand proof of each theorem is in the comment before it. In short: the twelve printed polytopes have the excesses 1 to 12 in dimensions at most 7; in a vertex sum the dimensions and the excesses add, and the vertex sum of projectively unique polytopes is projectively
unique (`VertexSum.vertex_sum`); a pyramid keeps the excess. For the first sentence use 83 = 6·12 + 11 and 7·7 = 49. For the second one write the excess as 83 + 12 j + f with f ≤ 11 and use 69 + 7 = 76.

=== FIDELITY
`excess_0_to_83_by_vertex_sums` is the first sentence, `family_exists` and `excess_from_83` are the other two. The comment before each theorem lists the differences. The main ones: the words that name the 69-dimensional polytopes as those of Adiprasito and Ziegler are
a citation, and Lean does not state them: `family_exists` gives polytopes with these excesses, and `excess_from_83` holds for each family of projectively unique 69-polytopes with these excesses. No published theorem is assumed.
Reader verdicts:
- `CountingPolytopes.ExcessSentences.excess_0_to_83_by_vertex_sums`: SAME, Section 7, at most seven of these polytopes, vertex sums and pyramids: Each excess 0 to 83 in each dimension d >= 49, with the printed pairs and with the number of the summands.
- `CountingPolytopes.ExcessSentences.family_exists`: SAME, Section 7, the 69-dimensional polytopes, read as existence: For each j a projectively unique 69-polytope with the excess 83+12j. It does not identify them as the polytopes of the cited theorem.
- `CountingPolytopes.ExcessSentences.excess_from_83`: SAME, Section 7, the vertex sums of these polytopes: Each excess from 83 on in a dimension at most 76, for every choice of the two vertices and every vertex sum; the 69-dimensional family is a premise, and `family_exists` gives one.
A separate reader read the Lean statements and their definitions alone, without the proofs, and then compared them with the printed text.
The other theorems of this file are steps of these proofs.
-/

open Module
open PU6 (HPoly HPU IsPolytope ProjectivelyUnique)
open CountingPolytopes.SimplexExcess (HasExcess product second)
open CountingPolytopes.VertexSum (IsVertexSum vertex_sum)

namespace CountingPolytopes.ExcessSentences

/-- `v` lists the vertices of a projectively unique polytope in `ℝ^d` whose vertex vectors `(1, v i)` are, after an invertible linear map and
positive factors, the vectors `x`. -/
def Realizes {ι E I : Type} [AddCommGroup E] [Module ℝ E] {d : ℕ} (x : ι → E) (v : I → Fin d → ℝ) : Prop :=
  IsPolytope v ∧ ProjectivelyUnique v ∧ ∃ (σ : I ≃ ι) (Θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] E) (t : I → ℝ), ∀ i, 0 < t i ∧ x (σ i) = t i • Θ (1, v i)

/-- "these polytopes": the products of simplices for the nine printed pairs `(a,b)` and the polytopes of the second construction for the three
printed pairs. -/
def Listed {I : Type} {d : ℕ} (v : I → Fin d → ℝ) : Prop :=
  (∃ p ∈ [(1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (2, 4), (3, 3), (2, 5), (3, 4)], Realizes (product p.1 p.2) v) ∨
  (∃ p ∈ [(2, 3), (2, 4), (3, 4)], Realizes (second p.1 p.2) v)

/-- `Sums m d I u`: `u` lists the vertices of a polytope in `ℝ^d` obtained by `m` successive vertex sums with listed polytopes, starting from the
point (the polytope of dimension 0). -/
inductive Sums : ℕ → (d : ℕ) → (I : Type) → (I → Fin d → ℝ) → Prop
  | point (v : Unit → Fin 0 → ℝ) : Sums 0 0 Unit v
  | add {m d e : ℕ} {I J : Type} {v : I → Fin d → ℝ} {w : J → Fin e → ℝ} {i0 : I} {j0 : J} {A : (Fin d → ℝ) →ᵃ[ℝ] (Fin (d + e) → ℝ)}
      {B : (Fin e → ℝ) →ᵃ[ℝ] (Fin (d + e) → ℝ)} {u : I ⊕ {j // j ≠ j0} → Fin (d + e) → ℝ} :
      Sums m d I v → Listed w → IsVertexSum v w i0 j0 A B u → Sums (m + 1) (d + e) (I ⊕ {j // j ≠ j0}) u

/-- `Pyramids v n J w`: `w` is obtained from `v` by successive pyramids. -/
inductive Pyramids {I : Type} {d : ℕ} (v : I → Fin d → ℝ) : (n : ℕ) → (J : Type) → (J → Fin n → ℝ) → Prop
  | base : Pyramids v d I v
  | step {n : ℕ} {J : Type} {w : J → Fin n → ℝ} {w' : Option J → Fin (n + 1) → ℝ} :
      Pyramids v n J w → PL.U1.IsPyramidOver w w' → Pyramids v (n + 1) (Option J) w'

/-- A homogeneous projectively unique polytope with `d + 1 + e` vectors in dimension `d + 1` is realized in `ℝ^d`. HAND PROOF. Cut by a positive linear form (`affine_of_homog'`). FIDELITY. A step for the two printed sentences below; it states no printed sentence by itself. -/
theorem realize {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {d e : ℕ} (x : ι → E)
    (h1 : Fintype.card ι = d + 1 + e) (h2 : finrank ℝ E = d + 1) (h3 : HPoly x) (h4 : HPU x) :
    ∃ v : Fin (d + 1 + e) → Fin d → ℝ, Realizes x v := by
  let s : Fin (d + 1 + e) ≃ ι := (finCongr h1.symm).trans (Fintype.equivFin ι).symm
  obtain ⟨v, Θ, t, ht, hv, pv⟩ := PT4.Cap.Cnt.affine_of_homog' h2 (x ∘ s) (PU6.HPoly_equiv x s h3) (PU6.HPU_equiv x s h4)
  exact ⟨v, hv, pv, s, Θ, t, ht⟩

/-- Each of the nine products is listed. HAND PROOF. `product_hpoly`, `product_hpu` and `realize`. FIDELITY. A step for the two printed sentences below; it states no printed sentence by itself. -/
theorem listed_product (a b d e : ℕ) (hm : (a, b) ∈ [(1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (2, 4), (3, 3), (2, 5), (3, 4)])
    (hd : a + b = d) (he : a * b = e) : ∃ v : Fin (d + 1 + e) → Fin d → ℝ, Listed v := by
  subst hd he
  obtain ⟨v, hv⟩ := realize (d := a + b) (e := a * b) (product a b) (by simp; ring) (CountingPolytopes.SimplexExcess.finrank_Sp a b)
    (CountingPolytopes.SimplexExcess.product_hpoly a b) (CountingPolytopes.SimplexExcess.product_hpu a b)
  exact ⟨v, .inl ⟨(a, b), hm, hv⟩⟩

/-- Each of the three polytopes of the second construction is listed. HAND PROOF. `second_hpoly`, `second_hpu` and `realize`. FIDELITY. A step for the two printed sentences below; it states no printed sentence by itself. -/
theorem listed_second (a b d e : ℕ) (hm : (a, b) ∈ [(2, 3), (2, 4), (3, 4)]) (ha : 0 < a) (hb : 0 < b)
    (hd : a + b = d) (he : a * b = e + 1) : ∃ v : Fin (d + 1 + e) → Fin d → ℝ, Listed v := by
  subst hd
  obtain ⟨v, hv⟩ := realize (d := a + b) (e := e) (second a b) (by simp; omega) (CountingPolytopes.SimplexExcess.finrank_Sp a b)
    (CountingPolytopes.SimplexExcess.second_hpoly ha hb) (CountingPolytopes.SimplexExcess.second_hpu ha hb)
  exact ⟨v, .inr ⟨(a, b), hm, hv⟩⟩

/-- Each excess from 1 to 12 is the excess of a listed polytope of dimension at most 7. HAND PROOF. The pairs (1,1),(1,2),(1,3),(2,2), second (2,3),
(2,3), second (2,4), (2,4), (3,3), (2,5), second (3,4), (3,4) give 1 to 12 in this order. FIDELITY. A step for the two printed
sentences below. The printed sentence on the excesses 1 to 12 is `SimplexExcess.excess_1_to_12`; this step also says that the polytope is one of `Listed`. -/
theorem listed_1_to_12 (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ 12) : ∃ q ≤ 7, ∃ v : Fin (q + 1 + r) → Fin q → ℝ, Listed v := by
  interval_cases r
  · exact ⟨2, by norm_num, listed_product 1 1 _ _ (by simp) rfl rfl⟩
  · exact ⟨3, by norm_num, listed_product 1 2 _ _ (by simp) rfl rfl⟩
  · exact ⟨4, by norm_num, listed_product 1 3 _ _ (by simp) rfl rfl⟩
  · exact ⟨4, by norm_num, listed_product 2 2 _ _ (by simp) rfl rfl⟩
  · exact ⟨5, by norm_num, listed_second 2 3 _ _ (by simp) (by norm_num) (by norm_num) rfl rfl⟩
  · exact ⟨5, by norm_num, listed_product 2 3 _ _ (by simp) rfl rfl⟩
  · exact ⟨6, by norm_num, listed_second 2 4 _ _ (by simp) (by norm_num) (by norm_num) rfl rfl⟩
  · exact ⟨6, by norm_num, listed_product 2 4 _ _ (by simp) rfl rfl⟩
  · exact ⟨6, by norm_num, listed_product 3 3 _ _ (by simp) rfl rfl⟩
  · exact ⟨7, by norm_num, listed_product 2 5 _ _ (by simp) rfl rfl⟩
  · exact ⟨7, by norm_num, listed_second 3 4 _ _ (by simp) (by norm_num) (by norm_num) rfl rfl⟩
  · exact ⟨7, by norm_num, listed_product 3 4 _ _ (by simp) rfl rfl⟩

/-- The point is a projectively unique polytope. HAND PROOF. In `ℝ^0` all points are equal, so the identity is the projective map. FIDELITY. A step for the two printed sentences below; it states no printed sentence by itself. -/
theorem point_pu {I : Type} [Nonempty I] [Subsingleton I] (v : I → Fin 0 → ℝ) : IsPolytope v ∧ ProjectivelyUnique v := by
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨⟨?_, Subsingleton.convexIndependent v⟩, ?_⟩
  · rw [eq_top_iff]
    intro x _
    rw [Subsingleton.elim x (v i)]
    exact subset_affineSpan ℝ _ ⟨i, rfl⟩
  · intro κ _ w _ σ _
    refine ⟨LinearEquiv.refl ℝ _, fun _ => 1, fun i => ⟨one_pos, ?_⟩⟩
    rw [one_smul, Subsingleton.elim (v i) (w (σ i))]
    rfl

/-- For `e ≤ 12 m` at most `m` vertex sums of listed polytopes give excess `e` in dimension at most `7` times their number. HAND PROOF. Induction on `m`: if `e ≤ 12 m` use the induction; otherwise add one listed polytope of excess `e - 12 m` to a sum of excess `12 m`. FIDELITY. A step for the two printed sentences below; it states no printed sentence by itself. -/
theorem sums_exist (m : ℕ) : ∀ e ≤ 12 * m, ∃ k ≤ m, ∃ d0 ≤ 7 * k, ∃ (I : Type) (_ : Fintype I) (v : I → Fin d0 → ℝ),
    Sums k d0 I v ∧ IsPolytope v ∧ ProjectivelyUnique v ∧ Fintype.card I = d0 + 1 + e := by
  induction m with
  | zero =>
    intro e he
    obtain rfl : e = 0 := by omega
    exact ⟨0, le_rfl, 0, le_rfl, Unit, inferInstance, fun _ => 0, .point _, (point_pu _).1, (point_pu _).2, rfl⟩
  | succ m ih =>
    intro e he
    by_cases c : e ≤ 12 * m
    · obtain ⟨k, hk, rest⟩ := ih e c
      exact ⟨k, by omega, rest⟩
    obtain ⟨k, hk, d0, hd0, I, _, v, sv, hv, pv, cI⟩ := ih (12 * m) le_rfl
    obtain ⟨r, hr⟩ : ∃ r, e = 12 * m + r := ⟨e - 12 * m, by omega⟩
    obtain ⟨q, hq, w, lw⟩ := listed_1_to_12 r (by omega) (by omega)
    have pw : IsPolytope w ∧ ProjectivelyUnique w := by
      rcases lw with ⟨p, -, h⟩ | ⟨p, -, h⟩ <;> exact ⟨h.1, h.2.1⟩
    have : Nonempty I := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨i0⟩ := this
    obtain ⟨a, ⟨A, B, u, hu⟩, -, c4⟩ := vertex_sum hv pw.1 pv pw.2 i0 (⟨0, by omega⟩ : Fin (q + 1 + r))
    obtain ⟨hu1, hu2⟩ := a A B u hu
    refine ⟨k + 1, by omega, d0 + q, by omega, _, inferInstance, u, .add sv lw hu, hu1, hu2, ?_⟩
    rw [c4 (12 * m) r cI (by simp), hr]

/-- `k` pyramids over a projectively unique polytope give a projectively unique polytope with `k` more dimensions and vertices. HAND PROOF. Induction on `k` (`lem_pyr`). FIDELITY. A step for the two printed sentences below; it states no printed sentence by itself. -/
theorem pyramids_exist {I : Type} [Fintype I] {d : ℕ} {v : I → Fin d → ℝ} (hv : IsPolytope v) (pv : ProjectivelyUnique v) (k : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (w : J → Fin (d + k) → ℝ), Pyramids v (d + k) J w ∧ IsPolytope w ∧ ProjectivelyUnique w ∧
      Fintype.card J = Fintype.card I + k := by
  induction k with
  | zero => exact ⟨I, inferInstance, v, .base, hv, pv, rfl⟩
  | succ k ih =>
    obtain ⟨J, _, w, pw, hw, uw, cJ⟩ := ih
    have h := CountingPolytopes.SimplexExcess.pyramid_over w
    obtain ⟨h1, h2⟩ := CountingPolytopes.lem_pyr hw uw h
    exact ⟨Option J, inferInstance, _, .step pw h, h1, h2, by rw [Fintype.card_option, cJ]; omega⟩

/--
PRINTED (Section 7, the excess): "Vertex sums of at most seven of these polytopes and pyramids give each excess from 0 to 83 in each
dimension d≥49."

HAND PROOF. The listed polytopes have each excess 1 to 12 in a dimension at most 7. A vertex sum adds the dimensions and the excesses
(McMullen, proved in `VertexSum.vertex_sum`), and it stays projectively unique. Since `83 = 6·12 + 11`, each `e ≤ 83` is a sum of at most
seven numbers from 1 to 12 (none for `e = 0`). The vertex sum of the summands has excess `e` and dimension `d₀ ≤ 7·7 = 49`. A pyramid over a
projectively unique polytope is projectively unique, has one more dimension and the same excess. So `d - d₀` pyramids give dimension `d`.

FIDELITY. `m` is the number of listed summands, `m ≤ 7`. `Listed` is: the product of simplices for the nine printed pairs, or the polytope of the
second construction for the three printed pairs, given by its vertex vectors up to an invertible linear map and positive factors (that the latter
is the dual of the vertex sum of duals of prisms is `SecondConstruction.second_construction`, not restated here). The sum of `m` polytopes is
taken one after another, starting from the point; so for `m = 0` it is the point, and for `m = 1` it is an affine copy of the summand in the sense
of `IsVertexSum` with the point. The vertices used for each vertex sum are not fixed by the print; here some choice is made. The pyramids are
taken over the vertex sum (the print does not say whether pyramids also occur between the sums). The dimension of the sum is stated: at most 49.
No cited theorem.
-/
theorem excess_0_to_83_by_vertex_sums (e : ℕ) (he : e ≤ 83) (d : ℕ) (hd : 49 ≤ d) :
    ∃ m ≤ 7, ∃ d0 ≤ 49, ∃ (I : Type) (_ : Fintype I) (v : I → Fin d0 → ℝ), Sums m d0 I v ∧
      ∃ (J : Type) (_ : Fintype J) (w : J → Fin d → ℝ), Pyramids v d J w ∧ IsPolytope w ∧ ProjectivelyUnique w ∧ Fintype.card J = d + 1 + e := by
  obtain ⟨m, hm, d0, hd0, I, _, v, sv, hv, pv, cI⟩ := sums_exist 7 e (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, d = d0 + k := ⟨d - d0, by omega⟩
  obtain ⟨J, _, w, pw, hw, uw, cJ⟩ := pyramids_exist hv pv k
  exact ⟨m, hm, d0, by omega, I, inferInstance, v, sv, J, inferInstance, w, pw, hw, uw, by omega⟩

/--
PRINTED (Section 7, the excess): "The polytopes in [Adiprasito and Ziegler, Theorem II] for the dimension 69 have the excesses 83, 95, 107, ....
Their vertex sums with a polytope of excess at most 11 and dimension at most 7 have each excess from 83 on in a dimension at most 76".

HAND PROOF. Let `e ≥ 83` and write `e = 83 + 12 j + f` with `f ≤ 11`. Take for `w` the point if `f = 0`, and otherwise a listed polytope of
excess `f` and dimension `q ≤ 7`. A vertex sum of `Z j` (dimension 69, excess `83 + 12 j`) and `w` is projectively unique, has dimension
`69 + q ≤ 76` and excess `83 + 12 j + f = e` (McMullen, proved in `VertexSum.vertex_sum`). Such a vertex sum exists for each pair of vertices.

FIDELITY. The first sentence is the cited theorem; it enters only as the premise: `Z` is ANY family of projectively unique 69-polytopes with the
excesses `83 + 12 j`. The theorem does not say that `Z j` are the polytopes of Adiprasito and Ziegler. The premise is satisfiable without that
theorem (`family_exists`). The second sentence is stated for all choices of the two vertices and for all vertex sums in `ℝ^(69+q)`, and one
exists. For `f = 0` the second polytope is the point; for `f ≠ 0` it is one of the listed polytopes.
-/
theorem excess_from_83 (Z : (j : ℕ) → Fin (69 + 1 + (83 + 12 * j)) → Fin 69 → ℝ)
    (hZ : ∀ j, IsPolytope (Z j) ∧ ProjectivelyUnique (Z j)) (e : ℕ) (he : 83 ≤ e) :
    ∃ j f q : ℕ, f ≤ 11 ∧ q ≤ 7 ∧ 69 + q ≤ 76 ∧ e = 83 + 12 * j + f ∧
      ∃ w : Fin (q + 1 + f) → Fin q → ℝ, IsPolytope w ∧ ProjectivelyUnique w ∧ (f ≠ 0 → Listed w) ∧
        ∀ i0 j0, (∃ A B u, IsVertexSum (n := 69 + q) (Z j) w i0 j0 A B u) ∧
          ∀ A B u, IsVertexSum (n := 69 + q) (Z j) w i0 j0 A B u →
            IsPolytope u ∧ ProjectivelyUnique u ∧ Fintype.card (Fin (69 + 1 + (83 + 12 * j)) ⊕ {k // k ≠ j0}) = (69 + q) + 1 + e := by
  obtain ⟨j, f, hf, rfl⟩ : ∃ j f, f ≤ 11 ∧ e = 83 + 12 * j + f := ⟨(e - 83) / 12, (e - 83) % 12, by omega, by omega⟩
  have small : ∃ q ≤ 7, ∃ w : Fin (q + 1 + f) → Fin q → ℝ, IsPolytope w ∧ ProjectivelyUnique w ∧ (f ≠ 0 → Listed w) := by
    by_cases c : f = 0
    · subst c
      have : Subsingleton (Fin (0 + 1 + 0)) := inferInstanceAs (Subsingleton (Fin 1))
      have : Nonempty (Fin (0 + 1 + 0)) := ⟨⟨0, by omega⟩⟩
      exact ⟨0, by omega, fun _ _ => 0, (point_pu _).1, (point_pu _).2, fun h => absurd rfl h⟩
    · obtain ⟨q, hq, w, lw⟩ := listed_1_to_12 f (by omega) (by omega)
      have pw : IsPolytope w ∧ ProjectivelyUnique w := by
        rcases lw with ⟨p, -, h⟩ | ⟨p, -, h⟩ <;> exact ⟨h.1, h.2.1⟩
      exact ⟨q, hq, w, pw.1, pw.2, fun _ => lw⟩
  obtain ⟨q, hq, w, hw, pw, lw⟩ := small
  refine ⟨j, f, q, hf, hq, by omega, rfl, w, hw, pw, lw, fun i0 j0 => ?_⟩
  obtain ⟨a, ex, -, c4⟩ := vertex_sum (hZ j).1 hw (hZ j).2 pw i0 j0
  exact ⟨ex, fun A B u h => ⟨(a A B u h).1, (a A B u h).2, c4 _ _ (by simp) (by simp)⟩⟩

/-- The premise of `excess_from_83` is satisfiable, without any cited theorem (by the stronger form of Remark 1.3, `all_vertex_numbers`).

PRINTED: "The polytopes in [Adiprasito and Ziegler, Theorem II] for the dimension 69 have the excesses 83, 95, 107, ...."

HAND PROOF. 69 ≥ 16, so each number of vertices at least 70 occurs for a projectively unique 69-polytope; choose one for each `j`.

FIDELITY. This gives polytopes with these excesses, not the polytopes of the cited theorem. -/
theorem family_exists : ∃ Z : (j : ℕ) → Fin (69 + 1 + (83 + 12 * j)) → Fin 69 → ℝ,
    ∀ j, IsPolytope (Z j) ∧ ProjectivelyUnique (Z j) := by
  have h := fun j => CountingPolytopes.AllVertexNumbers.all_vertex_numbers 69 (by omega) (69 + 1 + (83 + 12 * j)) (by omega)
  exact ⟨fun j => (h j).choose, fun j => (h j).choose_spec⟩

end CountingPolytopes.ExcessSentences

#print axioms CountingPolytopes.ExcessSentences.excess_0_to_83_by_vertex_sums
#print axioms CountingPolytopes.ExcessSentences.excess_from_83
#print axioms CountingPolytopes.ExcessSentences.family_exists
#print axioms CountingPolytopes.ExcessSentences.realize
#print axioms CountingPolytopes.ExcessSentences.listed_product
#print axioms CountingPolytopes.ExcessSentences.listed_second
#print axioms CountingPolytopes.ExcessSentences.listed_1_to_12
#print axioms CountingPolytopes.ExcessSentences.point_pu
#print axioms CountingPolytopes.ExcessSentences.sums_exist
#print axioms CountingPolytopes.ExcessSentences.pyramids_exist
