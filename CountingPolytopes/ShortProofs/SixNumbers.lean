/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.ShortProofs.TableCriterion
public import Library.TwentyOne.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Lemmas 9.2, 9.3 and 9.4 of "Projective uniqueness and the number of convex polytopes": the six numbers of a realization of the table 𝒯₂₁

=== HAND PROOF
Printed: Lemma 9.2. After a linear change of coordinates and positive or negative factors for the vectors, v₁ = e₁, v₇ = e₂, v₁₄ = e₃, v₃ = e₄, v₀ = e₅, v₁₅ = (1,1,1,1,1), where e₁, ..., e₅ is the standard basis. There are unique numbers x, q, a, u, k, C such that, up to factors, F₇ = (1, -x, 0, 0, x-1), F₁₀ = (0, 0, 0, -q, 1), v₁₆ = (a, a, 1, k, a), F₅ = (-x, x² - xu + x + C, x(u-x), 0, 0).
Printed: Lemma 9.3. The numbers x, q, a, u, k, C determine all vectors v_i and all forms F_j up to factors.
Printed: Lemma 9.4. We have C = u, and k is a rational function of x, q, a, u.

Lemma 9.2.
1. Existence. The pattern 14/F₀, 7/F₁₆, 1/F₁, 3/F₂, 0/F₃ shows that the five vectors are a basis (the library uses the pattern 14/F₀, 0/F₃, 3/F₁₀, 7/F₆, 1/F₁). Let v₁₅ = c₁v₁ + c₇v₇ + c₁₄v₁₄ + c₃v₃ + c₀v₀. The forms F₀, F₃, F₁₀ give c₁₄ > 0, c₀ < 0, c₃ > 0. The forms F₄ and F₇ give c₁ ≠ 0 and c₇ ≠ 0. So we can scale the basis such that v₁₅ = (1,1,1,1,1). The zeros of F₇ at v₁₄, v₃, v₁₅ give its shape, with x ≠ 0, 1. The zeros of F₁₀ at v₁, v₇, v₁₄ give its shape. The vertex 16 is on F₄, which is a multiple of (1, -1, 0, 0, 0), and on F₇, and it is off F₀; this gives the shape of v₁₆. The form F₅ is 0 at v₃ and v₀ and not at v₁. We scale it so that the first coordinate is -x. Then the third coordinate defines u and the second one defines C. This is the library theorem `PT4.T21.raw`.
2. The coordinates are unique up to one factor (`frame_unique`). Let g and g' be two such changes of coordinates. Then g'(e_i) = c_i g(e_i) for i = 1, ..., 5 and g'(1,1,1,1,1) = c g(1,1,1,1,1). So c_i = c for all i, and g' = c g. A common factor changes the vectors and the forms only by factors. So the shapes for g and for g' have the same numbers.
3. The numbers are unique (`Shape.unique`). Two multiples of (1, -x, 0, 0, x-1) and (1, -x', 0, 0, x'-1) that are equal have the same factor by the first coordinate, so x = x'. In the same way F₁₀ gives q by its fifth coordinate, and v₁₆ gives a and k by its third coordinate. We have x ≠ 0, because 7 is off F₇. So the first coordinate of F₅ gives equal factors, the third one gives u, and then the second one gives C.

Lemma 9.3. In each step a new object is found: it is 0 with four known objects that are independent by a triangular pattern, so it is determined up to a factor, and its coordinates are polynomials in the numbers. This gives 44 of the 46 objects: all vertices and all forms but F₂₁ and F₂₂. The library does this after the eliminations of Lemma 9.4, with the numbers x, u, P = xu(q-1), Y = (u-1)/(1-a), which are functions of the six numbers (`numbers`, `objects`). The form F₂₁ is 0 at v₄, v₆, v₁₈, v₂₀, and these are independent by the pattern 4/F₂₄, 6/F₂₃, 18/F₁₆, 20/F₀. The form F₂₂ is 0 at v₄, v₁₀, v₁₈, v₂₀, and these are independent by the pattern 4/F₂₃, 10/F₂₄, 18/F₁₆, 20/F₀. So these two forms are also determined up to factors (`same`). By step 2 above the choice of the coordinates changes nothing (`to_start`).

Lemma 9.4. The equation F₂₀(v₉) = 0 is linear in k. With K = -Yk it is C(xu+P)K = x²u² - xu³ - xuYC + xu²C - x²u + xu² + xPC - PYC - 2xuC + u²C - PC (`PT4.T21.eqK`), and C(xu+P) ≠ 0. After the elimination of k the equation F₁₅(v₁₂) = 0 gives C = u (`PT4.T21.eqC`). We put C = u, divide by u, and insert P = xu(q-1) and Y(1-a) = u-1. This gives
  xuq(u-1) k = xuq(u-1) - (1-a)(x²uq - xuq - x² + u²).
The sign arguments of the library give 1 < x < u, q > 1 and a < 1. So the coefficient of k is not 0.

=== STATEMENTS
* T21, Numbers, Frame, Shape : the table with the printed rows; six real numbers; the first and the second display of the printed Lemma 9.2. `Frame g x` says that x₁ = s g(e₁) with s ≠ 0, and so on, so g is the inverse of the printed change of coordinates. `Shape g x h p` says that h₇(g(y)) = s (1, -x, 0, 0, x-1)·y for all y with s ≠ 0, and so on.
* lem_frame21 : the printed Lemma 9.2. For each realization a frame g exists. There are six numbers p such that for each frame g and for all six numbers p' the shapes hold for g and p' exactly if p' = p.
  Reader verdict: stronger than the printed Lemma 9.2: the six numbers also do not depend on the coordinates. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* lem_steps21 : the printed Lemma 9.3 for all 21 vectors and all 25 forms. If two realizations have frames g and g' with the same six numbers, then in these coordinates each vector and each form of the second one is a multiple of that of the first one, with a factor that is not 0.
  Reader verdict: the same as the printed Lemma 9.3.
* lem_two21 : the printed Lemma 9.4. In each realization C = u, and k is the quotient of two polynomials in x, q, a, u, which the statement writes out; the denominator x u q (u-1) is not 0.
  Reader verdict: stronger than the printed Lemma 9.4: the formula for k is explicit, and its denominator is not 0.
* T21_separating, T21_rigid, T21_realization : the three properties of the table that the proof of Proposition 9.1 uses, in the words of Definition 7.1. They show that the hypotheses of the three lemmas can be satisfied. The last `example` is Proposition 9.1, by Lemma 7.2.
  Reader verdict: each of the three says the same as the property in the words of the printed Definition 7.1.
Differences between the statements and the paper: (1) Lemma 9.2 also says that the six numbers do not depend on the choice of the coordinates. (2) Lemma 9.3 is written for two realizations with the same numbers: this is what "determine" means. Lean does not state formulas for the vectors and the forms here; `CountingPolytopes.lem_steps21` gives them for 44 of the 46 objects. (3) Lemma 9.4 gives the formula for k, and the paper does not print it. (4) The order of the steps in the proof of Lemma 9.3 is not the order of the printed table: the library makes the two eliminations of Lemma 9.4 first and then finds all objects.
-/

open Module

namespace Short.Six
open PT4 PT4.T21 Short.Table

/-- the rows `F₀, …, F₂₄` of the printed table -/
def rows : List (List ℕ) := [
  [0, 1, 3, 6, 7, 8], [0, 2, 3, 9, 10, 11, 12], [0, 2, 6, 8, 9, 13, 14], [1, 3, 5, 7, 8, 10, 15], [0, 3, 8, 13, 14, 15, 16],
  [0, 3, 9, 10, 11, 13, 17], [1, 11, 13, 14, 17], [3, 10, 13, 14, 15, 16, 17], [4, 5, 10, 11, 18], [1, 4, 5, 9, 11, 12, 13, 18],
  [1, 4, 7, 9, 12, 13, 14, 18], [1, 5, 7, 10, 11, 15, 19], [1, 7, 11, 14, 16, 17, 19], [10, 11, 15, 16, 17, 19], [4, 6, 7, 8, 15, 18, 19],
  [7, 12, 14, 16, 18, 19], [0, 1, 2, 3, 4, 5, 20], [0, 1, 2, 6, 20], [1, 4, 6, 7, 20], [2, 3, 4, 5, 10, 20],
  [2, 6, 8, 9, 12, 14, 16, 20], [4, 6, 18, 20], [4, 10, 18, 20], [2, 10, 11, 12, 18, 20], [6, 8, 12, 15, 16, 18, 19, 20]]

/-- the table `𝒯₂₁` with the vertices `0, …, 20` and the rows `F₀, …, F₂₄` -/
def T21 : IncidenceTable (Fin 21) (Fin 25) := fun f => {v | (v : ℕ) ∈ rows.getD f []}

instance (f : Fin 25) (v : Fin 21) : Decidable (v ∈ T21 f) := inferInstanceAs (Decidable ((v : ℕ) ∈ rows.getD f []))

/-- the six numbers of the lemma -/
@[ext] structure Numbers where
  (x q a u k C : ℝ)

/-- In the coordinates given by the linear bijection `g`, the vectors `v₁, v₇, v₁₄, v₃, v₀` are the standard basis and `v₁₅` is `(1,1,1,1,1)`, up to factors that are not 0. -/
structure Frame (g : E5 ≃ₗ[ℝ] E5) (x : Fin 21 → E5) : Prop where
  v1 : ∃ s : ℝ, s ≠ 0 ∧ x 1 = s • g ![1, 0, 0, 0, 0]
  v7 : ∃ s : ℝ, s ≠ 0 ∧ x 7 = s • g ![0, 1, 0, 0, 0]
  v14 : ∃ s : ℝ, s ≠ 0 ∧ x 14 = s • g ![0, 0, 1, 0, 0]
  v3 : ∃ s : ℝ, s ≠ 0 ∧ x 3 = s • g ![0, 0, 0, 1, 0]
  v0 : ∃ s : ℝ, s ≠ 0 ∧ x 0 = s • g ![0, 0, 0, 0, 1]
  v15 : ∃ s : ℝ, s ≠ 0 ∧ x 15 = s • g ![1, 1, 1, 1, 1]

/-- In the coordinates given by `g`, the forms `F₇`, `F₁₀`, `F₅` and the vector `v₁₆` have the printed shape with the six numbers `p`, up to factors that are not 0. -/
structure Shape (g : E5 ≃ₗ[ℝ] E5) (x : Fin 21 → E5) (h : Fin 25 → Dual ℝ E5) (p : Numbers) : Prop where
  F7 : ∃ s : ℝ, s ≠ 0 ∧ ∀ y, h 7 (g y) = s * (![1, -p.x, 0, 0, p.x - 1] ⬝ᵥ y)
  F10 : ∃ s : ℝ, s ≠ 0 ∧ ∀ y, h 10 (g y) = s * (![0, 0, 0, -p.q, 1] ⬝ᵥ y)
  v16 : ∃ s : ℝ, s ≠ 0 ∧ x 16 = s • g ![p.a, p.a, 1, p.k, p.a]
  F5 : ∃ s : ℝ, s ≠ 0 ∧ ∀ y, h 5 (g y) = s * (![-p.x, p.x ^ 2 - p.x * p.u + p.x + p.C, p.x * (p.u - p.x), 0, 0] ⬝ᵥ y)

/-! ## The realization as one list of vectors -/

/-- the coordinates of a form -/
def vec (φ : Dual ℝ E5) : E5 := fun i => φ (fun j => if i = j then 1 else 0)

theorem vec_dot (φ : Dual ℝ E5) (y : E5) : vec φ ⬝ᵥ y = φ y := by
  rw [LinearMap.pi_apply_eq_sum_univ φ y]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- the vectors and the forms in one list: the vertex `v` has the number `v`, and the row `F_f` has the number `50 + f` -/
def all (x : Fin 21 → E5) (h : Fin 25 → Dual ℝ E5) : ℕ → E5 :=
  jn (fun v => if hv : v < 21 then x ⟨v, hv⟩ else 0) (fun f => if hf : f < 25 then vec (h ⟨f, hf⟩) else 0)

theorem all_v (x : Fin 21 → E5) (h : Fin 25 → Dual ℝ E5) (v : Fin 21) : all x h v = x v := by
  simp only [all, jn, show (v : ℕ) < 50 by omega, ite_true, v.2, dite_true]

theorem all_f (x : Fin 21 → E5) (h : Fin 25 → Dual ℝ E5) (f : Fin 25) : all x h (50 + f) = vec (h f) := by
  simp only [all, jn, show ¬ 50 + (f : ℕ) < 50 by omega, ite_false, Nat.add_sub_cancel_left, f.2, dite_true]

theorem rows_eq : rows = Tab := rfl

variable {x x' : Fin 21 → E5} {h h' : Fin 25 → Dual ℝ E5} {g g' : E5 ≃ₗ[ℝ] E5} {p p' : Numbers}

/-- a realization in the words of the library -/
theorem re (R : Realization T21 4 x h) : Re Tab 21 F21 (fun v => if hv : v < 21 then x ⟨v, hv⟩ else 0) (fun f => if hf : f < 25 then vec (h ⟨f, hf⟩) else 0) := by
  intro f hf v hv
  have hf' : f < 25 := by simp only [F21, List.mem_cons, List.not_mem_nil, or_false] at hf; omega
  simp only [hv, hf', dite_true, vec_dot]
  have e : (Tab.getD f []).contains v = true ↔ (⟨v, hv⟩ : Fin 21) ∈ T21 ⟨f, hf'⟩ := by
    rw [List.contains_iff_mem]; rfl
  rw [e]
  by_cases hi : (⟨v, hv⟩ : Fin 21) ∈ T21 ⟨f, hf'⟩
  · have h0 := R.zero _ _ hi
    exact ⟨h0.ge, fun _ => hi, fun _ => h0⟩
  · have h0 := R.pos _ _ hi
    exact ⟨h0.le, fun h1 => absurd h1 h0.ne', fun h1 => absurd h1 hi⟩

theorem geo (R : Realization T21 4 x h) : Geo (all x h) := geoOf (by decide +kernel) (re R)

theorem pl_v (g : E5 ≃ₗ[ℝ] E5) (x : Fin 21 → E5) (h : Fin 25 → Dual ℝ E5) (v : Fin 21) : pl g (all x h) v = g.symm (x v) := by
  simp only [pl, show (v : ℕ) < 50 by omega, ite_true, all_v]

theorem pl_f (g : E5 ≃ₗ[ℝ] E5) (x : Fin 21 → E5) (h : Fin 25 → Dual ℝ E5) (f : Fin 25) (y : E5) : pl g (all x h) (50 + f) ⬝ᵥ y = h f (g y) := by
  simp only [pl, show ¬ 50 + (f : ℕ) < 50 by omega, ite_false, all_f]
  rw [← Z.pull_dot, vec_dot]

theorem to_v {w : E5} {v : Fin 21} : (∃ s : ℝ, s ≠ 0 ∧ x v = s • g w) ↔ ∃ s : ℝ, s ≠ 0 ∧ pl g (all x h) v = s • w := by
  simp only [pl_v]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [LinearEquiv.symm_apply_eq, map_smul]

theorem to_f {w : E5} {f : Fin 25} : (∃ s : ℝ, s ≠ 0 ∧ ∀ y, h f (g y) = s * (w ⬝ᵥ y)) ↔ ∃ s : ℝ, s ≠ 0 ∧ pl g (all x h) (50 + f) = s • w := by
  refine exists_congr fun s => and_congr_right fun _ => ⟨fun e => ?_, fun e y => ?_⟩
  · refine dotProduct_eq _ _ fun y => ?_
    rw [pl_f, e, smul_dotProduct, smul_eq_mul]
  · rw [← pl_f g x h, e, smul_dotProduct, smul_eq_mul]

theorem Raw.frame {p : Numbers} (r : Raw (pl g (all x h)) p.x p.q p.a p.u p.k p.C) : Frame g x :=
  ⟨(to_v (h := h) (v := 1)).2 r.p1, (to_v (h := h) (v := 7)).2 r.p7, (to_v (h := h) (v := 14)).2 r.p14, (to_v (h := h) (v := 3)).2 r.p3,
    (to_v (h := h) (v := 0)).2 r.p0, (to_v (h := h) (v := 15)).2 r.p15⟩

theorem Raw.shape {p : Numbers} (r : Raw (pl g (all x h)) p.x p.q p.a p.u p.k p.C) : Shape g x h p :=
  ⟨(to_f (x := x) (f := 7)).2 r.f7, (to_f (x := x) (f := 10)).2 r.f10, (to_v (h := h) (v := 16)).2 r.p16, (to_f (x := x) (f := 5)).2 r.f5⟩

/-! ## The coordinates are unique up to one factor -/

theorem factor {a b w : E5} (h1 : ∃ s : ℝ, s ≠ 0 ∧ w = s • a) (h2 : ∃ s : ℝ, s ≠ 0 ∧ w = s • b) : ∃ s : ℝ, s ≠ 0 ∧ b = s • a := by
  obtain ⟨s, hs, e⟩ := h1
  obtain ⟨t, ht, e'⟩ := h2
  exact ⟨t⁻¹ * s, mul_ne_zero (inv_ne_zero ht) hs, by rw [mul_smul, ← e, e', smul_smul, inv_mul_cancel₀ ht, one_smul]⟩

theorem frame_unique (hg : Frame g x) (hg' : Frame g' x) : ∃ c : ℝ, c ≠ 0 ∧ ∀ y, g' y = c • g y := by
  obtain ⟨c1, h1, e1⟩ := factor hg.v1 hg'.v1
  obtain ⟨c7, h7, e7⟩ := factor hg.v7 hg'.v7
  obtain ⟨c14, h14, e14⟩ := factor hg.v14 hg'.v14
  obtain ⟨c3, h3, e3⟩ := factor hg.v3 hg'.v3
  obtain ⟨c0, h0, e0⟩ := factor hg.v0 hg'.v0
  obtain ⟨c, hc, e⟩ := factor hg.v15 hg'.v15
  have key : ∀ y : E5, g' y = g ![y 0 * c1, y 1 * c7, y 2 * c14, y 3 * c3, y 4 * c0] := by
    intro y
    have d1 : y = y 0 • ![1, 0, 0, 0, 0] + y 1 • ![0, 1, 0, 0, 0] + y 2 • ![0, 0, 1, 0, 0] + y 3 • ![0, 0, 0, 1, 0] + y 4 • ![0, 0, 0, 0, 1] := by
      refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp
    have d2 : (![y 0 * c1, y 1 * c7, y 2 * c14, y 3 * c3, y 4 * c0] : E5) = (y 0 * c1) • ![1, 0, 0, 0, 0] + (y 1 * c7) • ![0, 1, 0, 0, 0]
        + (y 2 * c14) • ![0, 0, 1, 0, 0] + (y 3 * c3) • ![0, 0, 0, 1, 0] + (y 4 * c0) • ![0, 0, 0, 0, 1] := by
      refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp
    rw [d2]
    conv_lhs => rw [d1]
    simp only [map_add, map_smul, e1, e7, e14, e3, e0, smul_smul]
  have h15 := key ![1, 1, 1, 1, 1]
  rw [e, ← map_smul] at h15
  have h16 := g.injective h15
  have k0 := congrFun h16 0
  have k1 := congrFun h16 1
  have k2 := congrFun h16 2
  have k3 := congrFun h16 3
  have k4 := congrFun h16 4
  simp at k0 k1 k2 k3 k4
  refine ⟨c, hc, fun y => ?_⟩
  rw [key, ← map_smul]
  congr 1
  refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [← k0, ← k1, ← k2, ← k3, ← k4, mul_comm]

theorem Shape.change (hs : Shape g x h p) {c : ℝ} (hc : c ≠ 0) (e : ∀ y, g' y = c • g y) : Shape g' x h p := by
  have kf : ∀ {f : Fin 25} {w : E5}, (∃ s : ℝ, s ≠ 0 ∧ ∀ y, h f (g y) = s * (w ⬝ᵥ y)) → ∃ s : ℝ, s ≠ 0 ∧ ∀ y, h f (g' y) = s * (w ⬝ᵥ y) := by
    rintro f w ⟨s, hs, e1⟩
    exact ⟨c * s, mul_ne_zero hc hs, fun y => by rw [e, map_smul, e1, smul_eq_mul, mul_assoc]⟩
  refine ⟨kf hs.F7, kf hs.F10, ?_, kf hs.F5⟩
  obtain ⟨s, h0, e1⟩ := hs.v16
  exact ⟨s / c, div_ne_zero h0 hc, by rw [e, smul_smul, div_mul_cancel₀ _ hc]; exact e1⟩

/-- in given coordinates the six numbers are unique -/
theorem Shape.unique (R : Realization T21 4 x h) (hg : Frame g x) (hs : Shape g x h p) (hs' : Shape g x h p') : p = p' := by
  obtain ⟨s, h0, e⟩ := hs.F7
  obtain ⟨s', h0', e'⟩ := hs'.F7
  have a0 := (e ![1, 0, 0, 0, 0]).symm.trans (e' ![1, 0, 0, 0, 0])
  have a1 := (e ![0, 1, 0, 0, 0]).symm.trans (e' ![0, 1, 0, 0, 0])
  simp at a0 a1
  subst a0
  have hx : p.x = p'.x := mul_left_cancel₀ h0 (by linarith)
  have x0 : p.x ≠ 0 := by
    intro h1
    obtain ⟨t, ht, e7⟩ := hg.v7
    have h2 := R.pos 7 7 (by decide)
    rw [e7, map_smul, e] at h2
    simp [h1] at h2
  obtain ⟨s, h1, e⟩ := hs.F10
  obtain ⟨s', h1', e'⟩ := hs'.F10
  have a0 := (e ![0, 0, 0, 0, 1]).symm.trans (e' ![0, 0, 0, 0, 1])
  have a1 := (e ![0, 0, 0, 1, 0]).symm.trans (e' ![0, 0, 0, 1, 0])
  simp at a0 a1
  subst a0
  have hq : p.q = p'.q := mul_left_cancel₀ h1 (by linarith)
  obtain ⟨s, h2, e⟩ := hs.v16
  obtain ⟨s', h2', e'⟩ := hs'.v16
  rw [e, ← map_smul, ← map_smul] at e'
  have e2 := g.injective e'
  have a0 := congrFun e2 2
  have a1 := congrFun e2 0
  have a2 := congrFun e2 3
  simp at a0 a1 a2
  subst a0
  have ha : p.a = p'.a := mul_left_cancel₀ h2 (by linarith)
  have hk : p.k = p'.k := mul_left_cancel₀ h2 (by linarith)
  obtain ⟨s, h3, e⟩ := hs.F5
  obtain ⟨s', h3', e'⟩ := hs'.F5
  have a0 := (e ![1, 0, 0, 0, 0]).symm.trans (e' ![1, 0, 0, 0, 0])
  have a1 := (e ![0, 1, 0, 0, 0]).symm.trans (e' ![0, 1, 0, 0, 0])
  have a2 := (e ![0, 0, 1, 0, 0]).symm.trans (e' ![0, 0, 1, 0, 0])
  simp only [Z.dot5] at a0 a1 a2
  simp at a0 a1 a2
  rw [← hx] at a0 a1 a2
  have hss : s = s' := mul_right_cancel₀ x0 (by linarith)
  subst hss
  have hu : p.u = p'.u := by
    have := mul_left_cancel₀ (mul_ne_zero h3 x0) (by linarith : s * p.x * (p.u - p.x) = s * p.x * (p'.u - p.x))
    linarith
  have hC : p.C = p'.C := by
    rw [← hu] at a1
    have := mul_left_cancel₀ h3 a1
    linarith
  ext <;> assumption

/-- there are coordinates and numbers with the data that the elimination uses -/
theorem start (R : Realization T21 4 x h) : ∃ (g : E5 ≃ₗ[ℝ] E5) (p : Numbers), Raw (pl g (all x h)) p.x p.q p.a p.u p.k p.C := by
  obtain ⟨g, x, q, a, u, k, C, r⟩ := raw (geo R)
  exact ⟨g, ⟨x, q, a, u, k, C⟩, r⟩

/-- **Lemma 9.2.** For each realization of `𝒯₂₁` there is a linear change of coordinates `g` after which, up to factors that are not 0, `v₁, v₇, v₁₄, v₃, v₀` are the standard basis and
`v₁₅ = (1,1,1,1,1)`. There are unique numbers `x, q, a, u, k, C` such that `F₇`, `F₁₀`, `v₁₆` and `F₅` have the printed shape up to factors that are not 0. The numbers are the same for
all such `g`. -/
theorem lem_frame21 (R : Realization T21 4 x h) : (∃ g, Frame g x) ∧ ∃ p : Numbers, ∀ g, Frame g x → ∀ p' : Numbers, Shape g x h p' ↔ p' = p := by
  obtain ⟨g0, p, r⟩ := start R
  refine ⟨⟨g0, Raw.frame r⟩, p, fun g hg p' => ?_⟩
  obtain ⟨c, hc, e⟩ := frame_unique (Raw.frame r) hg
  have h1 := (Raw.shape r).change hc e
  exact ⟨fun h2 => Shape.unique R hg h2 h1, fun h2 => h2 ▸ h1⟩

/-! ## The numbers determine all objects -/

/-- the relations between the six numbers and the numbers of the elimination -/
theorem numbers {Y : ℕ → E5} {x q a u k C P y K : ℝ} (r : Raw Y x q a u k C) (M : Mid Y x P y u K C) :
    P = x * u * (q - 1) ∧ y = (u - 1) / (1 - a) ∧ K = -y * k := by
  obtain ⟨s, h1, e1⟩ := r.f10
  obtain ⟨t, h2, e2⟩ := M.f10
  rw [e1] at e2
  have a0 := congrFun e2 3
  have a1 := congrFun e2 4
  simp at a0 a1
  obtain ⟨s', h3, e3⟩ := r.p16
  obtain ⟨t', h4, e4⟩ := M.p16
  rw [e3] at e4
  have b0 := congrFun e4 0
  have b1 := congrFun e4 2
  have b2 := congrFun e4 3
  simp at b0 b1 b2
  have hy : y * (1 - a) = u - 1 := by
    refine mul_left_cancel₀ h4 ?_
    rw [b1] at b0; linear_combination b0
  have ha : 1 - a ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hy
    linarith [M.x1, M.xu]
  refine ⟨?_, ?_, ?_⟩
  · refine mul_left_cancel₀ h2 ?_
    rw [a1] at a0; linear_combination a0
  · rw [eq_div_iff ha, hy]
  · refine mul_left_cancel₀ h4 ?_
    rw [b1] at b2; linear_combination -b2

/-- all objects but `F₂₁` and `F₂₂` as polynomial vectors -/
theorem objects {Y : ℕ → E5} {x q a u k C : ℝ} (r : Raw Y x q a u k C) :
    ∀ i < 44, ∃ s : ℝ, s ≠ 0 ∧ Y (ob Cc.KN i) = s • evV (rr x (x * u * (q - 1)) ((u - 1) / (1 - a)) u 0 0) (vc Cc.KN i) := by
  obtain ⟨P, y, K, M⟩ := mid r
  obtain ⟨h1, h2, -⟩ := numbers r M
  rw [← h1, ← h2]
  exact (last M).2.1

/-- two realizations with the same six numbers, in the coordinates of `start` -/
theorem same (R : Realization T21 4 x h) (R' : Realization T21 4 x' h') (r : Raw (pl g (all x h)) p.x p.q p.a p.u p.k p.C)
    (r' : Raw (pl g' (all x' h')) p.x p.q p.a p.u p.k p.C) :
    (∀ v : Fin 21, ∃ s : ℝ, s ≠ 0 ∧ pl g' (all x' h') v = s • pl g (all x h) v) ∧
      ∀ f : Fin 25, ∃ s : ℝ, s ≠ 0 ∧ pl g' (all x' h') (50 + f) = s • pl g (all x h) (50 + f) := by
  have key : ∀ a, cov a = true → ∃ s : ℝ, s ≠ 0 ∧ pl g' (all x' h') a = s • pl g (all x h) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := cov_ob ha
    exact factor ⟨1, one_ne_zero, (one_smul ℝ _).symm⟩ (by
      obtain ⟨s, h1, e⟩ := objects r i hi
      obtain ⟨t, h2, e'⟩ := objects r' i hi
      exact ⟨s / t, div_ne_zero h1 h2, by rw [e, e', smul_smul, div_mul_cancel₀ _ h2]⟩)
  have cv : ∀ v : Fin 21, cov v = true := by decide
  have hv := fun v : Fin 21 => key v (cv v)
  -- the values of the pulled forms at the pulled vectors
  have q : ∀ (g : E5 ≃ₗ[ℝ] E5) (x : Fin 21 → E5) (h : Fin 25 → Dual ℝ E5) (f : Fin 25) (v : Fin 21),
      pl g (all x h) (50 + f) ⬝ᵥ pl g (all x h) v = h f (x v) := fun g x h f v => by rw [pl_f, pl_v, LinearEquiv.apply_symm_apply]
  have q' : ∀ (g : E5 ≃ₗ[ℝ] E5) (x : Fin 21 → E5) (h : Fin 25 → Dual ℝ E5) (f : Fin 25) (v : Fin 21),
      pl g (all x h) v ⬝ᵥ pl g (all x h) (50 + f) = h f (x v) := fun g x h f v => by rw [dotProduct_comm, q]
  have nz : ∀ {x : Fin 21 → E5} {h : Fin 25 → Dual ℝ E5}, Realization T21 4 x h → ∀ (g : E5 ≃ₗ[ℝ] E5) (f : Fin 25), (0 : Fin 21) ∉ T21 f →
      pl g (all x h) (50 + f) ≠ 0 := fun R g f hf => Z.ne_of_dot' (x := pl g (all _ _) (0 : Fin 21)) (by rw [q]; exact R.pos _ _ hf)
  -- a form is determined by four independent vectors at which it is 0
  have four : ∀ (f f1 f2 f3 f4 : Fin 25) (a b c d : Fin 21), (0 : Fin 21) ∉ T21 f → a ∈ T21 f → b ∈ T21 f → c ∈ T21 f → d ∈ T21 f →
      a ∉ T21 f1 → b ∈ T21 f1 → c ∈ T21 f1 → d ∈ T21 f1 → b ∉ T21 f2 → c ∈ T21 f2 → d ∈ T21 f2 → c ∉ T21 f3 → d ∈ T21 f3 → d ∉ T21 f4 →
      ∃ s : ℝ, s ≠ 0 ∧ pl g' (all x' h') (50 + f) = s • pl g (all x h) (50 + f) := by
    intro f f1 f2 f3 f4 a b c d hf ha hb hc hd a1 b1 c1 d1 b2 c2 d2 c3 d3 d4
    have li : LinearIndependent ℝ ![pl g (all x h) a, pl g (all x h) b, pl g (all x h) c, pl g (all x h) d] := by
      refine Z.li4 (p := pl g (all x h) (50 + f1)) (q := pl g (all x h) (50 + f2)) (r := pl g (all x h) (50 + f3)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (Z.ne_of_dot (f := pl g (all x h) (50 + f4)) ?_)
      · rw [q]; exact (R.pos _ _ a1).ne'
      · rw [q]; exact R.zero _ _ b1
      · rw [q]; exact R.zero _ _ c1
      · rw [q]; exact R.zero _ _ d1
      · rw [q]; exact (R.pos _ _ b2).ne'
      · rw [q]; exact R.zero _ _ c2
      · rw [q]; exact R.zero _ _ d2
      · rw [q]; exact (R.pos _ _ c3).ne'
      · rw [q]; exact R.zero _ _ d3
      · rw [q]; exact R.pos _ _ d4
    obtain ⟨_, ka⟩ := hv a
    obtain ⟨_, kb⟩ := hv b
    obtain ⟨_, kc⟩ := hv c
    obtain ⟨_, kd⟩ := hv d
    refine prop4 li ka kb kc kd ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (nz R g f hf) (nz R' g' f hf)
    · rw [q']; exact R.zero _ _ ha
    · rw [q']; exact R.zero _ _ hb
    · rw [q']; exact R.zero _ _ hc
    · rw [q']; exact R.zero _ _ hd
    · rw [q']; exact R'.zero _ _ ha
    · rw [q']; exact R'.zero _ _ hb
    · rw [q']; exact R'.zero _ _ hc
    · rw [q']; exact R'.zero _ _ hd
  refine ⟨hv, fun f => ?_⟩
  by_cases h1 : f = 21
  · subst h1
    exact four 21 24 23 16 0 4 6 18 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h2 : f = 22
  · subst h2
    exact four 22 23 24 16 0 4 10 18 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have cf : ∀ f : Fin 25, f ≠ 21 → f ≠ 22 → cov (50 + f) = true := by decide
    exact key _ (cf f h1 h2)

/-- the coordinates of a frame are those of `start` up to one factor, and the numbers are the same -/
theorem to_start (R : Realization T21 4 x h) (hg : Frame g x) (hs : Shape g x h p) :
    ∃ (g0 : E5 ≃ₗ[ℝ] E5) (c : ℝ), c ≠ 0 ∧ (∀ y, g y = c • g0 y) ∧ Raw (pl g0 (all x h)) p.x p.q p.a p.u p.k p.C := by
  obtain ⟨g0, p0, r⟩ := start R
  obtain ⟨c, hc, e⟩ := frame_unique (Raw.frame r) hg
  obtain rfl := Shape.unique R hg hs ((Raw.shape r).change hc e)
  exact ⟨g0, c, hc, e, r⟩

/-- **Lemma 9.3.** The numbers `x, q, a, u, k, C` determine all vectors `v_i` and all forms `F_j` up to factors: if two realizations of `𝒯₂₁` have the same six numbers, then in the
coordinates of Lemma 9.2 each vector and each form of the second one is a multiple, with a factor that is not 0, of the corresponding vector or form of the first one. -/
theorem lem_steps21 (R : Realization T21 4 x h) (R' : Realization T21 4 x' h') (hg : Frame g x) (hg' : Frame g' x') (hs : Shape g x h p) (hs' : Shape g' x' h' p) :
    (∀ v, ∃ s : ℝ, s ≠ 0 ∧ g'.symm (x' v) = s • g.symm (x v)) ∧ ∀ f, ∃ s : ℝ, s ≠ 0 ∧ ∀ y, h' f (g' y) = s * h f (g y) := by
  obtain ⟨g0, c, hc, e, r⟩ := to_start R hg hs
  obtain ⟨g0', c', hc', e', r'⟩ := to_start R' hg' hs'
  obtain ⟨h1, h2⟩ := same R R' r r'
  have i1 : ∀ {g g0 : E5 ≃ₗ[ℝ] E5} {c : ℝ}, c ≠ 0 → (∀ y, g y = c • g0 y) → ∀ y, g.symm y = c⁻¹ • g0.symm y := by
    intro g g0 c hc e y
    rw [LinearEquiv.symm_apply_eq, e, map_smul, LinearEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hc, one_smul]
  constructor
  · intro v
    obtain ⟨s, h0, e1⟩ := h1 v
    rw [pl_v, pl_v] at e1
    refine ⟨c'⁻¹ * s * c, mul_ne_zero (mul_ne_zero (inv_ne_zero hc') h0) hc, ?_⟩
    rw [i1 hc e, i1 hc' e', e1, smul_smul, smul_smul, mul_assoc _ c, mul_inv_cancel₀ hc, mul_one]
  · intro f
    obtain ⟨s, h0, e1⟩ := h2 f
    refine ⟨c' * s * c⁻¹, mul_ne_zero (mul_ne_zero hc' h0) (inv_ne_zero hc), fun y => ?_⟩
    have e2 := congrArg (· ⬝ᵥ y) e1
    simp only [smul_dotProduct, smul_eq_mul, pl_f] at e2
    rw [e, e', map_smul, map_smul, smul_eq_mul, smul_eq_mul, e2]
    field_simp

/-- **Lemma 9.4.** In each realization of `𝒯₂₁` we have `C = u`, and `k` is a rational function of `x, q, a, u`: the formula is explicit, and its denominator is not 0. -/
theorem lem_two21 (R : Realization T21 4 x h) (hg : Frame g x) (hs : Shape g x h p) :
    p.C = p.u ∧ p.x * p.u * p.q * (p.u - 1) ≠ 0 ∧
      p.k = (p.x * p.u * p.q * (p.u - 1) - (1 - p.a) * (p.x ^ 2 * p.u * p.q - p.x * p.u * p.q - p.x ^ 2 + p.u ^ 2)) / (p.x * p.u * p.q * (p.u - 1)) := by
  obtain ⟨g0, c, _, _, r⟩ := to_start R hg hs
  obtain ⟨x, q, a, u, k, C⟩ := p
  simp only at r ⊢
  obtain ⟨P, y, K, M⟩ := mid r
  obtain ⟨h1, h2, h3⟩ := numbers r M
  obtain ⟨s1, s2, s3, s4, s5⟩ := rawSigns r
  have hC := eqC M
  have hK := (eqK M).2
  have u1 : u - 1 ≠ 0 := by intro h0; linarith
  have a1 : 1 - a ≠ 0 := by intro h0; linarith
  have u0 : u ≠ 0 := by intro h0; linarith
  have x0 : x ≠ 0 := by intro h0; linarith
  have q0 : q ≠ 0 := by intro h0; linarith
  have hD : x * u * q * (u - 1) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero x0 u0) q0) u1
  refine ⟨hC, hD, ?_⟩
  rw [eq_div_iff hD]
  have hy : y * (1 - a) = u - 1 := by rw [h2, div_mul_cancel₀ _ a1]
  rw [hC, h3, h1] at hK
  have h4 := mul_left_cancel₀ u0 (show u * (x * u * q * (y * k)) = u * (x * u * q * y - (x ^ 2 * u * q - x * u * q - x ^ 2 + u ^ 2)) by linear_combination -hK)
  linear_combination (1 - a) * h4 + (x * u * q - x * u * q * k) * hy

/-! ## The table in the words of Definition 7.1 -/

theorem T21_separating : Separating T21 := by
  have key : ∀ v w : Fin 21, v ≠ w → ∃ f : Fin 25, (v : ℕ) ∈ rows.getD f [] ∧ (w : ℕ) ∉ rows.getD f [] := by decide +kernel
  exact key

theorem T21_rigid : Rigid T21 4 := by
  intro x h x' h' R R'
  obtain ⟨e, c, hc⟩ := unique21 (re R) (re R')
  exact ⟨e, fun v => c v, fun v => by simpa using hc v v.2⟩

theorem T21_realization : ∃ x h, Realization T21 4 x h := by
  obtain ⟨x, h, R⟩ := Md.model21
  have e : ∀ (f : Fin 25) (v : Fin 21), (Tab.getD f []).contains (v : ℕ) = true ↔ v ∈ T21 f := fun f v => by rw [List.contains_iff_mem]; rfl
  have hf : ∀ f : Fin 25, (f : ℕ) ∈ F21 := by decide
  refine ⟨fun v => x v, fun f => HubN.dl (h f), span_top (geoOf (by decide +kernel) R) le_rfl, fun f v hv => ?_, fun f v hv => ?_⟩
  · rw [HubN.dl_apply]; exact R.z _ _ (hf f) v.2 ((e f v).2 hv)
  · rw [HubN.dl_apply]; exact R.p _ _ (hf f) v.2 (by rw [← Bool.not_eq_true]; exact fun h1 => hv ((e f v).1 h1))

/-- Proposition 9.1 by Lemma 7.2 -/
example : ∃ v : Fin 21 → Fin 4 → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v := by
  have h := lem_criterion T21 (by norm_num) T21_separating T21_rigid T21_realization
  rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at h

end Short.Six
