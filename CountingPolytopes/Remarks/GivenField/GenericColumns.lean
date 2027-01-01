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
# Generic columns

=== STATEMENTS
`generic_columns`: columns can be chosen in given finite sets so that each tuple of designated cells of a box determines exactly one form `w · = 1`, and no cell with a column that the tuple does not use is on this form. `few_choices`: each form comes from at most `(2m+e)^(m(2m+e))` tuples.

=== HAND PROOF
The determinant of the designated cells is a polynomial in the columns. It is not zero, because it is not zero at the centres of the clusters. For a cell with a fresh column the bordered determinant is, as a polynomial in this column, of degree two with a coefficient of the square that is not zero. The number of these polynomials and their degrees are bounded, so a point of the product of the finite sets is a zero of none (`choose_point`). For the second statement, a tuple with the same form uses only columns of the first tuple, and there are at most `2m+e` of them for each of the `m(2m+e)` places.

=== FIDELITY
A step of the proof of `even_dimensions` in `GivenFieldCount.lean`, which is Theorem 6.2 of the paper for even `d`. The printed proof takes the same way; nobody has compared this module with it line by line. No published result is assumed.
-/

namespace UniquePolytopes.Generic

open MvPolynomial Matrix

/-- one point at which finitely many nonzero polynomials are all not zero, with coordinates in given sets -/
theorem choose_point {σ ι : Type} [Fintype σ] [Fintype ι] (Q : ι → MvPolynomial σ ℝ) (hQ : ∀ j, Q j ≠ 0) (D : ℕ) (hD : ∀ j, (Q j).totalDegree ≤ D)
    (S : σ → Finset ℝ) (hS : ∀ i, Fintype.card ι * D < (S i).card) : ∃ t : σ → ℝ, (∀ i, t i ∈ S i) ∧ ∀ j, eval t (Q j) ≠ 0 := by
  classical
  by_contra hc
  push Not at hc
  have hP : ∏ j, Q j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hQ j
  refine hP (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _ S (fun i => ?_) fun x hx => ?_)
  · refine lt_of_le_of_lt ((degreeOf_le_totalDegree _ _).trans ((totalDegree_finsetProd _ _).trans ?_)) (hS i)
    calc _ ≤ ∑ _j : ι, D := Finset.sum_le_sum fun j _ => hD j
      _ = _ := by simp
  · obtain ⟨j, hj⟩ := hc x hx
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj

/-- the degree of a determinant -/
theorem degree_det {σ n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial σ ℝ)) (D : ℕ) (h : ∀ i j, (M i j).totalDegree ≤ D) :
    M.det.totalDegree ≤ Fintype.card n * D := by
  rw [det_apply]
  refine totalDegree_finsetSum_le fun s _ => ?_
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc _ ≤ ∑ _j : n, D := Finset.sum_le_sum fun j _ => h _ _
    _ = _ := by simp

/-- the places of the coefficients: `t_i` and `t_i ^ 2` for the `m` places with free columns, and `e` further functions of the cell -/
abbrev Pl (m e : ℕ) : Type := (Fin m × Fin 2) ⊕ Fin e

/-- the vector of a cell: `t_i, t_i ^ 2` at the free places, and the vector `g` at the other places -/
def rowv {m e : ℕ} (t : Fin m → ℝ) (g : Fin e → ℝ) : Pl m e → ℝ := Sum.elim (fun p => t p.1 ^ ((p.2 : ℕ) + 1)) g

/-- the vector of a cell, with a variable for each column -/
noncomputable def rowP {σ : Type} {m e : ℕ} (k : Fin m → σ) (g : Fin e → ℝ) : Pl m e → MvPolynomial σ ℝ := Sum.elim (fun p => X (k p.1) ^ ((p.2 : ℕ) + 1)) fun j => C (g j)

theorem eval_rowP {σ : Type} {m e : ℕ} (k : Fin m → σ) (g : Fin e → ℝ) (t : σ → ℝ) (j : Pl m e) : eval t (rowP k g j) = rowv (t ∘ k) g j := by
  rcases j with p | j <;> simp [rowP, rowv]

theorem degree_rowP {σ : Type} {m e : ℕ} (k : Fin m → σ) (g : Fin e → ℝ) (j : Pl m e) : (rowP k g j).totalDegree ≤ 2 := by
  rcases j with p | j
  · simp only [rowP, Sum.elim_inl]
    refine (totalDegree_pow _ _).trans ?_
    rw [totalDegree_X]; have := p.2.2; omega
  · simp [rowP]

/-- the value of a form at a cell, as a function of one column -/
theorem quad {m e : ℕ} (w : Pl m e → ℝ) (t : Fin m → ℝ) (g : Fin e → ℝ) (i : Fin m) (x : ℝ) :
    w ⬝ᵥ rowv (Function.update t i x) g = w ⬝ᵥ rowv (Function.update t i 0) g + w (.inl (i, 0)) * x + w (.inl (i, 1)) * x ^ 2 := by
  classical
  have h : ∀ y, w ⬝ᵥ rowv (Function.update t i y) g = (w (.inl (i, 0)) * y + w (.inl (i, 1)) * y ^ 2 +
      ∑ j ∈ {i}ᶜ, (w (.inl (j, 0)) * t j + w (.inl (j, 1)) * t j ^ 2)) + ∑ j, w (.inr j) * g j := by
    intro y
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, rowv, Sum.elim_inl, Sum.elim_inr]
    rw [Fintype.sum_eq_add_sum_compl i]
    congr 2
    · simp
    · refine Finset.sum_congr rfl fun j hj => ?_
      have : j ≠ i := by simpa using hj
      simp [Function.update_of_ne this]
  rw [h x, h 0]; ring

section
variable {m e : ℕ} {B Z H : Type} {n : ℕ}

/-- the columns: a place, a cluster and a number in the cluster -/
abbrev Col (m n : ℕ) (Z : Type) : Type := Fin m × Z × Fin n

/-- the columns of the designated cell `a` of the box `b`, for the choice `f` -/
def cel (z : B → Pl m e → Fin m → Z) (b : B) (f : Pl m e → Fin m → Fin n) (a : Pl m e) : Fin m → Col m n Z := fun i => (i, z b a i, f a i)

/-- the matrix of the designated cells of a box -/
noncomputable def matP (z : B → Pl m e → Fin m → Z) (g : B → Pl m e → Fin e → ℝ) (b : B) (f : Pl m e → Fin m → Fin n) : Matrix (Pl m e) (Pl m e) (MvPolynomial (Col m n Z) ℝ) :=
  fun a => rowP (cel z b f a) (g b a)

/-- the matrix of the designated cells of a box and of one more cell, with a column of ones -/
noncomputable def matQ (z : B → Pl m e → Fin m → Z) (g : B → Pl m e → Fin e → ℝ) (gq : H → Fin e → ℝ) (b : B) (f : Pl m e → Fin m → Fin n) (c : Fin m → Z × Fin n) (h : H) :
    Matrix (Option (Pl m e)) (Option (Pl m e)) (MvPolynomial (Col m n Z) ℝ) :=
  fun r s => match s with
    | none => 1
    | some j => match r with
      | some a => rowP (cel z b f a) (g b a) j
      | none => rowP (fun i => (i, c i)) (gq h) j

/-- the cell `c` has a column that no designated cell uses -/
def Fresh (z : B → Pl m e → Fin m → Z) (b : B) (f : Pl m e → Fin m → Fin n) (c : Fin m → Z × Fin n) : Prop := ∃ i, ∀ a, (z b a i, f a i) ≠ c i

theorem degree_matQ (z : B → Pl m e → Fin m → Z) (g : B → Pl m e → Fin e → ℝ) (gq : H → Fin e → ℝ) (b : B) (f : Pl m e → Fin m → Fin n) (c : Fin m → Z × Fin n) (h : H)
    (r s : Option (Pl m e)) : (matQ z g gq b f c h r s).totalDegree ≤ 2 := by
  rcases s with _ | j
  · show (1 : MvPolynomial (Col m n Z) ℝ).totalDegree ≤ 2
    rw [totalDegree_one]; omega
  · rcases r with _ | a
    · show (rowP (fun i => ((i, c i) : Col m n Z)) (gq h) j).totalDegree ≤ 2
      exact degree_rowP _ _ _
    · show (rowP (cel z b f a) (g b a) j).totalDegree ≤ 2
      exact degree_rowP _ _ _

/-- the bordered determinant is zero exactly if some form has the value 1 at all the cells, when the designated cells are independent -/
theorem bordered {J : Type} [Fintype J] [DecidableEq J] (R : J → J → ℝ) (q : J → ℝ) (M : Matrix (Option J) (Option J) ℝ)
    (h0 : ∀ r, M r none = 1) (h1 : ∀ a j, M (some a) (some j) = R a j) (h2 : ∀ j, M none (some j) = q j) {w : J → ℝ} (hw : ∀ a, w ⬝ᵥ R a = 1) :
    (w ⬝ᵥ q = 1 → M.det = 0) ∧ ((∀ v : J → ℝ, (∀ a, v ⬝ᵥ R a = 0) → v = 0) → w ⬝ᵥ q ≠ 1 → M.det ≠ 0) := by
  constructor
  · intro hq
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun s => s.elim (-1) w, fun h => ?_, ?_⟩
    · have := congrFun h none; simp at this
    · funext r
      simp only [mulVec, dotProduct, Fintype.sum_option, h0, Option.elim, Pi.zero_apply]
      rcases r with _ | a
      · simp only [h2]
        have : ∑ j, q j * w j = 1 := by rw [← hq]; simp only [dotProduct, mul_comm]
        linarith
      · simp only [h1]
        have : ∑ j, R a j * w j = 1 := by rw [← hw a]; simp only [dotProduct, mul_comm]
        linarith
  · intro ind hq hd
    obtain ⟨u, u0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    let v : J → ℝ := fun j => u (some j)
    have e1 : ∀ a, u none + v ⬝ᵥ R a = 0 := by
      intro a
      have := congrFun hu (some a)
      simp only [mulVec, dotProduct, Fintype.sum_option, h0, h1, Pi.zero_apply] at this
      simp only [dotProduct, v]; rw [← this]; simp only [mul_comm, one_mul]
    have e2 : u none + v ⬝ᵥ q = 0 := by
      have := congrFun hu none
      simp only [mulVec, dotProduct, Fintype.sum_option, h0, h2, Pi.zero_apply] at this
      simp only [dotProduct, v]; rw [← this]; simp only [mul_comm, one_mul]
    have e3 : v + u none • w = 0 := ind _ fun a => by rw [add_dotProduct, smul_dotProduct, hw a, smul_eq_mul]; linarith [e1 a]
    have e4 : v ⬝ᵥ q + u none * (w ⬝ᵥ q) = 0 := by
      have := congrArg (fun x => x ⬝ᵥ q) e3
      simpa [add_dotProduct, smul_dotProduct] using this
    have e5 : u none = 0 := by
      have : u none * (w ⬝ᵥ q - 1) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hq)
    apply u0
    funext r
    rcases r with _ | a
    · exact e5
    · have := congrFun e3 a
      simpa [v, e5] using this

variable [Fintype B] [Fintype Z] [Fintype H] [DecidableEq Z]

set_option maxHeartbeats 800000 in
/-- **Generic columns.** `S c` is the finite set for the column `c`. `one`, `sq`, `ind`: the centres of the clusters have the form `w0` with squares, and they are independent. See the head of the file. -/
theorem generic_columns (z : B → Pl m e → Fin m → Z) (g : B → Pl m e → Fin e → ℝ) (gq : H → Fin e → ℝ) (ζ : Z → ℝ) (w0 : B → Pl m e → ℝ)
    (one : ∀ b a, w0 b ⬝ᵥ rowv (fun i => ζ (z b a i)) (g b a) = 1) (sq : ∀ b i, w0 b (.inl (i, 1)) ≠ 0)
    (ind : ∀ b (v : Pl m e → ℝ), (∀ a, v ⬝ᵥ rowv (fun i => ζ (z b a i)) (g b a) = 0) → v = 0)
    (S : Col m n Z → Finset ℝ)
    (hS : ∀ c, (Fintype.card B * (n ^ m) ^ (2 * m + e) * ((Fintype.card Z * n) ^ m * Fintype.card H + 1)) * (2 * (2 * m + e + 1)) < (S c).card) :
    ∃ t : Col m n Z → ℝ, (∀ c, t c ∈ S c) ∧ ∀ b (f : Pl m e → Fin m → Fin n),
      (∃! w : Pl m e → ℝ, ∀ a, w ⬝ᵥ rowv (t ∘ cel z b f a) (g b a) = 1) ∧
      ∀ w : Pl m e → ℝ, (∀ a, w ⬝ᵥ rowv (t ∘ cel z b f a) (g b a) = 1) →
        ∀ (c : Fin m → Z × Fin n) (h : H), Fresh z b f c → w ⬝ᵥ rowv (fun i => t (i, c i)) (gq h) ≠ 1 := by
  classical
  let I1 := B × (Pl m e → Fin m → Fin n)
  let I2 := {x : I1 × (Fin m → Z × Fin n) × H // Fresh z x.1.1 x.1.2 x.2.1}
  let Q : I1 ⊕ I2 → MvPolynomial (Col m n Z) ℝ := Sum.elim (fun x => (matP z g x.1 x.2).det) fun x => (matQ z g gq x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2).det
  have cJ : Fintype.card (Pl m e) = 2 * m + e := by simp [mul_comm]
  have hQ : ∀ j, Q j ≠ 0 := by
    rintro (⟨b, f⟩ | ⟨⟨⟨b, f⟩, c, h⟩, i, hi⟩) h0
    · have := congrArg (eval fun c : Col m n Z => ζ c.2.1) h0
      simp only [Q, Sum.elim_inl, map_zero, RingHom.map_det] at this
      obtain ⟨u, u0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 this
      refine u0 (ind b u fun a => ?_)
      have := congrFun hu a
      simp only [mulVec, RingHom.mapMatrix_apply, Pi.zero_apply] at this
      rw [← this, dotProduct_comm]
      congr 1; funext j
      simp only [map_apply, matP, eval_rowP]
      rfl
    · simp only at hi
      -- a value of the new column at which the first form is not 1
      obtain ⟨x, hx⟩ : ∃ x : ℝ, w0 b ⬝ᵥ rowv (Function.update (fun j => ζ (c j).1) i x) (gq h) ≠ 1 := by
        by_contra hc
        push Not at hc
        have a1 := hc 1; have a2 := hc (-1); have a0 := hc 0
        rw [quad] at a1 a2
        exact sq b i (by linarith)
      have := congrArg (eval fun k : Col m n Z => if k = (i, c i) then x else ζ k.2.1) h0
      simp only [Q, Sum.elim_inr, map_zero, RingHom.map_det] at this
      refine (bordered (fun a => rowv (fun i => ζ (z b a i)) (g b a)) (rowv (Function.update (fun j => ζ (c j).1) i x) (gq h)) _ ?_ ?_ ?_ (one b)).2 (ind b) hx this
      · intro r; simp [matQ]
      · intro a j
        simp only [RingHom.mapMatrix_apply, map_apply, matQ, eval_rowP]
        congr 1; funext j'
        simp only [Function.comp, cel]
        refine ite_eq_right_iff.2 fun h => ?_
        exfalso
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, h1⟩ := h
        exact hi a h1
      · intro j
        simp only [RingHom.mapMatrix_apply, map_apply, matQ, eval_rowP]
        congr 1; funext j'
        simp only [Function.comp, Function.update_apply, Prod.mk.injEq]
        by_cases h : j' = i
        · subst h; simp
        · simp [h]
  have hD : ∀ j, (Q j).totalDegree ≤ 2 * (2 * m + e + 1) := by
    rintro (⟨b, f⟩ | ⟨⟨⟨b, f⟩, c, h⟩, _⟩)
    · refine (degree_det _ 2 fun a j => degree_rowP _ _ _).trans ?_
      rw [cJ]; omega
    · refine (degree_det _ 2 fun r s => degree_matQ z g gq b f c h r s).trans ?_
      rw [Fintype.card_option, cJ]; omega
  have c1 : Fintype.card I1 = Fintype.card B * (n ^ m) ^ (2 * m + e) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, cJ]
  have c3 : Fintype.card ((Fin m → Z × Fin n) × H) = (Fintype.card Z * n) ^ m * Fintype.card H := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have c2 : Fintype.card I2 ≤ Fintype.card I1 * Fintype.card ((Fin m → Z × Fin n) × H) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_le_of_injective (fun x : I2 => x.1) Subtype.val_injective
  have card : Fintype.card (I1 ⊕ I2) ≤ Fintype.card B * (n ^ m) ^ (2 * m + e) * ((Fintype.card Z * n) ^ m * Fintype.card H + 1) := by
    rw [Fintype.card_sum]
    rw [c3] at c2
    rw [← c1]
    generalize Fintype.card I1 = u at *
    generalize Fintype.card I2 = v at *
    linarith
  obtain ⟨t, ht, ne⟩ := choose_point Q hQ _ hD S fun c => lt_of_le_of_lt (Nat.mul_le_mul_right _ card) (hS c)
  refine ⟨t, ht, fun b f => ⟨?_, fun w hw c h fr h1 => ?_⟩⟩
  · have d := ne (.inl (b, f))
    simp only [Q, Sum.elim_inl, RingHom.map_det] at d
    have e : ∀ (w : Pl m e → ℝ) a, ((eval t).mapMatrix (matP z g b f) *ᵥ w) a = w ⬝ᵥ rowv (t ∘ cel z b f a) (g b a) := by
      intro w a
      rw [mulVec, dotProduct_comm]
      congr 1; funext j
      simp only [RingHom.mapMatrix_apply, map_apply, matP, eval_rowP]
    have inj := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 d))
    have sur := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 d))
    obtain ⟨w, hw⟩ := sur fun _ => 1
    refine ⟨w, fun a => by rw [← e, hw], fun w' hw' => inj ?_⟩
    rw [hw]; funext a; rw [e, hw' a]
  · refine ne (.inr ⟨((b, f), c, h), fr⟩) ?_
    simp only [Q, Sum.elim_inr, RingHom.map_det]
    refine (bordered (fun a => rowv (t ∘ cel z b f a) (g b a)) (rowv (fun i => t (i, c i)) (gq h)) _ ?_ ?_ ?_ hw).1 h1
    · intro r; simp [matQ]
    · intro a j
      simp only [RingHom.mapMatrix_apply, map_apply, matQ, eval_rowP]
    · intro j
      simp only [RingHom.mapMatrix_apply, map_apply, matQ, eval_rowP]
      rfl

/-- **Few choices for one cap.** See the head of the file. -/
theorem few_choices {z : B → Pl m e → Fin m → Z} {g : B → Pl m e → Fin e → ℝ} {gq : H → Fin e → ℝ} {t : Col m n Z → ℝ} {b : B} (hg : ∀ a, ∃ h, gq h = g b a)
    (gen : ∀ (f : Pl m e → Fin m → Fin n) (w : Pl m e → ℝ), (∀ a, w ⬝ᵥ rowv (t ∘ cel z b f a) (g b a) = 1) →
        ∀ (c : Fin m → Z × Fin n) (h : H), Fresh z b f c → w ⬝ᵥ rowv (fun i => t (i, c i)) (gq h) ≠ 1) (w : Pl m e → ℝ) :
    Nat.card {f : Pl m e → Fin m → Fin n // ∀ a, w ⬝ᵥ rowv (t ∘ cel z b f a) (g b a) = 1} ≤ (2 * m + e) ^ (m * (2 * m + e)) := by
  classical
  let F := {f : Pl m e → Fin m → Fin n // ∀ a, w ⬝ᵥ rowv (t ∘ cel z b f a) (g b a) = 1}
  have cJ : Fintype.card (Pl m e) = 2 * m + e := by simp [mul_comm]
  rcases isEmpty_or_nonempty F with hF | ⟨⟨f0, h0⟩⟩
  · exact (Nat.card_of_isEmpty (α := F)).trans_le (Nat.zero_le _)
  have use : ∀ (f : F) (a : Pl m e) (i : Fin m), ∃ a', (z b a' i, f0 a' i) = (z b a i, f.1 a i) := by
    intro f a i
    obtain ⟨h, hh⟩ := hg a
    by_contra hc
    push Not at hc
    refine gen f0 w h0 (fun i => (z b a i, f.1 a i)) h ⟨i, hc⟩ ?_
    rw [hh]; exact f.2 a
  choose u hu using use
  have inj : Function.Injective u := by
    intro f f' e
    refine Subtype.ext (funext fun a => funext fun i => ?_)
    have h1 := hu f a i
    have h2 := hu f' a i
    rw [e] at h1
    exact (Prod.ext_iff.1 (h1.symm.trans h2)).2
  rw [Nat.card_eq_fintype_card]
  refine (Fintype.card_le_of_injective u inj).trans (le_of_eq ?_)
  rw [Fintype.card_fun, Fintype.card_fun, cJ, Fintype.card_fin, ← pow_mul]

end

end UniquePolytopes.Generic

#print axioms UniquePolytopes.Generic.generic_columns
#print axioms UniquePolytopes.Generic.few_choices
