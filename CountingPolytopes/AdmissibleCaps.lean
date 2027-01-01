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

Definition 3.2 of "Projective uniqueness and the number of convex polytopes": admissible vectors

=== HAND PROOF
A definition has no proof. This file writes Definition 3.2 with the printed formulas (`Admissible`), and it proves that the conditions `AdmE` (even d) and `AdmO` (odd d) of the proofs of Theorem 4.1 are the same conditions in other coordinates (`admissible_even`, `admissible_odd`).

1. Coordinates. The printed form of the cell (t, σ) is T(y; u; h) = h - σu - ∑ a_(t_l) · y_l. For even d there is no u. For odd d the proofs use the coordinates ((y; h - u), 2u). In these coordinates the form for σ = 1 is h' - ∑ a_(t_l) · y_l with h' = h - u, and the form for σ = -1 is h' + 2u - ∑ a_(t_l) · y_l. The map is a linear bijection, and h > 0 becomes 2h' + 2u > 0.

2. Pair caps. The printed vectors D, D', X, X' in the places 1 and l are the vectors of the proofs (`rowCap_eq`, `place_eq`). By Lemma 3.1 the form of (t, σ) is negative at such a vector if and only if the pair (t_1, t_l) is in the printed hole of the cap. So a cell is in no hole of a pair cap if and only if this holds for the holes as lists of pairs (`pairHoles`).

3. Independent forms. Let E have dimension D + 1, let w ≠ 0 be in E, and let S be a set of forms that are 0 at w. The common zeros of S form a space of dimension D + 1 - rank S, and this space contains w. So rank S ≤ D. The rank is D if and only if all common zeros are multiples of w (`rank_iff`). There are D independent forms in S if and only if the rank is D (`indep_iff`). With D = d this shows that (ii) is the condition on the common zeros in the proofs.

4. Linking caps. For σ = 1 and σ = -1 the forms h - ∑ a_(t_l) · y_l on ℝ^(2k+1), for the valid cells (t, σ) whose forms are 0 at (y; u; h), are 0 at the vector (y; h - σu). This vector is not 0, because y and y' are independent. By step 3 with D = 2k the rank is 2k if and only if all common zeros are multiples of (y; h - σu). This is the condition in the proofs (`link_rank`, `link_iff`).

=== STATEMENTS
* Admissible : the printed Definition 3.2, with `cellForm`, `hole`, `rowCap`, `place`, `freeRegion` and `Valid` for the words that it uses.
  Reader verdict: SAME as the printed Definition 3.2. The Lean definition also makes sense for k = 1 and for each n ≥ 1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* admissible_even, admissible_odd : for n ≥ 7 the definition is equivalent to `AdmE` and to `AdmO`.
  Reader verdict: equivalences that connect Definition 3.2 with the conditions of the proofs; the paper has no such sentence. They do not say that admissible vectors exist.
Differences between the statement and the paper: (1) k is written as m + 1. The paper has k ≥ 2, so m ≥ 1. The places 1, …, k have the numbers 0, …, m. (2) δ is a natural number, and u and σ are functions on a set with δ elements. For δ = 0 there is no u and no σ. For δ = 1 each of them is one number. "u ≠ 0" is then the statement that this function is not 0. (3) A residue t is represented by the integer from 0 to n - 1 in the formula a_t; the vector does not depend on this choice. (4) The assumptions of Section 3 that n ≥ 55 is prime to 3 and that k ≥ 2 are not part of the definition. They are hypotheses of the theorems that use it. (5) The classes in {52, …, n - 5} are the residues of the integers c with 52 ≤ c and c + 5 ≤ n.
-/

open Module

namespace CountingPolytopes.GeneralCaps

/-! ## Cells and forms -/

/-- `θ = 2π/n`. -/
noncomputable def angle (n : ℕ) : ℝ := 2 * Real.pi / n

/-- `a_s = (cos sθ, sin sθ)`. -/
noncomputable def dir (n : ℕ) (s : ℝ) : Fin 2 → ℝ := ![Real.cos (s * angle n), Real.sin (s * angle n)]

/-- The space `(ℝ²)^k × ℝ^δ × ℝ`; its vectors are `(y; u; h)`. -/
abbrev Space (k δ : ℕ) : Type := (Fin k → Fin 2 → ℝ) × (Fin δ → ℝ) × ℝ

/-- A cell `(t, σ)`: `k` residues modulo `n` and, for `δ = 1`, a sign. -/
abbrev Cell (k δ n : ℕ) : Type := (Fin k → ZMod n) × (Fin δ → ℤˣ)

/-- The form `h - ∑ a_{t_l} · y_l` on `(ℝ²)^k × ℝ`. -/
noncomputable def planeForm {k n : ℕ} (t : Fin k → ZMod n) : Dual ℝ ((Fin k → Fin 2 → ℝ) × ℝ) where
  toFun x := x.2 - ∑ l, dir n (t l).val ⬝ᵥ x.1 l
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, dotProduct_add, Finset.sum_add_distrib]; ring
  map_smul' c x := by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, dotProduct_smul, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring

/-- The form of a cell: `T_{t,σ}(y; u; h) = h - σ u - ∑ a_{t_l} · y_l`. For `δ = 0` there is no term `σ u`. -/
noncomputable def cellForm {k δ n : ℕ} (s : Cell k δ n) : Dual ℝ (Space k δ) where
  toFun x := x.2.2 - ∑ i, ((s.2 i : ℤ) : ℝ) * x.2.1 i - ∑ l, dir n (s.1 l).val ⬝ᵥ x.1 l
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, dotProduct_add, Finset.sum_add_distrib, mul_add]; ring
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, dotProduct_smul, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c, ← Finset.mul_sum]; ring

/-- The hole of a vector: the set of the cells whose forms are negative at it. -/
def hole {k δ : ℕ} (n : ℕ) (w : Space k δ) : Set (Cell k δ n) := {s | cellForm s w < 0}

/-! ## The pair caps -/

/-- `p = 1 - cos θ`. -/
noncomputable def capP (n : ℕ) : ℝ := 1 - Real.cos (angle n)
/-- `q = cos θ - cos 2θ`. -/
noncomputable def capQ (n : ℕ) : ℝ := Real.cos (angle n) - Real.cos (2 * angle n)
/-- `ϱ = cos (θ/2) - cos (3θ/2)`. -/
noncomputable def capR (n : ℕ) : ℝ := Real.cos (angle n / 2) - Real.cos (3 * angle n / 2)

/-- The space `ℝ² × ℝ² × ℝ` of the caps for `k = 2`, `δ = 0`. -/
abbrev PairSpace : Type := (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ

/-- `D(i,j) = (p a_{i+1/2}, ϱ a_j, p cos (θ/2) + ϱ cos θ)`. -/
noncomputable def capD {n : ℕ} (i j : ZMod n) : PairSpace := (capP n • dir n (i.val + 1 / 2), capR n • dir n j.val, capP n * Real.cos (angle n / 2) + capR n * Real.cos (angle n))
/-- `D'(i,j) = (ϱ a_i, p a_{j+1/2}, ϱ cos θ + p cos (θ/2))`. -/
noncomputable def capD' {n : ℕ} (i j : ZMod n) : PairSpace := (capR n • dir n i.val, capP n • dir n (j.val + 1 / 2), capR n * Real.cos (angle n) + capP n * Real.cos (angle n / 2))
/-- `X(i,j) = (p a_i, q a_j, (p + q) cos θ)`. -/
noncomputable def capX {n : ℕ} (i j : ZMod n) : PairSpace := (capP n • dir n i.val, capQ n • dir n j.val, (capP n + capQ n) * Real.cos (angle n))
/-- `X'(i,j) = (q a_i, p a_j, (p + q) cos θ)`. -/
noncomputable def capX' {n : ℕ} (i j : ZMod n) : PairSpace := (capQ n • dir n i.val, capP n • dir n j.val, (capP n + capQ n) * Real.cos (angle n))

/-- The eight caps of the row `j`: `D(3j+b, j)` for `b = 0, 5, 10`, `D'(3j+b, j)` for `b = 18, 23, 28`, `X(3j+35, j)` and `X'(3j+45, j)`. -/
noncomputable def rowCap {n : ℕ} (j : ZMod n) : Fin 8 → PairSpace :=
  ![capD (3 * j) j, capD (3 * j + 5) j, capD (3 * j + 10) j, capD' (3 * j + 18) j, capD' (3 * j + 23) j, capD' (3 * j + 28) j, capX (3 * j + 35) j, capX' (3 * j + 45) j]

/-- `ι_l` puts `y` in the place `1`, `z` in the place `l`, `h` in the last place, and `0` in all other places. The places `1, …, k` have the numbers `0, …, m`, where `k = m + 1`; the place `l ≥ 2` has the number
`l.succ`. -/
def place {m δ : ℕ} (l : Fin m) (x : PairSpace) : Space (m + 1) δ := (fun i => if i = 0 then x.1 else if i = l.succ then x.2.1 else 0, 0, x.2.2)

/-- The free region: the cells for which all classes `t_1 - 3 t_l`, `2 ≤ l ≤ k`, are in `{52, …, n - 5}`. -/
def freeRegion (m δ n : ℕ) : Set (Cell (m + 1) δ n) := {s | ∀ l : Fin m, ∃ c : ℕ, 52 ≤ c ∧ c + 5 ≤ n ∧ s.1 0 - 3 * s.1 l.succ = (c : ZMod n)}

/-! ## Definition 3.2 -/

/-- A cell is valid if it is in no hole of a pair cap or of one of the `w_m`. -/
def Valid {n m δ M : ℕ} (w : Fin M → Space (m + 1) δ) (s : Cell (m + 1) δ n) : Prop :=
  (∀ (l : Fin m) (j : ZMod n) (c : Fin 8), s ∉ hole n (place l (rowCap j c))) ∧ ∀ a, s ∉ hole n (w a)

/-- **Definition 3.2**, admissible vectors `w_1, …, w_M`, with `k = m + 1`, `δ` in `{0, 1}` and `d = 2k + δ`. -/
structure Admissible (n : ℕ) {m δ M : ℕ} (w : Fin M → Space (m + 1) δ) : Prop where
  /-- all `h > 0` -/
  height : ∀ a, 0 < (w a).2.2
  /-- (i) the holes are not empty -/
  hole_nonempty : ∀ a, (hole n (w a)).Nonempty
  /-- (i) the holes are contained in the free region -/
  hole_free : ∀ a, hole n (w a) ⊆ freeRegion m δ n
  /-- (i) the holes are disjoint -/
  hole_disjoint : ∀ a b, a ≠ b → Disjoint (hole n (w a)) (hole n (w b))
  /-- (ii) for each `a` there are `d` valid cells with independent forms that are `0` at `w_a` -/
  rim : ∀ a, ∃ s : Fin (2 * (m + 1) + δ) → Cell (m + 1) δ n, (∀ i, Valid w (s i) ∧ cellForm (s i) (w a) = 0) ∧ LinearIndependent ℝ fun i => cellForm (s i)
  /-- (iii) for `δ = 1` there are two linking caps -/
  link : δ = 1 → ∃ a b, (w a).2.1 ≠ 0 ∧ (w b).2.1 ≠ 0 ∧ LinearIndependent ℝ ![(w a).1, (w b).1] ∧ ∀ c, c = a ∨ c = b → ∀ σ : Fin δ → ℤˣ,
    finrank ℝ (Submodule.span ℝ {f : Dual ℝ ((Fin (m + 1) → Fin 2 → ℝ) × ℝ) | ∃ t : Fin (m + 1) → ZMod n, Valid w (t, σ) ∧ cellForm (t, σ) (w c) = 0 ∧ f = planeForm t}) = 2 * (m + 1)

/-! ## Independent forms and common zeros -/

section Rank

variable {E ι : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {D : ℕ}

theorem rank_iff (hE : finrank ℝ E = D + 1) (S : Set (Dual ℝ E)) {w : E} (hw : w ≠ 0) (h0 : ∀ f ∈ S, f w = 0) :
    finrank ℝ (Submodule.span ℝ S) ≤ D ∧ (finrank ℝ (Submodule.span ℝ S) = D ↔ ∀ x : E, (∀ f ∈ S, f x = 0) → ∃ c : ℝ, x = c • w) := by
  have key := Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span ℝ S)
  rw [hE] at key
  have mem : ∀ x : E, x ∈ (Submodule.span ℝ S).dualCoannihilator ↔ ∀ f ∈ S, f x = 0 := fun x => by
    rw [Submodule.mem_dualCoannihilator]
    refine ⟨fun h f hf => h f (Submodule.subset_span hf), fun h f hf => ?_⟩
    induction hf using Submodule.span_induction with
    | mem f hf => exact h f hf
    | zero => rfl
    | add f g _ _ hf hg => rw [LinearMap.add_apply, hf, hg, add_zero]
    | smul c f _ hf => rw [LinearMap.smul_apply, hf, smul_zero]
  let w' : (Submodule.span ℝ S).dualCoannihilator := ⟨w, (mem w).2 h0⟩
  have hw' : w' ≠ 0 := fun h => hw (congrArg Subtype.val h)
  have pos : 0 < finrank ℝ (Submodule.span ℝ S).dualCoannihilator := finrank_pos_iff_exists_ne_zero.2 ⟨w', hw'⟩
  refine ⟨by omega, ?_⟩
  rw [show finrank ℝ (Submodule.span ℝ S) = D ↔ finrank ℝ (Submodule.span ℝ S).dualCoannihilator = 1 by omega, finrank_eq_one_iff_of_nonzero' w' hw']
  refine ⟨fun h x hx => ?_, fun h x => ?_⟩
  · obtain ⟨c, hc⟩ := h ⟨x, (mem x).2 hx⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  · obtain ⟨c, hc⟩ := h x.1 ((mem _).1 x.2)
    exact ⟨c, Subtype.ext hc.symm⟩

theorem indep_iff (hE : finrank ℝ E = D + 1) (φ : ι → Dual ℝ E) (P : ι → Prop) {w : E} (hw : w ≠ 0) (h0 : ∀ i, P i → φ i w = 0) :
    (∃ s : Fin D → ι, (∀ i, P (s i)) ∧ LinearIndependent ℝ fun i => φ (s i)) ↔ ∀ x : E, (∀ i, P i → φ i x = 0) → ∃ c : ℝ, x = c • w := by
  obtain ⟨le, iff⟩ := rank_iff hE {f | ∃ i, P i ∧ φ i = f} hw (by rintro _ ⟨i, hi, rfl⟩; exact h0 i hi)
  have e : (∀ x : E, (∀ i, P i → φ i x = 0) → ∃ c : ℝ, x = c • w) ↔ ∀ x : E, (∀ f ∈ {f | ∃ i, P i ∧ φ i = f}, f x = 0) → ∃ c : ℝ, x = c • w :=
    forall_congr' fun x => imp_congr_left ⟨by rintro h _ ⟨i, hi, rfl⟩; exact h i hi, fun h i hi => h _ ⟨i, hi, rfl⟩⟩
  rw [e, ← iff]
  constructor
  · rintro ⟨s, h1, h2⟩
    refine le_antisymm le ?_
    have h3 := finrank_span_eq_card h2
    rw [Fintype.card_fin] at h3
    rw [← h3]
    exact Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, h1 i, rfl⟩))
  · intro h
    obtain ⟨f, h1, -, h3⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ {f | ∃ i, P i ∧ φ i = f}
    choose s h4 h5 using h1
    refine ⟨fun i => s (Fin.cast h.symm i), fun i => h4 _, ?_⟩
    simp only [h5]
    exact h3.comp _ (Fin.cast_injective h.symm)

end Rank

/-! ## Comparison with the definitions of the proofs -/

section Compare

open PT4.Cap PT4.Dim

variable {n m : ℕ}

theorem dir_dot (t : ZMod n) (y : Fin 2 → ℝ) : dir n t.val ⬝ᵥ y = dt t y := by
  rw [dt_apply]; simp [dir, dotProduct, Fin.sum_univ_two, ang, angle, th]

theorem planeForm_eq (t : Fin (m + 1) → ZMod n) : planeForm t = TT t := by
  refine LinearMap.ext fun x => ?_
  rw [TT_apply]
  show x.2 - ∑ l, dir n (t l).val ⬝ᵥ x.1 l = _
  simp only [dir_dot]

theorem cellForm_eq {δ : ℕ} (s : Cell (m + 1) δ n) (x : Space (m + 1) δ) : cellForm s x = TT s.1 (x.1, x.2.2) - ∑ i, ((s.2 i : ℤ) : ℝ) * x.2.1 i := by
  rw [← planeForm_eq]
  show x.2.2 - _ - _ = (x.2.2 - _) - _
  ring

/-- A cap as a vector of `ℝ⁵`. -/
def flat (x : PairSpace) : E5 := ![x.1 0, x.1 1, x.2.1 0, x.2.1 1, x.2.2]

theorem place_eq {δ : ℕ} (l : Fin m) (x : PairSpace) : (((place l x : Space (m + 1) δ).1, (place l x : Space (m + 1) δ).2.2) : Sp (m + 1)) = emb l (flat x) := by
  refine Prod.ext (funext fun i => ?_) rfl
  show (if i = 0 then x.1 else if i = l.succ then x.2.1 else 0) = (Pi.single 0 ![x.1 0, x.1 1] + Pi.single l.succ ![x.2.1 0, x.2.1 1] : Fin (m + 1) → Fin 2 → ℝ) i
  have e : ∀ y : Fin 2 → ℝ, ![y 0, y 1] = y := fun y => by ext j; fin_cases j <;> rfl
  rw [e, e, Pi.add_apply]
  by_cases h0 : i = 0
  · subst h0; rw [ite_eq_left rfl, Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succ_ne_zero l).symm, add_zero]
  · by_cases h1 : i = l.succ
    · rw [ite_eq_right h0, ite_eq_left h1, h1, Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succ_ne_zero l), zero_add]
    · rw [ite_eq_right h0, ite_eq_right h1, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1, add_zero]

theorem half (i : ZMod n) : ((i.val : ℝ) + 1 / 2) * angle n = ang i + th n / 2 := by simp only [angle, ang, th]; ring

theorem dir_half (i : ZMod n) : dir n (i.val + 1 / 2) = ![Real.cos (ang i + th n / 2), Real.sin (ang i + th n / 2)] := by rw [dir, half]

theorem rowCap_eq (j : ZMod n) (c : Fin 8) : flat (rowCap j c) = cap (fam c).1 (fce (c, j)) := by
  have hD : ∀ i j : ZMod n, flat (capD i j) = cap .D (i, j) := fun i j => by
    rw [capD, dir_half]
    ext r; fin_cases r <;> simp [flat, cap, VE, UC, dir, capP, capR, PT4.Cap.p, PT4.Cap.Q, angle, ang, th]
  have hD' : ∀ i j : ZMod n, flat (capD' i j) = cap .D' (i, j) := fun i j => by
    rw [capD', dir_half]
    ext r; fin_cases r <;> simp [flat, cap, UE, VC, dir, capP, capR, PT4.Cap.p, PT4.Cap.Q, angle, ang, th]
  have hX : ∀ i j : ZMod n, flat (capX i j) = cap .X (i, j) := fun i j => by
    ext r; fin_cases r <;> simp [flat, capX, cap, VC, UC, dir, capP, capQ, PT4.Cap.p, PT4.Cap.q, angle, ang, th]
    ring
  have hX' : ∀ i j : ZMod n, flat (capX' i j) = cap .X' (i, j) := fun i j => by
    ext r; fin_cases r <;> simp [flat, capX', cap, VC, UC, dir, capP, capQ, PT4.Cap.p, PT4.Cap.q, angle, ang, th]
    ring
  fin_cases c
  · refine (hD _ _).trans (congrArg _ (Prod.ext ?_ rfl)); simp [fce, fam]
  · refine (hD _ _).trans (congrArg _ (Prod.ext ?_ rfl)); simp [fce, fam]
  · refine (hD _ _).trans (congrArg _ (Prod.ext ?_ rfl)); simp [fce, fam]
  · refine (hD' _ _).trans (congrArg _ (Prod.ext ?_ rfl)); simp [fce, fam]
  · refine (hD' _ _).trans (congrArg _ (Prod.ext ?_ rfl)); simp [fce, fam]
  · refine (hD' _ _).trans (congrArg _ (Prod.ext ?_ rfl)); simp [fce, fam]
  · refine (hX _ _).trans (congrArg _ (Prod.ext ?_ rfl)); simp [fce, fam]
  · refine (hX' _ _).trans (congrArg _ (Prod.ext ?_ rfl)); simp [fce, fam]

/-- The hole of a pair cap is the hole of the table of Lemma 3.1. -/
theorem pairHole [NeZero n] (hn : 7 ≤ n) {δ : ℕ} (s : Cell (m + 1) δ n) (l : Fin m) (j : ZMod n) (c : Fin 8) :
    s ∈ hole n (place l (rowCap j c)) ↔ InHole (fam c).1 (fce (c, j)) (s.1 0, s.1 l.succ) := by
  have hk : (fam c).1 ≠ .O := by fin_cases c <;> decide
  have e : cellForm s (place l (rowCap j c)) = T (s.1 0, s.1 l.succ) (cap (fam c).1 (fce (c, j))) := by
    rw [cellForm_eq, place_eq, TT_emb, rowCap_eq]
    simp [place]
  show cellForm s _ < 0 ↔ _
  rw [e]
  obtain ⟨h1, h2, h3⟩ := (CountingPolytopes.lem_holes hn (fam c).1 hk (fce (c, j))).1 (s.1 0, s.1 l.succ)
  refine ⟨fun h => ?_, h1⟩
  by_contra hh
  by_cases hb : InBd (fam c).1 (fce (c, j)) (s.1 0, s.1 l.succ)
  · exact h.ne (h2 hb)
  · exact h.not_gt (h3 hh hb)

theorem pairHoles [NeZero n] (hn : 7 ≤ n) {δ : ℕ} (s : Cell (m + 1) δ n) :
    (∀ (l : Fin m) (j : ZMod n) (c : Fin 8), s ∉ hole n (place l (rowCap j c))) ↔ FVd s.1 := by
  simp only [pairHole hn]
  exact ⟨fun h l a => h l a.2 a.1, fun h l j c => h l (c, j)⟩

/-! ### Even dimension -/

/-- For `δ = 0` the space is `(ℝ²)^k × ℝ`. -/
def evenChart (k : ℕ) : Space k 0 ≃ₗ[ℝ] Sp k where
  toFun x := (x.1, x.2.2)
  invFun x := (x.1, 0, x.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) rfl)
  right_inv _ := rfl

theorem even_form (s : Cell (m + 1) 0 n) (x : Space (m + 1) 0) : cellForm s x = TT s.1 (evenChart _ x) := by
  rw [cellForm_eq]; simp [evenChart]

theorem even_hole (t : Fin (m + 1) → ZMod n) (x : Space (m + 1) 0) : (t, 1) ∈ hole n x ↔ TT t (evenChart _ x) < 0 := by
  show cellForm _ _ < 0 ↔ _
  rw [even_form]

theorem finrank_plane (k : ℕ) : finrank ℝ (Sp k) = 2 * k + 1 := by
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype]
  simp [mul_comm]

theorem even_valid [NeZero n] (hn : 7 ≤ n) {M : ℕ} (w : Fin M → Space (m + 1) 0) (s : Cell (m + 1) 0 n) :
    Valid w s ↔ Vl (fun a => evenChart _ (w a)) s.1 := by
  refine and_congr (pairHoles hn s) (forall_congr' fun a => ?_)
  show ¬ cellForm s (w a) < 0 ↔ _
  rw [even_form, not_lt]

/-- For even `d` Definition 3.2 is the condition `AdmE` of Theorem 4.1. -/
theorem admissible_even [NeZero n] (hn : 7 ≤ n) {M : ℕ} (w : Fin M → Space (m + 1) 0) : Admissible n w ↔ AdmE n fun a => evenChart _ (w a) := by
  have all : ∀ {P : Cell (m + 1) 0 n → Prop}, (∀ s, P s) ↔ ∀ t, P (t, 1) := fun {P} => ⟨fun h t => h _, fun h s => by
    rw [show s = (s.1, 1) from Prod.ext rfl (Subsingleton.elim _ _)]; exact h _⟩
  have rim : (∀ a, 0 < (w a).2.2) → ((∀ a, ∃ s : Fin (2 * (m + 1) + 0) → Cell (m + 1) 0 n, (∀ i, Valid w (s i) ∧ cellForm (s i) (w a) = 0) ∧ LinearIndependent ℝ fun i => cellForm (s i)) ↔
      ∀ a (x : Sp (m + 1)), (∀ t : Ce (m + 1) n, Vl (fun a => evenChart _ (w a)) t → TT t (evenChart _ (w a)) = 0 → TT t x = 0) → ∃ c : ℝ, x = c • evenChart _ (w a)) := fun ht => by
    refine forall_congr' fun a => ?_
    rw [indep_iff (D := 2 * (m + 1) + 0) (w := w a) ((evenChart _).finrank_eq.trans (finrank_plane _)) (fun s : Cell (m + 1) 0 n => cellForm s) (fun s => Valid w s ∧ cellForm s (w a) = 0)
      (fun h => (ht a).ne' (by rw [h]; rfl)) (fun s h => h.2)]
    refine Iff.trans ?_ (evenChart (m + 1)).surjective.forall.symm
    refine forall_congr' fun x => imp_congr ?_ (exists_congr fun c => ?_)
    · rw [all]
      refine forall_congr' fun t => ?_
      rw [even_valid hn, even_form, even_form, and_imp]
    · rw [← map_smul, (evenChart (m + 1)).injective.eq_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, -⟩
    refine ⟨h1, fun a => ?_, fun a b t ha hb => ?_, fun a t ha => ?_, (rim h1).1 h5⟩
    · obtain ⟨s, hs⟩ := h2 a
      exact ⟨s.1, by rw [← even_form]; exact hs⟩
    · by_contra hab
      exact Set.disjoint_left.1 (h4 a b hab) ((even_hole t _).2 ha) ((even_hole t _).2 hb)
    · exact h3 a ((even_hole t _).2 ha)
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, fun a => ?_, fun a s hs => ?_, fun a b hab => ?_, (rim h1).2 h5, fun h => absurd h (by norm_num)⟩
    · obtain ⟨t, ht⟩ := h2 a
      exact ⟨(t, 1), by show cellForm _ _ < 0; rw [even_form]; exact ht⟩
    · change cellForm s _ < 0 at hs
      rw [even_form] at hs
      exact h4 a s.1 hs
    · refine Set.disjoint_left.2 fun s ha hb => hab ?_
      change cellForm s _ < 0 at ha hb
      rw [even_form] at ha hb
      exact h3 a b s.1 ha hb

/-! ### Odd dimension -/

/-- For `δ = 1` the coordinates of the proofs are `((y; h - u), 2u)`. -/
noncomputable def oddChart (k : ℕ) : Space k 1 ≃ₗ[ℝ] Sp k × ℝ where
  toFun x := ((x.1, x.2.2 - x.2.1 0), 2 * x.2.1 0)
  invFun x := (x.1.1, fun _ => x.2 / 2, x.1.2 + x.2 / 2)
  map_add' x y := by
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · show x.2.2 + y.2.2 - (x.2.1 0 + y.2.1 0) = x.2.2 - x.2.1 0 + (y.2.2 - y.2.1 0); ring
    · show 2 * (x.2.1 0 + y.2.1 0) = 2 * x.2.1 0 + 2 * y.2.1 0; ring
  map_smul' c x := by
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · show c * x.2.2 - c * x.2.1 0 = c * (x.2.2 - x.2.1 0); ring
    · show 2 * (c * x.2.1 0) = c * (2 * x.2.1 0); ring
  left_inv x := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_)
    · rw [Subsingleton.elim i 0]; show 2 * x.2.1 0 / 2 = x.2.1 0; ring
    · show x.2.2 - x.2.1 0 + 2 * x.2.1 0 / 2 = x.2.2; ring
  right_inv x := by
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · show x.1.2 + x.2 / 2 - x.2 / 2 = x.1.2; ring
    · show 2 * (x.2 / 2) = x.2; ring

/-- The sign `1` is `false` and the sign `-1` is `true`. -/
def signOf (b : Bool) : Fin 1 → ℤˣ := fun _ => if b then -1 else 1

theorem sign_cases (σ : Fin 1 → ℤˣ) : ∃ b, σ = signOf b := by
  rcases Int.units_eq_one_or (σ 0) with h | h
  · exact ⟨false, funext fun i => by rw [Subsingleton.elim i 0, h]; rfl⟩
  · exact ⟨true, funext fun i => by rw [Subsingleton.elim i 0, h]; rfl⟩

theorem odd_form (t : Fin (m + 1) → ZMod n) (b : Bool) (x : Space (m + 1) 1) : cellForm (t, signOf b) x = TO (t, b) (oddChart _ x) := by
  rw [cellForm_eq]
  cases b
  · rw [TO_false, TT_apply, TT_apply]; simp [oddChart, signOf]; ring
  · rw [TO_true, TT_apply, TT_apply]; simp [oddChart, signOf]; ring

theorem odd_hole (t : Fin (m + 1) → ZMod n) (b : Bool) (x : Space (m + 1) 1) : (t, signOf b) ∈ hole n x ↔ TO (t, b) (oddChart _ x) < 0 := by
  show cellForm _ _ < 0 ↔ _
  rw [odd_form]

theorem odd_valid [NeZero n] (hn : 7 ≤ n) {M : ℕ} (w : Fin M → Space (m + 1) 1) (t : Fin (m + 1) → ZMod n) (b : Bool) :
    Valid w (t, signOf b) ↔ Vlo (fun a => oddChart _ (w a)) (t, b) := by
  refine and_congr (pairHoles hn _) (forall_congr' fun a => ?_)
  show ¬ cellForm _ (w a) < 0 ↔ _
  rw [odd_form, not_lt]

/-- The rank condition of (iii) for one vector and one sign, as a condition on the common zeros. -/
theorem link_rank [NeZero n] (hn : 7 ≤ n) {M : ℕ} (w : Fin M → Space (m + 1) 1) (a : Fin M) (hy : (w a).1 ≠ 0) (b : Bool) {z : Sp (m + 1)} (hz : z.1 = (w a).1)
    (hv : ∀ t : Fin (m + 1) → ZMod n, TO (t, b) (oddChart _ (w a)) = TT t z) :
    finrank ℝ (Submodule.span ℝ {f : Dual ℝ ((Fin (m + 1) → Fin 2 → ℝ) × ℝ) | ∃ t : Fin (m + 1) → ZMod n, Valid w (t, signOf b) ∧ cellForm (t, signOf b) (w a) = 0 ∧ f = planeForm t}) = 2 * (m + 1) ↔
      ∀ x : Sp (m + 1), (∀ t : Ce (m + 1) n, Vlo (fun a => oddChart _ (w a)) (t, b) → TO (t, b) (oddChart _ (w a)) = 0 → TT t x = 0) → ∃ c : ℝ, x = c • z := by
  rw [(rank_iff (D := 2 * (m + 1)) (finrank_plane _) _ (w := z) (fun h => hy (by rw [← hz, h]; rfl)) (by
    rintro _ ⟨t, -, h, rfl⟩
    rw [planeForm_eq, ← hv, ← odd_form]; exact h)).2]
  refine forall_congr' fun x => imp_congr_left ?_
  constructor
  · intro h t h1 h2
    rw [← planeForm_eq]
    exact h _ ⟨t, (odd_valid hn w t b).2 h1, by rw [odd_form]; exact h2, rfl⟩
  · rintro h _ ⟨t, h1, h2, rfl⟩
    rw [planeForm_eq]
    exact h t ((odd_valid hn w t b).1 h1) (by rw [← odd_form]; exact h2)

theorem link_iff [NeZero n] (hn : 7 ≤ n) {M : ℕ} (w : Fin M → Space (m + 1) 1) (a : Fin M) (hy : (w a).1 ≠ 0) :
    ((w a).2.1 ≠ 0 ∧ ∀ σ : Fin 1 → ℤˣ,
      finrank ℝ (Submodule.span ℝ {f : Dual ℝ ((Fin (m + 1) → Fin 2 → ℝ) × ℝ) | ∃ t : Fin (m + 1) → ZMod n, Valid w (t, σ) ∧ cellForm (t, σ) (w a) = 0 ∧ f = planeForm t}) = 2 * (m + 1)) ↔
      Lk n (fun a => oddChart _ (w a)) a := by
  have hu : (w a).2.1 ≠ 0 ↔ (oddChart _ (w a)).2 ≠ 0 := by
    show _ ↔ 2 * (w a).2.1 0 ≠ 0
    refine not_congr ⟨fun h => by rw [h]; simp, fun h => funext fun i => ?_⟩
    rw [Subsingleton.elim i 0]; simpa using h
  refine and_congr hu ?_
  rw [show (∀ σ : Fin 1 → ℤˣ, finrank ℝ (Submodule.span ℝ {f : Dual ℝ ((Fin (m + 1) → Fin 2 → ℝ) × ℝ) | ∃ t : Fin (m + 1) → ZMod n, Valid w (t, σ) ∧ cellForm (t, σ) (w a) = 0 ∧ f = planeForm t}) = 2 * (m + 1)) ↔
    ∀ b, finrank ℝ (Submodule.span ℝ {f : Dual ℝ ((Fin (m + 1) → Fin 2 → ℝ) × ℝ) | ∃ t : Fin (m + 1) → ZMod n, Valid w (t, signOf b) ∧ cellForm (t, signOf b) (w a) = 0 ∧ f = planeForm t}) = 2 * (m + 1) from
    ⟨fun h b => h _, fun h σ => by obtain ⟨b, rfl⟩ := sign_cases σ; exact h b⟩, Bool.forall_bool]
  refine and_congr (link_rank hn w a hy false rfl fun t => TO_false _ _) (link_rank hn w a hy true (z := (oddChart _ (w a)).1 + (oddChart _ (w a)).2 • ctrS (m + 1)) ?_ fun t => ?_)
  · show (w a).1 + (2 * (w a).2.1 0) • (0 : Fin (m + 1) → Fin 2 → ℝ) = (w a).1
    rw [smul_zero, add_zero]
  · rw [TO_true, map_add, map_smul, TT_apply t (ctrS (m + 1))]
    simp [ctrS]

/-- For odd `d` Definition 3.2 is the condition `AdmO` of Theorem 4.1. -/
theorem admissible_odd [NeZero n] (hn : 7 ≤ n) {M : ℕ} (w : Fin M → Space (m + 1) 1) : Admissible n w ↔ AdmO n fun a => oddChart _ (w a) := by
  have all : ∀ {P : Cell (m + 1) 1 n → Prop}, (∀ s, P s) ↔ ∀ s : Ce (m + 1) n × Bool, P (s.1, signOf s.2) := fun {P} => ⟨fun h s => h _, fun h s => by
    obtain ⟨b, hb⟩ := sign_cases s.2
    rw [show s = (s.1, signOf b) from Prod.ext rfl hb]; exact h (s.1, b)⟩
  have ht : ∀ a, 0 < (w a).2.2 ↔ 0 < 2 * (oddChart _ (w a)).1.2 + (oddChart _ (w a)).2 := fun a => by
    show _ ↔ 0 < 2 * ((w a).2.2 - (w a).2.1 0) + 2 * (w a).2.1 0
    constructor <;> intro h <;> linarith
  have rim : (∀ a, 0 < (w a).2.2) → ((∀ a, ∃ s : Fin (2 * (m + 1) + 1) → Cell (m + 1) 1 n, (∀ i, Valid w (s i) ∧ cellForm (s i) (w a) = 0) ∧ LinearIndependent ℝ fun i => cellForm (s i)) ↔
      ∀ a (x : Sp (m + 1) × ℝ), (∀ s : Ce (m + 1) n × Bool, Vlo (fun a => oddChart _ (w a)) s → TO s (oddChart _ (w a)) = 0 → TO s x = 0) → ∃ c : ℝ, x = c • oddChart _ (w a)) := fun ht => by
    refine forall_congr' fun a => ?_
    rw [indep_iff (w := w a) ((oddChart _).finrank_eq.trans (by rw [Module.finrank_prod, finrank_plane, Module.finrank_self])) (fun s : Cell (m + 1) 1 n => cellForm s) (fun s => Valid w s ∧ cellForm s (w a) = 0)
      (fun h => (ht a).ne' (by rw [h]; rfl)) (fun s h => h.2)]
    refine Iff.trans ?_ (oddChart (m + 1)).surjective.forall.symm
    refine forall_congr' fun x => imp_congr ?_ (exists_congr fun c => ?_)
    · rw [all]
      refine forall_congr' fun s => ?_
      rw [odd_valid hn, odd_form, odd_form, and_imp]
    · rw [← map_smul, (oddChart (m + 1)).injective.eq_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun a => (ht a).1 (h1 a), fun a => ?_, fun a b s ha hb => ?_, fun a s ha => ?_, (rim h1).1 h5, ?_⟩
    · obtain ⟨⟨t, σ⟩, hs⟩ := h2 a
      obtain ⟨b, rfl⟩ := sign_cases σ
      exact ⟨(t, b), by rw [← odd_form]; exact hs⟩
    · by_contra hab
      exact Set.disjoint_left.1 (h4 a b hab) ((odd_hole s.1 s.2 _).2 ha) ((odd_hole s.1 s.2 _).2 hb)
    · exact h3 a ((odd_hole s.1 s.2 _).2 ha)
    · obtain ⟨a, b, ua, ub, li, h⟩ := h6 rfl
      have ya : (w a).1 ≠ 0 := li.ne_zero 0
      have yb : (w b).1 ≠ 0 := li.ne_zero 1
      refine ⟨a, b, (link_iff hn w a ya).1 ⟨ua, h a (Or.inl rfl)⟩, (link_iff hn w b yb).1 ⟨ub, h b (Or.inr rfl)⟩, fun r s e => ?_⟩
      have := LinearIndependent.pair_iff.1 li r (-s) (by rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero]; exact e)
      exact ⟨this.1, neg_eq_zero.1 this.2⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have h1 := fun a => (ht a).2 (h1 a)
    refine ⟨h1, fun a => ?_, fun a s hs => ?_, fun a b hab => ?_, (rim h1).2 h5, fun _ => ?_⟩
    · obtain ⟨s, hs⟩ := h2 a
      exact ⟨(s.1, signOf s.2), by show cellForm _ _ < 0; rw [odd_form]; exact hs⟩
    · obtain ⟨t, σ⟩ := s
      obtain ⟨b, rfl⟩ := sign_cases σ
      change cellForm _ _ < 0 at hs
      rw [odd_form] at hs
      exact h4 a (t, b) hs
    · refine Set.disjoint_left.2 fun s ha hb => hab ?_
      obtain ⟨t, σ⟩ := s
      obtain ⟨c, rfl⟩ := sign_cases σ
      change cellForm _ _ < 0 at ha hb
      rw [odd_form] at ha hb
      exact h3 a b (t, c) ha hb
    · obtain ⟨a, b, la, lb, li⟩ := h6
      have li' : LinearIndependent ℝ ![(w a).1, (w b).1] := LinearIndependent.pair_iff.2 fun r s e => by
        have := li r (-s) (by rw [neg_smul, ← sub_eq_zero, sub_neg_eq_add]; exact e)
        exact ⟨this.1, neg_eq_zero.1 this.2⟩
      have ka := (link_iff hn w a (li'.ne_zero 0)).2 la
      have kb := (link_iff hn w b (li'.ne_zero 1)).2 lb
      refine ⟨a, b, ka.1, kb.1, li', ?_⟩
      rintro c (rfl | rfl) σ
      exacts [ka.2 σ, kb.2 σ]

end Compare

end CountingPolytopes.GeneralCaps
