/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.GivenField.PairSpan
public import Library.NumberFields.Main
public import Library.NumberFields.Down

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The space of the product

=== STATEMENTS
The space `Sp m` of the vectors with the constant, the two functions of each of the `m` columns and the two functions of the row, of dimension `2m + 3`; the form `Phi x z` of a cell; the inclusion `emb l` of the space `ℝ^5` of the pair `l`; `big`: three large columns are valid in each row; `ker_dim`: the common kernel of a triangular table of forms; `scale`: two maps that agree up to factors on four rows agree up to one factor on the functions of the row.

=== HAND PROOF
Direct computation. For `ker_dim`: the forms are independent, because their table on the given vectors is triangular.

=== FIDELITY
A step of the proof of `even_dimensions` in `GivenFieldCount.lean`, which is Theorem 6.2 of the paper for even `d`. The printed proof takes the same way; nobody has compared this module with it line by line. No published result is assumed. The paper has these objects for regular polygons in Section 5; here the columns are the columns of an arithmetic system.
-/

open Module

namespace UniquePolytopes.Product

open PT4.Red PT4.Arith

/-! ### 1. The space, the forms and the pairs -/

/-- the space of the functions `c + ∑ (a_i x_i + b_i x_i ^ 2) + a z + b z ^ 2` of `m` columns and one row -/
abbrev Sp (m : ℕ) : Type := Option ((Fin m × Fin 2) ⊕ Fin 2) → ℝ

/-- the value at the point `(x, z)` -/
noncomputable def Phi {m : ℕ} (x : Fin m → ℝ) (z : ℝ) : Dual ℝ (Sp m) where
  toFun y := y none + ∑ i, (y (some (.inl (i, 0))) * x i + y (some (.inl (i, 1))) * x i ^ 2) + y (some (.inr 0)) * z + y (some (.inr 1)) * z ^ 2
  map_add' a b := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have : ∑ i, (c * a (some (.inl (i, 0))) * x i + c * a (some (.inl (i, 1))) * x i ^ 2) = c * ∑ i, (a (some (.inl (i, 0))) * x i + a (some (.inl (i, 1))) * x i ^ 2) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring

theorem Phi_apply {m : ℕ} (x : Fin m → ℝ) (z : ℝ) (y : Sp m) :
    Phi x z y = y none + ∑ i, (y (some (.inl (i, 0))) * x i + y (some (.inl (i, 1))) * x i ^ 2) + y (some (.inr 0)) * z + y (some (.inr 1)) * z ^ 2 := rfl

/-- the functions of the column at the place `l` and of the row -/
def emb {m : ℕ} (l : Fin m) : (Fin 5 → ℝ) →ₗ[ℝ] Sp m where
  toFun e j := match j with
    | none => e 0
    | some (.inl (i, k)) => if i = l then (if k = 0 then e 1 else e 2) else 0
    | some (.inr k) => if k = 0 then e 3 else e 4
  map_add' a b := by
    funext j
    rcases j with _ | ⟨i, k⟩ | k
    · rfl
    · simp only [Pi.add_apply]; split_ifs <;> simp
    · simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c a := by
    funext j
    rcases j with _ | ⟨i, k⟩ | k
    · rfl
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem Phi_emb {m : ℕ} (x : Fin m → ℝ) (z : ℝ) (l : Fin m) (e : Fin 5 → ℝ) : Phi x z (emb l e) = T (pt (x l)) (pt z) e := by
  rw [Phi_apply, Finset.sum_eq_single l]
  · simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, T, pt]; simp; ring
  · intro i _ hi
    simp [emb, hi]
  · simp

/-- the part of a function that does not depend on the columns -/
def rowPart {m : ℕ} : Sp m →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun y := ![y none, 0, 0, y (some (.inr 0)), y (some (.inr 1))]
  map_add' a b := by funext k; fin_cases k <;> simp
  map_smul' c a := by funext k; fin_cases k <;> simp

/-- the part that depends on the column at the place `l` -/
def colPart {m : ℕ} (l : Fin m) : Sp m →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun y := ![0, y (some (.inl (l, 0))), y (some (.inl (l, 1))), 0, 0]
  map_add' a b := by funext k; fin_cases k <;> simp
  map_smul' c a := by funext k; fin_cases k <;> simp

theorem rowPart_emb {m : ℕ} (l : Fin m) (e : Fin 5 → ℝ) : rowPart (emb l e) = ![e 0, 0, 0, e 3, e 4] := by
  funext k; fin_cases k <;> simp [rowPart, emb]

theorem colPart_emb {m : ℕ} (l i : Fin m) (e : Fin 5 → ℝ) : colPart i (emb l e) = if i = l then ![0, e 1, e 2, 0, 0] else 0 := by
  split_ifs with h
  · subst h; funext k; fin_cases k <;> simp [colPart, emb]
  · funext k; fin_cases k <;> simp [colPart, emb, h]

/-- each function is a sum of functions of the pairs -/
theorem decomp {m : ℕ} (l0 : Fin m) (y : Sp m) : y = emb l0 (rowPart y) + ∑ i, emb i (colPart i y) := by
  funext j
  rw [Pi.add_apply, Finset.sum_apply]
  rcases j with _ | ⟨i, k⟩ | k
  · simp [emb, rowPart, colPart]
  · rw [Finset.sum_eq_single i]
    · fin_cases k <;> simp [emb, rowPart, colPart]
    · intro a _ ha; simp [emb, Ne.symm ha]
    · simp
  · fin_cases k <;> simp [emb, rowPart, colPart]

/-- two linear maps are equal if they agree on the functions of each pair -/
theorem ext_emb {m : ℕ} (hm : 0 < m) {E : Type} [AddCommGroup E] [Module ℝ E] {A B : Sp m →ₗ[ℝ] E} (h : ∀ l e, A (emb l e) = B (emb l e)) : A = B := by
  refine LinearMap.ext fun y => ?_
  rw [decomp ⟨0, hm⟩ y, map_add, map_add, map_sum, map_sum, h]
  congr 1
  exact Finset.sum_congr rfl fun i _ => h _ _

theorem finrank_Sp (m : ℕ) : finrank ℝ (Sp m) = 2 * m + 3 := by simp; ring

/-! ### 2. The sides and the forms of the cells -/

/-- the side with the number `i` has its roots at the columns `i` and `i + 1` -/
theorem side_root {n : ℕ} [NeZero n] (hn : 1 < n) (f : ℕ → ℝ) (i : ZMod n) : ∃ k : ℝ, k ≠ 0 ∧ side n f i.val 0 = k * (f i.val * f (i + 1).val) ∧
    side n f i.val 1 = k * (-(f i.val + f (i + 1).val)) ∧ side n f i.val 2 = k := by
  rw [puValSucc hn]
  by_cases h : i.val + 1 < n
  · exact ⟨1, one_ne_zero, by simp [side, h]⟩
  · refine ⟨-1, by norm_num, ?_⟩
    simp [side, h]

/-- a linear form that is zero at two consecutive sides is a multiple of the value at the common root -/
theorem quad_form {n : ℕ} [NeZero n] (hn : 3 ≤ n) {f : ℕ → ℝ} (hf : ∀ a b, a < n → b < n → f a = f b → a = b) (t : ZMod n) {p0 p1 p2 : ℝ}
    (h1 : p0 * side n f (t - 1).val 0 + p1 * side n f (t - 1).val 1 + p2 * side n f (t - 1).val 2 = 0)
    (h2 : p0 * side n f t.val 0 + p1 * side n f t.val 1 + p2 * side n f t.val 2 = 0) : p1 = p0 * f t.val ∧ p2 = p0 * f t.val ^ 2 := by
  obtain ⟨k, k0, a0, a1, a2⟩ := side_root (by omega) f (t - 1)
  obtain ⟨k', k0', b0, b1, b2⟩ := side_root (by omega) f t
  rw [a0, a1, a2, sub_add_cancel] at h1
  rw [b0, b1, b2] at h2
  have e1 : p0 * (f (t - 1).val * f t.val) - p1 * (f (t - 1).val + f t.val) + p2 = 0 := mul_left_cancel₀ k0 (by linear_combination h1)
  have e2 : p0 * (f t.val * f (t + 1).val) - p1 * (f t.val + f (t + 1).val) + p2 = 0 := mul_left_cancel₀ k0' (by linear_combination h2)
  have ne : f (t - 1).val - f (t + 1).val ≠ 0 := by
    intro h
    have := ZMod.val_injective n (hf _ _ (ZMod.val_lt _) (ZMod.val_lt _) (sub_eq_zero.1 h))
    have h2 : ((2 : ℕ) : ZMod n) ≠ 0 := by
      intro h
      rw [CharP.cast_eq_zero_iff (ZMod n) n 2] at h
      have := Nat.le_of_dvd (by norm_num) h
      omega
    exact h2 (by push_cast; linear_combination -this)
  have e3 : p0 * f t.val - p1 = 0 := mul_left_cancel₀ ne (by linear_combination e1 - e2)
  refine ⟨by linarith, ?_⟩
  have : p1 = p0 * f t.val := by linarith
  rw [this] at e1; linear_combination e1

section
variable {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell}

/-- a linear form that is zero at the four sides on a cell is a multiple of the form of the cell -/
theorem cell_form (hA : PT4.Cls.Sys0 N1 M1 X C) (φ : Dual ℝ (Fin 5 → ℝ)) (t : ZMod (nn N1 X)) (r : ZMod (mm M1))
    (a1 : φ (vec N1 M1 X C (.inl (t - 1))) = 0) (a2 : φ (vec N1 M1 X C (.inl t)) = 0)
    (b1 : φ (vec N1 M1 X C (.inr (.inl (r - 1)))) = 0) (b2 : φ (vec N1 M1 X C (.inr (.inl r))) = 0) (e : Fin 5 → ℝ) :
    φ e = φ (Pi.single 0 1) * TT N1 M1 X t r e := by
  have d : ∀ e : Fin 5 → ℝ, φ e = φ (Pi.single 0 1) * e 0 + φ (Pi.single 1 1) * e 1 + φ (Pi.single 2 1) * e 2 + φ (Pi.single 3 1) * e 3 + φ (Pi.single 4 1) * e 4 := by
    intro e
    conv_lhs => rw [show e = ∑ k, e k • (Pi.single k (1 : ℝ) : Fin 5 → ℝ) by
      funext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum, Fin.sum_univ_five]
    simp only [map_smul, smul_eq_mul]; ring
  rw [d] at a1 a2 b1 b2
  simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero] at a1 a2 b1 b2
  obtain ⟨h1, h2⟩ := quad_form (by simp only [nn]; omega) (f := col N1 X) (fun a b ha hb h => col_inj hA.hX ha hb h) t a1 a2
  obtain ⟨h3, h4⟩ := quad_form (by simp only [mm]; omega) (f := fun k : ℕ => (k : ℝ)) (fun a b _ _ h => by exact_mod_cast h) r b1 b2
  rw [d e, h1, h2, h3, h4]
  simp only [TT, T, pt]; ring

/-- in each row there are three valid integer columns with values at least `N1`, two of them neighbours -/
theorem big (hA : PT4.Cls.Sys0 N1 M1 X C) (r : ZMod (mm M1)) : ∃ c c' : ZMod (nn N1 X), ok N1 M1 X C c r ∧ ok N1 M1 X C (c + 1) r ∧ ok N1 M1 X C c' r ∧ c' ≠ c ∧ c' ≠ c + 1 ∧
    (N1 : ℝ) ≤ col N1 X c.val ∧ (N1 : ℝ) ≤ col N1 X (c + 1).val ∧ (N1 : ℝ) ≤ col N1 X c'.val := by
  have hr := ZMod.val_lt r
  have er : ((r.val : ℕ) : ZMod (mm M1)) = r := ZMod.natCast_zmod_val r
  have v : ∀ q : ℕ, q ≤ 100 → (N1 : ℝ) ≤ col N1 X ((N1 + q + X.card : ℕ) : ZMod (nn N1 X)).val := by
    intro q hq
    rw [vt (by simp only [nn]; omega), show N1 + q + X.card = N1 + X.card + q by ring, col_big hA.hX q hq]
    have : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    linarith
  have s : ∀ q : ℕ, ((N1 + q + X.card : ℕ) : ZMod (nn N1 X)) + 1 = ((N1 + (q + 1) + X.card : ℕ) : ZMod (nn N1 X)) := by intro q; push_cast; ring
  have ne : ∀ a b : ℕ, a ≤ 100 → b ≤ 100 → a ≠ b → ((N1 + a + X.card : ℕ) : ZMod (nn N1 X)) ≠ ((N1 + b + X.card : ℕ) : ZMod (nn N1 X)) := fun a b ha hb h =>
    cast_ne (by simp only [nn]; omega) (by simp only [nn]; omega) (by omega)
  have key : ∀ a b : ℕ, a + 1 ≤ 100 → b ≤ 100 → b ≠ a → b ≠ a + 1 → (∀ q, (q = a ∨ q = a + 1 ∨ q = b) → ok N1 M1 X C ((N1 + q + X.card : ℕ) : ZMod (nn N1 X)) r) →
      ∃ c c' : ZMod (nn N1 X), ok N1 M1 X C c r ∧ ok N1 M1 X C (c + 1) r ∧ ok N1 M1 X C c' r ∧ c' ≠ c ∧ c' ≠ c + 1 ∧
        (N1 : ℝ) ≤ col N1 X c.val ∧ (N1 : ℝ) ≤ col N1 X (c + 1).val ∧ (N1 : ℝ) ≤ col N1 X c'.val := by
    intro a b ha hb h1 h2 h
    refine ⟨((N1 + a + X.card : ℕ) : ZMod (nn N1 X)), ((N1 + b + X.card : ℕ) : ZMod (nn N1 X)), h a (.inl rfl), ?_, h b (.inr (.inr rfl)), ne _ _ hb (by omega) h1, ?_, v a (by omega), ?_, v b hb⟩
    · rw [s]; exact h _ (.inr (.inl rfl))
    · rw [s]; exact ne _ _ hb ha h2
    · rw [s]; exact v _ ha
  by_cases hz : r.val < M1 ∨ M1 + 34 < r.val
  · refine key 96 98 (by omega) (by omega) (by omega) (by omega) fun q hq => ?_
    rw [← er]; exact PT4.Acn.ok1' (PT4.Cls.toSys hA) (by omega) hz hr
  · push Not at hz
    rcases Nat.mod_two_eq_zero_or_one r.val with h | h
    · refine key 3 0 (by omega) (by omega) (by omega) (by omega) fun q hq => ?_
      rw [← er]; exact PT4.Acn.ok2' (PT4.Cls.toSys hA) (by omega) (.inl ⟨h, by omega⟩)
    · refine key 0 2 (by omega) (by omega) (by omega) (by omega) fun q hq => ?_
      rw [← er]; exact PT4.Acn.ok2' (PT4.Cls.toSys hA) (by omega) (.inr ⟨h, by omega⟩)

end

/-! ### 3. Linear algebra -/

/-- the common kernel of `2 |J| + 1` forms with a triangular table -/
theorem ker_dim {E J : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J] [DecidableEq J] (f0 : Dual ℝ E) (g h : J → Dual ℝ E) (u : E) (a b : J → E)
    (h1 : f0 u ≠ 0) (h2 : ∀ i, f0 (a i) = 0) (h3 : ∀ i, f0 (b i) = 0) (h4 : ∀ i j, g i (a j) = 0) (h5 : ∀ i j, i ≠ j → h i (a j) = 0) (h6 : ∀ i, h i (a i) ≠ 0)
    (h7 : ∀ i j, i ≠ j → g i (b j) = 0) (h8 : ∀ i, g i (b i) ≠ 0) (h9 : ∀ i j, i ≠ j → h i (b j) = 0) :
    ∃ Z : Submodule ℝ E, finrank ℝ Z + (2 * Fintype.card J + 1) = finrank ℝ E ∧ ∀ y, y ∈ Z ↔ f0 y = 0 ∧ (∀ i, g i y = 0) ∧ ∀ i, h i y = 0 := by
  classical
  let Φ : E →ₗ[ℝ] (Option (J ⊕ J) → ℝ) := LinearMap.pi fun o => o.elim f0 (Sum.elim g h)
  let Γ : (Option (J ⊕ J) → ℝ) →ₗ[ℝ] E :=
    { toFun := fun c => c none • u + ∑ i, (c (some (.inl i)) • a i + c (some (.inr i)) • b i)
      map_add' := fun c d => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun k c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, Finset.smul_sum, smul_smul] }
  have inj : Function.Injective (Φ.comp Γ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have ev : ∀ o : Option (J ⊕ J), (o.elim f0 (Sum.elim g h) : Dual ℝ E) (Γ c) = 0 := fun o => congrFun hc o
    have ex : ∀ φ : Dual ℝ E, φ (Γ c) = c none * φ u + ∑ i, (c (some (.inl i)) * φ (a i) + c (some (.inr i)) * φ (b i)) := by
      intro φ
      simp only [Γ, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul, smul_eq_mul]
    have c0 : c none = 0 := by
      have e := ev none
      rw [ex] at e
      simp only [Option.elim, h2, h3, mul_zero, add_zero, Finset.sum_const_zero] at e
      exact (mul_eq_zero.1 e).resolve_right h1
    have cb : ∀ i, c (some (.inr i)) = 0 := by
      intro i
      have e := ev (some (.inl i))
      rw [ex, c0, Finset.sum_eq_single i (fun j _ hj => by simp only [Option.elim, Sum.elim_inl]; rw [h4, h7 _ _ (Ne.symm hj)]; ring) (by simp)] at e
      simp only [Option.elim, Sum.elim_inl, h4, mul_zero, zero_mul, zero_add] at e
      exact (mul_eq_zero.1 e).resolve_right (h8 i)
    have ca : ∀ i, c (some (.inl i)) = 0 := by
      intro i
      have e := ev (some (.inr i))
      rw [ex, c0, Finset.sum_eq_single i (fun j _ hj => by simp only [Option.elim, Sum.elim_inr]; rw [h5 _ _ (Ne.symm hj), h9 _ _ (Ne.symm hj)]; ring) (by simp)] at e
      simp only [Option.elim, Sum.elim_inr, cb, zero_mul, zero_add, add_zero] at e
      exact (mul_eq_zero.1 e).resolve_right (h6 i)
    funext o
    rcases o with _ | i | i
    exacts [c0, ca i, cb i]
  have sur : Function.Surjective Φ := by
    have s := (LinearMap.injective_iff_surjective (f := Φ.comp Γ)).1 inj
    intro y; obtain ⟨c, hc⟩ := s y; exact ⟨Γ c, hc⟩
  refine ⟨LinearMap.ker Φ, ?_, fun y => ?_⟩
  · have := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.2 sur, finrank_top] at this
    have c : finrank ℝ (Option (J ⊕ J) → ℝ) = 2 * Fintype.card J + 1 := by simp; ring
    omega
  · rw [LinearMap.mem_ker]
    constructor
    · intro hy
      have ev : ∀ o : Option (J ⊕ J), (o.elim f0 (Sum.elim g h) : Dual ℝ E) y = 0 := fun o => congrFun hy o
      exact ⟨ev none, fun i => ev (some (.inl i)), fun i => ev (some (.inr i))⟩
    · rintro ⟨y0, y1, y2⟩
      funext o
      rcases o with _ | i | i
      exacts [y0, y1 i, y2 i]

section
variable {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell}

theorem row_vec {r : ℕ} (hr : r + 1 < mm M1) : vec N1 M1 X C (.inr (.inl (r : ZMod (mm M1)))) = ![(r : ℝ) * (r + 1), 0, 0, -(2 * r + 1), 1] := by
  funext k
  have h : (r : ZMod (mm M1)).val = r := vr (by omega)
  fin_cases k <;> simp [vec, h, side, hr]
  ring

/-- two linear maps that agree up to factors at the first four rows agree up to one factor on the functions of the row -/
theorem scale {E : Type} [AddCommGroup E] [Module ℝ E] (A B : (Fin 5 → ℝ) →ₗ[ℝ] E) (hB : Function.Injective B) (ρ : ℕ → ℝ)
    (h : ∀ r : ℕ, r < 4 → A (vec N1 M1 X C (.inr (.inl (r : ZMod (mm M1))))) = ρ r • B (vec N1 M1 X C (.inr (.inl (r : ZMod (mm M1)))))) (e : Fin 5 → ℝ) (e1 : e 1 = 0) (e2 : e 2 = 0) :
    A e = ρ 0 • B e := by
  have v : ∀ r : ℕ, r < 4 → A ![(r : ℝ) * (r + 1), 0, 0, -(2 * r + 1), 1] = ρ r • B ![(r : ℝ) * (r + 1), 0, 0, -(2 * r + 1), 1] := by
    intro r hr
    have := h r hr
    rwa [row_vec (by simp only [mm]; omega)] at this
  have v0 := v 0 (by omega); have v1 := v 1 (by omega); have v2 := v 2 (by omega); have v3 := v 3 (by omega)
  push_cast at v0 v1 v2 v3
  set q0 : Fin 5 → ℝ := ![(0 : ℝ) * (0 + 1), 0, 0, -(2 * 0 + 1), 1] with h0
  set q1 : Fin 5 → ℝ := ![(1 : ℝ) * (1 + 1), 0, 0, -(2 * 1 + 1), 1] with h1
  set q2 : Fin 5 → ℝ := ![(2 : ℝ) * (2 + 1), 0, 0, -(2 * 2 + 1), 1] with h2
  have q3 : (![(3 : ℝ) * (3 + 1), 0, 0, -(2 * 3 + 1), 1] : Fin 5 → ℝ) = q0 - (3 : ℝ) • q1 + (3 : ℝ) • q2 := by
    funext k; fin_cases k <;> simp [h0, h1, h2] <;> norm_num
  rw [q3] at v3
  have z : B ((ρ 3 - ρ 0) • q0 + (-3 * (ρ 3 - ρ 1)) • q1 + (3 * (ρ 3 - ρ 2)) • q2) = 0 := by
    simp only [map_add, map_sub, map_smul] at v3 ⊢
    rw [v0, v1, v2] at v3
    linear_combination (norm := module) -v3
  have z' := hB (z.trans (map_zero B).symm)
  have c0 := congrFun z' 0; have c3 := congrFun z' 3; have c4 := congrFun z' 4
  simp [h0, h1, h2] at c0 c3 c4
  have r1 : ρ 1 = ρ 0 := by linarith
  have r2 : ρ 2 = ρ 0 := by linarith
  have de : e = ((e 0 + 2 * e 3 + 4 * e 4) / 2) • q0 + ((-2 * e 0 - 3 * e 3 - 3 * e 4) / 2) • q1 + ((e 0 + e 3 + e 4) / 2) • q2 := by
    funext k
    fin_cases k
    · simp [h0, h1, h2]; ring
    · simpa [h0, h1, h2] using e1
    · simpa [h0, h1, h2] using e2
    · simp [h0, h1, h2]; ring
    · simp [h0, h1, h2]; ring
  rw [de]
  simp only [map_add, map_smul]
  rw [v0, v1, v2, r1, r2]
  module

end

end UniquePolytopes.Product
