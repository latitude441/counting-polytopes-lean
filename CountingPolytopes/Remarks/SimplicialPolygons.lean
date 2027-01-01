/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.SimplicialMain

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

The free sum of regular polygons: its forms and cells

=== HAND PROOF
1. A linear form is C0 + C1 cos α + C2 sin α at the vertex with the angle α of one regular n-gon (`poly_form`).
2. Let this be nonnegative at all vertices and 0 at two vertices that are not neighbours. Write it as ρ (cos(α - γ) - cos δ), where γ ± δ are the angles of the two vertices. A vertex between them gives ρ ≥ 0, a vertex on the other side gives ρ ≤ 0. So C0 = 0 (`two_zeros`).
3. If C0 = 0 and the values are nonnegative, then they are all 0, because their sum is 0 (`zero_sum`). So a form that is nonnegative at the vertices of all polygons and is 0 at the common centre is 0 (`form_zero`).
4. So the zeros of a form H ≠ 0, H ≥ 0, on each polygon are at most two neighbours. So they are on one cell (`cover`). A cell has at most 2k polygon vertices (`pv_card`).

=== STATEMENTS AND FIDELITY
An auxiliary module: the statements are steps of the proof of Theorem 5.11 and Proposition 5.10. They were not read by an independent reader.
* All lemmas are auxiliary. The regular n-gon l has the vertices pv l j, j a residue modulo n, and TT t is the form of the cell t.
-/

open Module

namespace CountingPolytopes.Simplicial
open PT4.Cap PT4.Cap.Level PT4.Cap.Ker PT4.Dim PT4.Dim.CoreG

section polygon
variable {n : ℕ} [NeZero n] {k : ℕ}

/-- a form at the vertices of one polygon -/
theorem poly_form (H : Dual ℝ (Sp k)) (l : Fin k) : ∃ C1 C2 : ℝ, ∀ j : ZMod n, H (pv l j) = Real.cos (th n / 2) * H (ctrS k) + C1 * Real.cos (ang j) + C2 * Real.sin (ang j) := by
  let u : Fin 2 → Sp k := fun e => (Pi.single l (Pi.single e 1), 0)
  refine ⟨Real.cos (th n / 2) * H (u 0) + Real.sin (th n / 2) * H (u 1), Real.cos (th n / 2) * H (u 1) - Real.sin (th n / 2) * H (u 0), fun j => ?_⟩
  have e : pv (n := n) l j = Real.cos (ang j + th n / 2) • u 0 + Real.sin (ang j + th n / 2) • u 1 + Real.cos (th n / 2) • ctrS k := by
    refine Prod.ext ?_ ?_
    · funext i; funext r
      by_cases h : i = l
      · subst h; fin_cases r <;> simp [pv, u, ctrS]
      · simp [pv, u, ctrS, Pi.single_eq_of_ne h]
    · simp [pv, u, ctrS]
  rw [e, map_add, map_add, map_smul, map_smul, map_smul, Real.cos_add, Real.sin_add]
  simp only [smul_eq_mul]; ring

theorem ang_mem (j : ZMod n) : 0 ≤ ang j ∧ ang j < 2 * Real.pi := by
  have h := Ker.th_pos (n := n)
  refine ⟨mul_nonneg (Nat.cast_nonneg _) h.le, ?_⟩
  have h1 : (j.val : ℝ) < n := by exact_mod_cast ZMod.val_lt j
  have h2 : (n : ℝ) * th n = 2 * Real.pi := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    unfold th; field_simp
  calc ang j = j.val * th n := rfl
    _ < n * th n := mul_lt_mul_of_pos_right h1 h
    _ = _ := h2

theorem ang_lt {a b : ZMod n} (h : a.val < b.val) : ang a < ang b := mul_lt_mul_of_pos_right (by exact_mod_cast h) Ker.th_pos

/-- a function `C0 + C1 cos + C2 sin` that is nonnegative at the vertices and is 0 at two vertices that are not neighbours is 0 -/
theorem two_zeros (C0 C1 C2 : ℝ) (h : ∀ j : ZMod n, 0 ≤ C0 + C1 * Real.cos (ang j) + C2 * Real.sin (ang j)) (a b : ZMod n) (hab : a.val < b.val)
    (ha : C0 + C1 * Real.cos (ang a) + C2 * Real.sin (ang a) = 0) (hb : C0 + C1 * Real.cos (ang b) + C2 * Real.sin (ang b) = 0)
    (h1 : b.val ≠ a.val + 1) (h2 : ¬ (a.val = 0 ∧ b.val + 1 = n)) : C0 = 0 := by
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (ang a + ang b) / 2 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (ang b - ang a) / 2 := ⟨_, rfl⟩
  have la := ang_lt hab
  obtain ⟨a0, _⟩ := ang_mem a
  obtain ⟨_, b1⟩ := ang_mem b
  have d0 : 0 < δ := by linarith
  have d1 : δ < Real.pi := by linarith
  have ea : ang a = γ - δ := by rw [hγ, hδ]; ring
  have eb : ang b = γ + δ := by rw [hγ, hδ]; ring
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = C1 * Real.cos γ + C2 * Real.sin γ := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = -C1 * Real.sin γ + C2 * Real.cos γ := ⟨_, rfl⟩
  have rot : ∀ x, C1 * Real.cos x + C2 * Real.sin x = ρ * Real.cos (x - γ) + τ * Real.sin (x - γ) := by
    intro x
    have q := Real.sin_sq_add_cos_sq γ
    rw [Real.cos_sub, Real.sin_sub, hρ, hτ]
    linear_combination (-(C1 * Real.cos x + C2 * Real.sin x)) * q
  have s0 : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi d0 d1
  have ra := rot (ang a)
  have rb := rot (ang b)
  rw [ea, show γ - δ - γ = -δ by ring, Real.cos_neg, Real.sin_neg, ← ea] at ra
  rw [eb, show γ + δ - γ = δ by ring, ← eb] at rb
  have t0 : τ = 0 := by
    have : τ * Real.sin δ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right s0.ne'
  rw [t0] at rb
  have c0 : C0 = -ρ * Real.cos δ := by linarith
  have val : ∀ j : ZMod n, 0 ≤ ρ * (Real.cos (ang j - γ) - Real.cos δ) := by
    intro j
    have := h j
    have r := rot (ang j)
    rw [t0] at r
    nlinarith
  have bn : b.val < n := ZMod.val_lt b
  -- a vertex between a and b
  have r0 : 0 ≤ ρ := by
    have hv : ((a.val + 1 : ℕ) : ZMod n).val = a.val + 1 := ZMod.val_natCast_of_lt (by omega)
    have g1 : ang a < ang ((a.val + 1 : ℕ) : ZMod n) := ang_lt (by rw [hv]; omega)
    have g2 : ang ((a.val + 1 : ℕ) : ZMod n) < ang b := ang_lt (by rw [hv]; omega)
    have g3 := val ((a.val + 1 : ℕ) : ZMod n)
    have g4 : Real.cos δ < Real.cos (ang ((a.val + 1 : ℕ) : ZMod n) - γ) := by
      rw [← Real.cos_abs (_ - γ)]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) d1.le (abs_lt.2 ⟨by linarith, by linarith⟩)
    exact nonneg_of_mul_nonneg_left g3 (by linarith)
  -- a vertex on the other side
  have out : ∀ y, δ < y → y < 2 * Real.pi - δ → Real.cos y < Real.cos δ := by
    intro y y1 y2
    by_cases hy : y ≤ Real.pi
    · exact Real.cos_lt_cos_of_nonneg_of_le_pi d0.le hy y1
    · rw [← Real.cos_two_pi_sub]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi d0.le (by linarith [not_le.1 hy]) (by linarith)
  have r1 : ρ ≤ 0 := by
    by_cases hb' : b.val + 1 < n
    · have hv : ((b.val + 1 : ℕ) : ZMod n).val = b.val + 1 := ZMod.val_natCast_of_lt hb'
      have g1 : ang b < ang ((b.val + 1 : ℕ) : ZMod n) := ang_lt (by rw [hv]; omega)
      have g2 := (ang_mem ((b.val + 1 : ℕ) : ZMod n)).2
      have g3 := val ((b.val + 1 : ℕ) : ZMod n)
      have g4 := out (ang ((b.val + 1 : ℕ) : ZMod n) - γ) (by linarith) (by linarith)
      by_contra hc
      have := mul_neg_of_pos_of_neg (not_le.1 hc) (by linarith : Real.cos (ang ((b.val + 1 : ℕ) : ZMod n) - γ) - Real.cos δ < 0)
      linarith
    · have z : ((0 : ZMod n)).val = 0 := ZMod.val_zero
      have g1 : ang (0 : ZMod n) < ang a := ang_lt (by rw [z]; omega)
      have g2 := (ang_mem (0 : ZMod n)).1
      have g3 := val 0
      have g4 := out (γ - ang (0 : ZMod n)) (by linarith) (by linarith)
      rw [← Real.cos_neg, neg_sub] at g4
      by_contra hc
      have := mul_neg_of_pos_of_neg (not_le.1 hc) (by linarith : Real.cos (ang (0 : ZMod n) - γ) - Real.cos δ < 0)
      linarith
  rw [c0, le_antisymm r1 r0]; ring

/-- without a constant term a nonnegative function is 0 -/
theorem zero_sum (hn : 3 ≤ n) (C1 C2 : ℝ) (h : ∀ j : ZMod n, 0 ≤ C1 * Real.cos (ang j) + C2 * Real.sin (ang j)) (j : ZMod n) : C1 * Real.cos (ang j) + C2 * Real.sin (ang j) = 0 := by
  let f : ZMod n → ℝ := fun j => C1 * Real.cos (ang j) + C2 * Real.sin (ang j)
  have rc : ∀ j, f (j + 1) + f (j - 1) = 2 * Real.cos (th n) * f j := by
    intro j
    have a1 := cos_add' j 1; have a2 := sin_add' j 1; have a3 := cos_add' j (-1); have a4 := sin_add' j (-1)
    push_cast at a1 a2 a3 a4
    simp only [f, sub_eq_add_neg]
    rw [a1, a2, a3, a4, one_mul, neg_one_mul, ← sub_eq_add_neg, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
    ring
  have s1 : ∑ j, f (j + 1) = ∑ j, f j := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) f
  have s2 : ∑ j, f (j - 1) = ∑ j, f j := Equiv.sum_comp (Equiv.subRight (1 : ZMod n)) f
  have s3 : ∑ j, f j + ∑ j, f j = 2 * Real.cos (th n) * ∑ j, f j := by
    have e : ∑ j, (f (j + 1) + f (j - 1)) = ∑ j, 2 * Real.cos (th n) * f j := Finset.sum_congr rfl fun j _ => rc j
    rw [Finset.sum_add_distrib, s1, s2, ← Finset.mul_sum] at e
    exact e
  have c1 : Real.cos (th n) < 1 := by
    have h2 := sin_th2 hn
    have : Real.cos (th n) = 1 - 2 * Real.sin (th n / 2) ^ 2 := by
      have := Real.cos_two_mul (th n / 2)
      rw [show 2 * (th n / 2) = th n by ring] at this
      have q := Real.sin_sq_add_cos_sq (th n / 2)
      linarith
    nlinarith
  have s4 : ∑ j, f j = 0 := by
    have : (2 - 2 * Real.cos (th n)) * ∑ j, f j = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h j).1 s4 j (Finset.mem_univ j)

/-- a form that is nonnegative at all polygon vertices and 0 at the centre is 0 -/
theorem form_zero (hn : 7 ≤ n) (H : Dual ℝ (Sp k)) (h : ∀ l (j : ZMod n), 0 ≤ H (pv l j)) (h0 : H (ctrS k) = 0) : H = 0 := by
  have z : ∀ l (j : ZMod n), H (pv l j) = 0 := by
    intro l j
    obtain ⟨C1, C2, hC⟩ := poly_form (n := n) H l
    rw [h0, mul_zero] at hC
    simp only [zero_add] at hC
    rw [hC]
    exact zero_sum (by omega) C1 C2 (fun j => by rw [← hC]; exact h l j) j
  refine LinearMap.ext fun y => ?_
  · rw [LinearMap.zero_apply, form_eq hn (fun _ => (0 : ZMod n)) H (fun l => ⟨z l _, z l _⟩), h0, zero_mul]

/-- **The zeros of a form at the polygon vertices are on one cell.** -/
theorem cover (hn : 7 ≤ n) (H : Dual ℝ (Sp k)) (hH : H ≠ 0) (h : ∀ l (j : ZMod n), 0 ≤ H (pv l j)) : ∃ t : Ce k n, ∀ l (j : ZMod n), H (pv l j) = 0 → TT t (pv l j) = 0 := by
  have c0 : H (ctrS k) ≠ 0 := fun h0 => hH (form_zero hn H h h0)
  have adj : ∀ l (a b : ZMod n), H (pv l a) = 0 → H (pv l b) = 0 → a.val < b.val → b = a + 1 ∨ a = b + 1 := by
    intro l a b ha hb hab
    by_contra hcon
    push Not at hcon
    obtain ⟨C1, C2, hC⟩ := poly_form (n := n) H l
    have := two_zeros _ C1 C2 (fun j => by rw [← hC]; exact h l j) a b hab (by rw [← hC]; exact ha) (by rw [← hC]; exact hb) (fun e => hcon.1 ?_) (fun e => hcon.2 ?_)
    · exact c0 ((mul_eq_zero.1 this).resolve_left (cos_half_pos hn).ne')
    · rw [← ZMod.natCast_zmod_val b, e]; push_cast; rw [ZMod.natCast_zmod_val]
    · rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, e.1]
      have : ((b.val + 1 : ℕ) : ZMod n) = 0 := by rw [e.2]; exact ZMod.natCast_self n
      push_cast at this ⊢; rw [this]
  have adj' : ∀ l (a b : ZMod n), H (pv l a) = 0 → H (pv l b) = 0 → a ≠ b → b = a + 1 ∨ a = b + 1 := by
    intro l a b ha hb hab
    rcases lt_trichotomy a.val b.val with h1 | h1 | h1
    · exact adj l a b ha hb h1
    · exact absurd (ZMod.val_injective n h1) hab
    · exact (adj l b a hb ha h1).symm
  have ex : ∀ l, ∃ t : ZMod n, ∀ j, H (pv l j) = 0 → j = t ∨ j = t - 1 := by
    intro l
    by_cases h1 : ∃ j0 : ZMod n, H (pv l j0) = 0
    · obtain ⟨j0, hj0⟩ := h1
      by_cases h2 : H (pv l (j0 + 1)) = 0
      · refine ⟨j0 + 1, fun j hj => ?_⟩
        by_cases e1 : j = j0 + 1
        · exact .inl e1
        by_cases e2 : j = j0
        · right; rw [e2]; ring
        exfalso
        have three : ((3 : ℕ) : ZMod n) ≠ 0 := by
          intro e; have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 n).1 e); omega
        rcases adj' l j0 j hj0 hj (Ne.symm e2) with h3 | h3
        · exact e1 h3
        · rcases adj' l (j0 + 1) j h2 hj (Ne.symm e1) with h4 | h4
          · apply three; push_cast
            linear_combination (-1 : ZMod n) * h3 - h4
          · exact e2 (by linear_combination -h4)
      · refine ⟨j0, fun j hj => ?_⟩
        by_cases e1 : j = j0
        · exact .inl e1
        rcases adj' l j0 j hj0 hj (Ne.symm e1) with h3 | h3
        · exact absurd (h3 ▸ hj) h2
        · right; rw [h3]; ring
    · exact ⟨0, fun j hj => absurd ⟨j, hj⟩ h1⟩
  choose t ht using ex
  refine ⟨t, fun l j hj => ?_⟩
  rw [TT_pv]
  refine (A_sign hn _).2.2 ?_
  rcases ht l j hj with e | e
  · left; rw [e]; ring
  · right; rw [e]; ring

theorem pv_nonneg (hn : 7 ≤ n) (t : Ce k n) (l : Fin k) (j : ZMod n) : 0 ≤ TT t (pv l j) := by rw [TT_pv]; exact (A_sign hn _).1

theorem pv_pos (hn : 7 ≤ n) (t : Ce k n) (l : Fin k) : 0 < TT t (pv l (t l + 1)) := by
  refine lt_of_le_of_ne (pv_nonneg hn _ _ _) fun e => ?_
  rw [TT_pv] at e
  have two : ((2 : ℕ) : ZMod n) ≠ 0 := by
    intro e; have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 n).1 e); omega
  have one : ((1 : ℕ) : ZMod n) ≠ 0 := by
    intro e; have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 1 n).1 e); omega
  rcases (A_sign hn _).2.1 e.symm with e | e
  · apply one; push_cast; linear_combination -e
  · apply two; push_cast; linear_combination -e

theorem pv_zero (hn : 7 ≤ n) (t : Ce k n) (l : Fin k) : TT t (pv l (t l)) = 0 ∧ TT t (pv l (t l - 1)) = 0 :=
  ⟨by rw [TT_pv]; exact (A_sign hn _).2.2 (.inl (sub_self _)), by rw [TT_pv]; exact (A_sign hn _).2.2 (.inr (sub_sub_cancel _ _))⟩

theorem pv_card (hn : 7 ≤ n) (t : Ce k n) : Nat.card {i : Fin k × ZMod n // TT t (pv i.1 i.2) = 0} ≤ 2 * k := by
  classical
  have : Function.Injective fun i : {i : Fin k × ZMod n // TT t (pv i.1 i.2) = 0} => (i.1.1, decide (i.1.2 = t i.1.1)) := by
    rintro ⟨⟨l, j⟩, h⟩ ⟨⟨l', j'⟩, h'⟩ e
    obtain ⟨rfl, e2⟩ := Prod.ext_iff.1 e
    simp only [decide_eq_decide] at e2
    have q : ∀ j, TT t (pv l j) = 0 → j = t l ∨ j = t l - 1 := fun j h => by
      rw [TT_pv] at h
      rcases (A_sign hn _).2.1 h with e | e
      · left; linear_combination -e
      · right; linear_combination -e
    have : j = j' := by
      rcases q j h with a | a <;> rcases q j' h' with b | b
      · rw [a, b]
      · rw [a, e2.1 a]
      · rw [b, e2.2 b]
      · rw [a, b]
    subst this; rfl
  have h1 := Nat.card_le_card_of_injective _ this
  refine h1.trans (le_of_eq ?_)
  simp [Nat.card_eq_fintype_card, mul_comm]
end polygon

end CountingPolytopes.Simplicial
