/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.GivenField.BoxCaps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The box caps are admissible

=== STATEMENTS
`BoxD`: the data of the boxes. `Cap`: the caps of a box: the value `-1` at the centre and zero at the designated cells. `BoxD.adm`: caps of different boxes are admissible in the sense of `Adm`. `BoxD.cap_L`: the coordinates of a cap are in each field that contains the columns.

=== HAND PROOF
By `near` and `region` a cap is not positive only at distance less than `2ρ` from the centre in each column and less than 2 in the row. Different boxes differ by `4ρ` in a column or by 4 in the row. The caps of the pairs are positive there: the rows are free, and the forced caps of the pairs have their holes at columns `> N1` or rows `> M1`. A form that is zero at the designated cells and at the centre is zero (`near` with `v = 0`), so a cap is known from its zero cells, and it is the only solution of a linear system over `L`.

=== FIDELITY
A step of the proof of `even_dimensions` in `GivenFieldCount.lean`, which is Theorem 6.2 of the paper for even `d`. The printed proof takes the same way; nobody has compared this module with it line by line. No published result is assumed.
-/

open Module

namespace UniquePolytopes.Product

open PT4.Red PT4.Arith PT4.PapLay UniquePolytopes.Generic

section
variable {m R K q : ℕ}

/-- the names of the boxes: a group of rows and a cluster of columns at each place -/
abbrev Bx (m R K : ℕ) : Type := Fin R × (Fin m → Fin K)

/-- the clusters of the designated cells: the two ends of each axis -/
def zz (b : Bx m R K) (a : Pl m 2) (j : Fin m) : Fin K × Fin 3 := (b.2 j, match a with
  | .inl (i, s) => if j = i then (if s = 0 then 0 else 2) else 1
  | .inr _ => 1)

/-- the rows of the designated cells -/
def rwz (z0 : ℕ) (b : Bx m R K) : Pl m 2 → ℕ
  | .inl _ => z0 + 4 * b.1 + 1
  | .inr s => z0 + 4 * b.1 + 2 * s

/-- the position in a cluster -/
def sh (j : Fin 3) : ℝ := ((j : ℕ) : ℝ) - 1

variable (m K q) in
/-- columns `t` near the points `c k - ρ`, `c k`, `c k + ρ` -/
structure BoxN (c : Fin K → ℝ) (ρ : ℝ) (t : Col m q (Fin K × Fin 3) → ℝ) : Prop where
  ρ0 : 0 < ρ
  near : ∀ i k j n, |t (i, (k, j), n) - (c k + sh j * ρ)| ≤ 1 / (48 * (m + 1) ^ 2) * ρ

variable (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell) (m R K q) in
/-- the data of the boxes: `K` centres `c k` with the width `ρ`, the free rows from `z0`, and columns `t` near the points `c k - ρ`, `c k`, `c k + ρ` -/
structure BoxD (c : Fin K → ℝ) (ρ : ℝ) (z0 : ℕ) (t : Col m q (Fin K × Fin 3) → ℝ) : Prop extends BoxN m K q c ρ t where
  cY : ∀ k, c k ∈ Y
  tY : ∀ x, t x ∈ Y
  gap : ∀ k k', k ≠ k' → 4 * ρ ≤ |c k - c k'|
  up : ∀ k, c k + 2 * ρ ≤ N1
  rows : z0 + 4 * R ≤ M1
  free : ∀ w ∈ C₁, ∀ x z : ℝ, (z0 : ℝ) ≤ z → 0 < w.F x z

variable (z0 : ℕ) (t : Col m q (Fin K × Fin 3) → ℝ) in
/-- the form of the vector `y` is zero at the designated cells of the box `b` with the choice `f` -/
def Dz (b : Bx m R K) (f : Pl m 2 → Fin m → Fin q) (y : Sp m) : Prop := ∀ a, Phi (t ∘ cel zz b f a) (rwz z0 b a) y = 0

/-- the value at the centre of the box -/
noncomputable def cv (c : Fin K → ℝ) (z0 : ℕ) (b : Bx m R K) : Dual ℝ (Sp m) := Phi (fun i => c (b.2 i)) ((z0 + 4 * b.1 + 1 : ℕ) : ℝ)

variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset PT4.Arith.Ell} {c : Fin K → ℝ} {ρ : ℝ} {z0 : ℕ} {t : Col m q (Fin K × Fin 3) → ℝ}

theorem BoxN.nrm (D : BoxN m K q c ρ t) (i k j n) : |(t (i, (k, j), n) - c k) / ρ - sh j| ≤ 1 / (48 * (m + 1) ^ 2) := by
  have h := D.near i k j n
  have r := D.ρ0
  rw [show (t (i, (k, j), n) - c k) / ρ - sh j = (t (i, (k, j), n) - (c k + sh j * ρ)) / ρ by field_simp; ring, abs_div, abs_of_pos r, div_le_iff₀ r]
  exact h

/-- the coefficients of a form that is zero at the designated cells -/
theorem BoxN.coef (D : BoxN m K q c ρ t) {b : Bx m R K} {f : Pl m 2 → Fin m → Fin q} {y : Sp m} (h : Dz z0 t b f y) :
    (∀ i, |y (some (.inl (i, 1))) * ρ ^ 2 + cv c z0 b y| ≤ |cv c z0 b y| / (8 * (m + 1)) ∧ |(y (some (.inl (i, 0))) + 2 * c (b.2 i) * y (some (.inl (i, 1)))) * ρ| ≤ |cv c z0 b y| / (8 * (m + 1))) ∧
      |y (some (.inr 1)) + cv c z0 b y| ≤ |cv c z0 b y| / (8 * (m + 1)) ∧ |y (some (.inr 0)) + 2 * ((z0 + 4 * b.1 + 1 : ℕ) : ℝ) * y (some (.inr 1))| ≤ |cv c z0 b y| / (8 * (m + 1)) := by
  have r := D.ρ0.ne'
  have s1 : sh 1 = 0 := by simp [sh]
  have s0 : sh 0 = -1 := by simp [sh]
  have s2 : sh 2 = 1 := by simp [sh]; norm_num
  have F := fun a => (Phi_box y (fun i => c (b.2 i)) (t ∘ cel zz b f a) ((z0 + 4 * b.1 + 1 : ℕ) : ℝ) (rwz z0 b a) r).symm.trans (h a)
  refine Product.near (fun i => y (some (.inl (i, 1))) * ρ ^ 2) (fun i => (y (some (.inl (i, 0))) + 2 * c (b.2 i) * y (some (.inl (i, 1)))) * ρ) _ _ _ (1 / (48 * (m + 1) ^ 2)) (by positivity) (by field_simp; exact le_rfl) ?_ ?_
  · have go : ∀ (u : Fin 2) (s : ℝ), s = 2 * ((u : ℕ) : ℝ) - 1 → ∃ x : Fin m → ℝ, (∀ j, |x j| ≤ 1 / (48 * ((m : ℝ) + 1) ^ 2)) ∧ ∑ j, (y (some (.inl (j, 1))) * ρ ^ 2 * x j ^ 2 + (y (some (.inl (j, 0))) + 2 * c (b.2 j) * y (some (.inl (j, 1)))) * ρ * x j) +
        y (some (.inr 1)) * s ^ 2 + (y (some (.inr 0)) + 2 * ((z0 + 4 * b.1 + 1 : ℕ) : ℝ) * y (some (.inr 1))) * s + cv c z0 b y = 0 := by
      intro u s hs
      refine ⟨fun j => ((t ∘ cel zz b f (.inr u)) j - c (b.2 j)) / ρ, fun j => ?_, ?_⟩
      · have := D.nrm j (b.2 j) 1 (f (.inr u) j)
        rwa [s1, sub_zero] at this
      · have := F (.inr u)
        rw [show ((rwz z0 b (.inr u) : ℕ) : ℝ) - ((z0 + 4 * b.1 + 1 : ℕ) : ℝ) = s by simp only [rwz]; push_cast; rw [hs]; ring] at this
        exact this
    rintro s (rfl | rfl)
    · exact go 1 1 (by norm_num)
    · exact go 0 (-1) (by norm_num)
  · have go : ∀ (i : Fin m) (u : Fin 2) (s : ℝ), s = sh (if u = 0 then 0 else 2) → ∃ x : Fin m → ℝ, |x i - s| ≤ 1 / (48 * ((m : ℝ) + 1) ^ 2) ∧ (∀ j, j ≠ i → |x j| ≤ 1 / (48 * ((m : ℝ) + 1) ^ 2)) ∧
        ∑ j, (y (some (.inl (j, 1))) * ρ ^ 2 * x j ^ 2 + (y (some (.inl (j, 0))) + 2 * c (b.2 j) * y (some (.inl (j, 1)))) * ρ * x j) + cv c z0 b y = 0 := by
      intro i u s hs
      refine ⟨fun j => ((t ∘ cel zz b f (.inl (i, u))) j - c (b.2 j)) / ρ, ?_, fun j hj => ?_, ?_⟩
      · have := D.nrm i (b.2 i) (if u = 0 then 0 else 2) (f (.inl (i, u)) i)
        rw [hs]
        simpa [cel, zz] using this
      · have := D.nrm j (b.2 j) 1 (f (.inl (i, u)) j)
        rw [s1, sub_zero] at this
        simpa [cel, zz, hj] using this
      · have := F (.inl (i, u))
        rw [show ((rwz z0 b (.inl (i, u)) : ℕ) : ℝ) - ((z0 + 4 * b.1 + 1 : ℕ) : ℝ) = 0 by simp only [rwz]; ring] at this
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at this
        exact this
    rintro i s (rfl | rfl)
    · exact go i 1 1 (by simp [s2])
    · exact go i 0 (-1) (by simp [s0])

/-- a form that is zero at the designated cells and at the centre is zero -/
theorem BoxN.zero (D : BoxN m K q c ρ t) {b : Bx m R K} {f : Pl m 2 → Fin m → Fin q} {y : Sp m} (h : Dz z0 t b f y) (h0 : cv c z0 b y = 0) : y = 0 := by
  have r := D.ρ0.ne'
  obtain ⟨h1, h2, h3⟩ := D.coef h
  rw [h0, abs_zero, zero_div] at h2 h3
  have a2 : y (some (.inr 1)) = 0 := by simpa using abs_nonpos_iff.1 h2
  have a3 := abs_nonpos_iff.1 h3
  rw [a2, mul_zero, add_zero] at a3
  have a4 : ∀ i, y (some (.inl (i, 1))) = 0 := by
    intro i
    have := (h1 i).1
    rw [h0, abs_zero, zero_div, add_zero] at this
    exact (mul_eq_zero.1 (abs_nonpos_iff.1 this)).resolve_right (pow_ne_zero _ r)
  have a5 : ∀ i, y (some (.inl (i, 0))) = 0 := by
    intro i
    have := (h1 i).2
    rw [h0, abs_zero, zero_div, a4, mul_zero, add_zero] at this
    exact (mul_eq_zero.1 (abs_nonpos_iff.1 this)).resolve_right r
  have a1 : y none = 0 := by
    rw [cv, Phi_apply] at h0
    simpa [a2, a3, a4, a5] using h0
  funext j
  rcases j with _ | ⟨i, k⟩ | k
  · exact a1
  · fin_cases k
    exacts [a5 i, a4 i]
  · fin_cases k
    exacts [a3, a2]

variable (c z0 t) in
/-- the caps of the box `b`: zero at the designated cells of some choice, and `-1` at the centre -/
def Cap (b : Bx m R K) (y : Sp m) : Prop := cv c z0 b y = -1 ∧ ∃ f, Dz z0 t b f y

/-- where a cap of a box is not positive, the cell is near the centre -/
theorem BoxN.reg (D : BoxN m K q c ρ t) {b : Bx m R K} {y : Sp m} (h : Cap c z0 t b y) (x : Fin m → ℝ) (z : ℝ) (hp : Phi x z y ≤ 0) :
    (∀ i, |x i - c (b.2 i)| < 2 * ρ) ∧ |z - ((z0 + 4 * b.1 + 1 : ℕ) : ℝ)| < 2 := by
  obtain ⟨h1, f, h2⟩ := h
  obtain ⟨a1, a2, a3⟩ := D.coef h2
  have r := D.ρ0
  rw [h1] at a1 a2 a3
  simp only [abs_neg, abs_one, ← sub_eq_add_neg] at a1 a2 a3
  rw [Phi_box y (fun i => c (b.2 i)) x ((z0 + 4 * b.1 + 1 : ℕ) : ℝ) z r.ne'] at hp
  obtain ⟨e1, e2⟩ := region _ _ _ _ a1 a2 a3 (fun i => (x i - c (b.2 i)) / ρ) (z - ((z0 + 4 * b.1 + 1 : ℕ) : ℝ)) (by
    have : Phi (fun i => c (b.2 i)) ((z0 + 4 * b.1 + 1 : ℕ) : ℝ) y = -1 := h1
    rw [this] at hp
    exact hp)
  refine ⟨fun i => ?_, e2⟩
  have := e1 i
  rwa [abs_div, abs_of_pos r, div_lt_iff₀ r] at this

/-- the caps of the boxes are positive outside their boxes -/
theorem BoxD.disj (D : BoxD m R K q N1 M1 Y C₁ c ρ z0 t) {b b' : Bx m R K} (hb : b' ≠ b) {y y' : Sp m} (h : Cap c z0 t b y) (h' : Cap c z0 t b' y') (x : Fin m → ℝ) (z : ℝ) (hp : Phi x z y ≤ 0) : 0 < Phi x z y' := by
  by_contra hc
  obtain ⟨a1, a2⟩ := D.reg h x z hp
  obtain ⟨b1, b2⟩ := D.reg h' x z (not_lt.1 hc)
  apply hb
  have e1 : b'.1 = b.1 := by
    have := abs_lt.1 a2; have := abs_lt.1 b2
    push_cast at *
    have u1 : ((b.1 : ℕ) : ℝ) < (b'.1 : ℕ) + 1 := by linarith
    have u2 : ((b'.1 : ℕ) : ℝ) < (b.1 : ℕ) + 1 := by linarith
    have u1 : (b.1 : ℕ) < (b'.1 : ℕ) + 1 := by exact_mod_cast u1
    have u2 : (b'.1 : ℕ) < (b.1 : ℕ) + 1 := by exact_mod_cast u2
    exact Fin.ext (by omega)
  refine Prod.ext e1 (funext fun i => ?_)
  by_contra ne
  have g := D.gap _ _ ne
  have := abs_lt.1 (a1 i); have := abs_lt.1 (b1 i)
  rcases le_abs.1 g with g | g <;> linarith

/-- a real column of the system has a number -/
theorem cell_of (hs : System N1 M1 Y C₁) {x : Fin m → ℝ} (hx : ∀ i, x i ∈ Y) {r : ℕ} (hr : r < mm M1) : ∃ (s : Fin m → ZMod (nn N1 Y)) (r' : ZMod (mm M1)), PhiC N1 Y s r' = Phi x (r : ℝ) := by
  have hg : PT4.Arith.Good N1 Y := hs.hY
  choose s h1 h2 using fun i => col_surj hg (x := x i) (.inl (hx i))
  refine ⟨fun i => (s i : ZMod (nn N1 Y)), (r : ZMod (mm M1)), ?_⟩
  rw [PhiC, vr hr]
  congr 1
  funext i
  rw [vt (h1 i), h2 i]

/-- in the box, all pairs are valid -/
theorem ok_box (hs : System N1 M1 Y C₁) (free : ∀ w ∈ C₁, ∀ x z : ℝ, (z0 : ℝ) ≤ z → 0 < w.F x z) {s : ZMod (nn N1 Y)} {r : ZMod (mm M1)} (h1 : col N1 Y s.val < N1) (h2 : z0 ≤ r.val) (h3 : r.val < M1) :
    ok N1 M1 Y (fam C₁) s r := by
  have hg : PT4.Arith.Good N1 Y := hs.hY
  rintro (w | w)
  · exact (free w.1 w.2 _ _ (by exact_mod_cast h2)).le
  · by_contra hc
    have := (c0_signs hg w.2 (ZMod.val_lt s) r.val).1 (not_le.1 hc)
    have h4 := (lt_iff_xi (col N1 Y s.val) N1).1 (by exact_mod_cast h1)
    rcases hol_out (cell hg (ZMod.val_lt s)) this with h | h <;> omega

/-- **The caps of the boxes are admissible.** -/
theorem BoxD.adm (D : BoxD m R K q N1 M1 Y C₁ c ρ z0 t) (hs : System N1 M1 Y C₁) {B : Type} (β : B → Bx m R K) (hβ : Function.Injective β) (W : B → Sp m) (h : ∀ b, Cap c z0 t (β b) (W b)) : Adm N1 M1 Y C₁ W := by
  have rr := D.rows
  have rb : ∀ b, ((β b).1 : ℕ) < R := fun b => (β b).1.2
  have M : ∀ r, r < M1 → r < mm M1 := fun r hr => by simp only [mm]; omega
  constructor
  · intro b
    obtain ⟨s, r, e⟩ := cell_of hs (x := fun i => c ((β b).2 i)) (fun i => D.cY _) (r := z0 + 4 * (β b).1 + 1) (M _ (by have := rb b; omega))
    refine ⟨s, r, ?_⟩
    rw [e, show Phi (fun i => c ((β b).2 i)) ((z0 + 4 * (β b).1 + 1 : ℕ) : ℝ) (W b) = -1 from (h b).1]
    norm_num
  · intro b s r hp
    obtain ⟨a1, a2⟩ := D.reg (h b) _ _ hp
    have b1 : ∀ l, col N1 Y (s l).val < N1 := fun l => by
      have := abs_lt.1 (a1 l); have := D.up ((β b).2 l)
      linarith
    have b2 := abs_lt.1 a2
    push_cast at b2
    have b3 : z0 + 4 * ((β b).1 : ℕ) < r.val + 1 := by
      have : ((z0 : ℝ) + 4 * ((β b).1 : ℕ)) < (r.val : ℕ) + 1 := by linarith
      exact_mod_cast this
    have b4 : r.val < z0 + 4 * ((β b).1 : ℕ) + 3 := by
      have : ((r.val : ℕ) : ℝ) < (z0 : ℝ) + 4 * ((β b).1 : ℕ) + 3 := by linarith
      exact_mod_cast this
    exact ⟨fun l => ok_box hs D.free (b1 l) (by omega) (by have := rb b; omega), b1, fun b' hb => D.disj (fun e => hb (hβ e)) (h b) (h b') _ _ hp⟩
  · intro b y hy
    obtain ⟨h1, f, h2⟩ := h b
    refine ⟨-cv c z0 (β b) y, ?_⟩
    have := D.zero (b := β b) (f := f) (y := y + cv c z0 (β b) y • W b) (fun a => ?_) (by rw [map_add, map_smul, h1, smul_eq_mul]; ring)
    · rw [neg_smul]; exact eq_neg_of_add_eq_zero_left this
    · rw [map_add, map_smul, h2 a, smul_zero, add_zero]
      obtain ⟨s, r, e⟩ := cell_of hs (x := t ∘ cel zz (β b) f a) (fun i => D.tY _) (r := rwz z0 (β b) a) (M _ (by
        have := rb b
        rcases a with a | a
        · simp only [rwz]; omega
        · have := a.2; simp only [rwz]; omega))
      rw [← e]
      exact hy s r (by rw [e]; exact h2 a)

/-- the coordinates of a cap of a box are in each field that contains the columns -/
theorem BoxD.cap_L (D : BoxD m R K q N1 M1 Y C₁ c ρ z0 t) (L : Subfield ℝ) (hY : ∀ y ∈ Y, y ∈ L) {b : Bx m R K} {y : Sp m} (h : Cap c z0 t b y) (j) : y j ∈ L := by
  obtain ⟨π, p1, p2, p3, p4⟩ := proj_L L
  obtain ⟨h1, f, h2⟩ := h
  have p0 : π 0 = 0 := p2 0 L.zero_mem
  have psum : ∀ (s : Finset (Fin m)) (g : Fin m → ℝ), π (∑ i ∈ s, g i) = ∑ i ∈ s, π (g i) := by
    classical
    intro s g
    induction s using Finset.induction_on with
    | empty => simpa using p0
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, p3, ih]
  have key : ∀ (x : Fin m → ℝ) (r : ℕ), (∀ i, x i ∈ L) → Phi x (r : ℝ) (fun j => π (y j)) = π (Phi x (r : ℝ) y) := by
    intro x r hx
    have r' : (r : ℝ) ∈ L := natCast_mem L r
    rw [Phi_apply, Phi_apply, p3, p3, p3, psum, p4 _ r', p4 _ (L.pow_mem r' 2)]
    simp only [p3, fun i => p4 _ (hx i), fun i => p4 _ (L.pow_mem (hx i) 2)]
  have := D.zero (b := b) (f := f) (y := (fun j => π (y j)) - y) (fun a => by rw [map_sub, h2 a, key (t ∘ cel zz b f a) _ fun i => hY _ (D.tY _), h2 a, p0, sub_zero])
    (by
      have e : cv c z0 b (fun j => π (y j)) = π (cv c z0 b y) := key _ _ fun i => hY _ (D.cY _)
      rw [map_sub, e, h1, p2 _ (L.neg_mem L.one_mem), sub_self])
  rw [← sub_eq_zero.1 (congrFun this j)]
  exact p1 _

end

end UniquePolytopes.Product

#print axioms UniquePolytopes.Product.BoxD.adm
#print axioms UniquePolytopes.Product.BoxD.cap_L
