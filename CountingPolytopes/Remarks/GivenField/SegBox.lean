/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.GivenField.SegLeast
public import CountingPolytopes.Remarks.GivenField.BoxSystem

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The box caps and the linking caps are admissible

=== STATEMENTS
`Dz`, `Cap`: a cap of a box is zero at `2m + 3` designated cells: two for each axis and one more at the centre with the sign `-`; its value at the centre with the sign `+` is `-1`. `lk`: the two linking caps. `SegD`: the data of the boxes with the free rows for the linking caps. `phantom`: a function of the type of a cap of the pair that is negative at the cells of all boxes and linking caps, not zero at a cell, and positive outside the free rows. `adm`: the linking caps and caps of different boxes are admissible. `link`: the condition `Link` for the linking caps. `cap_L`, `lk_L`: the coordinates of the further caps are in each field that contains the columns.

=== HAND PROOF
Let `y + s e` be a cap of a box and let `y' = y + e` be the function of the cells with the sign `+`. The designated cells with this sign are the cells of the even case, so `y'` is a cap in the sense of the even case. The last designated cell shows that the value at the centre with the sign `-` is at most `1/8` in absolute value, because the coefficients of `y'` are at most `9/8` in absolute value. So `2 e ≤ -7/8`, and at a cell where the cap is not positive for some sign, `y'` is not positive. So the hole cells and zero cells of the cap are in the box, by the even case. A function that is zero at the designated cells and at the centre with the sign `+` is zero, also by the even case. So a cap is known from its zero cells. A linking cap is `H - 4` for the sign `+` and `H - 1` for the sign `-`, where `H` is the square of the distance to an integer point. The zero cells on the axes at distance 2 and at distance 1 give the two functions up to a factor. The boxes and the two linking caps are in different rows. The phantom is an ellipse with the centre in the middle of the free rows; its last coefficient avoids finitely many values.

=== FIDELITY
A step of the proof of `odd_dimensions` in `OddFieldCount.lean`, which is Theorem 6.2 of the paper for odd `d`. The printed proof takes the same way; nobody has compared this module with it line by line. No published result is assumed.
-/

open Module

namespace UniquePolytopes.Seg

open PT4.Red PT4.Arith PT4.PapLay UniquePolytopes.Generic
open UniquePolytopes.Product (Sp Phi Phi_apply PhiC Fx x0 Bx BoxN BoxD cv sh zz rwz Phi_box ok_box pr_surj finrank_Sp cx)
open PT4.Cls (Part)

section
variable {m R K q : ℕ}

/-! ## 1. The caps of the boxes -/

/-- the clusters of the designated cells: the two ends of each axis, and the centre -/
def zs (b : Bx m R K) (a : Pl m 3) (j : Fin m) : Fin K × Fin 3 := (b.2 j, match a with
  | .inl (i, s) => if j = i then (if s = 0 then 0 else 2) else 1
  | .inr _ => 1)

/-- the rows of the designated cells -/
def rws (z0 : ℕ) (b : Bx m R K) : Pl m 3 → ℕ
  | .inl _ => z0 + 4 * b.1 + 1
  | .inr s => z0 + 4 * b.1 + (if s = 0 then 0 else if s = 1 then 2 else 1)

/-- the signs of the designated cells -/
def sgn : Pl m 3 → Bool
  | .inl _ => true
  | .inr s => if s = 2 then false else true

variable (z0 : ℕ) (t : Col m q (Fin K × Fin 3) → ℝ) in
/-- the form of the vector `y` is zero at the designated cells of the box `b` with the choice `f` -/
def Dz (b : Bx m R K) (f : Pl m 3 → Fin m → Fin q) (y : Sq m) : Prop := ∀ a, Phi (t ∘ cel zs b f a) (rws z0 b a) y.1 + sg (sgn a) * y.2 = 0

/-- the value at the centre of the box, with the sign `+` -/
noncomputable def cs (c : Fin K → ℝ) (z0 : ℕ) (b : Bx m R K) : Dual ℝ (Sq m) := (cv c z0 b).comp (LinearMap.fst ℝ (Sp m) ℝ) + LinearMap.snd ℝ (Sp m) ℝ

theorem cs_apply (c : Fin K → ℝ) (z0 : ℕ) (b : Bx m R K) (y : Sq m) : cs c z0 b y = cv c z0 b y.1 + y.2 := rfl

/-- the function of the cells with the sign `+` -/
def plus (y : Sq m) : Sp m := y.1 + y.2 • one m

theorem Phi_plus (y : Sq m) (x : Fin m → ℝ) (z : ℝ) : Phi x z (plus y) = Phi x z y.1 + y.2 := by
  rw [plus, map_add, map_smul, Phi_one, smul_eq_mul, mul_one]

/-- the choice for the cells with the sign `+` -/
def fp (f : Pl m 3 → Fin m → Fin q) : Pl m 2 → Fin m → Fin q := fun a => f (Sum.map id Fin.castSucc a)

variable {c : Fin K → ℝ} {ρ : ℝ} {z0 : ℕ} {t : Col m q (Fin K × Fin 3) → ℝ}

theorem cv_plus (b : Bx m R K) (y : Sq m) : cv c z0 b (plus y) = cs c z0 b y := Phi_plus _ _ _

theorem Dz.plus {b : Bx m R K} {f : Pl m 3 → Fin m → Fin q} {y : Sq m} (h : Dz z0 t b f y) : Product.Dz z0 t b (fp f) (plus y) := by
  intro a
  rw [Phi_plus]
  have := h (Sum.map id Fin.castSucc a)
  rcases a with a | s
  · simp only [Sum.map_inl, id, sgn, sg_true, one_mul] at this
    exact this
  · fin_cases s
    · have g : Phi (t ∘ cel zs b f (.inr 0)) (rws z0 b (.inr 0)) y.1 + sg (sgn (.inr 0)) * y.2 = 0 := h (.inr 0)
      rw [show sgn (m := m) (.inr 0) = true from rfl, sg_true, one_mul] at g
      exact g
    · have g : Phi (t ∘ cel zs b f (.inr 1)) (rws z0 b (.inr 1)) y.1 + sg (sgn (.inr 1)) * y.2 = 0 := h (.inr 1)
      rw [show sgn (m := m) (.inr 1) = true from rfl, sg_true, one_mul] at g
      exact g

/-- the value at the centre with the sign `-` is small -/
theorem minus_small (D : BoxN m K q c ρ t) {b : Bx m R K} {f : Pl m 3 → Fin m → Fin q} {y : Sq m} (h : Dz z0 t b f y) :
    |cv c z0 b y.1 - y.2| ≤ |cs c z0 b y| / 8 := by
  have r := D.ρ0.ne'
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨h1, -, -⟩ := D.coef h.plus
  rw [cv_plus] at h1
  obtain ⟨V, hV⟩ : ∃ V, V = |cs c z0 b y| := ⟨_, rfl⟩
  rw [← hV] at h1 ⊢
  have V0 : 0 ≤ V := by rw [hV]; exact abs_nonneg _
  have co : ∀ i k, plus y (some (.inl (i, k))) = y.1 (some (.inl (i, k))) := fun i k => by simp [plus, one]
  simp only [co] at h1
  have s1 : sh 1 = 0 := by simp [sh]
  have e := h (.inr 2)
  have e2 : ((rws z0 b (.inr 2) : ℕ) : ℝ) = ((z0 + 4 * b.1 + 1 : ℕ) : ℝ) := by simp [rws]
  rw [e2, Phi_box y.1 (fun i => c (b.2 i)) _ ((z0 + 4 * b.1 + 1 : ℕ) : ℝ) _ r] at e
  simp only [sgn, ite_true, sg_false, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at e
  have e3 : Phi (fun i => c (b.2 i)) ((z0 + 4 * b.1 + 1 : ℕ) : ℝ) y.1 = cv c z0 b y.1 := rfl
  rw [e3] at e
  have e4 : cv c z0 b y.1 - y.2 = -∑ i, (y.1 (some (.inl (i, 1))) * ρ ^ 2 * (((t ∘ cel zs b f (.inr 2)) i - c (b.2 i)) / ρ) ^ 2 + (y.1 (some (.inl (i, 0))) + 2 * c (b.2 i) * y.1 (some (.inl (i, 1)))) * ρ * (((t ∘ cel zs b f (.inr 2)) i - c (b.2 i)) / ρ)) := by
    linear_combination e
  rw [e4, abs_neg]
  have κ1 : V / (8 * (m + 1)) ≤ V / 8 := by gcongr; nlinarith
  have δ1 : 1 / (48 * ((m : ℝ) + 1) ^ 2) ≤ 1 / (48 * (m + 1)) := by gcongr; nlinarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (48 * (m + 1)) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δ2 : δ * (48 * (m + 1)) = 1 := by rw [hδ]; field_simp
  have term : ∀ i, |y.1 (some (.inl (i, 1))) * ρ ^ 2 * (((t ∘ cel zs b f (.inr 2)) i - c (b.2 i)) / ρ) ^ 2 + (y.1 (some (.inl (i, 0))) + 2 * c (b.2 i) * y.1 (some (.inl (i, 1)))) * ρ * (((t ∘ cel zs b f (.inr 2)) i - c (b.2 i)) / ρ)| ≤ δ * (2 * V) := by
    intro i
    have n := D.nrm i (b.2 i) 1 (f (.inr 2) i)
    rw [s1, sub_zero] at n
    have n : |((t ∘ cel zs b f (.inr 2)) i - c (b.2 i)) / ρ| ≤ δ := by rw [hδ]; exact le_trans n δ1
    generalize ((t ∘ cel zs b f (.inr 2)) i - c (b.2 i)) / ρ = u at *
    obtain ⟨a1, a2⟩ := h1 i
    generalize y.1 (some (.inl (i, 1))) * ρ ^ 2 = p at *
    generalize (y.1 (some (.inl (i, 0))) + 2 * c (b.2 i) * y.1 (some (.inl (i, 1)))) * ρ = p' at *
    have b1 : |p| ≤ 9 / 8 * V := by
      calc |p| = |(p + cs c z0 b y) - cs c z0 b y| := by ring_nf
        _ ≤ |p + cs c z0 b y| + |cs c z0 b y| := abs_sub _ _
        _ ≤ _ := by rw [← hV]; linarith
    have δ3 : δ ≤ 1 := by nlinarith
    have u2 : u ^ 2 ≤ δ := by rw [← sq_abs]; nlinarith [abs_nonneg u]
    calc _ ≤ |p * u ^ 2| + |p' * u| := abs_add_le _ _
      _ = |p| * u ^ 2 + |p'| * |u| := by rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg u)]
      _ ≤ (9 / 8 * V) * δ + (V / 8) * δ := by gcongr; exact a2.trans κ1
      _ ≤ _ := by nlinarith [mul_nonneg V0 δ0.le]
  calc _ ≤ ∑ i, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, δ * (2 * V) := Finset.sum_le_sum fun i _ => term i
    _ = m * (δ * (2 * V)) := by simp
    _ ≤ _ := by nlinarith [mul_nonneg m0 δ0.le, mul_nonneg (mul_nonneg m0 δ0.le) V0, mul_nonneg δ0.le V0]

/-- a form that is zero at the designated cells and at the centre is zero -/
theorem zero (D : BoxN m K q c ρ t) {b : Bx m R K} {f : Pl m 3 → Fin m → Fin q} {y : Sq m} (h : Dz z0 t b f y) (h0 : cs c z0 b y = 0) : y = 0 := by
  have h1 := D.zero h.plus (by rw [cv_plus]; exact h0)
  have h2 := minus_small D h
  rw [h0, abs_zero, zero_div] at h2
  have h3 := abs_nonpos_iff.1 h2
  rw [cs_apply] at h0
  have h4 : y.2 = 0 := by linarith
  rw [plus, h4, zero_smul, add_zero] at h1
  exact Prod.ext h1 h4

variable (c z0 t) in
/-- the caps of the box `b`: zero at the designated cells of some choice, and `-1` at the centre with the sign `+` -/
def Cap (b : Bx m R K) (y : Sq m) : Prop := cs c z0 b y = -1 ∧ ∃ f, Dz z0 t b f y

theorem Cap.plus {b : Bx m R K} {y : Sq m} (h : Cap c z0 t b y) : Product.Cap c z0 t b (plus y) := by
  obtain ⟨h1, f, h2⟩ := h
  exact ⟨by rw [cv_plus]; exact h1, _, h2.plus⟩

/-- where a cap is not positive for some sign, the function of the sign `+` is not positive -/
theorem Cap.le (D : BoxN m K q c ρ t) {b : Bx m R K} {y : Sq m} (h : Cap c z0 t b y) (x : Fin m → ℝ) (z : ℝ) (s : Bool) (hp : Phi x z y.1 + sg s * y.2 ≤ 0) : Phi x z (Seg.plus y) ≤ 0 := by
  rw [Phi_plus]
  cases s
  · obtain ⟨h1, f, h2⟩ := h
    have h3 := minus_small D h2
    rw [h1, abs_neg, abs_one] at h3
    rw [cs_apply] at h1
    have := (abs_le.1 h3).1
    simp only [sg_false] at hp
    linarith
  · simpa using hp

/-! ## 2. The linking caps -/

/-- the square of the distance, minus the square of a number, is known from its zero points on the axes -/
theorem axes {r g h : ℝ} (r0 : r ≠ 0) (X : Sp m) (h1 : ∀ s : ℝ, (s = 1 ∨ s = -1) → Phi (fun _ => g) (h + s * r) X = 0)
    (h2 : ∀ i, ∀ s : ℝ, (s = 1 ∨ s = -1) → Phi (Function.update (fun _ => g) i (g + s * r)) h X = 0) : ∃ c : ℝ, X = c • (sph m g h - (r ^ 2) • one m) := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, v = Phi (fun _ => g) h X := ⟨_, rfl⟩
  have F := fun x z => Phi_box X (fun _ => g) x h z one_ne_zero
  have a1 : ∀ s : ℝ, (s = 1 ∨ s = -1) → X (some (.inr 1)) * (s * r) ^ 2 + (X (some (.inr 0)) + 2 * h * X (some (.inr 1))) * (s * r) + v = 0 := by
    intro s hs
    have := (F _ _).symm.trans (h1 s hs)
    rw [← hv] at this
    simpa using this
  have a2 : ∀ i, ∀ s : ℝ, (s = 1 ∨ s = -1) → X (some (.inl (i, 1))) * (s * r) ^ 2 + (X (some (.inl (i, 0))) + 2 * g * X (some (.inl (i, 1)))) * (s * r) + v = 0 := by
    intro i s hs
    have := (F _ _).symm.trans (h2 i s hs)
    rw [← hv, Finset.sum_eq_single i (fun j _ hj => by rw [Function.update_of_ne hj]; simp) (by simp), Function.update_self] at this
    simpa using this
  have two : ∀ p p' : ℝ, (∀ s : ℝ, (s = 1 ∨ s = -1) → p * (s * r) ^ 2 + p' * (s * r) + v = 0) → p * r ^ 2 = -v ∧ p' = 0 := by
    intro p p' H
    have e1 := H 1 (.inl rfl); have e2 := H (-1) (.inr rfl)
    exact ⟨by linear_combination (e1 + e2) / 2, (mul_eq_zero.1 (by linear_combination (e1 - e2) / 2 : p' * r = 0)).resolve_right r0⟩
  obtain ⟨b1, b2⟩ := two _ _ a1
  have b3 := fun i => two _ _ (a2 i)
  have r2 : r ^ 2 ≠ 0 := pow_ne_zero _ r0
  have b4 : ∀ i, X (some (.inl (i, 1))) = X (some (.inr 1)) := fun i => mul_right_cancel₀ r2 ((b3 i).1.trans b1.symm)
  have b5 : ∀ i, X (some (.inl (i, 0))) = -2 * g * X (some (.inr 1)) := fun i => by have := (b3 i).2; rw [b4] at this; linarith
  have b6 : X (some (.inr 0)) = -2 * h * X (some (.inr 1)) := by linarith
  refine ⟨X (some (.inr 1)), ?_⟩
  funext j
  rcases j with _ | ⟨i, k⟩ | k
  · rw [Phi_apply] at hv
    simp only [b4, b5, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hv
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, one, Pi.single_eq_same, sph]
    rw [b6] at hv
    linear_combination -hv + b1
  · fin_cases k
    · simp [one, sph, b5]; ring
    · simp [one, sph, b4]
  · fin_cases k
    · simp [one, sph, b6]; ring
    · simp [one, sph]

/-- the rows of the centres of the linking caps -/
def lr (z0 R : ℕ) (s : Bool) : ℕ := if s then z0 + 4 * R + 2 else z0 + 4 * R + 8

/-- the linking caps -/
noncomputable def lk (m T z0 R : ℕ) (s : Bool) : Sq m := (sph m ((T + 2 : ℕ) : ℝ) (lr z0 R s : ℝ) - (5 / 2 : ℝ) • one m, -(3 / 2))

theorem lk_val (T : ℕ) (b : Bool) (x : Fin m → ℝ) (z : ℝ) (s : Bool) : Phi x z (lk m T z0 R b).1 + sg s * (lk m T z0 R b).2 = ∑ i, (x i - ((T + 2 : ℕ) : ℝ)) ^ 2 + (z - (lr z0 R b : ℝ)) ^ 2 - (if s then 4 else 1) := by
  have : Phi x z (lk m T z0 R b).1 = ∑ i, (x i - ((T + 2 : ℕ) : ℝ)) ^ 2 + (z - (lr z0 R b : ℝ)) ^ 2 - 5 / 2 := by
    show Phi x z (sph m _ _ - (5 / 2 : ℝ) • one m) = _
    rw [map_sub, map_smul, Phi_one, Phi_sph]; simp
  rw [this]
  cases s <;> simp [lk] <;> ring

/-! ## 3. The data -/

variable (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell) (m R K q) in
/-- the data of the boxes: the data of the even case, the columns `T, .., T + 4` around the boxes, and free rows above and below the rows of the boxes and of the linking caps -/
structure SegD (c : Fin K → ℝ) (ρ : ℝ) (z0 : ℕ) (t : Col m q (Fin K × Fin 3) → ℝ) (T zf : ℕ) : Prop extends BoxD m R K q N1 M1 Y C₁ c ρ z0 t where
  lo : ∀ k, (T : ℝ) ≤ c k - 2 * ρ
  hi : ∀ k, c k + 2 * ρ ≤ T + 4
  TN : T + 10 ≤ N1
  zf0 : zf + (2 * R + 5) = z0
  top : z0 + 6 * R + 15 ≤ M1
  free' : ∀ w ∈ C₁, ∀ x z : ℝ, (zf : ℝ) ≤ z → 0 < w.F x z

variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset PT4.Arith.Ell} {T zf : ℕ}

/-- **The phantom.** A function of the type of a cap that is negative at all cells near the boxes and the linking caps. -/
theorem SegD.phantom (D : SegD m R K q N1 M1 Y C₁ c ρ z0 t T zf) (hs : System N1 M1 Y C₁) : ∃ w : Ell,
    Part N1 M1 Y (fam C₁) (fun t r => ok N1 M1 Y (fam C₁) t r ∧ 0 ≤ w.F (col N1 Y t.val) (r.val : ℝ)) ∧
      ∀ x z : ℝ, (T : ℝ) ≤ x → x ≤ T + 4 → (z0 : ℝ) ≤ z → z ≤ z0 + 4 * R + 10 → w.F x z < 0 := by
  classical
  obtain ⟨dz, hdz⟩ : ∃ dz : ℝ, dz = z0 + 2 * R + 5 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 4 * R + 10 := ⟨_, rfl⟩
  have R0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have b0 : 0 < b := by rw [hb]; positivity
  let u : ℝ × ℝ → ℝ := fun p => 1 / 9 * (p.1 - (T + 2)) ^ 2 + 1 / b ^ 2 * (p.2 - dz) ^ 2
  let V : Finset ℝ := ((Y ∪ (Finset.range (N1 + 1)).image fun k : ℕ => (k : ℝ)) ×ˢ (Finset.range (M1 + 1)).image fun k : ℕ => (k : ℝ)).image u
  obtain ⟨r, hr, hrV⟩ := (Set.Ioo_infinite (show (7 / 10 : ℝ) < 1 by norm_num)).exists_notMem_finset V
  let w : Ell := ⟨1 / 9, 1 / b ^ 2, r, T + 2, dz⟩
  have wF : ∀ x z, w.F x z = u (x, z) - r := fun x z => rfl
  have sq1 : ∀ z : ℝ, b ≤ |z - dz| → 1 ≤ 1 / b ^ 2 * (z - dz) ^ 2 := by
    intro z hz
    rw [one_div_mul_eq_div, one_le_div (by positivity), ← sq_abs (z - dz)]
    exact pow_le_pow_left₀ b0.le hz 2
  have ge1 : ∀ x z : ℝ, b ≤ |z - dz| → 0 < w.F x z := by
    intro x z hz
    have := sq1 z hz
    have : 0 ≤ 1 / 9 * (x - (T + 2)) ^ 2 := by positivity
    rw [wF]; simp only [u]; linarith [hr.2]
  have tp : ((z0 : ℝ) + 6 * R + 15) ≤ M1 := by exact_mod_cast D.top
  have tn : ((T : ℝ) + 10) ≤ N1 := by exact_mod_cast D.TN
  have zf' : (zf : ℝ) + (2 * R + 5) = z0 := by exact_mod_cast D.zf0
  refine ⟨w, PT4.Cls.part_of (sys0 hs) ⟨by norm_num [w], by show 0 < 1 / b ^ 2; positivity⟩ ?_ ?_ ?_, ?_⟩
  · rintro x z (h | h)
    · have h1 : 8 ≤ x - (T + 2) := by linarith
      have h2 : 0 ≤ 1 / b ^ 2 * (z - dz) ^ 2 := by positivity
      rw [wF]; simp only [u]; nlinarith [hr.2]
    · refine ge1 x z (le_trans ?_ (le_abs_self _))
      rw [hb, hdz]; linarith
  · intro x hx z hz h0
    apply hrV
    rw [wF] at h0
    refine Finset.mem_image.2 ⟨(x, (z : ℝ)), Finset.mem_product.2 ⟨?_, Finset.mem_image.2 ⟨z, Finset.mem_range.2 (by omega), rfl⟩⟩, by linarith⟩
    rcases hx with hx | ⟨k, hk, rfl⟩
    · exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩)
  · intro i x hx z hz h0
    have h1 : (z : ℝ) < zf := by
      by_contra hc
      exact (D.free' i.1 i.2 x z (not_lt.1 hc)).ne' h0
    refine (ge1 x z ?_).le
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    rw [hb, hdz]; linarith
  · intro x z h1 h2 h3 h4
    have a1 : (x - (T + 2)) ^ 2 ≤ 4 := by nlinarith
    have a2 : 1 / b ^ 2 * (z - dz) ^ 2 ≤ 1 / 4 := by
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      have : |z - dz| ≤ b / 2 := by rw [abs_le, hb, hdz]; constructor <;> linarith
      rw [← sq_abs]
      calc |z - dz| ^ 2 ≤ (b / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = _ := by ring
    rw [wF]; simp only [u]; linarith [hr.1]

/-- a real point with columns of the system has a cell -/
theorem cell_of (hs : System N1 M1 Y C₁) {x : Fin m → ℝ} (hx : ∀ i, x i ∈ Cols (N1 + 100) Y) {r : ℕ} (hr : r < mm M1) : ∃ (s : Fin m → ZMod (nn N1 Y)) (r' : ZMod (mm M1)), PhiC N1 Y s r' = Phi x (r : ℝ) := by
  have hg : PT4.Arith.Good N1 Y := hs.hY
  choose s h1 h2 using fun i => col_surj hg (hx i)
  refine ⟨fun i => (s i : ZMod (nn N1 Y)), (r : ZMod (mm M1)), ?_⟩
  rw [PhiC, vr hr]
  congr 1
  funext i
  rw [vt (h1 i), h2 i]

/-- the further caps: the two linking caps and one cap for each box -/
noncomputable def WW (T z0 R : ℕ) {B : Type} (W : B → Sq m) : Bool ⊕ B → Sq m := Sum.elim (lk m T z0 R) W

/-- the linking caps are positive outside their rows and columns -/
theorem lk_reg (T : ℕ) (b : Bool) (x : Fin m → ℝ) (z : ℝ) (s : Bool) (h : Phi x z (lk m T z0 R b).1 + sg s * (lk m T z0 R b).2 ≤ 0) : (∀ i, (T : ℝ) ≤ x i ∧ x i ≤ T + 4) ∧ |z - (lr z0 R b : ℝ)| ≤ 2 := by
  rw [lk_val] at h
  have h4 : ∑ i, (x i - ((T + 2 : ℕ) : ℝ)) ^ 2 + (z - (lr z0 R b : ℝ)) ^ 2 ≤ 4 := by
    have : (if s then (4 : ℝ) else 1) ≤ 4 := by split_ifs <;> norm_num
    linarith
  have h5 : 0 ≤ ∑ i, (x i - ((T + 2 : ℕ) : ℝ)) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  constructor
  · intro i
    have h6 := Finset.single_le_sum (f := fun i => (x i - ((T + 2 : ℕ) : ℝ)) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    have h7 : (x i - ((T + 2 : ℕ) : ℝ)) ^ 2 ≤ 2 ^ 2 := by nlinarith [sq_nonneg (z - (lr z0 R b : ℝ))]
    have := abs_le.1 (abs_le_of_sq_le_sq h7 (by norm_num))
    push_cast at this
    constructor <;> linarith
  · exact abs_le_of_sq_le_sq (by nlinarith) (by norm_num)

/-- **The linking caps and the caps of the boxes are admissible.** -/
theorem SegD.adm (D : SegD m R K q N1 M1 Y C₁ c ρ z0 t T zf) (hs : System N1 M1 Y C₁) {w : Ell} (hw : ∀ x z : ℝ, (T : ℝ) ≤ x → x ≤ T + 4 → (z0 : ℝ) ≤ z → z ≤ z0 + 4 * R + 10 → w.F x z < 0)
    {B : Type} (β : B → Bx m R K) (hβ : Function.Injective β) (W : B → Sq m) (h : ∀ b, Cap c z0 t (β b) (W b)) :
    Adm N1 M1 Y C₁ (fun t r => ok N1 M1 Y (fam C₁) t r ∧ 0 ≤ w.F (col N1 Y t.val) (r.val : ℝ)) (WW T z0 R W) := by
  have rr := D.rows
  have rt := D.top
  have rz := D.zf0
  have rT := D.TN
  have rb : ∀ b, ((β b).1 : ℕ) < R := fun b => (β b).1.2
  have M : ∀ r, r < M1 → r < mm M1 := fun r hr => by simp only [mm]; omega
  have cY : ∀ x ∈ Y, x ∈ Cols (N1 + 100) Y := fun x hx => .inl hx
  have cI : ∀ k : ℕ, k ≤ N1 + 100 → (k : ℝ) ∈ Cols (N1 + 100) Y := fun k hk => .inr ⟨k, hk, rfl⟩
  have tn : ((T : ℝ) + 10) ≤ N1 := by exact_mod_cast D.TN
  have lrb : ∀ b, z0 + 4 * R + 2 ≤ lr z0 R b ∧ lr z0 R b ≤ z0 + 4 * R + 8 := fun b => by cases b <;> simp [lr]
  have lrd : ∀ b b' : Bool, b' ≠ b → lr z0 R b + 6 ≤ lr z0 R b' ∨ lr z0 R b' + 6 ≤ lr z0 R b := fun b b' hb => by
    cases b <;> cases b' <;> first | exact absurd rfl hb | (simp only [lr]; simp)
  -- the part of the columns and rows of a cell at which a cap is not positive
  have rect : ∀ (s : Fin m → ZMod (nn N1 Y)) (r : ZMod (mm M1)), (∀ l, (T : ℝ) ≤ col N1 Y (s l).val ∧ col N1 Y (s l).val ≤ T + 4) → z0 ≤ r.val → r.val ≤ z0 + 4 * R + 10 →
      (∀ l, ok N1 M1 Y (fam C₁) (s l) r) ∧ ∀ l, ¬ (ok N1 M1 Y (fam C₁) (s l) r ∧ 0 ≤ w.F (col N1 Y (s l).val) (r.val : ℝ)) := by
    intro s r a1 a2 a3
    refine ⟨fun l => ok_box hs D.free (by linarith [(a1 l).2]) a2 (by omega), fun l hc => ?_⟩
    exact absurd hc.2 (not_le.2 (hw _ _ (a1 l).1 (a1 l).2 (by exact_mod_cast a2) (by exact_mod_cast a3)))
  have regB : ∀ b x z s, Phi x z (W b).1 + sg s * (W b).2 ≤ 0 → (∀ i, (T : ℝ) ≤ x i ∧ x i ≤ T + 4) ∧ |z - ((z0 + 4 * (β b).1 + 1 : ℕ) : ℝ)| < 2 := by
    intro b x z s hp
    obtain ⟨a1, a2⟩ := D.reg (h b).plus x z ((h b).le D.toBoxN x z s hp)
    refine ⟨fun i => ?_, a2⟩
    have := abs_lt.1 (a1 i); have := D.lo ((β b).2 i); have := D.hi ((β b).2 i)
    constructor <;> linarith
  have rowB : ∀ b (r : ℕ), |(r : ℝ) - ((z0 + 4 * (β b).1 + 1 : ℕ) : ℝ)| < 2 → z0 ≤ r ∧ r < z0 + 4 * R := by
    intro b r hr
    have b2 := abs_lt.1 hr
    push_cast at b2
    have b3 : z0 + 4 * ((β b).1 : ℕ) < r + 1 := by
      have : ((z0 : ℝ) + 4 * ((β b).1 : ℕ)) < (r : ℕ) + 1 := by linarith
      exact_mod_cast this
    have b4 : r < z0 + 4 * ((β b).1 : ℕ) + 3 := by
      have : ((r : ℕ) : ℝ) < (z0 : ℝ) + 4 * ((β b).1 : ℕ) + 3 := by linarith
      exact_mod_cast this
    have := rb b
    omega
  have rowL : ∀ b (r : ℕ), |(r : ℝ) - (lr z0 R b : ℝ)| ≤ 2 → lr z0 R b ≤ r + 2 ∧ r ≤ lr z0 R b + 2 := by
    intro b r hr
    have b2 := abs_le.1 hr
    constructor
    · have : ((lr z0 R b : ℕ) : ℝ) ≤ (r : ℕ) + 2 := by linarith
      exact_mod_cast this
    · have : ((r : ℕ) : ℝ) ≤ (lr z0 R b : ℕ) + 2 := by linarith
      exact_mod_cast this
  constructor
  · rintro (b | b)
    · obtain ⟨s, r, e⟩ := cell_of (m := m) hs (x := fun _ => ((T + 2 : ℕ) : ℝ)) (fun i => cI _ (by omega)) (r := lr z0 R b) (M _ (by have := lrb b; omega))
      refine ⟨s, r, true, ?_⟩
      rw [Ps_apply, e]
      show Phi _ _ (lk m T z0 R b).1 + sg true * (lk m T z0 R b).2 < 0
      rw [lk_val]; simp
    · obtain ⟨s, r, e⟩ := cell_of hs (x := fun i => c ((β b).2 i)) (fun i => cY _ (D.cY _)) (r := z0 + 4 * (β b).1 + 1) (M _ (by have := rb b; omega))
      refine ⟨s, r, true, ?_⟩
      rw [Ps_apply, e, sg_true, one_mul]
      have : Phi (fun i => c ((β b).2 i)) ((z0 + 4 * (β b).1 + 1 : ℕ) : ℝ) (W b).1 + (W b).2 = -1 := (h b).1
      show Phi (fun i => c ((β b).2 i)) ((z0 + 4 * (β b).1 + 1 : ℕ) : ℝ) (W b).1 + (W b).2 < 0
      rw [this]; norm_num
  · rintro (b | b) s r σ hp
    · obtain ⟨a1, a2⟩ := lk_reg T b _ _ σ hp
      have a3 := rowL b _ a2
      have a4 := lrb b
      obtain ⟨g1, g2⟩ := rect s r a1 (by omega) (by omega)
      refine ⟨g1, g2, ?_⟩
      rintro (b' | b') hb
      · by_contra hc
        obtain ⟨-, c2⟩ := lk_reg T b' _ _ σ (not_lt.1 hc)
        have c3 := rowL b' _ c2
        have : b' ≠ b := fun e => hb (by rw [e])
        have := lrd b b' this
        omega
      · by_contra hc
        obtain ⟨-, c2⟩ := regB b' _ _ σ (not_lt.1 hc)
        have c3 := rowB b' _ c2
        omega
    · obtain ⟨a1, a2⟩ := regB b _ _ σ hp
      have a3 := rowB b _ a2
      obtain ⟨g1, g2⟩ := rect s r a1 (by omega) (by omega)
      refine ⟨g1, g2, ?_⟩
      rintro (b' | b') hb
      · by_contra hc
        obtain ⟨-, c2⟩ := lk_reg T b' _ _ σ (not_lt.1 hc)
        have c3 := rowL b' _ c2
        have a4 := lrb b'
        omega
      · by_contra hc
        have p1 := (h b).le D.toBoxN _ _ σ hp
        have p2 := (h b').le D.toBoxN _ _ σ (not_lt.1 hc)
        exact absurd (D.disj (fun e => hb (by rw [hβ e])) (h b).plus (h b').plus _ _ p1) (not_lt.2 p2)
  · rintro (b | b) y hy
    · -- the zero cells of the two signs
      have a4 := lrb b
      have val : ∀ (x : Fin m → ℝ) (r : ℕ) (σ : Bool), (∀ i, x i ∈ Cols (N1 + 100) Y) → r < mm M1 → ∑ i, (x i - ((T + 2 : ℕ) : ℝ)) ^ 2 + ((r : ℝ) - (lr z0 R b : ℝ)) ^ 2 - (if σ then 4 else 1) = 0 → Phi x (r : ℝ) (y.1 + (sg σ * y.2) • one m) = 0 := by
        intro x r σ hx hr h0
        obtain ⟨s, r', e⟩ := cell_of hs hx hr
        have := hy s r' σ (by rw [Ps_apply, e]; show Phi x (r : ℝ) (lk m T z0 R b).1 + sg σ * (lk m T z0 R b).2 = 0; rw [lk_val]; exact h0)
        rw [Ps_apply, e] at this
        rw [map_add, map_smul, Phi_one, smul_eq_mul, mul_one]; exact this
      have ax : ∀ (σ : Bool) (n : ℕ), (n = if σ then 2 else 1) → ∃ c : ℝ, y.1 + (sg σ * y.2) • one m = c • (sph m ((T + 2 : ℕ) : ℝ) (lr z0 R b : ℝ) - ((n : ℝ) ^ 2) • one m) := by
        intro σ n hn
        have n2 : n ≤ 2 := by rw [hn]; split_ifs <;> omega
        have n1 : 1 ≤ n := by rw [hn]; split_ifs <;> omega
        have nq : ((n : ℝ)) ^ 2 = if σ then 4 else 1 := by rw [hn]; cases σ <;> norm_num
        have cast : ∀ (a : ℕ) (s : ℝ), n ≤ a → (s = 1 ∨ s = -1) → ∃ a' : ℕ, a' ≤ a + n ∧ (a : ℝ) + s * n = a' := by
          rintro a s ha (rfl | rfl)
          · exact ⟨a + n, le_rfl, by push_cast; ring⟩
          · exact ⟨a - n, by omega, by rw [Nat.cast_sub ha]; ring⟩
        refine axes (by positivity) _ (fun s hs' => ?_) (fun i s hs' => ?_)
        · obtain ⟨a', u1, u2⟩ := cast (lr z0 R b) s (by omega) hs'
          rw [u2]
          refine val _ a' σ (fun i => cI _ (by omega)) (M _ (by omega)) ?_
          rw [← u2, ← nq]
          have : s ^ 2 = 1 := by rcases hs' with rfl | rfl <;> norm_num
          simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
          linear_combination (n : ℝ) ^ 2 * this
        · obtain ⟨a', u1, u2⟩ := cast (T + 2) s (by omega) hs'
          rw [u2]
          refine val _ (lr z0 R b) σ (fun j => ?_) (M _ (by omega)) ?_
          · by_cases hj : j = i
            · subst hj; rw [Function.update_self]; exact cI _ (by omega)
            · rw [Function.update_of_ne hj]; exact cI _ (by omega)
          · rw [Finset.sum_eq_single i (fun j _ hj => by rw [Function.update_of_ne hj]; simp) (by simp), Function.update_self, ← u2, ← nq]
            have : s ^ 2 = 1 := by rcases hs' with rfl | rfl <;> norm_num
            linear_combination (n : ℝ) ^ 2 * this
      obtain ⟨c1, e1⟩ := ax false 1 rfl
      obtain ⟨c4, e4⟩ := ax true 2 rfl
      have d1 := congrFun e1 (some (.inr 1)); have d4 := congrFun e4 (some (.inr 1))
      have f1 := congrFun e1 none; have f4 := congrFun e4 none
      simp [one, sph] at d1 d4 f1 f4
      have c14 : c4 = c1 := by rw [← d1, ← d4]
      rw [c14] at f4 e4
      have y2 : y.2 = -(3 / 2) * c1 := by linarith
      refine ⟨c1, Prod.ext ?_ ?_⟩
      · show y.1 = c1 • (sph m _ _ - (5 / 2 : ℝ) • one m)
        have : y.1 = c1 • (sph m ((T + 2 : ℕ) : ℝ) (lr z0 R b : ℝ) - (((1 : ℕ) : ℝ) ^ 2) • one m) - (sg false * y.2) • one m := by rw [← e1]; module
        rw [this, y2, sg_false]; module
      · show y.2 = c1 * -(3 / 2)
        rw [y2]; ring
    · obtain ⟨h1, f, h2⟩ := h b
      refine ⟨-cs c z0 (β b) y, ?_⟩
      have := zero D.toBoxN (b := β b) (f := f) (y := y + cs c z0 (β b) y • W b) (fun a => ?_) (by rw [map_add, map_smul, h1, smul_eq_mul]; ring)
      · rw [neg_smul]; exact eq_neg_of_add_eq_zero_left this
      · obtain ⟨s, r, e⟩ := cell_of hs (x := t ∘ cel zs (β b) f a) (fun i => cY _ (D.tY _)) (r := rws z0 (β b) a) (M _ (by
          have := rb b
          rcases a with a | a
          · simp only [rws]; omega
          · simp only [rws]; split_ifs <;> omega))
        have g1 := h2 a
        have g2 := hy s r (sgn a) (by rw [Ps_apply, e]; exact g1)
        rw [Ps_apply, e] at g2
        show Phi _ _ (y.1 + cs c z0 (β b) y • (W b).1) + sg (sgn a) * (y.2 + cs c z0 (β b) y * (W b).2) = 0
        rw [map_add, map_smul, smul_eq_mul]
        linear_combination g2 + cs c z0 (β b) y * g1

/-- the condition `Link` for the linking caps -/
theorem SegD.link (D : SegD m R K q N1 M1 Y C₁ c ρ z0 t T zf) (hs : System N1 M1 Y C₁) {B : Type} (W : B → Sq m) :
    Link N1 M1 Y (WW T z0 R W) .inl ((T + 2 : ℕ) : ℝ) (fun s => (lr z0 R s : ℝ)) := by
  have rt := D.top
  have rT := D.TN
  have M : ∀ r, r < M1 → r < mm M1 := fun r hr => by simp only [mm]; omega
  have cI : ∀ k : ℕ, k ≤ N1 + 100 → (k : ℝ) ∈ Cols (N1 + 100) Y := fun k hk => .inr ⟨k, hk, rfl⟩
  have lrb : ∀ b, z0 + 4 * R + 2 ≤ lr z0 R b ∧ lr z0 R b ≤ z0 + 4 * R + 8 := fun b => by cases b <;> simp [lr]
  have ax : ∀ (b : Bool) (n : ℕ), 1 ≤ n → n ≤ 2 → ∀ X : Sp m, (∀ (t : Fin m → ZMod (nn N1 Y)) (r : ZMod (mm M1)), PhiC N1 Y t r (sph m ((T + 2 : ℕ) : ℝ) (lr z0 R b : ℝ)) = (n : ℝ) ^ 2 → PhiC N1 Y t r X = 0) →
      ∃ c : ℝ, X = c • (sph m ((T + 2 : ℕ) : ℝ) (lr z0 R b : ℝ) - ((n : ℝ) ^ 2) • one m) := by
    intro b n n1 n2 X hX
    have a4 := lrb b
    have val : ∀ (x : Fin m → ℝ) (r : ℕ), (∀ i, x i ∈ Cols (N1 + 100) Y) → r < mm M1 → ∑ i, (x i - ((T + 2 : ℕ) : ℝ)) ^ 2 + ((r : ℝ) - (lr z0 R b : ℝ)) ^ 2 = (n : ℝ) ^ 2 → Phi x (r : ℝ) X = 0 := by
      intro x r hx hr h0
      obtain ⟨s, r', e⟩ := cell_of hs hx hr
      have := hX s r' (by rw [e, Phi_sph]; exact h0)
      rwa [e] at this
    have cast : ∀ (a : ℕ) (s : ℝ), n ≤ a → (s = 1 ∨ s = -1) → ∃ a' : ℕ, a' ≤ a + n ∧ (a : ℝ) + s * n = a' := by
      rintro a s ha (rfl | rfl)
      · exact ⟨a + n, le_rfl, by push_cast; ring⟩
      · exact ⟨a - n, by omega, by rw [Nat.cast_sub ha]; ring⟩
    refine axes (by positivity) _ (fun s hs' => ?_) (fun i s hs' => ?_)
    · obtain ⟨a', u1, u2⟩ := cast (lr z0 R b) s (by omega) hs'
      rw [u2]
      refine val _ a' (fun i => cI _ (by omega)) (M _ (by omega)) ?_
      rw [← u2]
      have : s ^ 2 = 1 := by rcases hs' with rfl | rfl <;> norm_num
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      linear_combination (n : ℝ) ^ 2 * this
    · obtain ⟨a', u1, u2⟩ := cast (T + 2) s (by omega) hs'
      rw [u2]
      refine val _ (lr z0 R b) (fun j => ?_) (M _ (by omega)) ?_
      · by_cases hj : j = i
        · subst hj; rw [Function.update_self]; exact cI _ (by omega)
        · rw [Function.update_of_ne hj]; exact cI _ (by omega)
      · rw [Finset.sum_eq_single i (fun j _ hj => by rw [Function.update_of_ne hj]; simp) (by simp), Function.update_self, ← u2]
        have : s ^ 2 = 1 := by rcases hs' with rfl | rfl <;> norm_num
        linear_combination (n : ℝ) ^ 2 * this
  refine ⟨?_, fun i => rfl, fun i X hX => ?_, fun i X hX => ?_⟩
  · simp [lr]
  · obtain ⟨c, hc⟩ := ax i 1 le_rfl (by omega) X fun t r h => hX t r (by rw [h]; norm_num)
    exact ⟨c, by rw [hc]; norm_num⟩
  · obtain ⟨c, hc⟩ := ax i 2 (by omega) le_rfl X fun t r h => hX t r (by rw [h]; norm_num)
    exact ⟨c, by rw [hc]; norm_num⟩

/-! ## 4. The field -/

theorem lk_L (L : Subfield ℝ) (T : ℕ) (b : Bool) : (∀ j, (lk m T z0 R b).1 j ∈ L) ∧ (lk m T z0 R b).2 ∈ L := by
  have n : ∀ k : ℕ, (k : ℝ) ∈ L := fun k => natCast_mem L k
  have h2 : (2 : ℝ) ∈ L := by exact_mod_cast n 2
  constructor
  · intro j
    show sph m _ _ j - (5 / 2 : ℝ) * one m j ∈ L
    refine L.sub_mem ?_ (L.mul_mem (L.div_mem (by exact_mod_cast n 5) h2) (one_L L j))
    rcases j with _ | ⟨i, k⟩ | k
    · exact L.add_mem (L.mul_mem (n _) (L.pow_mem (n _) 2)) (L.pow_mem (n _) 2)
    · show (if k = 0 then _ else (1 : ℝ)) ∈ L
      split_ifs
      exacts [L.mul_mem (L.neg_mem h2) (n _), L.one_mem]
    · show (if k = 0 then _ else (1 : ℝ)) ∈ L
      split_ifs
      exacts [L.mul_mem (L.neg_mem h2) (n _), L.one_mem]
  · exact L.neg_mem (L.div_mem (by exact_mod_cast n 3) h2)

/-- the coordinates of a cap of a box are in each field that contains the columns -/
theorem SegD.cap_L (D : SegD m R K q N1 M1 Y C₁ c ρ z0 t T zf) (L : Subfield ℝ) (hY : ∀ y ∈ Y, y ∈ L) {b : Bx m R K} {y : Sq m} (h : Cap c z0 t b y) : (∀ j, y.1 j ∈ L) ∧ y.2 ∈ L := by
  obtain ⟨π, p1, p2, p3, p4⟩ := proj_L L
  obtain ⟨h1, f, h2⟩ := h
  have p0 : π 0 = 0 := p2 0 L.zero_mem
  have psum : ∀ (s : Finset (Fin m)) (g : Fin m → ℝ), π (∑ i ∈ s, g i) = ∑ i ∈ s, π (g i) := by
    classical
    intro s g
    induction s using Finset.induction_on with
    | empty => simpa using p0
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, p3, ih]
  have key : ∀ (x : Fin m → ℝ) (r : ℕ), (∀ i, x i ∈ L) → Phi x (r : ℝ) (fun j => π (y.1 j)) = π (Phi x (r : ℝ) y.1) := by
    intro x r hx
    have r' : (r : ℝ) ∈ L := natCast_mem L r
    rw [Phi_apply, Phi_apply, p3, p3, p3, psum, p4 _ r', p4 _ (L.pow_mem r' 2)]
    simp only [p3, fun i => p4 _ (hx i), fun i => p4 _ (L.pow_mem (hx i) 2)]
  have := zero D.toBoxN (b := b) (f := f) (y := ((fun j => π (y.1 j)), π y.2) - y) (fun a => by
      show Phi _ _ ((fun j => π (y.1 j)) - y.1) + sg (sgn a) * (π y.2 - y.2) = 0
      have g := congrArg π (h2 a)
      rw [p3, p0, mul_comm (sg _), p4 _ (sg_L L _)] at g
      rw [map_sub, key (t ∘ cel zs b f a) _ fun i => hY _ (D.tY _)]
      linear_combination g - h2 a)
    (by
      show cv c z0 b ((fun j => π (y.1 j)) - y.1) + (π y.2 - y.2) = 0
      have e : cv c z0 b (fun j => π (y.1 j)) = π (cv c z0 b y.1) := key _ _ fun i => hY _ (D.cY _)
      have g := congrArg π h1
      rw [cs_apply, p3, p2 _ (L.neg_mem L.one_mem)] at g
      rw [cs_apply] at h1
      rw [map_sub, e]
      linear_combination g - h1)
  have a1 := congrArg Prod.fst this
  have a2 := congrArg Prod.snd this
  refine ⟨fun j => ?_, ?_⟩
  · rw [← sub_eq_zero.1 (congrFun a1 j)]; exact p1 _
  · rw [← sub_eq_zero.1 a2]; exact p1 _

end

end UniquePolytopes.Seg

#print axioms UniquePolytopes.Seg.SegD.phantom
#print axioms UniquePolytopes.Seg.SegD.adm
#print axioms UniquePolytopes.Seg.SegD.link
#print axioms UniquePolytopes.Seg.SegD.cap_L
