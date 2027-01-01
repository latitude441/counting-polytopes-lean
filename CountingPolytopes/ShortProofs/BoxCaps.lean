/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Box

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Lemma 5.1 of "Projective uniqueness and the number of convex polytopes": caps in a box

=== HAND PROOF
Printed: Lemma 5.1. Let R ≥ 1 be an integer with ρ = R θ ≤ 1/(10k), let η = 1/(100k), and let c be a cell. Let Q(c) be the set of the c + a with all |a_m| < 3R/2. Let p_(m,±) = c ± R e_m + a_(m,±) with offsets of absolute value at most ηR. There is exactly one ray of vectors w = (y; h) with T_p(w) = 0 at these 2k points and T_c(w) < 0. The 2k forms T_p are independent. For the vector w of the ray with T_c(w) = -1: (a) T_t(w) > 0 for t outside Q(c); (b) a_(t_m) · y_m > 0 for t in Q(c) and each m; (c) T_t(w) < 0 for t = c + a with all |a_m| ≤ ηR; (d) h > 0.

1. Coordinates. For a cell t put X_m = (t_m - c_m) / R with |ρ X_m| ≤ π. Let C(x) = 4 sin²(ρx/2) / ρ² and S(x) = sin(ρx) / ρ. In each plane rotate the frame to the direction a_(c_m). The coordinates λ = -T_c(w), α and β of w satisfy
  a_(t_m) · y_m = (2 α_m / ρ²) cos(ρ X_m) - β_m S(X_m),      (1)
  T_t(w) = Σ C(X_m) α_m + Σ S(X_m) β_m - λ.

2. The equations. At the point p_(m,±) let E be the vector (C(X_i)) minus the unit vector e_m, and let F be the vector (S(X_i)) minus ± e_m. The equation T_p(w) = 0 is
  α_m ± β_m = λ - E · α - F · β.
Taylor bounds for the coordinate m, and |S(x)| ≤ √C(x) ≤ |x| for the other coordinates, give with ρ² ≤ η
  |E|₁ ≤ 2η + k η² + ρ² (1 + η)⁴ / 12 ≤ 2.1 η,   |F|₁ ≤ k η + ρ² (1 + η)³ / 6 ≤ 0.012.

3. The size of the solution. Let μ be the largest of the numbers |α_m - λ| and |β_m|. Half the sum and half the difference of the two equations for m give μ ≤ 2.1 η (|λ| + μ) + 0.012 μ. So μ ≤ |λ| / (40k). If λ = 0, then the solution is zero. So λ is injective on the common kernel of the 2k forms. This kernel has dimension at least one, because the space has dimension 2k + 1. So it is a line, the forms are independent, and the ray with T_c < 0 is unique.

4. Parts (a) and (c). Let λ = 1 and D = Σ C(X_m). Since |S| ≤ √C ≤ 1 + C, we get |T_t(w) + 1 - D| ≤ μ (k + 2D) ≤ (1 + 2D) / 40. Outside Q(c) some |X_m| is at least 3/2. Since C increases with |x|, D ≥ C(3/2) ≥ 9/4 - ρ² (3/2)⁴ / 12 > 2, and T_t(w) > 0. If all |X_m| ≤ η, then D ≤ k η² < 1/2, and T_t(w) < 0.

5. Parts (b) and (d). On Q(c) all |ρ X_m| are at most 3ρ/2 ≤ 0.15. The right side of (1) is at least 1.95 · cos(0.15) / ρ² - (3/2) / 40 > 1 for each m. This is (b). For t = c it gives h = Σ a_(c_m) · y_m - 1 > 0. This is (d).

The numbers in parts 4 and 5 are chosen so that they hold for each k ≥ 1. The paper has k ≥ 2, and there the bounds (1 + D) / 40, 0.075 and 1.96 hold too.

=== STATEMENTS
* box_lemma_paper : the printed Lemma 5.1, for each k ≥ 1 and each n ≥ 1. The hypotheses are R ≥ 1, R θ ≤ 1/(10k), and offsets of absolute value at most R/(100k). The conclusion has all parts: the 2k forms at the points p_(m,±) are independent; there is w with T_c(w) = -1 at which they are zero; each common zero is a multiple of w; each common zero with T_c < 0 is a positive multiple of w; parts (a), (b), (c), (d). `pt R c e l b` is the point p_(l,±), `InBox R c t` says that t is in Q(c), and `dt` is the scalar product with a_(t_m).
* box_even_short : the form of the lemma that the count of the polytopes uses, with R = 100 k q and offsets at most q, for n ≥ 6300 k² q. The `example` compares it with the library theorem `PT4.Dim.box_even`: the statements are the same. It follows from box_lemma_paper.
Difference: the printed lemma speaks of residues modulo n; Lean writes a cell as a residue and an offset as an integer vector. There is no other difference.
-/

namespace Short.Box
open Module PT4.Dim PT4.Cap

set_option maxHeartbeats 800000

variable {n k R : ℕ} {δ : ℝ}

/-- `ρ = R θ` -/
noncomputable def rad (n R : ℕ) : ℝ := R * th n
/-- `C(a / R)` with `C(x) = 4 sin² (ρ x / 2) / ρ² = 2 (1 - cos (ρ x)) / ρ²` -/
noncomputable def chord (n R : ℕ) (a : ℤ) : ℝ := 2 * (1 - Real.cos (a * th n)) / rad n R ^ 2
/-- `S(a / R)` with `S(x) = sin (ρ x) / ρ` -/
noncomputable def sine (n R : ℕ) (a : ℤ) : ℝ := Real.sin (a * th n) / rad n R
/-- the coordinate `α_i` of the rotated frame at the centre `c` -/
noncomputable def alpha (c : Ce k n) (R : ℕ) (x : Sp k) (i : Fin k) : ℝ :=
  (Real.cos (ang (c i)) * x.1 i 0 + Real.sin (ang (c i)) * x.1 i 1) * (rad n R ^ 2 / 2)
/-- the coordinate `β_i` of the rotated frame at the centre `c` -/
noncomputable def beta (c : Ce k n) (R : ℕ) (x : Sp k) (i : Fin k) : ℝ :=
  -((Real.cos (ang (c i)) * x.1 i 1 - Real.sin (ang (c i)) * x.1 i 0) * rad n R)
/-- the offset `± R e_l + a_{l, ±}` -/
def place (R : ℕ) (e : Of k) (l : Fin k) (b : Bool) (i : Fin k) : ℤ := (if i = l then (if b then (R : ℤ) else -(R : ℤ)) else 0) + e l b i
/-- the point `p_{l, ±} = c ± R e_l + a_{l, ±}` -/
def pt (R : ℕ) (c : Ce k n) (e : Of k) (l : Fin k) (b : Bool) : Ce k n := fun i => c i + (place R e l b i : ZMod n)
/-- the box `Q(c)` -/
def InBox (R : ℕ) (c t : Ce k n) : Prop := ∃ a : Fin k → ℤ, (∀ i, |(a i : ℝ)| < 3 / 2 * R) ∧ ∀ i, t i = c i + (a i : ZMod n)

structure Bounds (n k R : ℕ) (δ : ℝ) : Prop where
  pos : 0 < rad n R
  small : rad n R ≤ 1 / 10
  square : rad n R ^ 2 ≤ δ
  dpos : 0 < δ
  dsmall : δ ≤ 1 / 100
  kd : (k : ℝ) * δ = 1 / 100

lemma parameters [NeZero n] (hk : 1 ≤ k) (hR : 1 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * k)) : Bounds n k R (1 / (100 * k)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have ht := Ker.th_pos (n := n)
  have hp : 0 < rad n R := mul_pos hR0 ht
  have hrk : rad n R * k ≤ 1 / 10 := by
    have := mul_le_mul_of_nonneg_right hr hk0.le
    have e : 1 / (10 * (k : ℝ)) * k = 1 / 10 := by field_simp
    rw [e] at this
    exact this
  have hr1 : rad n R ≤ 1 / 10 := by nlinarith
  refine ⟨hp, hr1, ?_, by positivity, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul hrk hr1 hp.le (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · field_simp

lemma projection [NeZero n] (h : Bounds n k R δ) (c : Ce k n)
    (x : Sp k) (i : Fin k) (a : ℤ) :
    dt (c i + (a : ZMod n)) (x.1 i) =
      2 * (alpha c R x i * Real.cos (a * th n)) / rad n R ^ 2 -
        beta c R x i * sine n R a := by
  have hr := h.pos.ne'
  rw [dt_apply, Ker.cos_add', Ker.sin_add', Real.cos_add, Real.sin_add]
  unfold alpha beta sine
  field_simp
  ring

lemma expansion [NeZero n] (h : Bounds n k R δ) (c : Ce k n)
    (x : Sp k) (a : Fin k → ℤ) :
    TT (fun i => c i + (a i : ZMod n)) x =
      (∑ i, alpha c R x i * chord n R (a i)) +
      (∑ i, beta c R x i * sine n R (a i)) + TT c x := by
  have hr := h.pos.ne'
  have diff (i : Fin k) :
      alpha c R x i * chord n R (a i) + beta c R x i * sine n R (a i) =
        dt (c i) (x.1 i) - dt (c i + (a i : ZMod n)) (x.1 i) := by
    rw [projection h, dt_apply]
    unfold alpha chord
    field_simp
    <;> ring
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => diff i),
    Finset.sum_sub_distrib, TT_apply, TT_apply]
  ring

lemma frame_zero (h : Bounds n k R δ) (c : Ce k n) (x : Sp k)
    (h0 : TT c x = 0) (ha : ∀ i, alpha c R x i = 0) (hb : ∀ i, beta c R x i = 0) :
    x = 0 := by
  have hr := h.pos
  have hy : x.1 = 0 := by
    funext i
    have a := (mul_eq_zero.mp (ha i)).resolve_right
      (show rad n R ^ 2 / 2 ≠ 0 by positivity)
    have b := (mul_eq_zero.mp (neg_eq_zero.mp (hb i))).resolve_right hr.ne'
    have unit := Real.sin_sq_add_cos_sq (ang (c i))
    funext j
    fin_cases j
    · change x.1 i 0 = 0
      linear_combination Real.cos (ang (c i)) * a - Real.sin (ang (c i)) * b -
        x.1 i 0 * unit
    · change x.1 i 1 = 0
      linear_combination Real.sin (ang (c i)) * a + Real.cos (ang (c i)) * b -
        x.1 i 1 * unit
  refine Prod.ext hy ?_
  rw [TT_apply, hy] at h0
  simpa using h0

/- Taylor estimates, with the actual angle z = ρX. -/
lemma sine_error (z : ℝ) : |Real.sin z - z| ≤ |z| ^ 3 / 6 := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz, abs_of_nonpos (sub_nonpos.mpr (Real.sin_le hz))]
    linarith [Real.sin_ge_sub_cube hz]
  · have h₁ := Real.sin_le (neg_nonneg.mpr hz)
    have h₂ := Real.sin_ge_sub_cube (neg_nonneg.mpr hz)
    rw [Real.sin_neg] at h₁ h₂
    rw [abs_of_nonpos hz, abs_of_nonneg (show 0 ≤ Real.sin z - z by linarith)]
    linarith

lemma chord_lower (z : ℝ) :
    |z| ^ 2 - |z| ^ 4 / 12 ≤ 2 * (1 - Real.cos z) := by
  have ht : 0 ≤ |z| / 2 := by positivity
  have hc := Real.cos_two_mul (|z| / 2)
  rw [show 2 * (|z| / 2) = |z| by ring, Real.cos_abs] at hc
  have he : 2 * (1 - Real.cos z) = 4 * Real.sin (|z| / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (|z| / 2)]
  rw [he]
  have h := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube ht) ht
  linear_combination 8 * h + 4 * sq_nonneg (Real.sin (|z| / 2) - |z| / 2)

lemma main_entry {z r σ : ℝ} (hr : 0 < r) (hr₂ : r ^ 2 ≤ δ)
    (hd : 0 < δ) (hd₁ : δ ≤ 1 / 100) (hs : |σ| = 1)
    (hz : |z - σ * r| ≤ δ * r) :
    |2 * (1 - Real.cos z) / r ^ 2 - 1| ≤ 209 / 100 * δ ∧
    |Real.sin z / r - σ| ≤ δ + 2 / 1000 := by
  have hs' : |σ * r| = r := by rw [abs_mul, hs, one_mul, abs_of_pos hr]
  have lo : (1 - δ) * r ≤ |z| := by
    have h := abs_add_le (z - σ * r) (-z)
    rw [show z - σ * r + -z = -(σ * r) by ring, abs_neg, hs', abs_neg] at h
    linarith
  have hi : |z| ≤ (1 + δ) * r := by
    have h := abs_add_le (z - σ * r) (σ * r)
    rw [sub_add_cancel, hs'] at h
    linarith
  have hi' : |z| ≤ 101 / 100 * r :=
    hi.trans (mul_le_mul_of_nonneg_right (by linarith) hr.le)
  have hd₂ := mul_le_mul_of_nonneg_right hd₁ hd.le
  have hr₃ := mul_le_mul_of_nonneg_right (hr₂.trans hd₁) hr.le
  constructor
  · rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add,
      le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor
    · have h₂ := pow_le_pow_left₀
        (mul_nonneg (show 0 ≤ 1 - δ by linarith) hr.le) lo 2
      have h₄ : |z| ^ 4 ≤ (101 / 100) ^ 4 * (δ * r ^ 2) := by
        refine (pow_le_pow_left₀ (abs_nonneg _) hi' 4).trans ?_
        rw [show (101 / 100 * r) ^ 4 = (101 / 100) ^ 4 * (r ^ 2 * r ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hr₂ (sq_nonneg _)) (by norm_num)
      nlinarith only [chord_lower z, h₂, h₄, sq_nonneg (δ * r),
        show 0 ≤ δ * r ^ 2 by positivity]
    · have h₂ := pow_le_pow_left₀ (abs_nonneg _) hi 2
      rw [sq_abs] at h₂
      nlinarith only [Real.one_sub_sq_div_two_le_cos (x := z), h₂,
        mul_le_mul_of_nonneg_right hd₂ (sq_nonneg r),
        show 0 ≤ δ * r ^ 2 by positivity]
  · rw [show Real.sin z / r - σ = (Real.sin z - z + (z - σ * r)) / r by
          field_simp <;> ring, abs_div, abs_of_pos hr, div_le_iff₀ hr]
    refine (abs_add_le _ _).trans ((add_le_add (sine_error z) hz).trans ?_)
    have h₃ := pow_le_pow_left₀ (abs_nonneg _) hi' 3
    nlinarith only [h₃, hr₃, hr]

lemma small_entry [NeZero n] (h : Bounds n k R δ) (a : ℤ) (ha : |(a : ℝ)| ≤ δ * R) :
    chord n R a ≤ δ ^ 2 ∧ |sine n R a| ≤ δ := by
  have ht := Ker.th_pos (n := n)
  have hr := h.pos
  have hz : |(a : ℝ) * th n| ≤ δ * rad n R := by
    rw [abs_mul, abs_of_pos ht, rad, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha ht.le
  constructor
  · unfold chord
    rw [div_le_iff₀ (by positivity), ← mul_pow]
    have hp := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at hp
    linarith [Real.one_sub_sq_div_two_le_cos (x := (a : ℝ) * th n)]
  · unfold sine
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
    exact Real.abs_sin_le_abs.trans hz

lemma chord_sq (n R : ℕ) (a : ℤ) : sine n R a ^ 2 ≤ chord n R a := by
  unfold chord sine
  rw [div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith [Real.sin_sq_add_cos_sq (a * th n), sq_nonneg (1 - Real.cos (a * th n))]

lemma chord_nonneg (n R : ℕ) (a : ℤ) : 0 ≤ chord n R a :=
  (sq_nonneg _).trans (chord_sq n R a)

/- A row with one distinguished entry. The sum in norms is the ℓ¹ error. -/
lemma dot_bound (u A : Fin k → ℝ) {M : ℝ} (hu : ∀ i, |u i| ≤ M) :
    |∑ i, u i * A i| ≤ M * ∑ i, |A i| := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _)

lemma row_bound (u A : Fin k → ℝ) (l : Fin k) (σ : ℝ) {M a b : ℝ}
    (hu : ∀ i, |u i| ≤ M) (hm : |A l - σ| ≤ a + b)
    (ho : ∀ i, i ≠ l → |A i| ≤ a) :
    |(∑ i, u i * A i) - u l * σ| ≤ M * (k * a + b) := by
  have hM := (abs_nonneg _).trans (hu l)
  have norms : (∑ i, |A i - (if i = l then σ else 0)|) ≤ k * a + b := by
    calc
      _ ≤ ∑ i : Fin k, (a + if i = l then b else 0) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : i = l
        · subst i
          simpa using hm
        · simpa [hi] using ho i hi
      _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
  have hb := (dot_bound u (fun i => A i - (if i = l then σ else 0)) hu).trans
    (mul_le_mul_of_nonneg_left norms hM)
  simpa [mul_sub, mul_ite, Finset.sum_sub_distrib] using hb

noncomputable def orient (b : Bool) : ℝ := if b then 1 else -1

lemma rows [NeZero n] (h : Bounds n k R δ) (e : Of k) (he : ∀ l b i, |(e l b i : ℝ)| ≤ δ * R)
    (u v : Fin k → ℝ) {U V : ℝ} (hu : ∀ i, |u i| ≤ U) (hv : ∀ i, |v i| ≤ V)
    (l : Fin k) (b : Bool) :
    |(∑ i, u i * chord n R (place R e l b i)) - u l| ≤ U * (21 / 10 * δ) ∧
    |(∑ i, v i * sine n R (place R e l b i)) - v l * orient b| ≤ V * (12 / 1000) := by
  have hz : |(place R e l b l : ℝ) * th n - orient b * rad n R| ≤ δ * rad n R := by
    have eq : (place R e l b l : ℝ) * th n - orient b * rad n R =
        (e l b l : ℝ) * th n := by
      cases b <;> simp [place, orient, rad] <;> ring
    have ht := Ker.th_pos (n := n)
    rw [eq, abs_mul, abs_of_pos ht, rad, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (he l b l) ht.le
  obtain ⟨hK, hS⟩ := main_entry h.pos h.square h.dpos h.dsmall
    (show |orient b| = 1 by cases b <;> norm_num [orient]) hz
  have off (i : Fin k) (hi : i ≠ l) :
      chord n R (place R e l b i) ≤ δ ^ 2 ∧ |sine n R (place R e l b i)| ≤ δ :=
    small_entry h _ (by simpa [place, hi] using he l b i)
  constructor
  · have hm : |chord n R (place R e l b l) - 1| ≤ δ ^ 2 + 209 / 100 * δ :=
      hK.trans (le_add_of_nonneg_left (sq_nonneg _))
    have r := row_bound u (fun i => chord n R (place R e l b i)) l 1 hu hm
      (fun i hi => by rw [abs_of_nonneg (chord_nonneg _ _ _)]; exact (off i hi).1)
    have eq : (k : ℝ) * δ ^ 2 + 209 / 100 * δ = 21 / 10 * δ := by
      linear_combination δ * h.kd
    rwa [mul_one, eq] at r
  · have hm : |sine n R (place R e l b l) - orient b| ≤ δ + 2 / 1000 := hS
    have r := row_bound v (fun i => sine n R (place R e l b i)) l (orient b) hv hm
      (fun i hi => (off i hi).2)
    have eq : (k : ℝ) * δ + 2 / 1000 = 12 / 1000 := by linarith [h.kd]
    rwa [eq] at r

lemma deviations [NeZero n] (h : Bounds n k R δ) (hk : 1 ≤ k)
    (c : Ce k n) (e : Of k) (he : ∀ l b i, |(e l b i : ℝ)| ≤ δ * R) (x : Sp k)
    (hx : ∀ l b, TT (pt R c e l b) x = 0) (L : ℝ) (hc : TT c x = -L) :
    ∀ i, |alpha c R x i - L| ≤ 5 / 2 * δ * |L| ∧ |beta c R x i| ≤ 5 / 2 * δ * |L| := by
  let u := alpha c R x
  let v := beta c R x
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun i => max |u i - L| |v i|
  let μ := max |u m - L| |v m|
  have mu (i) : |u i - L| ≤ μ := (le_max_left _ _).trans (hm i)
  have mv (i) : |v i| ≤ μ := (le_max_right _ _).trans (hm i)
  have m0 := (abs_nonneg _).trans (mv m)
  have ma (i) : |u i| ≤ |L| + μ := by
    have a := abs_add_le (u i - L) L
    rw [sub_add_cancel] at a
    linarith [mu i]
  let ε := (|L| + μ) * (21 / 10 * δ) + μ * (12 / 1000)
  have row (b : Bool) : |u m - L + v m * orient b| ≤ ε := by
    obtain ⟨r₁, r₂⟩ := rows h e he u v ma mv m b
    have eq := expansion h c x (place R e m b)
    change TT (pt R c e m b) x =
      (∑ i, u i * chord n R (place R e m b i)) +
      (∑ i, v i * sine n R (place R e m b i)) + TT c x at eq
    rw [hx, hc] at eq
    dsimp only [ε]
    obtain ⟨a₁, a₂⟩ := abs_le.mp r₁
    obtain ⟨b₁, b₂⟩ := abs_le.mp r₂
    exact abs_le.mpr ⟨by linarith only [eq, a₂, b₂], by linarith only [eq, a₁, b₁]⟩
  have hμ : μ ≤ ε := by
    have p := row true
    have s := row false
    rw [show orient true = 1 from rfl, mul_one, abs_le] at p
    rw [show orient false = -1 from rfl, mul_neg_one, abs_le] at s
    apply max_le <;> rw [abs_le] <;> constructor <;> linarith only [p.1, p.2, s.1, s.2]
  have bound : μ ≤ 5 / 2 * δ * |L| := by
    dsimp only [ε] at hμ
    nlinarith only [hμ, mul_le_mul_of_nonneg_left h.dsmall m0,
      mul_nonneg h.dpos.le (abs_nonneg L)]
  exact fun i => ⟨(mu i).trans bound, (mv i).trans bound⟩

/- Adjoin the centre form to the 2k vanishing forms. -/
lemma generator [NeZero n] (h : Bounds n k R δ) (hk : 1 ≤ k)
    (c : Ce k n) (e : Of k) (he : ∀ l b i, |(e l b i : ℝ)| ≤ δ * R) :
    ∃ w : Sp k, TT c w = -1 ∧ (∀ l b, TT (pt R c e l b) w = 0) ∧
      (∀ x : Sp k, (∀ l b, TT (pt R c e l b) x = 0) → ∃ r : ℝ, x = r • w) ∧
      LinearIndependent ℝ (fun p : Fin k × Bool => TT (pt R c e p.1 p.2)) := by
  let Φ : Sp k →ₗ[ℝ] ℝ × (Fin k × Bool → ℝ) :=
    (TT c).prod (LinearMap.pi fun p : Fin k × Bool => TT (pt R c e p.1 p.2))
  have inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : TT c x = 0 := congrArg Prod.fst hx
    have hx' : ∀ l b, TT (pt R c e l b) x = 0 :=
      fun l b => congrFun (congrArg Prod.snd hx) (l, b)
    have hz := deviations h hk c e he x hx' 0 (by rw [h0, neg_zero])
    simp only [sub_zero, abs_zero, mul_zero] at hz
    refine frame_zero h c x h0 (fun i => ?_) (fun i => ?_)
    · exact abs_eq_zero.mp (le_antisymm (hz i).1 (abs_nonneg _))
    · exact abs_eq_zero.mp (le_antisymm (hz i).2 (abs_nonneg _))
  have dim : finrank ℝ (Sp k) = finrank ℝ (ℝ × (Fin k × Bool → ℝ)) := by
    have ds : finrank ℝ (Sp k) = 2 * k + 1 := by
      rw [finrank_prod, finrank_self, finrank_pi_fintype]
      simp [mul_comm]
    rw [ds, finrank_prod, finrank_self, finrank_pi, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    ring
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
  obtain ⟨w, hw⟩ := sur (-1, 0)
  refine ⟨w, congrArg Prod.fst hw, fun l b => congrFun (congrArg Prod.snd hw) (l, b), ?_, ?_⟩
  · intro x hx
    refine ⟨-TT c x, inj ?_⟩
    rw [map_smul, hw]
    refine Prod.ext ?_ (funext fun p => ?_)
    · change TT c x = -TT c x * (-1)
      ring
    · change TT (pt R c e p.1 p.2) x = -TT c x * 0
      rw [hx, mul_zero]
  · rw [Fintype.linearIndependent_iff]
    intro g hg p
    obtain ⟨x, hx⟩ := sur (0, Pi.single p 1)
    have hp : ∀ p' : Fin k × Bool, TT (pt R c e p'.1 p'.2) x = (Pi.single p 1 : Fin k × Bool → ℝ) p' :=
      fun p' => congrFun (congrArg Prod.snd hx) p'
    have he' := congrArg (fun f => f x) hg
    simpa [LinearMap.sum_apply, hp, Pi.single_apply] using he'

/- The total chord sum controls the value at every offset. -/
lemma total_error [NeZero n] (h : Bounds n k R δ) (c : Ce k n) (w : Sp k)
    (hc : TT c w = -1)
    (near : ∀ i, |alpha c R w i - 1| ≤ 5 / 2 * δ ∧ |beta c R w i| ≤ 5 / 2 * δ)
    (a : Fin k → ℤ) :
    |TT (fun i => c i + (a i : ZMod n)) w + 1 - ∑ i, chord n R (a i)| ≤
      (1 + 2 * ∑ i, chord n R (a i)) / 40 := by
  let D := ∑ i, chord n R (a i)
  have d0 : 0 ≤ D := Finset.sum_nonneg fun i _ => chord_nonneg _ _ _
  have absK : (∑ i, |chord n R (a i)|) = D :=
    Finset.sum_congr rfl fun i _ => abs_of_nonneg (chord_nonneg _ _ _)
  have absS : (∑ i, |sine n R (a i)|) ≤ k + D := by
    calc
      _ ≤ ∑ i, (1 + chord n R (a i)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hs : |sine n R (a i)| ^ 2 ≤ chord n R (a i) := by
          rw [sq_abs]
          exact chord_sq _ _ _
        linarith only [hs, sq_nonneg (|sine n R (a i)| - 1), chord_nonneg n R (a i)]
      _ = _ := by simp [Finset.sum_add_distrib, D]
  have r₁ := dot_bound (fun i => alpha c R w i - 1) (fun i => chord n R (a i))
    (fun i => (near i).1)
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, absK] at r₁
  have r₂ := dot_bound (beta c R w) (fun i => sine n R (a i)) (fun i => (near i).2)
  have hδ := h.dpos
  have hb := r₂.trans (mul_le_mul_of_nonneg_left absS (by positivity))
  have ht : 5 / 2 * δ * D + 5 / 2 * δ * (k + D) ≤ (1 + 2 * D) / 40 := by
    nlinarith only [h.kd, mul_le_mul_of_nonneg_right h.dsmall d0]
  rw [expansion h, hc]
  refine le_trans ?_ ht
  have ha := abs_le.mp r₁
  have hb' := abs_le.mp hb
  change |(∑ i, alpha c R w i * chord n R (a i)) + (∑ i, beta c R w i * sine n R (a i)) +
    -1 + 1 - D| ≤ _
  exact abs_le.mpr ⟨by linarith only [ha.1, hb'.1], by linarith only [ha.2, hb'.2]⟩

lemma exterior [NeZero n] (h : Bounds n k R δ) (a : ℤ)
    (ha : 3 / 2 * (R : ℝ) ≤ |(a : ℝ)|) (hb : 2 * |a| ≤ n) : 2 < chord n R a := by
  have ht := Ker.th_pos (n := n)
  have hr := h.pos
  have hb' : 2 * |(a : ℝ)| ≤ n := by exact_mod_cast hb
  have lo : 3 / 2 * rad n R ≤ |(a : ℝ) * th n| := by
    rw [abs_mul, abs_of_pos ht]
    unfold rad
    linarith [mul_le_mul_of_nonneg_right ha ht.le]
  have hi : |(a : ℝ) * th n| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos ht]
    linarith [mul_le_mul_of_nonneg_right hb' ht.le, Ker.n_th (n := n)]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hi lo
  rw [Real.cos_abs] at hc
  have hp := chord_lower (3 / 2 * rad n R)
  rw [abs_of_pos (by positivity)] at hp
  have hr₄ := mul_le_mul_of_nonneg_right (h.square.trans h.dsmall) (sq_nonneg (rad n R))
  unfold chord
  rw [lt_div_iff₀ (by positivity)]
  nlinarith only [hp, hc, hr₄, pow_pos hr 2]

lemma inside_projection [NeZero n] (h : Bounds n k R δ) (c : Ce k n)
    (w : Sp k) (i : Fin k)
    (near : |alpha c R w i - 1| ≤ 5 / 2 * δ ∧ |beta c R w i| ≤ 5 / 2 * δ)
    (a : ℤ) (ha : |(a : ℝ)| ≤ 3 / 2 * R) :
    1 < dt (c i + (a : ZMod n)) (w.1 i) := by
  have ht := Ker.th_pos (n := n)
  have hr := h.pos
  have hz : |(a : ℝ) * th n| ≤ 3 / 2 * rad n R := by
    rw [abs_mul, abs_of_pos ht]
    unfold rad
    linarith [mul_le_mul_of_nonneg_right ha ht.le]
  have hz' : |(a : ℝ) * th n| ≤ 3 / 20 := by linarith [h.small]
  have hc : 9 / 10 ≤ Real.cos (a * th n) := by
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hz' 2
    rw [sq_abs] at h₂
    linarith [Real.one_sub_sq_div_two_le_cos (x := (a : ℝ) * th n)]
  have hs : |sine n R a| ≤ 3 / 2 := by
    unfold sine
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
    exact Real.abs_sin_le_abs.trans hz
  have hu : 39 / 40 ≤ alpha c R w i := by linarith [(abs_le.mp near.1).1, h.dsmall]
  have hv : |beta c R w i| ≤ 1 / 40 := by linarith [near.2, h.dsmall]
  have main : 2 < 2 * (alpha c R w i * Real.cos (a * th n)) / rad n R ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [mul_le_mul hu hc (by norm_num) (by linarith), h.square, h.dsmall]
  have err : |beta c R w i * sine n R a| ≤ 1 / 40 * (3 / 2) := by
    rw [abs_mul]
    exact mul_le_mul hv hs (abs_nonneg _) (by norm_num)
  rw [projection h]
  linarith [(abs_le.mp err).2]

/-- **Lemma 5.1, for each integer `R ≥ 1`.** -/
theorem box_lemma_paper [NeZero n] (hk : 1 ≤ k) (hR : 1 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * k)) (c : Ce k n) (e : Of k)
    (he : ∀ l b i, |(e l b i : ℝ)| ≤ 1 / (100 * k) * R) :
    LinearIndependent ℝ (fun p : Fin k × Bool => TT (pt R c e p.1 p.2)) ∧
    ∃ w : Sp k, TT c w = -1 ∧ (∀ l b, TT (pt R c e l b) w = 0) ∧
      (∀ x : Sp k, (∀ l b, TT (pt R c e l b) x = 0) → ∃ r : ℝ, x = r • w) ∧
      (∀ x : Sp k, (∀ l b, TT (pt R c e l b) x = 0) → TT c x < 0 → ∃ r : ℝ, 0 < r ∧ x = r • w) ∧
      (∀ t : Ce k n, ¬ InBox R c t → 0 < TT t w) ∧
      (∀ t : Ce k n, InBox R c t → ∀ i, 0 < dt (t i) (w.1 i)) ∧
      (∀ a : Fin k → ℤ, (∀ i, |(a i : ℝ)| ≤ 1 / (100 * k) * R) → TT (fun i => c i + (a i : ZMod n)) w < 0) ∧
      0 < w.2 := by
  have h := parameters hk hR hr
  obtain ⟨w, hc, hw, ker, ind⟩ := generator h hk c e he
  have near := deviations h hk c e he w hw 1 hc
  simp only [abs_one, mul_one] at near
  have estimate := total_error h c w hc near
  have proj := fun i => inside_projection h c w i (near i)
  refine ⟨ind, w, hc, hw, ker, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hneg
    obtain ⟨r, rfl⟩ := ker x hx
    refine ⟨r, ?_, rfl⟩
    rw [map_smul, hc, smul_eq_mul] at hneg
    linarith
  · intro t ht
    let a : Fin k → ℤ := fun i => (t i - c i).valMinAbs
    have rep : t = fun i => c i + (a i : ZMod n) := by funext i; simp [a]
    obtain ⟨i, hout⟩ : ∃ i, 3 / 2 * (R : ℝ) ≤ |(a i : ℝ)| := by
      by_contra hno
      push Not at hno
      exact ht ⟨a, hno, fun i => congrFun rep i⟩
    have hπ : 2 * |a i| ≤ (n : ℤ) := by
      obtain ⟨hl, hr⟩ := ZMod.valMinAbs_mem_Ioc (t i - c i)
      dsimp only [a]
      rcases abs_choice (t i - c i).valMinAbs with eq | eq <;> rw [eq] <;> linarith
    have big : 2 < ∑ j, chord n R (a j) :=
      (exterior h (a i) hout hπ).trans_le
        (Finset.single_le_sum (f := fun j => chord n R (a j))
          (fun _ _ => chord_nonneg _ _ _) (Finset.mem_univ i))
    have low := (abs_le.mp (estimate a)).1
    rw [← rep] at low
    linarith
  · rintro t ⟨a, ha, ht⟩ i
    rw [ht i]
    exact lt_trans zero_lt_one (proj i (a i) (ha i).le)
  · intro a ha
    have hd : (∑ i, chord n R (a i)) ≤ k * (1 / (100 * (k : ℝ))) ^ 2 := by
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        (small_entry h (a i) (ha i)).1
      rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have eq : (k : ℝ) * (1 / (100 * (k : ℝ))) ^ 2 = 1 / (100 * (k : ℝ)) / 100 := by
      linear_combination (1 / (100 * (k : ℝ))) * h.kd
    rw [eq] at hd
    have small : (∑ i, chord n R (a i)) < 1 / 2 := by linarith [h.dsmall]
    linarith [(abs_le.mp (estimate a)).2]
  · have here (i : Fin k) : 1 < dt (c i) (w.1 i) := by
      have hi := proj i 0 (by rw [Int.cast_zero, abs_zero]; positivity)
      simpa using hi
    let j : Fin k := ⟨0, hk⟩
    have high : 1 < ∑ i, dt (c i) (w.1 i) :=
      (here j).trans_le (Finset.single_le_sum (f := fun i => dt (c i) (w.1 i))
        (fun i _ => by linarith [here i]) (Finset.mem_univ j))
    rw [TT_apply] at hc
    linarith

/-- **Lemma 5.1 in the form that the count uses.** -/
theorem box_even_short {k n : ℕ} [NeZero n] (hk : 1 ≤ k) (q : ℕ) (hq : 1 ≤ q) (hqn : 6300 * k ^ 2 * q ≤ n) (c : Ce k n) (e : Of k) (he : Small q e) :
    ∃ w : Sp k, InBx q c w ∧ (∀ l b, TT (pc q c e l b) w = 0) ∧ (∀ x : Sp k, (∀ l b, TT (pc q c e l b) x = 0) → ∃ r : ℝ, x = r • w) ∧
      (∀ t : Ce k n, Bx q c t → ∀ i, 0 < dt (t i) (w.1 i)) ∧ ∀ a : Fin k → ℤ, (∀ i, |a i| ≤ q) → TT (fun i => c i + (a i : ZMod n)) w < 0 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have ht := Ker.th_pos (n := n)
  have hR : 1 ≤ 100 * k * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have cR : ((100 * k * q : ℕ) : ℝ) = 100 * k * q := by push_cast; ring
  have hq' : 1 / (100 * (k : ℝ)) * ((100 * k * q : ℕ) : ℝ) = q := by rw [cR]; field_simp
  have hr : ((100 * k * q : ℕ) : ℝ) * th n ≤ 1 / (10 * k) := by
    have hsize : (6300 : ℝ) * k ^ 2 * q ≤ n := by exact_mod_cast hqn
    have hprod := mul_le_mul_of_nonneg_right hsize ht.le
    rw [Ker.n_th] at hprod
    rw [cR, le_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_d2]
  have hpt : ∀ l b, pt (100 * k * q) c e l b = pc q c e l b := by
    intro l b
    funext i
    simp only [pt, place, pc]
    push_cast
    rfl
  obtain ⟨_, w, hc, hw, ker, _, out, pos, neg, high⟩ := box_lemma_paper hk hR hr c e
    (fun l b i => by rw [hq']; exact_mod_cast he l b i)
  simp only [hpt] at hw ker
  have box : ∀ t, InBox (100 * k * q) c t ↔ Bx q c t := by
    intro t
    refine exists_congr fun a => and_congr (forall_congr' fun i => ?_) Iff.rfl
    rw [cR, show (3 : ℝ) / 2 * (100 * k * q) = ((150 * k * q : ℤ) : ℝ) by push_cast; ring]
    exact_mod_cast Iff.rfl
  refine ⟨w, ⟨hc, high, fun t htw => ?_, fun x hx => ker x fun l b => hx _ (hw l b)⟩, hw, ker, fun t htb => pos t ((box t).mpr htb), fun a ha => neg a fun i => by rw [hq']; exact_mod_cast ha i⟩
  by_contra hno
  exact absurd (out t fun hb => hno ((box t).mp hb)) (not_lt.mpr htw)

example : type_of% @PT4.Dim.box_even := @box_even_short

end Short.Box
