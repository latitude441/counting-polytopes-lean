/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Caps.Kernel

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Lemma 3.1 of "Projective uniqueness and the number of convex polytopes": holes and rims of the caps

=== HAND PROOF
Printed: Lemma 3.1. Let w be one of the caps D, D', X, X' with the centre (i, j). The form T of a cell is negative at w exactly for the cells of the hole, zero exactly for the cells of the rim, and positive at all other cells, as in the printed table. The common kernel of the forms of the rim is the line of w.

1. Signs. By a rotation the centre is (0, 0). The caps D' and X' come from D and X by the interchange of the two factors. Put B(s) = 1 - cos(s θ). The function A increases strictly with the distance of s from 1/2, and its first two values are 0 and ϱ. The function B increases strictly with the distance of s from 0, and its first three values are 0, p and p + q. With these functions
  T_(a,b)(D) = p A(a) + ϱ (B(b) - p),   T_(a,b)(X) = p B(a) + q B(b) - p (p + q).
For b = 0 the value for D is zero when A(a) = ϱ, and the value for X is zero when B(a) = p + q. For b = 1 or b = -1 the values are zero when A(a) = 0 and when B(a) = p. For all other b we have B(b) ≥ p + q and q > p > 0, so the values are positive. This gives the table.

2. Kernel. Let a vector (y, z, h) be zero at all forms of the rim. The rim contains the four corners of a rectangle over b = 1 and b = -1. The differences of the four equations along the two directions of the rectangle show that y is parallel to the first component of the cap and z to the second. One equation at a corner and one equation at b = 0 are left. They have the same coefficient at h and different coefficients at the length of z. So the solutions are the multiples of the cap.

=== STATEMENTS
* holes_short : the printed Lemma 3.1 for n ≥ 7: the three signs, and "all forms of the rim are zero at x if and only if x is a multiple of the cap". `InHole` and `InBd` are the two columns of the printed table, and `cap k c` is the cap of the kind k with the centre c, as a vector (y, z, h) in ℝ⁵.
Differences: the library has a fifth kind `O` of caps, which the lemma does not concern; the hypothesis `k ≠ .O` excludes it. The paper has n ≥ 55 and n prime to 3; here n ≥ 7 is enough.
-/

open Module

namespace Short.Cap
open PT4.Cap PT4.Cap.Ker PT4.Cap.Level

section
variable {n : ℕ} [NeZero n]

/-- `B(s) = 1 - cos(s θ)` -/
noncomputable def B {n : ℕ} (k : ZMod n) : ℝ := 1 - Real.cos (ang k)

omit [NeZero n] in
theorem B_eq (k : ZMod n) : B k = M k + p n := by simp only [B, M, p]; ring

/-- the initial levels `0, p, p + q` of `B`, by circular distance from `0` -/
theorem B_levels (hn : 7 ≤ n) (k : ZMod n) : (k = 0 ∧ B k = 0) ∨ ((k = 1 ∨ k = -1) ∧ B k = p n) ∨ ((k = 2 ∨ k = -2) ∧ B k = p n + q n) ∨
    ((¬ (k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2)) ∧ p n + q n < B k) := by
  rw [B_eq]
  obtain ⟨m0, m1, m2, m3⟩ := level_M hn k
  by_cases a0 : k = 0
  · exact .inl ⟨a0, by rw [m0 a0]; ring⟩
  by_cases a1 : k = 1 ∨ k = -1
  · exact .inr (.inl ⟨a1, by rw [m1 a1]; ring⟩)
  by_cases a2 : k = 2 ∨ k = -2
  · exact .inr (.inr (.inl ⟨a2, by rw [m2 a2]; ring⟩))
  · have a : ¬ (k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2) := by tauto
    exact .inr (.inr (.inr ⟨a, by linarith [m3 a]⟩))

/-- the initial levels `0, ϱ` of `A`, by circular distance from `1/2` -/
theorem A_levels (hn : 7 ≤ n) (k : ZMod n) : ((k = 0 ∨ k = 1) ∧ A k = 0) ∨ ((k = -1 ∨ k = 2) ∧ A k = Q n) ∨
    ((¬ (k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2)) ∧ Q n < A k) := by
  obtain ⟨m1, m2, m3⟩ := level_A hn k
  by_cases a1 : k = 0 ∨ k = 1
  · exact .inl ⟨a1, m1 a1⟩
  by_cases a2 : k = -1 ∨ k = 2
  · exact .inr (.inl ⟨a2, m2 a2⟩)
  · have a : ¬ (k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2) := by tauto
    exact .inr (.inr ⟨a, m3 a⟩)

/-- signs of `p A(a) + ϱ (B(b) - p)` from the thresholds in `a` at `b = 0, ±1` -/
theorem sign_D (hn : 7 ≤ n) (a b : ZMod n) :
    (b = 0 ∧ (a = 0 ∨ a = 1) → p n * A a + Q n * (B b - p n) < 0) ∧
    ((b = 0 ∧ (a = -1 ∨ a = 2)) ∨ ((b = 1 ∨ b = -1) ∧ (a = 0 ∨ a = 1)) → p n * A a + Q n * (B b - p n) = 0) ∧
    (¬ (b = 0 ∧ (a = 0 ∨ a = 1)) → ¬ ((b = 0 ∧ (a = -1 ∨ a = 2)) ∨ ((b = 1 ∨ b = -1) ∧ (a = 0 ∨ a = 1))) → 0 < p n * A a + Q n * (B b - p n)) := by
  obtain ⟨hp, hq, hQ, _, _⟩ := level_pos hn
  have n1 : (1 : ZMod n) ≠ 0 := by simpa using fun h => absurd (Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 n).1 (by simpa using h))) (by omega)
  have b1 : ∀ {b : ZMod n}, b = 1 ∨ b = -1 → b ≠ 0 := by
    rintro b (rfl | rfl)
    · exact n1
    · exact neg_ne_zero.2 n1
  have a0 : 0 ≤ A a := by rcases A_levels hn a with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> linarith
  have az : A a = 0 → a = 0 ∨ a = 1 := by rcases A_levels hn a with ⟨h, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> intro h' <;> first | exact h | (exfalso; linarith)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨rfl, h⟩
    have e : A a = 0 := (level_A hn a).1 h
    have e' : B (0 : ZMod n) = 0 := by simp [B, ang]
    rw [e, e']; nlinarith
  · rintro (⟨rfl, h⟩ | ⟨h, h'⟩)
    · have e : A a = Q n := (level_A hn a).2.1 h
      have e' : B (0 : ZMod n) = 0 := by simp [B, ang]
      rw [e, e']; ring
    · have e : A a = 0 := (level_A hn a).1 h'
      have e' : B b = p n := by rw [B_eq, (level_M hn b).2.1 h]; ring
      rw [e, e']; ring
  · intro h1 h2
    rcases B_levels hn b with ⟨hb, e⟩ | ⟨hb, e⟩ | ⟨hb, e⟩ | ⟨hb, e⟩
    · -- threshold `A(a) = ϱ`
      have : Q n < A a := by
        rcases A_levels hn a with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd ⟨hb, h⟩ h1
        · exact absurd (.inl ⟨hb, h⟩) h2
        · exact h
      rw [e]; nlinarith
    · -- threshold `A(a) = 0`
      have : 0 < A a := lt_of_le_of_ne a0 fun h => h2 (.inr ⟨hb, az h.symm⟩)
      rw [e]; nlinarith
    · rw [e]; nlinarith [mul_nonneg hp.le a0, mul_pos hQ (hp.trans hq)]
    · nlinarith [mul_nonneg hp.le a0, mul_pos hQ (hp.trans hq), mul_pos hQ (sub_pos.2 e)]

/-- signs of `p B(a) + q B(b) - p (p + q)` from the thresholds in `a` at `b = 0, ±1` -/
theorem sign_X (hn : 7 ≤ n) (a b : ZMod n) :
    ((b = 0 ∧ (a = 0 ∨ a = 1 ∨ a = -1)) ∨ ((b = 1 ∨ b = -1) ∧ a = 0) → p n * B a + q n * B b - p n * (p n + q n) < 0) ∧
    ((b = 0 ∧ (a = 2 ∨ a = -2)) ∨ ((b = 1 ∨ b = -1) ∧ (a = 1 ∨ a = -1)) → p n * B a + q n * B b - p n * (p n + q n) = 0) ∧
    (¬ ((b = 0 ∧ (a = 0 ∨ a = 1 ∨ a = -1)) ∨ ((b = 1 ∨ b = -1) ∧ a = 0)) → ¬ ((b = 0 ∧ (a = 2 ∨ a = -2)) ∨ ((b = 1 ∨ b = -1) ∧ (a = 1 ∨ a = -1))) →
      0 < p n * B a + q n * B b - p n * (p n + q n)) := by
  obtain ⟨hp, hq, _, _, _⟩ := level_pos hn
  have hq0 : 0 < q n := hp.trans hq
  have e0 : B (0 : ZMod n) = 0 := by simp [B, ang]
  have e1 : ∀ {b : ZMod n}, b = 1 ∨ b = -1 → B b = p n := fun h => by rw [B_eq, (level_M hn _).2.1 h]; ring
  have e2 : ∀ {b : ZMod n}, b = 2 ∨ b = -2 → B b = p n + q n := fun h => by rw [B_eq, (level_M hn _).2.2.1 h]; ring
  have a0 : 0 ≤ B a := by rcases B_levels hn a with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨rfl, rfl | h⟩ | ⟨h, rfl⟩)
    · rw [e0]; nlinarith
    · rw [e0, e1 h]; nlinarith
    · rw [e0, e1 h]; nlinarith
  · rintro (⟨rfl, h⟩ | ⟨h, h'⟩)
    · rw [e0, e2 h]; ring
    · rw [e1 h, e1 h']; ring
  · intro h1 h2
    rcases B_levels hn b with ⟨hb, e⟩ | ⟨hb, e⟩ | ⟨hb, e⟩ | ⟨hb, e⟩
    · -- threshold `B(a) = p + q`
      have : p n + q n < B a := by
        rcases B_levels hn a with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd (.inl ⟨hb, .inl h⟩) h1
        · exact absurd (.inl ⟨hb, .inr h⟩) h1
        · exact absurd (.inl ⟨hb, h⟩) h2
        · exact h
      rw [e]; nlinarith
    · -- threshold `B(a) = p`
      have : p n < B a := by
        rcases B_levels hn a with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact absurd (.inr ⟨hb, h⟩) h1
        · exact absurd (.inr ⟨hb, h⟩) h2
        · linarith
        · linarith
      rw [e]; nlinarith
    · rw [e]; nlinarith [mul_nonneg hp.le a0, mul_pos (add_pos hp hq0) (sub_pos.2 hq)]
    · nlinarith [mul_nonneg hp.le a0, mul_pos (add_pos hp hq0) (sub_pos.2 hq), mul_pos hq0 (sub_pos.2 e)]

/-- the rectangle over `b = ±1`, a corner and one more rim equation at `b = 0` -/
theorem rect {u v u' v' h α α' θ : ℝ} (s1 : Real.sin α ≠ 0) (s2 : Real.sin θ ≠ 0)
    (e1 : h - (u * Real.cos α + v * Real.sin α) - (u' * Real.cos θ + v' * Real.sin θ) = 0)
    (e2 : h - (u * Real.cos α - v * Real.sin α) - (u' * Real.cos θ + v' * Real.sin θ) = 0)
    (e3 : h - (u * Real.cos α + v * Real.sin α) - (u' * Real.cos θ - v' * Real.sin θ) = 0)
    (e4 : h - (u * Real.cos α' + v * Real.sin α') - u' = 0) :
    v = 0 ∧ v' = 0 ∧ u * (Real.cos α - Real.cos α') = u' * (1 - Real.cos θ) ∧ h = u * Real.cos α + u' * Real.cos θ := by
  have hv : v = 0 := (mul_eq_zero.1 (show v * Real.sin α = 0 by linarith)).resolve_right s1
  have hv' : v' = 0 := (mul_eq_zero.1 (show v' * Real.sin θ = 0 by linarith)).resolve_right s2
  rw [hv, hv'] at e1
  rw [hv] at e4
  exact ⟨hv, hv', by linarith, by linarith⟩

theorem last4 {u u' p R x y : ℝ} (hp : p ≠ 0) (e : u * R = u' * p) : u * x + u' * y = u / p * (p * x + R * y) := by
  rw [div_mul_eq_mul_div, eq_div_iff hp]; linear_combination (-y) * e

theorem pD {a0 a1 b0 : Prop} : (a0 ∧ b0 ∨ a1 ∧ b0) ↔ (b0 ∧ (a0 ∨ a1)) := by tauto
theorem rD {a0 a1 am a2 b0 b1 bm : Prop} : (am ∧ b0 ∨ a2 ∧ b0 ∨ a0 ∧ b1 ∨ a0 ∧ bm ∨ a1 ∧ b1 ∨ a1 ∧ bm) ↔ (b0 ∧ (am ∨ a2)) ∨ ((b1 ∨ bm) ∧ (a0 ∨ a1)) := by tauto
theorem pD' {a0 b0 b1 : Prop} : (a0 ∧ b0 ∨ a0 ∧ b1) ↔ (a0 ∧ (b0 ∨ b1)) := by tauto
theorem rD' {a0 a1 am b0 b1 bm b2 : Prop} : (a0 ∧ bm ∨ a0 ∧ b2 ∨ a1 ∧ b0 ∨ am ∧ b0 ∨ a1 ∧ b1 ∨ am ∧ b1) ↔ (a0 ∧ (bm ∨ b2)) ∨ ((a1 ∨ am) ∧ (b0 ∨ b1)) := by tauto
theorem pX {a0 a1 am b0 b1 bm : Prop} : (a0 ∧ b0 ∨ a1 ∧ b0 ∨ am ∧ b0 ∨ a0 ∧ b1 ∨ a0 ∧ bm) ↔ (b0 ∧ (a0 ∨ a1 ∨ am)) ∨ ((b1 ∨ bm) ∧ a0) := by tauto
theorem rX {a1 am a2 al b0 b1 bm : Prop} : (a2 ∧ b0 ∨ al ∧ b0 ∨ a1 ∧ b1 ∨ a1 ∧ bm ∨ am ∧ b1 ∨ am ∧ bm) ↔ (b0 ∧ (a2 ∨ al)) ∨ ((b1 ∨ bm) ∧ (a1 ∨ am)) := by tauto
theorem pX' {a0 a1 am b0 b1 bm : Prop} : (a0 ∧ b0 ∨ a1 ∧ b0 ∨ am ∧ b0 ∨ a0 ∧ b1 ∨ a0 ∧ bm) ↔ (a0 ∧ (b0 ∨ b1 ∨ bm)) ∨ ((a1 ∨ am) ∧ b0) := by tauto
theorem rX' {a0 a1 am b1 bm b2 bl : Prop} : (a0 ∧ b2 ∨ a0 ∧ bl ∨ a1 ∧ b1 ∨ a1 ∧ bm ∨ am ∧ b1 ∨ am ∧ bm) ↔ (a0 ∧ (b2 ∨ bl)) ∨ ((a1 ∨ am) ∧ (b1 ∨ bm)) := by tauto

/-- the common kernel of the forms of the rim is the line of the cap -/
theorem rim_kernel (hn : 7 ≤ n) (k : Kind) (hk : k ≠ .O) (c : Cl n) (x : E5) (h : ∀ e ∈ k.bd, T (shift c e) x = 0) : ∃ r : ℝ, x = r • cap k c := by
  obtain ⟨hp, hq, hQ, _, _⟩ := level_pos hn
  have s1 : Real.sin (th n) ≠ 0 := (sin_th (by omega)).ne'
  have s2 : Real.sin (th n / 2) ≠ 0 := (sin_th2 (by omega)).ne'
  have hpn := hp.ne'
  have rot := T_rot c
  cases k with
  | O => exact absurd rfl hk
  | D =>
    simp only [Kind.bd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    obtain ⟨h1, _, h3, h4, h5, _⟩ := h
    rw [rot _ x (ang c.1 + th n / 2) (-(3 * th n / 2)) (ang c.2) 0 (by push_cast; ring) (by push_cast; ring)] at h1
    rw [rot _ x (ang c.1 + th n / 2) (-(th n / 2)) (ang c.2) (th n) (by push_cast; ring) (by push_cast; ring)] at h3
    rw [rot _ x (ang c.1 + th n / 2) (-(th n / 2)) (ang c.2) (-(th n)) (by push_cast; ring) (by push_cast; ring)] at h4
    rw [rot _ x (ang c.1 + th n / 2) (th n / 2) (ang c.2) (th n) (by push_cast; ring) (by push_cast; ring)] at h5
    simp only [Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero] at h1 h3 h4 h5
    obtain ⟨a1, a2, a3, a4⟩ := rect (u := Real.cos (ang c.1 + th n / 2) * x 0 + Real.sin (ang c.1 + th n / 2) * x 1)
      (v := -(Real.cos (ang c.1 + th n / 2) * x 1 - Real.sin (ang c.1 + th n / 2) * x 0)) (u' := Real.cos (ang c.2) * x 2 + Real.sin (ang c.2) * x 3)
      (v' := Real.cos (ang c.2) * x 3 - Real.sin (ang c.2) * x 2) (h := x 4) (α' := 3 * th n / 2) s2 s1 (by linear_combination h3) (by linear_combination h5) (by linear_combination h4) (by linear_combination h1)
    refine ⟨(Real.cos (ang c.1 + th n / 2) * x 0 + Real.sin (ang c.1 + th n / 2) * x 1) / p n, ?_⟩
    refine fin x _ (ang c.1 + th n / 2) (ang c.2) _ (p n) (Q n) (by simp [cap, VE, UC]) (by simp [cap, VE, UC]) (by simp [cap, VE, UC]) (by simp [cap, VE, UC])
      (by field_simp) (neg_eq_zero.1 a1) (by rw [div_mul_eq_mul_div, eq_div_iff hpn]; exact a3.symm) a2 ?_
    have : cap .D c 4 = p n * Real.cos (th n / 2) + Q n * Real.cos (th n) := by simp [cap, VE, UC]
    have a3' : (Real.cos (ang c.1 + th n / 2) * x 0 + Real.sin (ang c.1 + th n / 2) * x 1) * Q n = (Real.cos (ang c.2) * x 2 + Real.sin (ang c.2) * x 3) * p n := a3
    rw [this, a4]; first | exact last4 hpn a3' | exact (last4 hpn a3').trans (by ring)
  | D' =>
    simp only [Kind.bd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    obtain ⟨h1, _, h3, h4, h5, _⟩ := h
    rw [rot _ x (ang c.1) 0 (ang c.2 + th n / 2) (-(3 * th n / 2)) (by push_cast; ring) (by push_cast; ring)] at h1
    rw [rot _ x (ang c.1) (th n) (ang c.2 + th n / 2) (-(th n / 2)) (by push_cast; ring) (by push_cast; ring)] at h3
    rw [rot _ x (ang c.1) (-(th n)) (ang c.2 + th n / 2) (-(th n / 2)) (by push_cast; ring) (by push_cast; ring)] at h4
    rw [rot _ x (ang c.1) (th n) (ang c.2 + th n / 2) (th n / 2) (by push_cast; ring) (by push_cast; ring)] at h5
    simp only [Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero] at h1 h3 h4 h5
    obtain ⟨a1, a2, a3, a4⟩ := rect (u := Real.cos (ang c.2 + th n / 2) * x 2 + Real.sin (ang c.2 + th n / 2) * x 3)
      (v := -(Real.cos (ang c.2 + th n / 2) * x 3 - Real.sin (ang c.2 + th n / 2) * x 2)) (u' := Real.cos (ang c.1) * x 0 + Real.sin (ang c.1) * x 1)
      (v' := Real.cos (ang c.1) * x 1 - Real.sin (ang c.1) * x 0) (h := x 4) (α' := 3 * th n / 2) s2 s1 (by linear_combination h3) (by linear_combination h5) (by linear_combination h4) (by linear_combination h1)
    refine ⟨(Real.cos (ang c.2 + th n / 2) * x 2 + Real.sin (ang c.2 + th n / 2) * x 3) / p n, ?_⟩
    refine fin x _ (ang c.1) (ang c.2 + th n / 2) _ (Q n) (p n) (by simp [cap, VC, UE]) (by simp [cap, VC, UE]) (by simp [cap, VC, UE]) (by simp [cap, VC, UE])
      (by rw [div_mul_eq_mul_div, eq_div_iff hpn]; exact a3.symm) a2 (by field_simp) (neg_eq_zero.1 a1) ?_
    have : cap .D' c 4 = Q n * Real.cos (th n) + p n * Real.cos (th n / 2) := by simp [cap, VC, UE]
    have a3' : (Real.cos (ang c.2 + th n / 2) * x 2 + Real.sin (ang c.2 + th n / 2) * x 3) * Q n = (Real.cos (ang c.1) * x 0 + Real.sin (ang c.1) * x 1) * p n := a3
    rw [this, a4]; first | exact last4 hpn a3' | exact (last4 hpn a3').trans (by ring)
  | X =>
    simp only [Kind.bd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    obtain ⟨h1, _, h3, h4, h5, _⟩ := h
    rw [rot _ x (ang c.1) (2 * th n) (ang c.2) 0 (by push_cast; ring) (by push_cast; ring)] at h1
    rw [rot _ x (ang c.1) (th n) (ang c.2) (th n) (by push_cast; ring) (by push_cast; ring)] at h3
    rw [rot _ x (ang c.1) (th n) (ang c.2) (-(th n)) (by push_cast; ring) (by push_cast; ring)] at h4
    rw [rot _ x (ang c.1) (-(th n)) (ang c.2) (th n) (by push_cast; ring) (by push_cast; ring)] at h5
    simp only [Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero] at h1 h3 h4 h5
    obtain ⟨a1, a2, a3, a4⟩ := rect (u := Real.cos (ang c.1) * x 0 + Real.sin (ang c.1) * x 1)
      (v := Real.cos (ang c.1) * x 1 - Real.sin (ang c.1) * x 0) (u' := Real.cos (ang c.2) * x 2 + Real.sin (ang c.2) * x 3)
      (v' := Real.cos (ang c.2) * x 3 - Real.sin (ang c.2) * x 2) (h := x 4) (α' := 2 * th n) s1 s1 (by linear_combination h3) (by linear_combination h5) (by linear_combination h4) (by linear_combination h1)
    refine ⟨(Real.cos (ang c.1) * x 0 + Real.sin (ang c.1) * x 1) / p n, ?_⟩
    refine fin x _ (ang c.1) (ang c.2) _ (p n) (q n) (by simp [cap, VC, UC]) (by simp [cap, VC, UC]) (by simp [cap, VC, UC]) (by simp [cap, VC, UC])
      (by field_simp) a1 (by rw [div_mul_eq_mul_div, eq_div_iff hpn]; exact a3.symm) a2 ?_
    have : cap .X c 4 = p n * Real.cos (th n) + q n * Real.cos (th n) := by simp [cap, VC, UC]
    have a3' : (Real.cos (ang c.1) * x 0 + Real.sin (ang c.1) * x 1) * q n = (Real.cos (ang c.2) * x 2 + Real.sin (ang c.2) * x 3) * p n := a3
    rw [this, a4]; first | exact last4 hpn a3' | exact (last4 hpn a3').trans (by ring)
  | X' =>
    simp only [Kind.bd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    obtain ⟨h1, _, h3, h4, h5, _⟩ := h
    rw [rot _ x (ang c.1) 0 (ang c.2) (2 * th n) (by push_cast; ring) (by push_cast; ring)] at h1
    rw [rot _ x (ang c.1) (th n) (ang c.2) (th n) (by push_cast; ring) (by push_cast; ring)] at h3
    rw [rot _ x (ang c.1) (th n) (ang c.2) (-(th n)) (by push_cast; ring) (by push_cast; ring)] at h4
    rw [rot _ x (ang c.1) (-(th n)) (ang c.2) (th n) (by push_cast; ring) (by push_cast; ring)] at h5
    simp only [Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero] at h1 h3 h4 h5
    obtain ⟨a1, a2, a3, a4⟩ := rect (u := Real.cos (ang c.2) * x 2 + Real.sin (ang c.2) * x 3)
      (v := Real.cos (ang c.2) * x 3 - Real.sin (ang c.2) * x 2) (u' := Real.cos (ang c.1) * x 0 + Real.sin (ang c.1) * x 1)
      (v' := Real.cos (ang c.1) * x 1 - Real.sin (ang c.1) * x 0) (h := x 4) (α' := 2 * th n) s1 s1 (by linear_combination h3) (by linear_combination h4) (by linear_combination h5) (by linear_combination h1)
    refine ⟨(Real.cos (ang c.2) * x 2 + Real.sin (ang c.2) * x 3) / p n, ?_⟩
    refine fin x _ (ang c.1) (ang c.2) _ (q n) (p n) (by simp [cap, VC, UC]) (by simp [cap, VC, UC]) (by simp [cap, VC, UC]) (by simp [cap, VC, UC])
      (by rw [div_mul_eq_mul_div, eq_div_iff hpn]; exact a3.symm) a2 (by field_simp) a1 ?_
    have : cap .X' c 4 = q n * Real.cos (th n) + p n * Real.cos (th n) := by simp [cap, VC, UC]
    have a3' : (Real.cos (ang c.2) * x 2 + Real.sin (ang c.2) * x 3) * q n = (Real.cos (ang c.1) * x 0 + Real.sin (ang c.1) * x 1) * p n := a3
    rw [this, a4]; first | exact last4 hpn a3' | exact (last4 hpn a3').trans (by ring)

/-- **Lemma 3.1: holes and rims of the caps.** -/
theorem holes_short (hn : 7 ≤ n) (k : Kind) (hk : k ≠ .O) (c : Cl n) :
    (∀ s : Cl n, (InHole k c s → T s (cap k c) < 0) ∧ (InBd k c s → T s (cap k c) = 0) ∧ (¬ InHole k c s → ¬ InBd k c s → 0 < T s (cap k c))) ∧
    ∀ x : E5, (∀ s : Cl n, InBd k c s → T s x = 0) ↔ ∃ r : ℝ, x = r • cap k c := by
  have sg : ∀ s : Cl n, (InHole k c s → T s (cap k c) < 0) ∧ (InBd k c s → T s (cap k c) = 0) ∧ (¬ InHole k c s → ¬ InBd k c s → 0 < T s (cap k c)) := by
    intro s
    obtain ⟨t1, t2, t3, t4, _⟩ := T_points s c.1
    obtain ⟨u1, u2, u3, u4, _⟩ := T_points s c.2
    have mb : ∀ a : ZMod n, M a = B a - p n := fun a => by rw [B_eq]; ring
    simp only [InHole, InBd, eq_shift]
    cases k with
    | O => exact absurd rfl hk
    | D =>
      have e : T s (cap .D c) = p n * A (s.1 - c.1) + Q n * (B (s.2 - c.2) - p n) := by simp only [cap, map_add, map_smul, smul_eq_mul, t1, u4, mb]
      have S := sign_D hn (s.1 - c.1) (s.2 - c.2)
      rw [e]
      simp only [Kind.hole, Kind.bd, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
      exact ⟨fun h => S.1 (pD.1 h), fun h => S.2.1 (rD.1 h), fun h1 h2 => S.2.2 (fun h => h1 (pD.2 h)) (fun h => h2 (rD.2 h))⟩
    | D' =>
      have e : T s (cap .D' c) = p n * A (s.2 - c.2) + Q n * (B (s.1 - c.1) - p n) := by simp only [cap, map_add, map_smul, smul_eq_mul, t2, u3, mb]; ring
      have S := sign_D hn (s.2 - c.2) (s.1 - c.1)
      rw [e]
      simp only [Kind.hole, Kind.bd, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
      exact ⟨fun h => S.1 (pD'.1 h), fun h => S.2.1 (rD'.1 h), fun h1 h2 => S.2.2 (fun h => h1 (pD'.2 h)) (fun h => h2 (rD'.2 h))⟩
    | X =>
      have e : T s (cap .X c) = p n * B (s.1 - c.1) + q n * B (s.2 - c.2) - p n * (p n + q n) := by simp only [cap, map_add, map_smul, smul_eq_mul, t2, u4, mb]; ring
      have S := sign_X hn (s.1 - c.1) (s.2 - c.2)
      rw [e]
      simp only [Kind.hole, Kind.bd, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
      exact ⟨fun h => S.1 (pX.1 h), fun h => S.2.1 (rX.1 h), fun h1 h2 => S.2.2 (fun h => h1 (pX.2 h)) (fun h => h2 (rX.2 h))⟩
    | X' =>
      have e : T s (cap .X' c) = p n * B (s.2 - c.2) + q n * B (s.1 - c.1) - p n * (p n + q n) := by simp only [cap, map_add, map_smul, smul_eq_mul, t2, u4, mb]; ring
      have S := sign_X hn (s.2 - c.2) (s.1 - c.1)
      rw [e]
      simp only [Kind.hole, Kind.bd, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
      exact ⟨fun h => S.1 (pX'.1 h), fun h => S.2.1 (rX'.1 h), fun h1 h2 => S.2.2 (fun h => h1 (pX'.2 h)) (fun h => h2 (rX'.2 h))⟩
  refine ⟨sg, fun x => ⟨fun h => rim_kernel hn k hk c x fun e he => h _ ⟨e, he, rfl⟩, ?_⟩⟩
  rintro ⟨r, rfl⟩ s hs
  rw [map_smul, (sg s).2.1 hs, smul_zero]
end

end Short.Cap
