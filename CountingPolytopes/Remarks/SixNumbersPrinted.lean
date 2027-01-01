/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.ShortProofs.SixNumbers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Lemma 9.7: the four numbers, the bound, and the decimals

=== HAND PROOF
The bound. Let `u ≥ 5/4` and `u = 5/4 + t`. The coefficients in `t` of `3u⁵-2u⁴-5u³+6u-2` and of `u⁶-u⁴-2u³+3u-1` are positive. So `q₁(u)(u-x) > 0` and `q₁(u)(x-1) < 0`, which is false for `1 < x < u`.
Decimals. The library has a zero `u*` of the polynomial with `40` known decimals, and at most one zero in the interval, because the polynomial increases on `[1, 1.22]` and is positive on
`[1.22, 1.25]`. So `u = u*`. With `q₁ x`, `q₁ P` and `q₁ (q₁ x) u Y` as polynomials in `u`, and `q₁(u) < 0`, each bound for `x`, `P`, `Y` is the sign of one polynomial at `u*`.

=== FIDELITY
Printed text (Lemma 9.7): "The numbers x,u,P,Y are the same in all realizations of T_21, and 1<u<5/4." and after it "The values are u=1.206892..., x=1.073790..., P=0.790858... and Y=0.333618...".
Lean: `lem_end21`: there are four numbers with these decimals (and `1 < u < 5/4`, and the four equations of Lemma 9.6) such that in each realization, in all coordinates of Lemma 9.2, the numbers are these.
`u_lt` is the printed argument for the bound: it uses only `1 < x < u` and the third equation of Lemma 9.6.
Reader verdicts:
- `CountingPolytopes.SixNumbersPrinted.lem_chain21`: SAME, Lemma 9.6, in the coordinates of Lemma 9.2: All four equations (9.2)-(9.5) with the printed P and Y; that such coordinates exist is a hypothesis here and comes from `CountingPolytopes.lem_chain21`.
- `CountingPolytopes.SixNumbersPrinted.u_lt`: SAME, Lemma 9.7, the bound u<5/4: This bound only, from 1<x<u and (9.4), as in the printed proof; the bound u>1 is immediate from the hypotheses.
- `CountingPolytopes.lem_chain21`: WEAKER, Lemma 9.5: All six inequalities, but only for one choice of coordinates. Missing: every choice; `SixNumbersPrinted.lem_end21` supplies it.
- `CountingPolytopes.lem_chain21`: WEAKER, Lemma 9.6: All four equations, but only for one choice of coordinates. Missing: every choice; `SixNumbersPrinted.lem_chain21` supplies it.
- `CountingPolytopes.lem_chain21`: WEAKER, Lemma 9.7: Gives 1<u<5/4 for one choice of coordinates. Missing: x, u, P, Y are the same in all realizations; `SixNumbersPrinted.lem_end21` supplies it.
- `CountingPolytopes.SixNumbersPrinted.decimals`: SAME, Section 9.4, decimals of u, x, P, Y: All four printed values, from 1<x<u and (9.2)-(9.5).
- `CountingPolytopes.lem_end21`: WEAKER, Lemma 9.7: Two realizations have coordinates with common x, u, P, Y. Missing: 1<u<5/4, and every choice of coordinates; `SixNumbersPrinted.lem_end21` supplies both.
- `CountingPolytopes.SixNumbersPrinted.lem_end21`: STRONGER, Lemma 9.7 with the decimals after it: One set of values for every realization and every choice of coordinates, 1<u<5/4, the decimals, and also C=u of Lemma 9.4; that coordinates exist comes from `CountingPolytopes.lem_chain21`.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/

open Module PT4 PT4.T21 PT4.T21.H PT4.T21.H Short.Table Short.Six

namespace CountingPolytopes.SixNumbersPrinted

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- the values of the variables -/
noncomputable abbrev at4 (x u P Y : ℝ) : ℕ → ℝ := rr x P Y u 0 0
/-- the number `L` of the proof of Lemma 9.5 -/
def LL (x u P Y : ℝ) : ℝ := x ^ 2 - x ^ 2 * u + x * u ^ 2 - x * P - u ^ 2 + P * Y + P
variable {x : Fin 21 → E5} {h : Fin 25 → Dual ℝ E5} {g : E5 ≃ₗ[ℝ] E5} {p : Numbers}

/-- the numbers of a realization, in the coordinates of Lemma 9.2: the open cell, `R0 = R1 = R2 = R3 = 0`, and `L ≠ 0` -/
theorem data (R : Realization T21 4 x h) (hg : Frame g x) (hs : Shape g x h p) : ∃ (g0 : E5 ≃ₗ[ℝ] E5) (c P Y : ℝ), c ≠ 0 ∧ (∀ y, g y = c • g0 y) ∧ P = p.x * p.u * (p.q - 1) ∧
    Y = (p.u - 1) / (1 - p.a) ∧ p.C = p.u ∧ Cell p.x P Y p.u ∧ Inv Cc.KN Cc.NZ (pl g0 (all x h)) (at4 p.x p.u P Y) 44 22 ∧ Geo (pl g0 (all x h)) ∧ LL p.x p.u P Y ≠ 0 := by
  obtain ⟨g0, c, hc, e, r⟩ := to_start R hg hs
  obtain ⟨P, y, K, M⟩ := mid r
  obtain ⟨h1, h2, -⟩ := numbers r M
  obtain ⟨cl, I⟩ := last M
  refine ⟨g0, c, P, y, hc, e, h1, h2, (lem_two21 R hg hs).1, cl, I, M.G, ?_⟩
  have := I.2 10 (by norm_num)
  simp [Cc.NZ, ev, rr] at this
  intro z; apply this; rw [LL] at z; linear_combination -z


/-- **Lemma 9.7, the bound**, by the printed argument: `1 < x < u` and the third equation of Lemma 9.6 give `u < 5/4`. -/
theorem u_lt {x u : ℝ} (h1 : 1 < x) (h2 : x < u) (e : (2 * u ^ 5 - 4 * u ^ 3 - 2 * u ^ 2 + 4 * u - 1) * x = -u ^ 6 + 2 * u ^ 5 + u ^ 4 - 2 * u ^ 3 - 2 * u ^ 2 + u) : u < 5 / 4 := by
  by_contra hu
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ u = 5 / 4 + t := ⟨u - 5 / 4, by linarith, by ring⟩
  set u := 5 / 4 + t with hut
  have p1 : 0 < 3 * u ^ 5 - 2 * u ^ 4 - 5 * u ^ 3 + 6 * u - 2 := by rw [hut]; ring_nf; positivity
  have p2 : 0 < u ^ 6 - u ^ 4 - 2 * u ^ 3 + 3 * u - 1 := by rw [hut]; ring_nf; positivity
  have u0 : 0 < u := by linarith
  have k1 : (2 * u ^ 5 - 4 * u ^ 3 - 2 * u ^ 2 + 4 * u - 1) * (u - x) = u * (3 * u ^ 5 - 2 * u ^ 4 - 5 * u ^ 3 + 6 * u - 2) := by linear_combination -e
  have k2 : (2 * u ^ 5 - 4 * u ^ 3 - 2 * u ^ 2 + 4 * u - 1) * (x - 1) = -(u ^ 6 - u ^ 4 - 2 * u ^ 3 + 3 * u - 1) := by linear_combination e
  have q : 0 < 2 * u ^ 5 - 4 * u ^ 3 - 2 * u ^ 2 + 4 * u - 1 := (pos_iff_pos_of_mul_pos (by rw [k1]; exact mul_pos u0 p1)).2 (by linarith)
  have := mul_pos q (by linarith : 0 < x - 1)
  linarith

/-- the four equations of Lemma 9.6 -/
structure Eqs (x u P Y : ℝ) : Prop where
  eP : P = x * u ^ 2 - u ^ 3 - x * u + x + u
  eY : x * u * Y = x * u * P - x ^ 2 + x * P - u * P + u ^ 2 - P
  ex : (2 * u ^ 5 - 4 * u ^ 3 - 2 * u ^ 2 + 4 * u - 1) * x = -u ^ 6 + 2 * u ^ 5 + u ^ 4 - 2 * u ^ 3 - 2 * u ^ 2 + u
  ew : 0 = 3 * u ^ 10 - 9 * u ^ 8 - 12 * u ^ 7 + 16 * u ^ 6 + 23 * u ^ 5 - 5 * u ^ 4 - 21 * u ^ 3 - u ^ 2 + 6 * u - 1

/-- the zero of the polynomial with its first 40 decimals -/
theorem root_unique {u : ℝ} (h1 : 1 < u) (h2 : u < 5 / 4) (e : 0 = 3 * u ^ 10 - 9 * u ^ 8 - 12 * u ^ 7 + 16 * u ^ 6 + 23 * u ^ 5 - 5 * u ^ 4 - 21 * u ^ 3 - u ^ 2 + 6 * u - 1) :
    (Md.A : ℝ) ≤ Md.S * u ∧ Md.S * u ≤ Md.B := by
  obtain ⟨u', a, b, z⟩ := Md.root
  have w' : El.w u' = 0 := by rw [← z]; simp [Md.w, ev, El.w]; ring
  have w0 : El.w u = 0 := by rw [El.w]; linarith
  have b1 : 1 < u' := by norm_num [Md.A, Md.S] at a; linarith
  have b2 : u' < 61 / 50 := by norm_num [Md.B, Md.S] at b; linarith
  have b3 : u < 61 / 50 := by
    by_contra k
    have := El.w_mid (not_lt.1 k) h2.le
    linarith
  have : u = u' := by
    rcases lt_trichotomy u u' with k | k | k
    · have := El.w_mono h1.le k b2.le; linarith
    · exact k
    · have := El.w_mono b1.le k b3.le; linarith
  rw [this]; exact ⟨a, b⟩

/-- **The decimals** of `u, x, P, Y`. -/
theorem decimals {x u P Y : ℝ} (h1 : 1 < x) (h2 : x < u) (q : Eqs x u P Y) : (1.206892 ≤ u ∧ u < 1.206893) ∧ (1.073790 ≤ x ∧ x < 1.073791) ∧ (0.790858 ≤ P ∧ P < 0.790859) ∧
    (0.333618 ≤ Y ∧ Y < 0.333619) := by
  have hu := u_lt h1 h2 q.ex
  obtain ⟨a, b⟩ := root_unique (by linarith) hu q.ew
  obtain ⟨hA, -, hS⟩ := Md.AB
  have k1 := ps_sound hA.le hS a b (p := H% ". -1073790 . 3295160 . -147580 . -2295160 . -1000000 . 147580 1000000") (by decide +kernel)
  have k2 := ps_sound hA.le hS a b (p := H% ". 1073791 . -3295164 . 147582 . 2295164 . 1000000 . -147582 -1000000") (by decide +kernel)
  have k3 := ps_sound hA.le hS a b (p := H% ". -790858 . 3163432 . -2581716 . -3163432 . 7000000 . 581716 . -4000000 . -3000000 3000000") (by decide +kernel)
  have k4 := ps_sound hA.le hS a b (p := H% ". 790859 . -3163436 . 2581718 . 3163436 . -7000000 . -581718 . 4000000 . 3000000 -3000000") (by decide +kernel)
  have k5 := ps_sound hA.le hS a b (p := H% ". 0 . 0 . 1333618 . -8001708 . 12668944 . 2002562 . -10670652 . -671506 . -662112 . -12663820 . 14998292 . 15665528 . -7332764 . -10000000 . 0 3000000") (by decide +kernel)
  have k6 := ps_sound hA.le hS a b (p := H% ". 0 . 0 . -1333619 . 8001714 . -12668952 . -2002571 . 10670666 . 671523 . 662096 . 12663810 . -14998286 . -15665524 . 7332762 . 10000000 . 0 -3000000") (by decide +kernel)
  have c1 : 1.206892 ≤ u ∧ u < 1.206893 := by norm_num [Md.A, Md.B, Md.S] at a b; constructor <;> norm_num <;> linarith
  have hq := El.q1_neg (by linarith : 1 < u) (by have := c1.2; norm_num at this ⊢; linarith)
  simp only [ev] at k1 k2 k3 k4 k5 k6
  push_cast at k1 k2 k3 k4 k5 k6
  have eP : (2 * u ^ 5 - 4 * u ^ 3 - 2 * u ^ 2 + 4 * u - 1) * P = (-u ^ 6 + 2 * u ^ 5 + u ^ 4 - 2 * u ^ 3 - 2 * u ^ 2 + u) * (u ^ 2 - u + 1) + (2 * u ^ 5 - 4 * u ^ 3 - 2 * u ^ 2 + 4 * u - 1) * (u - u ^ 3) := by
    rw [q.eP, ← q.ex]; ring
  have neg : ∀ {y c : ℝ}, 0 < (2 * u ^ 5 - 4 * u ^ 3 - 2 * u ^ 2 + 4 * u - 1) * (c - y) → c < y := fun {y c} k => by
    by_contra z; exact absurd k (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hq.le (by linarith)))
  have xl : 1.073790 < x := neg (by have := q.ex; norm_num; linarith)
  have xh : x < 1.073791 := by
    have := neg (y := -x) (c := -1.073791) (by have := q.ex; norm_num; linarith)
    linarith
  have Pl : 0.790858 < P := neg (by norm_num; linarith)
  have Ph : P < 0.790859 := by
    have := neg (y := -P) (c := -0.790859) (by norm_num; linarith)
    linarith
  have hN : 0 < (2 * u ^ 5 - 4 * u ^ 3 - 2 * u ^ 2 + 4 * u - 1) * (-u ^ 6 + 2 * u ^ 5 + u ^ 4 - 2 * u ^ 3 - 2 * u ^ 2 + u) * u := by
    rw [← q.ex]
    have : 0 < (2 * u ^ 5 - 4 * u ^ 3 - 2 * u ^ 2 + 4 * u - 1) ^ 2 * x * u := mul_pos (mul_pos (by rw [sq]; exact mul_pos_of_neg_of_neg hq hq) (by linarith)) (by linarith)
    linarith
  set Q1 := 2 * u ^ 5 - 4 * u ^ 3 - 2 * u ^ 2 + 4 * u - 1 with hQ1
  set N1 := -u ^ 6 + 2 * u ^ 5 + u ^ 4 - 2 * u ^ 3 - 2 * u ^ 2 + u with hN1
  have eY : Q1 * N1 * u * Y = N1 * u * (N1 * (u ^ 2 - u + 1) + Q1 * (u - u ^ 3)) - N1 ^ 2 + N1 * (N1 * (u ^ 2 - u + 1) + Q1 * (u - u ^ 3)) - u * Q1 * (N1 * (u ^ 2 - u + 1) + Q1 * (u - u ^ 3))
      + u ^ 2 * Q1 ^ 2 - Q1 * (N1 * (u ^ 2 - u + 1) + Q1 * (u - u ^ 3)) := by
    have ex' : Q1 * x = N1 := q.ex
    rw [← eP, ← ex']; linear_combination Q1 ^ 2 * q.eY
  have Yl : 0.333618 < Y := by
    have : 0 < Q1 * N1 * u * (Y - 0.333618) := by rw [mul_sub, eY, hQ1, hN1]; norm_num; linarith
    linarith [(pos_iff_pos_of_mul_pos this).1 hN]
  have Yh : Y < 0.333619 := by
    have : 0 < Q1 * N1 * u * (0.333619 - Y) := by rw [mul_sub, eY, hQ1, hN1]; norm_num; linarith
    linarith [(pos_iff_pos_of_mul_pos this).1 hN]
  exact ⟨c1, ⟨xl.le, xh⟩, ⟨Pl.le, Ph⟩, Yl.le, Yh⟩

/-- the equations of Lemma 9.6 in the coordinates of Lemma 9.2 -/
theorem lem_chain21 (R : Realization T21 4 x h) (hg : Frame g x) (hs : Shape g x h p) : Eqs p.x p.u (p.x * p.u * (p.q - 1)) ((p.u - 1) / (1 - p.a)) := by
  obtain ⟨g0, c, P, Y, hc, e, hP, hY, -, cl, I, G, hL⟩ := data R hg hs
  rw [← hP, ← hY]
  obtain ⟨a1, a2, a3, a4⟩ := El.rels cl (zer_sound G I Cc.z0) (zer_sound G I Cc.z1) (zer_sound G I Cc.z2) (zer_sound G I Cc.z3)
  exact ⟨a1, by linarith, a3, by linarith⟩

/-- **Lemma 9.7** and the values after it. There are numbers `x₀, u₀, P₀, Y₀` with `1 < u₀ < 5/4` and the printed decimals such that each realization of `𝒯₂₁`, in all coordinates of Lemma 9.2, has
`x = x₀`, `u = u₀` (and `C = u₀`), `P = xu(q-1) = P₀` and `Y = (u-1)/(1-a) = Y₀`. -/
theorem lem_end21 : ∃ x₀ u₀ P₀ Y₀ : ℝ, (1 < u₀ ∧ u₀ < 5 / 4) ∧ Eqs x₀ u₀ P₀ Y₀ ∧ ((1.206892 ≤ u₀ ∧ u₀ < 1.206893) ∧ (1.073790 ≤ x₀ ∧ x₀ < 1.073791) ∧ (0.790858 ≤ P₀ ∧ P₀ < 0.790859) ∧
    (0.333618 ≤ Y₀ ∧ Y₀ < 0.333619)) ∧ ∀ (x : Fin 21 → E5) (h : Fin 25 → Dual ℝ E5) (g : E5 ≃ₗ[ℝ] E5) (p : Numbers), Realization T21 4 x h → Frame g x → Shape g x h p →
      p.x = x₀ ∧ p.u = u₀ ∧ p.C = u₀ ∧ p.x * p.u * (p.q - 1) = P₀ ∧ (p.u - 1) / (1 - p.a) = Y₀ := by
  obtain ⟨x, h, R⟩ := T21_realization
  obtain ⟨⟨g, hg⟩, p, hp⟩ := lem_frame21 R
  have hs : Shape g x h p := (hp g hg p).2 rfl
  obtain ⟨g0, c, P, Y, hc, e, hP, hY, hC, cl, I, G, hL⟩ := data R hg hs
  have q := lem_chain21 R hg hs
  rw [← hP, ← hY] at q
  refine ⟨p.x, p.u, P, Y, ⟨by linarith [cl.x1, cl.xu], u_lt cl.x1 cl.xu q.ex⟩, q, decimals cl.x1 cl.xu q, fun x' h' g' p' R' hg' hs' => ?_⟩
  obtain ⟨g0', c', P', Y', hc', e', hP', hY', hC', cl', I', G', hL'⟩ := data R' hg' hs'
  rw [← hP', ← hY', hC']
  obtain ⟨a1, a2, a3, a4⟩ := El.one_state cl' cl (zer_sound G' I' Cc.z0) (zer_sound G' I' Cc.z1) (zer_sound G' I' Cc.z2) (zer_sound G' I' Cc.z3) (zer_sound G I Cc.z0) (zer_sound G I Cc.z1)
    (zer_sound G I Cc.z2) (zer_sound G I Cc.z3)
  exact ⟨a1, a4, a4, a2, a3⟩

end CountingPolytopes.SixNumbersPrinted

#print axioms CountingPolytopes.SixNumbersPrinted.u_lt
#print axioms CountingPolytopes.SixNumbersPrinted.decimals
#print axioms CountingPolytopes.SixNumbersPrinted.lem_chain21
#print axioms CountingPolytopes.SixNumbersPrinted.lem_end21
