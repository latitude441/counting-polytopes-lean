/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.ShortProofs.BoxCaps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Lemma 5.2 of "Projective uniqueness and the number of convex polytopes": caps in a box, odd dimension

=== HAND PROOF
Printed: Lemma 5.2. Let δ = 1. Let the points p_(m,±) = c ± R e_m + a_(m,±) be given, and let p' = c + a' with |a'_m| ≤ ηR for all m. There is exactly one ray of vectors w = (y; u; h) with T_(p,1)(w) = 0 for the 2k points p, T_(p',-1)(w) = 0 and T_(c,1)(w) < 0. These d forms are independent. Each cell (t, σ) with T_(t,σ)(w) ≤ 0 has t in Q(c). We have h > 0, and y is a positive multiple of the y in Lemma 5.1.
Here R ≥ 1 is an integer with Rθ ≤ 1/(10k), η = 1/(100k), and the entries of the vectors a_(m,±) have absolute value at most ηR.

1. We have T_(t,1)(y; u; h) = T_t(y; h - u) and T_(t,-1)(y; u; h) = T_t(y; h - u) + 2u. So the conditions at the 2k points and at c say that (y; h - u) is on the ray of Lemma 5.1. Scale w such that (y; h - u) is the vector w_0 of this ray with T_c(w_0) = -1.

2. The last condition is 2u = -T_(p')(w_0). By Lemma 5.1 (c) this number is positive. So w is determined, and there is exactly one ray.

3. A common zero of the d forms has (y; h - u) = s w_0 for a number s by Lemma 5.1, and then 2u = -s T_(p')(w_0). So it is s times w. If T_(c,1) is negative at it, then s > 0.

4. The d forms are independent. In a linear relation evaluate at the vector with y = 0, h - u = 0 and 2u = 1. The forms with the sign + are 0 there and the form of (p', -1) is 1. So the coefficient of the last form is 0. The other 2k forms are independent on the vectors with u = 0 by Lemma 5.1. So all coefficients are 0.

5. Let T_(t,σ)(w) ≤ 0. Since u > 0, T_t(w_0) ≤ T_(t,σ)(w) ≤ 0. By Lemma 5.1 (a), t is in Q(c).

6. The height is h = h(w_0) + u > 0 by Lemma 5.1 (d). The vector y is the y of w_0, and each vector of the ray of Lemma 5.1 is a positive multiple of w_0.

=== STATEMENTS
* box_odd_paper : the printed Lemma 5.2 for each k ≥ 1, each integer R ≥ 1 with Rθ ≤ 1/(10k), and all offsets of absolute value at most R/(100k). The conclusion says: the d = 2k + 1 forms are independent; there is a vector w with T_(c,+)(w) = -1 at which they are 0; each common zero is a multiple of w; each common zero with T_(c,+) < 0 is a positive multiple of w; each cell with a form ≤ 0 at w is over the box; 2u > 0; 2h > 0; and for each vector w0 of the ray of Lemma 5.1 the y of w is a positive multiple of the y of w0.
* ptO : the d signed cells. `none` is the cell (p', -) and `some (m, ±)` is the cell (p_(m,±), +).
* capRay, capRayO : the rays of Lemmas 5.1 and 5.2, as sets of vectors, for a given choice of the offsets. Lemmas 5.4 and 5.5 use them.
* capRay_props, capRayO_props : each of these sets is a ray {r w : r > 0}, and the properties of its vectors that Lemmas 5.4 and 5.5 use.
Differences from the paper.
1. Lean writes a vector (y; u; h) in the coordinates ((y; h - u), 2u). So `w.2` is 2u, and `2 * w.1.2 + w.2` is 2h. The sign + is `false`, and the sign - is `true`.
2. "Exactly one ray" is stated as: there is a vector w with the conditions, and each vector with the conditions is a positive multiple of w.
3. "The y in Lemma 5.1" is the y of any vector of the ray of Lemma 5.1 for the same points.
4. The fact u > 0 is in the printed proof and not in the printed statement. Lean states it also.
5. Lean allows k = 1. The paper has k ≥ 2.
-/

open Module

namespace Short.Box
open PT4.Dim PT4.Cap

variable {n k R : ℕ}

/-- the `d = 2k + 1` signed cells: the `2k` points `p_(m,±)` with the sign `+` (`false`), and `p' = c + a'` with the sign `-` (`true`) -/
def ptO (R : ℕ) (c : Ce k n) (e : Of k) (e' : Fin k → ℤ) : Option (Fin k × Bool) → Ce k n × Bool
  | none => (fun i => c i + (e' i : ZMod n), true)
  | some p => (pt R c e p.1 p.2, false)

/-- the ray of Lemma 5.1: `T_p(w) = 0` at the `2k` points and `T_c(w) < 0` -/
def capRay (R : ℕ) (c : Ce k n) (e : Of k) : Set (Sp k) := {w | (∀ l b, TT (pt R c e l b) w = 0) ∧ TT c w < 0}

/-- the ray of Lemma 5.2: the `d` forms are 0 at `w`, and `T_(c,+)(w) < 0` -/
def capRayO (R : ℕ) (c : Ce k n) (e : Of k) (e' : Fin k → ℤ) : Set (Sp k × ℝ) := {w | (∀ o, TO (ptO R c e e' o) w = 0) ∧ TO (c, false) w < 0}

/-- **Lemma 5.2, for each integer `R ≥ 1`.** -/
theorem box_odd_paper [NeZero n] (hk : 1 ≤ k) (hR : 1 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * k)) (c : Ce k n) (e : Of k)
    (he : ∀ l b i, |(e l b i : ℝ)| ≤ 1 / (100 * k) * R) (e' : Fin k → ℤ) (he' : ∀ i, |(e' i : ℝ)| ≤ 1 / (100 * k) * R) :
    LinearIndependent ℝ (fun o : Option (Fin k × Bool) => TO (ptO R c e e' o)) ∧
    ∃ w : Sp k × ℝ, TO (c, false) w = -1 ∧ (∀ o, TO (ptO R c e e' o) w = 0) ∧
      (∀ x : Sp k × ℝ, (∀ o, TO (ptO R c e e' o) x = 0) → ∃ r : ℝ, x = r • w) ∧
      (∀ x : Sp k × ℝ, (∀ o, TO (ptO R c e e' o) x = 0) → TO (c, false) x < 0 → ∃ r : ℝ, 0 < r ∧ x = r • w) ∧
      (∀ s : Ce k n × Bool, TO s w ≤ 0 → InBox R c s.1) ∧
      0 < w.2 ∧ 0 < 2 * w.1.2 + w.2 ∧
      ∀ w0 : Sp k, w0 ∈ capRay R c e → ∃ r : ℝ, 0 < r ∧ w.1.1 = r • w0.1 := by
  obtain ⟨ind, w0, hc, hw, ker, ray, out, _, neg, high⟩ := box_lemma_paper hk hR hr c e he
  obtain ⟨r, hr'⟩ : ∃ r, r = -TT (fun i => c i + (e' i : ZMod n)) w0 := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr']; exact neg_pos.2 (neg e' he')
  have z : ∀ o, TO (ptO R c e e' o) (w0, r) = 0 := by
    rintro (_ | p)
    · show TO (_, true) (w0, r) = 0
      rw [TO_true, hr']; exact add_neg_cancel _
    · show TO (_, false) (w0, r) = 0
      rw [TO_false]; exact hw p.1 p.2
  have cen : TO (c, false) ((w0, r) : Sp k × ℝ) = -1 := by rw [TO_false]; exact hc
  have kr : ∀ x : Sp k × ℝ, (∀ o, TO (ptO R c e e' o) x = 0) → ∃ s : ℝ, x = s • (w0, r) := by
    intro x h
    obtain ⟨s, hs⟩ := ker x.1 fun l b => by
      have := h (some (l, b))
      rwa [show ptO R c e e' (some (l, b)) = (pt R c e l b, false) from rfl, TO_false] at this
    refine ⟨s, Prod.ext hs ?_⟩
    have h2 := h none
    rw [show ptO R c e e' none = (fun i => c i + (e' i : ZMod n), true) from rfl, TO_true, hs, map_smul, smul_eq_mul] at h2
    show x.2 = s * r
    rw [hr']; linarith
  refine ⟨?_, (w0, r), cen, z, kr, fun x h hx => ?_, ?_, r0, ?_, fun v hv => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g none = 0 := by
      have he := congrArg (fun f => f ((0 : Sp k), (1 : ℝ))) hg
      simpa [Fintype.sum_option, LinearMap.sum_apply, ptO, TO_true, TO_false] using he
    have hi := Fintype.linearIndependent_iff.mp ind (fun p => g (some p)) (by
      refine LinearMap.ext fun x => ?_
      have he := congrArg (fun f => f (x, (0 : ℝ))) hg
      simpa [Fintype.sum_option, LinearMap.sum_apply, ptO, TO_false, h0] using he)
    rintro (_ | p)
    · exact h0
    · exact hi p
  · obtain ⟨s, rfl⟩ := kr x h
    refine ⟨s, ?_, rfl⟩
    rw [map_smul, cen, smul_eq_mul] at hx
    linarith
  · rintro ⟨t, b⟩ ht
    by_contra hno
    have h0 := out t hno
    cases b
    · rw [TO_false] at ht
      exact absurd h0 (not_lt.2 ht)
    · rw [TO_true] at ht
      change TT t w0 + r ≤ 0 at ht
      linarith
  · show 0 < 2 * w0.2 + r
    linarith
  · obtain ⟨s, s0, rfl⟩ := ray v hv.1 hv.2
    exact ⟨s⁻¹, inv_pos.2 s0, by show w0.1 = s⁻¹ • (s • w0.1); rw [inv_smul_smul₀ s0.ne']⟩

/-- what the later lemmas use of a vector of the ray of Lemma 5.1 -/
theorem capRay_props [NeZero n] (hk : 1 ≤ k) (hR : 1 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * k)) (c : Ce k n) (e : Of k)
    (he : ∀ l b i, |(e l b i : ℝ)| ≤ 1 / (100 * k) * R) :
    (∃ w, capRay R c e = {x | ∃ r : ℝ, 0 < r ∧ x = r • w}) ∧ (capRay R c e).Nonempty ∧ ∀ w ∈ capRay R c e, 0 < w.2 ∧ (∀ t : Ce k n, TT t w ≤ 0 → InBox R c t) ∧
      (∀ x : Sp k, (∀ l b, TT (pt R c e l b) x = 0) → ∃ r : ℝ, x = r • w) ∧ ∀ t : Ce k n, InBox R c t → ∀ i, 0 < dt (t i) (w.1 i) := by
  obtain ⟨_, w0, hc, hw, ker, ray, out, pos, _, high⟩ := box_lemma_paper hk hR hr c e he
  refine ⟨⟨w0, Set.ext fun x => ⟨fun h => ray x h.1 h.2, ?_⟩⟩, ⟨w0, hw, by rw [hc]; norm_num⟩, fun w h => ?_⟩
  · rintro ⟨r, r0, rfl⟩
    exact ⟨fun l b => by rw [map_smul, hw, smul_zero], by rw [map_smul, hc, smul_eq_mul]; linarith⟩
  · obtain ⟨r, r0, rfl⟩ := ray w h.1 h.2
    refine ⟨mul_pos r0 high, fun t ht => ?_, fun x hx => ?_, fun t ht i => ?_⟩
    · by_contra hno
      rw [map_smul, smul_eq_mul] at ht
      exact absurd (mul_pos r0 (out t hno)) (not_lt.2 ht)
    · obtain ⟨s, rfl⟩ := ker x hx
      exact ⟨s * r⁻¹, by rw [smul_smul, inv_mul_cancel_right₀ r0.ne']⟩
    · rw [Prod.smul_fst, Pi.smul_apply, map_smul, smul_eq_mul]
      exact mul_pos r0 (pos t ht i)

/-- what the later lemmas use of a vector of the ray of Lemma 5.2 -/
theorem capRayO_props [NeZero n] (hk : 1 ≤ k) (hR : 1 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * k)) (c : Ce k n) (e : Of k)
    (he : ∀ l b i, |(e l b i : ℝ)| ≤ 1 / (100 * k) * R) (e' : Fin k → ℤ) (he' : ∀ i, |(e' i : ℝ)| ≤ 1 / (100 * k) * R) :
    (∃ w, capRayO R c e e' = {x | ∃ r : ℝ, 0 < r ∧ x = r • w}) ∧ (capRayO R c e e').Nonempty ∧ ∀ w ∈ capRayO R c e e', 0 < 2 * w.1.2 + w.2 ∧
      (∀ s : Ce k n × Bool, TO s w ≤ 0 → InBox R c s.1) ∧
      (∀ x : Sp k × ℝ, (∀ o, TO (ptO R c e e' o) x = 0) → ∃ r : ℝ, x = r • w) ∧ ∀ t : Ce k n, InBox R c t → ∀ i, 0 < dt (t i) (w.1.1 i) := by
  obtain ⟨_, w0, hc, hw, ker, ray, box, up, high, par⟩ := box_odd_paper hk hR hr c e he e' he'
  obtain ⟨_, ⟨v, hv⟩, hv'⟩ := capRay_props hk hR hr c e he
  obtain ⟨q, q0, hq⟩ := par v hv
  have pos := (hv' v hv).2.2.2
  refine ⟨⟨w0, Set.ext fun x => ⟨fun h => ray x h.1 h.2, ?_⟩⟩, ⟨w0, hw, by rw [hc]; norm_num⟩, fun w h => ?_⟩
  · rintro ⟨r, r0, rfl⟩
    exact ⟨fun o => by rw [map_smul, hw, smul_zero], by rw [map_smul, hc, smul_eq_mul]; linarith⟩
  · obtain ⟨r, r0, rfl⟩ := ray w h.1 h.2
    refine ⟨?_, fun s hs => ?_, fun x hx => ?_, fun t ht i => ?_⟩
    · show 0 < 2 * (r * w0.1.2) + r * w0.2
      have := mul_pos r0 high
      linarith
    · refine box s ?_
      rw [map_smul, smul_eq_mul] at hs
      by_contra hno
      exact absurd (mul_pos r0 (not_le.1 hno)) (not_lt.2 hs)
    · obtain ⟨s, rfl⟩ := ker x hx
      exact ⟨s * r⁻¹, by rw [smul_smul, inv_mul_cancel_right₀ r0.ne']⟩
    · rw [Prod.smul_fst, Prod.smul_fst, Pi.smul_apply, map_smul, smul_eq_mul, hq, Pi.smul_apply, map_smul, smul_eq_mul]
      exact mul_pos r0 (mul_pos q0 (pos t ht i))

end Short.Box

#print axioms Short.Box.box_odd_paper
