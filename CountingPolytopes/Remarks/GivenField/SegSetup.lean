/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.GivenField.SegCount
public import CountingPolytopes.Remarks.GivenField.BoxSetup

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The choice of the columns

=== STATEMENTS
`setup`: for each number field and all `R, κ, q` there is a system with `R (2^κ)^m` boxes, `q` columns in each cluster, free rows for the linking caps, and at most `a (1 + R + h 2^κ (q+1))` fixed vertices, where `2^h` is at least a polynomial in the parameters.

=== HAND PROOF
Take the centres `T + (8k+4)ρ` with `ρ = 2^-(κ+3)` and for each column more than the necessary number of points `z / 2^h` near its place. Choose generic points of these sets (`many_caps`), then the system of `dyadic_columns` that contains them and has at least `8R + 30` free rows and more than `T + 10` integer columns, and move the caps to its free rows.

=== FIDELITY
A step of the proof of `odd_dimensions` in `OddFieldCount.lean`, which is Theorem 6.2 of the paper for odd `d`. The printed proof takes the same way; nobody has compared this module with it line by line. No published result is assumed.
-/

open Module

namespace UniquePolytopes.Seg

open PT4.Red PT4.Arith PT4.PapLay UniquePolytopes.Generic
open UniquePolytopes.Product (Fx Bx BoxN BoxD sh cl fx_card)

set_option maxHeartbeats 1600000 in
/-- **The choice of the columns.** For each number field and all parameters there is an arithmetic system with `R (2^κ)^m` boxes and `S` caps for each box; the number of fixed vertices is at most linear in `R` and `h (2^κ) (q + 1)`. -/
theorem setup (F : Subfield ℝ) (hF : FiniteDimensional ℚ F) (m : ℕ) : ∃ a : ℕ, ∀ (R κ q h : ℕ), (thr m R (2 ^ κ) q + 1) * (48 * (m + 1) ^ 2) * 2 ^ (κ + 3) ≤ 2 ^ h →
    ∃ (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell) (c : Fin (2 ^ κ) → ℝ) (ρ : ℝ) (z0 : ℕ) (t : Col m q (Fin (2 ^ κ) × Fin 3) → ℝ) (T zf : ℕ), System N1 M1 Y C₁ ∧ SegD m R (2 ^ κ) q N1 M1 Y C₁ c ρ z0 t T zf ∧
      Nat.card (Fs N1 M1 Y C₁ m ⊕ Bool) ≤ a * (1 + R + h * (2 ^ κ * (q + 1))) ∧ (∀ L : Subfield ℝ, (∀ y ∈ Y, y ∈ L) ↔ F ≤ L) ∧
      ∀ (b : Bx m R (2 ^ κ)) (S : ℕ), S * (2 * m + 3) ^ (m * (2 * m + 3)) ≤ (q ^ m) ^ (2 * m + 3) → ∃ ζ : Fin S → Sq m, Function.Injective ζ ∧ ∀ a, Cap c z0 t b (ζ a) := by
  classical
  obtain ⟨c0, T, H⟩ := UniquePolytopes.Strength.dyadic_columns F hF
  refine ⟨3000 * (m + 1) * (1 + c0 * (31 + T + 3 * m)) + 4, fun R κ q h hh => ?_⟩
  set U := thr m R (2 ^ κ) q + 1 with hU
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 / 2 ^ (κ + 3) := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  have ρK : 8 * (2 : ℝ) ^ κ * ρ = 1 := by rw [hρ, pow_add]; field_simp; norm_num
  have hκ : κ + 3 ≤ h := by
    refine (Nat.pow_le_pow_iff_right (a := 2) (by norm_num)).1 (le_trans ?_ hh)
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have ρh : (2 : ℝ) ^ h * ρ = ((2 ^ (h - (κ + 3)) : ℕ) : ℝ) := by
    rw [hρ, mul_one_div, div_eq_iff (by positivity), Nat.cast_pow, Nat.cast_ofNat, ← pow_add]; congr 1; omega
  have small : ∀ u : ℕ, u < U → (u : ℝ) / 2 ^ h ≤ 1 / (48 * (m + 1) ^ 2) * ρ := by
    intro u hu
    have h1 : ((U * (48 * (m + 1) ^ 2) * 2 ^ (κ + 3) : ℕ) : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by exact_mod_cast hh
    push_cast at h1
    have h2 : (u : ℝ) ≤ U := by exact_mod_cast hu.le
    rw [hρ, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (u : ℝ) * (48 * ((m : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (κ + 3)) ≤ (U : ℝ) * (48 * ((m : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (κ + 3)) := by gcongr
      _ = (U : ℝ) * (48 * ((m : ℝ) + 1) ^ 2) * (2 : ℝ) ^ (κ + 3) := by ring
      _ ≤ _ := by linarith
  let cc : Fin (2 ^ κ) → ℝ := fun k => (8 * (k : ℕ) + 4) * ρ
  have δ1 : 1 / (48 * ((m : ℝ) + 1) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  let pt0 : Fin (2 ^ κ) × Fin 3 → ℕ → ℝ := fun z u => cc z.1 + sh z.2 * ρ + (u : ℝ) / 2 ^ h
  have kb : ∀ k : Fin (2 ^ κ), (8 * ((k : ℕ) : ℝ) + 8) * ρ ≤ 1 := by
    intro k
    have : ((k : ℕ) : ℝ) + 1 ≤ 2 ^ κ := by exact_mod_cast k.2
    calc _ = 8 * (((k : ℕ) : ℝ) + 1) * ρ := by ring
      _ ≤ 8 * 2 ^ κ * ρ := by gcongr
      _ = 1 := ρK
  have shb : ∀ j : Fin 3, -1 ≤ sh j ∧ sh j ≤ 1 := by intro j; fin_cases j <;> simp [sh]; norm_num
  have ptb : ∀ z u, u < U → 0 < pt0 z u ∧ pt0 z u < 1 := by
    intro z u hu
    have h1 := small u hu
    have h2 : 1 / (48 * ((m : ℝ) + 1) ^ 2) * ρ ≤ 1 * ρ := by gcongr
    have h3 : (0 : ℝ) ≤ (u : ℝ) / 2 ^ h := by positivity
    have h4 := shb z.2
    have h5 := kb z.1
    have h6 : (0 : ℝ) ≤ ((z.1 : ℕ) : ℝ) * ρ := by positivity
    have h7 : -1 * ρ ≤ sh z.2 * ρ := by gcongr; exact h4.1
    have h8 : sh z.2 * ρ ≤ 1 * ρ := by gcongr; exact h4.2
    simp only [pt0, cc]
    constructor <;> nlinarith
  have ptd : ∀ z u, ∃ w : ℤ, 2 ^ h * pt0 z u = w := by
    intro z u
    refine ⟨(8 * (z.1 : ℕ) + 4 + (((z.2 : ℕ) : ℤ) - 1)) * ((2 ^ (h - (κ + 3)) : ℕ) : ℤ) + u, ?_⟩
    simp only [pt0, cc, sh]
    have : (2 : ℝ) ^ h * ((8 * (z.1 : ℕ) + 4) * ρ + (((z.2 : ℕ) : ℝ) - 1) * ρ + (u : ℝ) / 2 ^ h) = (8 * (z.1 : ℕ) + 4 + (((z.2 : ℕ) : ℝ) - 1)) * (2 ^ h * ρ) + u := by field_simp
    rw [this, ρh]; push_cast; ring
  let A : Col m q (Fin (2 ^ κ) × Fin 3) → Finset ℝ := fun x => (Finset.range U).image fun u => T + pt0 x.2.1 u
  have cA : ∀ x, (A x).card = U := by
    intro x
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro u u' e
    have e : (T : ℝ) + (cc x.2.1.1 + sh x.2.1.2 * ρ + (u : ℝ) / 2 ^ h) = T + (cc x.2.1.1 + sh x.2.1.2 * ρ + (u' : ℝ) / 2 ^ h) := e
    have e : (u : ℝ) / 2 ^ h = (u' : ℝ) / 2 ^ h := by linarith
    have := (div_left_inj' (by positivity : (2 : ℝ) ^ h ≠ 0)).1 e
    exact_mod_cast this
  let c : Fin (2 ^ κ) → ℝ := fun k => T + cc k
  obtain ⟨t, ht, N, many⟩ := many_caps (m := m) (R := R) (q := q) (c := c) (z0 := 1) ρ0 le_rfl A (fun i z n x hx => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      have := small u (Finset.mem_range.1 hu)
      rw [show (T : ℝ) + pt0 z u - cl c ρ z = (u : ℝ) / 2 ^ h by simp only [pt0, cl, c]; ring, abs_of_nonneg (by positivity)]
      exact this) (fun x => by rw [cA]; omega)
  have tm : ∀ x, ∃ u, u < U ∧ t x = T + pt0 x.2.1 u := fun x => by
    obtain ⟨u, hu, e⟩ := Finset.mem_image.1 (ht x)
    exact ⟨u, Finset.mem_range.1 hu, e.symm⟩
  have cm : ∀ k, cc k = pt0 (k, 1) 0 := fun k => by simp [pt0, sh]
  let P : Finset ℝ := Finset.univ.image (fun x => t x - T) ∪ Finset.univ.image cc
  have Pc : P.card ≤ m * (2 ^ κ * 3 * q) + 2 ^ κ := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le.trans ?_) (Finset.card_image_le.trans ?_)) <;> simp
  obtain ⟨N1, M1, Y, C₁, hs, h1, h2, h3, h4, h5, h6⟩ := H (T + 30 + 8 * R) h P (fun s hs => by
    rcases Finset.mem_union.1 hs with hs | hs
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨u, hu, e⟩ := tm x
      have : t x - T = pt0 x.2.1 u := by rw [e]; ring
      show 0 < t x - T ∧ t x - T < 1 ∧ _
      rw [this]; exact ⟨(ptb _ _ hu).1, (ptb _ _ hu).2, ptd _ _⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs
      rw [cm]; exact ⟨(ptb _ _ (by omega)).1, (ptb _ _ (by omega)).2, ptd _ _⟩)
  have cY : ∀ k, c k ∈ Y := fun k => by
    have := h3 (cc k) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    rwa [add_comm] at this
  have tY : ∀ x, t x ∈ Y := fun x => by
    have := h3 (t x - T) (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun x => t x - T) (Finset.mem_univ x)))
    rwa [sub_add_cancel] at this
  obtain ⟨zf, hsM⟩ : ∃ zf, M1 = zf + (T + 30 + 8 * R) := ⟨M1 - (T + 30 + 8 * R), by omega⟩
  obtain ⟨s, hs1⟩ : ∃ s, s = zf + 2 * R + 4 := ⟨_, rfl⟩
  have fr : ∀ w ∈ C₁, ∀ x z : ℝ, (zf : ℝ) ≤ z → 0 < w.F x z := fun w hw x z hz => by
    refine h6 w hw x z (le_trans ?_ hz)
    rw [hsM]; push_cast; linarith
  refine ⟨N1, M1, Y, C₁, c, ρ, 1 + s, t, T, zf, hs, { toBoxN := N, cY := cY, tY := tY, gap := ?_, up := ?_, rows := by omega, free := ?_, lo := ?_, hi := ?_, TN := by omega, zf0 := by omega, top := by omega, free' := fr }, ?_, h5, ?_⟩
  · intro k k' hk
    have e : c k - c k' = 8 * (((k : ℕ) : ℝ) - (k' : ℕ)) * ρ := by simp only [c, cc]; ring
    have : (1 : ℝ) ≤ |((k : ℕ) : ℝ) - (k' : ℕ)| := by
      have : (1 : ℤ) ≤ |((k : ℕ) : ℤ) - (k' : ℕ)| := Int.one_le_abs (by
        intro h0; exact hk (Fin.ext (by omega)))
      exact_mod_cast this
    rw [e, abs_mul, abs_mul, abs_of_pos ρ0]
    norm_num
    nlinarith
  · intro k
    have g1 := (hs.hY _ (cY k)).2.1
    have g2 : (T : ℝ) < c k := by
      have := (ptb (k, 1) 0 (by omega)).1
      rw [← cm] at this
      show (T : ℝ) < T + cc k
      linarith
    have g3 : T + 1 ≤ N1 := by
      have : (T : ℝ) < N1 := g2.trans g1
      exact_mod_cast this
    have g3 : (T : ℝ) + 1 ≤ N1 := by exact_mod_cast g3
    have := kb k
    simp only [c, cc]
    nlinarith
  · intro w hw x z hz
    refine fr w hw x z (le_trans ?_ hz)
    rw [hs1]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) R]
  · intro k
    have : (0 : ℝ) ≤ ((k : ℕ) : ℝ) * ρ := by positivity
    simp only [c, cc]; linarith
  · intro k
    have := kb k
    simp only [c, cc]; linarith
  · have e0 : Nat.card (Fs N1 M1 Y C₁ m ⊕ Bool) = Nat.card (Fx N1 M1 Y C₁ m) + 4 := by
      have : Finite (Fx N1 M1 Y C₁ m) := by
        have : Fintype {c : Ix0 // c.Ok N1 M1 Y.card} := Fintype.ofFinite _
        infer_instance
      rw [Nat.card_sum, Nat.card_sum]; simp
    rw [e0]
    refine (Nat.add_le_add_right (fx_card N1 M1 Y C₁ m) 4).trans ?_
    refine le_trans (Nat.add_le_add_right ?_ 4) (show 3000 * (m + 1) * (1 + c0 * (31 + T + 3 * m)) * (1 + R + h * (2 ^ κ * (q + 1))) + 4 ≤ _ by
      rw [Nat.add_mul (3000 * (m + 1) * (1 + c0 * (31 + T + 3 * m)))]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right 4 (by positivity)) _)
    rw [mul_assoc (3000 * (m + 1))]
    refine Nat.mul_le_mul_left _ ?_
    have e1 : h * P.card ≤ h * (m * (2 ^ κ * 3 * q) + 2 ^ κ) := Nat.mul_le_mul_left _ Pc
    have e2 : h * (m * (2 ^ κ * 3 * q) + 2 ^ κ) ≤ (1 + 3 * m) * (h * (2 ^ κ * (q + 1))) := by
      have : m * (2 ^ κ * 3 * q) + 2 ^ κ ≤ (1 + 3 * m) * (2 ^ κ * (q + 1)) := by
        generalize 2 ^ κ = w
        nlinarith [Nat.zero_le (w * q), Nat.zero_le (m * w)]
      calc _ ≤ h * ((1 + 3 * m) * (2 ^ κ * (q + 1))) := Nat.mul_le_mul_left _ this
        _ = _ := by ring
    generalize h * (2 ^ κ * (q + 1)) = w at *
    have e3 : c0 * (1 + (T + 30 + 8 * R) + h * P.card) ≤ c0 * ((31 + T + 3 * m) * (1 + R + w)) := by
      refine Nat.mul_le_mul_left _ ?_
      nlinarith [Nat.zero_le (m * R), Nat.zero_le (m * w), Nat.zero_le (T * R), Nat.zero_le (T * w)]
    have e4 : (1 + c0 * (31 + T + 3 * m)) * (1 + R + w) = 1 + R + w + c0 * ((31 + T + 3 * m) * (1 + R + w)) := by ring
    rw [e4]
    have := h4.trans e3
    omega
  · intro b S hS
    obtain ⟨ζ, i1, i2⟩ := many b S hS
    exact ⟨fun a => sft s (ζ a), fun a a' e => i1 (sft_inj _ e), fun a => cap_sft (i2 a) s⟩

end UniquePolytopes.Seg

#print axioms UniquePolytopes.Seg.setup
