/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.GivenField.ProductBase

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# A pair of polygons that is known at a part of its cells

=== STATEMENTS
`Part`: a set `Q` of valid cells of a pair that contains all zero cells of the caps, meets each row and each column in three cells, is connected, and contains the cells of three domino caps in all but three rows and columns. `part_any`: vectors of any space that have the signs of the pair at the cells of `Q` are, up to positive factors, the image of the vectors of the pair under an injective linear map. `part_of`: the valid cells at which one further function `w` of the type of a cap is not negative are such a set, if `w` has no zero at a cell, is positive outside the box, and is not negative at the zero cells of the caps.

=== HAND PROOF
`part_any`: the proof of `pair_any` uses the valid cells only through the properties of `Part`, so it applies with `Q` in place of the set of valid cells. A factor is positive because the form of one cell of `Q` is positive at the vertex. `part_of`: add `w` to the caps of the pair as a cap that is not a vertex. The host caps stay as they are. The layout theorem of the host (`PT4.Acn.layout`) permits further caps that are not rigid, and it gives all properties of `Part` for the family with `w`. The caps in these properties have a zero cell, so none of them is `w`.

=== FIDELITY
A step of the proof of `odd_dimensions` in `OddFieldCount.lean`, which is Theorem 6.2 of the paper for odd `d`. The printed proof takes the same way; nobody has compared this module with it line by line. No published result is assumed.
-/

open Module

namespace PT4.Cls

open PT4.Red PT4.Red.Int PT4.Arith UniquePolytopes.PairSpan

section
variable {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell}

variable (N1 M1 X C) in
/-- the properties of a set `Q` of valid cells that the uniqueness of the pair uses -/
structure Part (Q : ZMod (nn N1 X) → ZMod (mm M1) → Prop) : Prop where
  sub : ∀ t r, Q t r → ok N1 M1 X C t r
  rim_ok : ∀ c t r, rim N1 M1 X C c t r → Q t r
  off : ∀ c, ∃ t r, Q t r ∧ ¬ rim N1 M1 X C c t r
  row : ∀ r a b, ∃ t, Q t r ∧ t ≠ a ∧ t ≠ b
  colu : ∀ t a b, ∃ r, Q t r ∧ r ≠ a ∧ r ≠ b
  dom : ∃ j₀ : ZMod (mm M1), ∀ j, j ≠ j₀ → j ≠ j₀ + 1 → j ≠ j₀ + 2 → Three Q (rim N1 M1 X C) j
  dom' : ∃ i₀ : ZMod (nn N1 X), ∀ i, i ≠ i₀ → i ≠ i₀ + 1 → i ≠ i₀ + 2 → Three (fun r t => Q t r) (fun c r t => rim N1 M1 X C c t r) i
  conn : Conn Q
  /-- three cells in each row, two of them neighbours -/
  nb : ∀ r, ∃ c c', Q c r ∧ Q (c + 1) r ∧ Q c' r ∧ c' ≠ c ∧ c' ≠ c + 1

theorem Part.lay {Q : ZMod (nn N1 X) → ZMod (mm M1) → Prop} (q : Part N1 M1 X C Q) (L : Layout N1 M1 X C) {R : List (ℤ × ℤ)}
    (hR : ∀ a b : ℤ, (a, b) ∈ R → 0 ≤ a ∧ a ≤ N1 + 100 ∧ 0 ≤ b ∧ b ≤ M1 + 100) (h : HasRim N1 M1 X C R) :
    ∃ c, Lay Q (rim N1 M1 X C) (puIota N1 X) (puIota' M1) c R := by
  obtain ⟨c, hc⟩ := puLayOf L hR h
  exact ⟨c, fun p hp => ⟨q.rim_ok _ _ _ (hc p hp).2, (hc p hp).2⟩⟩

/-- a vector that is zero at the cells of `Q` on a side of the column polygon -/
theorem partV (L : Layout N1 M1 X C) {Q : ZMod (nn N1 X) → ZMod (mm M1) → Prop} (q : Part N1 M1 X C Q) (s : ZMod (nn N1 X)) (y : Fin 5 → ℝ)
    (h : ∀ t r, Q t r → (t = s ∨ t = s + 1) → TT N1 M1 X t r y = 0) :
    ∃ l : ℝ, y = l • vec N1 M1 X C (Sum.inl s) := by
  obtain ⟨r1, o1, -, -⟩ := q.colu s 0 0
  obtain ⟨r2, o2, n21, -⟩ := q.colu s r1 r1
  obtain ⟨r3, o3, n31, n32⟩ := q.colu s r1 r2
  obtain ⟨r4, o4, -, -⟩ := q.colu (s + 1) 0 0
  have e1 := h s r1 o1 (Or.inl rfl)
  have e2 := h s r2 o2 (Or.inl rfl)
  have e3 := h s r3 o3 (Or.inl rfl)
  have e4 := h (s + 1) r4 o4 (Or.inr rfl)
  simp only [TT, T, pt] at e1 e2 e3 e4
  have d21 : (r2.val : ℝ) - r1.val ≠ 0 := sub_ne_zero.2 (fun e => n21 (ZMod.val_injective _ (Nat.cast_injective e)))
  have d31 : (r3.val : ℝ) - r1.val ≠ 0 := sub_ne_zero.2 (fun e => n31 (ZMod.val_injective _ (Nat.cast_injective e)))
  have d32 : (r3.val : ℝ) - r2.val ≠ 0 := sub_ne_zero.2 (fun e => n32 (ZMod.val_injective _ (Nat.cast_injective e)))
  have q1 : y 3 + y 4 * ((r2.val : ℝ) + r1.val) = 0 := by
    have k : ((r2.val : ℝ) - r1.val) * (y 3 + y 4 * ((r2.val : ℝ) + r1.val)) = 0 := by linear_combination e2 - e1
    exact (mul_eq_zero.1 k).resolve_left d21
  have q2 : y 3 + y 4 * ((r3.val : ℝ) + r1.val) = 0 := by
    have k : ((r3.val : ℝ) - r1.val) * (y 3 + y 4 * ((r3.val : ℝ) + r1.val)) = 0 := by linear_combination e3 - e1
    exact (mul_eq_zero.1 k).resolve_left d31
  have y4 : y 4 = 0 := by
    have k : ((r3.val : ℝ) - r2.val) * y 4 = 0 := by linear_combination q2 - q1
    exact (mul_eq_zero.1 k).resolve_left d32
  have y3 : y 3 = 0 := by rw [y4] at q1; linarith
  have E1 : y 0 + col N1 X s.val * y 1 + col N1 X s.val ^ 2 * y 2 = 0 := by rw [y3, y4] at e1; linear_combination e1
  have E4 : y 0 + col N1 X (s + 1).val * y 1 + col N1 X (s + 1).val ^ 2 * y 2 = 0 := by rw [y3, y4] at e4; linear_combination e4
  have hns : s ≠ s + 1 := by
    intro e
    have one : (1 : ZMod (nn N1 X)) = 0 := by linear_combination -e
    exact nz1 (n := nn N1 X) (by simp only [nn]; omega) one
  have dc : col N1 X s.val - col N1 X (s + 1).val ≠ 0 :=
    sub_ne_zero.2 (fun e => hns (ZMod.val_injective _ (puColInj L (ZMod.val_lt s) (ZMod.val_lt (s + 1)) e)))
  have hv := puValSucc (n := nn N1 X) (by simp only [nn]; omega) s
  by_cases hlt : s.val + 1 < nn N1 X
  · rw [ite_eq_left hlt] at hv
    rw [hv] at E4 dc
    have f1 : y 1 = -(y 2 * (col N1 X s.val + col N1 X (s.val + 1))) := by
      have k : (col N1 X s.val - col N1 X (s.val + 1)) * (y 1 + y 2 * (col N1 X s.val + col N1 X (s.val + 1))) = 0 := by
        linear_combination E1 - E4
      have := (mul_eq_zero.1 k).resolve_left dc
      linarith
    have f0 : y 0 = y 2 * (col N1 X s.val * col N1 X (s.val + 1)) := by linear_combination E1 - col N1 X s.val * f1
    refine ⟨y 2, ?_⟩
    funext k
    fin_cases k
    · simp [vec, side, hlt, -ZMod.natCast_val]; linear_combination f0
    · simp [vec, side, hlt, -ZMod.natCast_val]; linear_combination f1
    · simp [vec, side, hlt, -ZMod.natCast_val]
    · simp [vec, side, hlt, -ZMod.natCast_val, y3]
    · simp [vec, side, hlt, -ZMod.natCast_val, y4]
  · rw [ite_eq_right hlt] at hv
    rw [hv] at E4 dc
    have f1 : y 1 = -(y 2 * (col N1 X s.val + col N1 X 0)) := by
      have k : (col N1 X s.val - col N1 X 0) * (y 1 + y 2 * (col N1 X s.val + col N1 X 0)) = 0 := by
        linear_combination E1 - E4
      have := (mul_eq_zero.1 k).resolve_left dc
      linarith
    have f0 : y 0 = y 2 * (col N1 X s.val * col N1 X 0) := by linear_combination E1 - col N1 X s.val * f1
    refine ⟨-y 2, ?_⟩
    funext k
    fin_cases k
    · simp [vec, side, hlt, -ZMod.natCast_val]; linear_combination f0
    · simp [vec, side, hlt, -ZMod.natCast_val]; linear_combination f1
    · simp [vec, side, hlt, -ZMod.natCast_val]
    · simp [vec, side, hlt, -ZMod.natCast_val, y3]
    · simp [vec, side, hlt, -ZMod.natCast_val, y4]

/-- a vector that is zero at the cells of `Q` on a side of the row polygon -/
theorem partU (L : Layout N1 M1 X C) {Q : ZMod (nn N1 X) → ZMod (mm M1) → Prop} (q : Part N1 M1 X C Q) (j : ZMod (mm M1)) (y : Fin 5 → ℝ)
    (h : ∀ t r, Q t r → (r = j ∨ r = j + 1) → TT N1 M1 X t r y = 0) :
    ∃ l : ℝ, y = l • vec N1 M1 X C (Sum.inr (Sum.inl j)) := by
  obtain ⟨t1, o1, -, -⟩ := q.row j 0 0
  obtain ⟨t2, o2, n21, -⟩ := q.row j t1 t1
  obtain ⟨t3, o3, n31, n32⟩ := q.row j t1 t2
  obtain ⟨t4, o4, -, -⟩ := q.row (j + 1) 0 0
  have e1 := h t1 j o1 (Or.inl rfl)
  have e2 := h t2 j o2 (Or.inl rfl)
  have e3 := h t3 j o3 (Or.inl rfl)
  have e4 := h t4 (j + 1) o4 (Or.inr rfl)
  simp only [TT, T, pt] at e1 e2 e3 e4
  have cd : ∀ {a b : ZMod (nn N1 X)}, a ≠ b → col N1 X a.val - col N1 X b.val ≠ 0 := fun hab =>
    sub_ne_zero.2 (fun e => hab (ZMod.val_injective _ (puColInj L (ZMod.val_lt _) (ZMod.val_lt _) e)))
  have q1 : y 1 + y 2 * (col N1 X t2.val + col N1 X t1.val) = 0 := by
    have k : (col N1 X t2.val - col N1 X t1.val) * (y 1 + y 2 * (col N1 X t2.val + col N1 X t1.val)) = 0 := by
      linear_combination e2 - e1
    exact (mul_eq_zero.1 k).resolve_left (cd n21)
  have q2 : y 1 + y 2 * (col N1 X t3.val + col N1 X t1.val) = 0 := by
    have k : (col N1 X t3.val - col N1 X t1.val) * (y 1 + y 2 * (col N1 X t3.val + col N1 X t1.val)) = 0 := by
      linear_combination e3 - e1
    exact (mul_eq_zero.1 k).resolve_left (cd n31)
  have y2 : y 2 = 0 := by
    have k : (col N1 X t3.val - col N1 X t2.val) * y 2 = 0 := by linear_combination q2 - q1
    exact (mul_eq_zero.1 k).resolve_left (cd n32)
  have y1 : y 1 = 0 := by rw [y2] at q1; linarith
  have E1 : y 0 + (j.val : ℝ) * y 3 + (j.val : ℝ) ^ 2 * y 4 = 0 := by rw [y1, y2] at e1; linear_combination e1
  have E4 : y 0 + ((j + 1).val : ℝ) * y 3 + ((j + 1).val : ℝ) ^ 2 * y 4 = 0 := by rw [y1, y2] at e4; linear_combination e4
  have hnj : j ≠ j + 1 := by
    intro e
    have one : (1 : ZMod (mm M1)) = 0 := by linear_combination -e
    exact nz1 (n := mm M1) (by simp only [mm]; omega) one
  have dr : (j.val : ℝ) - ((j + 1).val : ℝ) ≠ 0 := sub_ne_zero.2 (fun e => hnj (ZMod.val_injective _ (Nat.cast_injective e)))
  have hv := puValSucc (n := mm M1) (by simp only [mm]; omega) j
  by_cases hlt : j.val + 1 < mm M1
  · rw [ite_eq_left hlt] at hv
    rw [hv] at E4 dr
    push_cast at E4 dr
    have f3 : y 3 = -(y 4 * ((j.val : ℝ) + ((j.val : ℝ) + 1))) := by
      have k : ((j.val : ℝ) - ((j.val : ℝ) + 1)) * (y 3 + y 4 * ((j.val : ℝ) + ((j.val : ℝ) + 1))) = 0 := by
        linear_combination E1 - E4
      have := (mul_eq_zero.1 k).resolve_left dr
      linarith
    have f0 : y 0 = y 4 * ((j.val : ℝ) * ((j.val : ℝ) + 1)) := by linear_combination E1 - (j.val : ℝ) * f3
    refine ⟨y 4, ?_⟩
    funext k
    fin_cases k
    · simp [vec, side, hlt, -ZMod.natCast_val]; linear_combination f0
    · simp [vec, side, hlt, -ZMod.natCast_val, y1]
    · simp [vec, side, hlt, -ZMod.natCast_val, y2]
    · simp [vec, side, hlt, -ZMod.natCast_val]; linear_combination f3
    · simp [vec, side, hlt, -ZMod.natCast_val]
  · rw [ite_eq_right hlt] at hv
    rw [hv] at E4 dr
    push_cast at E4 dr
    have f3 : y 3 = -(y 4 * (j.val : ℝ)) := by
      have k : (j.val : ℝ) * (y 3 + y 4 * (j.val : ℝ)) = 0 := by linear_combination E1 - E4
      have dr' : (j.val : ℝ) ≠ 0 := by simpa using dr
      have := (mul_eq_zero.1 k).resolve_left dr'
      linarith
    have f0 : y 0 = 0 := by linear_combination E4
    refine ⟨-y 4, ?_⟩
    funext k
    fin_cases k
    · simp [vec, side, hlt, -ZMod.natCast_val, f0]
    · simp [vec, side, hlt, -ZMod.natCast_val, y1]
    · simp [vec, side, hlt, -ZMod.natCast_val, y2]
    · simp [vec, side, hlt, -ZMod.natCast_val]; linear_combination f3
    · simp [vec, side, hlt, -ZMod.natCast_val]

set_option maxHeartbeats 1000000 in
/-- the forms of a pair in a space of dimension 5, from the cells of `Q` (the proof of `PT4.Cls.pair_first`) -/
theorem part_first (L : Layout N1 M1 X C) {Q : ZMod (nn N1 X) → ZMod (mm M1) → Prop} (q : Part N1 M1 X C Q) (hC : ∀ k : ℕ, ∀ x ∈ X, x ≠ k) (R : (ZMod (nn N1 X) → ℝ × ℝ) → Prop)
    (rg : ∀ a : ZMod (nn N1 X) → ℝ × ℝ, Poly a → (∀ t, ∀ k : ℕ, col N1 X t.val = k → a t = pt (k : ℝ)) →
      (∀ i : ι, ∃ f g : Fin 3 → ℝ, ∀ t r, Q t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) ∧
        (PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) = 0 ↔ (C i).F (col N1 X t.val) (r.val : ℝ) = 0)) → R a)
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x : Vtx ι N1 M1 X → E} {F : ZMod (nn N1 X) → ZMod (mm M1) → Dual ℝ E} (hd : finrank ℝ E = 5)
    (hF' : ∀ t r, Q t r → ∀ i, 0 ≤ F t r (x i) ∧ (F t r (x i) = 0 ↔ Inc N1 M1 X C t r i)) : ∃ a₀ : ZMod (nn N1 X) → ℝ × ℝ, R a₀ ∧ ∃ Ψ : E ≃ₗ[ℝ] (Fin 5 → ℝ), ∀ t r, Q t r → ∃ k : ℝ, 0 < k ∧ ∀ x, F t r x = k * T (a₀ t) (pt (r.val : ℝ)) (Ψ x) := by
  have hn3 : 3 ≤ nn N1 X := by simp only [nn]; omega
  have hn : 4 ≤ nn N1 X := by simp only [nn]; omega
  have hm : 4 ≤ mm M1 := by simp only [mm]; omega
  have hS : Side (fun t => (x (Sum.inl t))) (fun r => (x (Sum.inr (Sum.inl r))))
      (fun c => (x (Sum.inr (Sum.inr c)))) F Q (rim N1 M1 X C) :=
    { fv := fun t r o i => hF' t r o (Sum.inl i)
      fu := fun t r o j => hF' t r o (Sum.inr (Sum.inl j))
      fw := fun t r o c => hF' t r o (Sum.inr (Sum.inr c))
      off := q.off
      row := q.row
      dom := q.dom }
  have hS' : Side (fun r => (x (Sum.inr (Sum.inl r)))) (fun t => (x (Sum.inl t)))
      (fun c => (x (Sum.inr (Sum.inr c)))) (fun r t => F t r) (fun r t => Q t r)
      (fun c r t => rim N1 M1 X C c t r) :=
    { fv := fun r t o j => hF' t r o (Sum.inr (Sum.inl j))
      fu := fun r t o i => hF' t r o (Sum.inl i)
      fw := fun r t o c => hF' t r o (Sum.inr (Sum.inr c))
      off := fun c => by obtain ⟨t, r, o, nr⟩ := q.off c; exact ⟨r, t, o, nr⟩
      row := q.colu
      dom := q.dom' }
  have sub : ∀ x ∈ Cols N1 X, x ∈ Cols (N1 + 100) X := by
    rintro x (hx | ⟨k, hk, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨k, by omega, rfl⟩
  have tI : ∀ t : ZMod (nn N1 X), ∀ x, col N1 X t.val = x → x ∈ Cols (N1 + 100) X → ((puCidx N1 X x : ℕ) : ZMod (nn N1 X)) = t := by
    intro t x e hx
    obtain ⟨lt, e2⟩ := puCidxSpec L hx
    have := puColInj L lt (ZMod.val_lt t) (e2.trans e.symm)
    rw [this, ZMod.natCast_zmod_val]
  -- the completion step
  obtain ⟨a₀, hR, Ψ, hΨ⟩ := completion_set (E := E) (N := (N1 : ℤ) + 100) (M := (M1 : ℤ) + 100) hn hm hd hS hS' q.conn (by omega) (by omega)
    (puIota N1 X) (puIota' M1)
    (fun k l k0 k1 l0 l1 e => by
      have hk := puIotaCol L k0 k1
      have hl := puIotaCol L l0 l1
      rw [e] at hk
      exact_mod_cast hk.symm.trans hl)
    (fun k l k0 k1 l0 l1 e => by
      have hk := puIota'Val (M1 := M1) k0 k1
      have hl := puIota'Val (M1 := M1) l0 l1
      rw [e] at hk
      exact_mod_cast hk.symm.trans hl)
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := L.capD i h1 h2
      exact ⟨j, j1, j2, q.lay L (fun a b hab => by simp only [Int.rimD, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := L.capX i h1 h2
      exact ⟨j, j1, j2, q.lay L (fun a b hab => by simp only [Int.rimX, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := L.capD' j h1 h2
      exact ⟨i, i1, i2, q.lay L (fun a b hab => by simp only [Int.rimD', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := L.capX' j h1 h2
      exact ⟨i, i1, i2, q.lay L (fun a b hab => by simp only [Int.rimX', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (c := (N1 : ℤ) + 40) (d := (N1 : ℤ) + 48) (c' := (M1 : ℤ) + 45) (c1 := (N1 : ℤ) + 47) (c1' := (M1 : ℤ) + 56)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (q.lay L (fun a b hab => by simp only [Int.rimL1, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL1)
    (q.lay L (fun a b hab => by simp only [Int.rimL2, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL2)
    (q.lay L (fun a b hab => by simp only [Int.rimL3, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL3)
    R (fun r => pt (r.val : ℝ))
    (fun a b wv pa pb cc ha hb => by
      have bE : ∀ r : ZMod (mm M1), b r = pt (r.val : ℝ) := by
        intro r
        have r1 : (r.val : ℤ) ≤ (M1 : ℤ) + 100 := by have := ZMod.val_lt r; simp only [mm] at this; omega
        have e := hb (r.val : ℤ) (by positivity) r1
        have er : puIota' M1 (r.val : ℤ) = r := by
          show (((r.val : ℤ).toNat : ℕ) : ZMod (mm M1)) = r
          rw [Int.toNat_natCast]
          exact ZMod.natCast_zmod_val r
        rw [er] at e
        rw [e]; simp [pt]
      refine ⟨rg a pa (fun t k e => ?_) (fun i => ?_), bE⟩
      · have hk : k ≤ N1 + 100 := by
          rcases L.mem t.val (ZMod.val_lt t) with hX | ⟨k', hk', e'⟩
          · exact absurd e (hC k _ hX)
          · rw [e] at e'; have : k = k' := by exact_mod_cast e'
            omega
        have e1 := ha (k : ℤ) (by positivity) (by omega)
        simp only [puIota, Int.cast_natCast] at e1
        rw [← tI t k e (Or.inr ⟨k, hk, rfl⟩), e1]; simp [pt]
      · refine ⟨![wv (Sum.inl i) 0, wv (Sum.inl i) 1, wv (Sum.inl i) 2], ![0, wv (Sum.inl i) 3, wv (Sum.inl i) 4], fun t r o => ?_⟩
        have T0 := cc (Sum.inl i) t r o
        rw [bE] at T0
        have e2 : PT4.Arith.aff ![wv (Sum.inl i) 0, wv (Sum.inl i) 1, wv (Sum.inl i) 2] (a t) + PT4.Arith.aff ![0, wv (Sum.inl i) 3, wv (Sum.inl i) 4] (pt (r.val : ℝ)) = T (a t) (pt (r.val : ℝ)) (wv (Sum.inl i)) := by
          simp only [T, PT4.Arith.aff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        rw [e2]; exact T0)
  exact ⟨a₀, hR, Ψ, hΨ⟩

/-- the vectors of a pair, when the forms of the cells of `Q` are the forms of the cells -/
theorem part_close (hA : Sys0 N1 M1 X C) (L : Layout N1 M1 X C) {Q : ZMod (nn N1 X) → ZMod (mm M1) → Prop} (q : Part N1 M1 X C Q) {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x : Vtx ι N1 M1 X → E} {F : ZMod (nn N1 X) → ZMod (mm M1) → Dual ℝ E}
    (hF' : ∀ t r, Q t r → ∀ i, 0 ≤ F t r (x i) ∧ (F t r (x i) = 0 ↔ Inc N1 M1 X C t r i)) (Ψ : E ≃ₗ[ℝ] (Fin 5 → ℝ))
    (hΨ : ∀ t r, Q t r → ∃ k : ℝ, 0 < k ∧ ∀ x, F t r x = k * T (pt (col N1 X t.val)) (pt (r.val : ℝ)) (Ψ x)) :
    ∃ l : Vtx ι N1 M1 X → ℝ, (∀ i, 0 < l i) ∧ ∀ i, Ψ (x i) = l i • vec N1 M1 X C i := by
  have hker : ∀ i : Vtx ι N1 M1 X, ∃ l : ℝ, Ψ (x i) = l • vec N1 M1 X C i := by
    intro i
    have z : ∀ t r, Q t r → Inc N1 M1 X C t r i → TT N1 M1 X t r (Ψ (x i)) = 0 := by
      intro t r o hi
      obtain ⟨k, kp, hk⟩ := hΨ t r o
      have e0 := (hF' t r o i).2.2 hi
      rw [hk] at e0
      exact (mul_eq_zero.1 e0).resolve_left kp.ne'
    rcases i with s | j | c
    · exact partV L q s _ (fun t r o hi => z t r o hi)
    · exact partU L q j _ (fun t r o hi => z t r o hi)
    · obtain ⟨l, hl⟩ := L.ker c _ (fun t r hr => z t r (q.rim_ok c t r hr) hr)
      exact ⟨l, hl⟩
  choose l hl using hker
  refine ⟨l, fun i => ?_, hl⟩
  obtain ⟨t0, r0, o0, n0⟩ : ∃ t r, Q t r ∧ ¬ Inc N1 M1 X C t r i := by
    rcases i with s | j | c
    · obtain ⟨t, o, h1, h2⟩ := q.row 0 s (s + 1)
      exact ⟨t, 0, o, fun h => h.elim h1 h2⟩
    · obtain ⟨r, o, h1, h2⟩ := q.colu 0 j (j + 1)
      exact ⟨0, r, o, fun h => h.elim h1 h2⟩
    · exact q.off c
  obtain ⟨k, kp, hk⟩ := hΨ t0 r0 o0
  have p1 : 0 < F t0 r0 (x i) := lt_of_le_of_ne (hF' t0 r0 o0 i).1 fun e => n0 ((hF' t0 r0 o0 i).2.1 e.symm)
  have a := form_val hA (q.sub _ _ o0) i
  have p2 : 0 < TT N1 M1 X t0 r0 (vec N1 M1 X C i) := lt_of_le_of_ne a.1 fun e => n0 (a.2.1 e.symm)
  rw [hk, show T (pt (col N1 X t0.val)) (pt (r0.val : ℝ)) (Ψ (x i)) = TT N1 M1 X t0 r0 (Ψ (x i)) from rfl, hl i,
    show TT N1 M1 X t0 r0 (l i • vec N1 M1 X C i) = l i * TT N1 M1 X t0 r0 (vec N1 M1 X C i) by simp only [TT, T, Pi.smul_apply, smul_eq_mul]; ring] at p1
  exact (mul_pos_iff_of_pos_right p2).1 ((mul_pos_iff_of_pos_left kp).1 p1)

/-! ### A set of cells from a further cap that is not a vertex -/

/-- in each row there are three valid columns, two of them neighbours -/
theorem nb_of {κ : Type} {C : κ → Ell} {K : κ → Prop} (hA : PT4.Acn.Sys N1 M1 X C K) (r : ZMod (mm M1)) : ∃ c c' : ZMod (nn N1 X), ok N1 M1 X C c r ∧ ok N1 M1 X C (c + 1) r ∧ ok N1 M1 X C c' r ∧ c' ≠ c ∧ c' ≠ c + 1 := by
  have hr := ZMod.val_lt r
  have er : ((r.val : ℕ) : ZMod (mm M1)) = r := ZMod.natCast_zmod_val r
  have s : ∀ q : ℕ, ((N1 + q + X.card : ℕ) : ZMod (nn N1 X)) + 1 = ((N1 + (q + 1) + X.card : ℕ) : ZMod (nn N1 X)) := by intro q; push_cast; ring
  have ne : ∀ a b : ℕ, a ≤ 100 → b ≤ 100 → a ≠ b → ((N1 + a + X.card : ℕ) : ZMod (nn N1 X)) ≠ ((N1 + b + X.card : ℕ) : ZMod (nn N1 X)) := fun a b ha hb h =>
    cast_ne (by simp only [nn]; omega) (by simp only [nn]; omega) (by omega)
  have key : ∀ a b : ℕ, a + 1 ≤ 100 → b ≤ 100 → b ≠ a → b ≠ a + 1 → (∀ q, (q = a ∨ q = a + 1 ∨ q = b) → ok N1 M1 X C ((N1 + q + X.card : ℕ) : ZMod (nn N1 X)) r) →
      ∃ c c' : ZMod (nn N1 X), ok N1 M1 X C c r ∧ ok N1 M1 X C (c + 1) r ∧ ok N1 M1 X C c' r ∧ c' ≠ c ∧ c' ≠ c + 1 := by
    intro a b ha hb h1 h2 h
    refine ⟨((N1 + a + X.card : ℕ) : ZMod (nn N1 X)), ((N1 + b + X.card : ℕ) : ZMod (nn N1 X)), h a (.inl rfl), ?_, h b (.inr (.inr rfl)), ne _ _ hb (by omega) h1, ?_⟩
    · rw [s]; exact h _ (.inr (.inl rfl))
    · rw [s]; exact ne _ _ hb ha h2
  by_cases hz : r.val < M1 ∨ M1 + 34 < r.val
  · refine key 96 98 (by omega) (by omega) (by omega) (by omega) fun q hq => ?_
    rw [← er]; exact PT4.Acn.ok1' hA (by omega) hz hr
  · push Not at hz
    rcases Nat.mod_two_eq_zero_or_one r.val with h | h
    · refine key 3 0 (by omega) (by omega) (by omega) (by omega) fun q hq => ?_
      rw [← er]; exact PT4.Acn.ok2' hA (by omega) (.inl ⟨h, by omega⟩)
    · refine key 0 2 (by omega) (by omega) (by omega) (by omega) fun q hq => ?_
      rw [← er]; exact PT4.Acn.ok2' hA (by omega) (.inr ⟨h, by omega⟩)

/-- the caps with one more function `w` that is not a vertex -/
def opt (w : Ell) (C : ι → Ell) : Option ι → Ell := fun o => o.elim w C

theorem ok_opt {w : Ell} {t : ZMod (nn N1 X)} {r : ZMod (mm M1)} : ok N1 M1 X (opt w C) t r ↔ ok N1 M1 X C t r ∧ 0 ≤ w.F (col N1 X t.val) (r.val : ℝ) := by
  constructor
  · intro h
    refine ⟨fun c => ?_, h (.inl none)⟩
    rcases c with i | d
    exacts [h (.inl (some i)), h (.inr d)]
  · rintro ⟨h, h'⟩ c
    rcases c with (_ | i) | d
    exacts [h', h (.inl i), h (.inr d)]

/-- the condition of the layout theorem for the caps with `w` -/
theorem sys_opt (hA : Sys0 N1 M1 X C) {w : Ell} (w0 : 0 < w.la ∧ 0 < w.mu) (w1 : ∀ x z : ℝ, (N1 : ℝ) ≤ x ∨ (M1 : ℝ) ≤ z → 0 < w.F x z)
    (w2 : ∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → w.F x z ≠ 0) (w3 : ∀ i, ∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (C i).F x z = 0 → 0 ≤ w.F x z) :
    PT4.Acn.Sys N1 M1 X (opt w C) (fun o => o.isSome) := by
  have h := toSys hA
  refine ⟨h.hX, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i); exacts [w0, h.ell i]
  · rintro (_ | i); exacts [w1, h.I1 i]
  · rintro (_ | i) (_ | j) x hx z hz e
    exacts [absurd e (w2 x hx z hz), absurd e (w2 x hx z hz), w3 i x hx z hz e, h.R i j x hx z hz e]
  · rintro (_ | i) hi
    · simp at hi
    · exact h.I3 i trivial

/-- **The cells at which `w` is not negative.** -/
theorem part_of (hA : Sys0 N1 M1 X C) {w : Ell} (w0 : 0 < w.la ∧ 0 < w.mu) (w1 : ∀ x z : ℝ, (N1 : ℝ) ≤ x ∨ (M1 : ℝ) ≤ z → 0 < w.F x z)
    (w2 : ∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → w.F x z ≠ 0) (w3 : ∀ i, ∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (C i).F x z = 0 → 0 ≤ w.F x z) :
    Part N1 M1 X C (fun t r => ok N1 M1 X C t r ∧ 0 ≤ w.F (col N1 X t.val) (r.val : ℝ)) := by
  have S := sys_opt hA w0 w1 w2 w3
  have L := PT4.Acn.layout S
  have e : ok N1 M1 X (opt w C) = fun t r => ok N1 M1 X C t r ∧ 0 ≤ w.F (col N1 X t.val) (r.val : ℝ) := by
    funext t r; exact propext ok_opt
  -- the names of the caps, without `w`
  let f : Kap ι N1 M1 X → Kap (Option ι) N1 M1 X := Sum.map some id
  have hf : ∀ c t r, rim N1 M1 X (opt w C) (f c) t r ↔ rim N1 M1 X C c t r := by
    rintro (i | d) t r <;> exact Iff.rfl
  have no : ∀ t r, ok N1 M1 X (opt w C) t r → ¬ rim N1 M1 X (opt w C) (.inl none) t r := by
    intro t r _ h
    have h : w.F (col N1 X t.val) (r.val : ℝ) = 0 := h
    obtain ⟨b1, b2⟩ := PT4.Acn.c1_box S (i := none) (t := t.val) (r := r.val) (le_of_eq h)
    exact w2 _ (cols_small hA.hX (ZMod.val_lt t) b1.le) _ b2.le h
  have back : ∀ c, (∃ t r, ok N1 M1 X (opt w C) t r ∧ rim N1 M1 X (opt w C) c t r) → ∃ c', c = f c' := by
    rintro ((_ | i) | d) ⟨t, r, o, h⟩
    exacts [absurd h (no t r o), ⟨.inl i, rfl⟩, ⟨.inr d, rfl⟩]
  have d1 : ∀ j, Three (ok N1 M1 X (opt w C)) (rim N1 M1 X (opt w C)) j → Three (ok N1 M1 X (opt w C)) (rim N1 M1 X C) j := by
    rintro j ⟨a1, a2, a3, i1, i2, i3, D1, D2, D3, A⟩
    have g : ∀ a i, Dom (ok N1 M1 X (opt w C)) (rim N1 M1 X (opt w C)) a i j → ∃ a', Dom (ok N1 M1 X (opt w C)) (rim N1 M1 X C) a' i j := by
      intro a i D
      obtain ⟨a', rfl⟩ := back a ⟨_, _, D.1.1, D.2.1.1⟩
      exact ⟨a', by simpa only [Dom, hf] using D⟩
    obtain ⟨b1, D1⟩ := g _ _ D1
    obtain ⟨b2, D2⟩ := g _ _ D2
    obtain ⟨b3, D3⟩ := g _ _ D3
    exact ⟨b1, b2, b3, i1, i2, i3, D1, D2, D3, A⟩
  have d2 : ∀ j, Three (fun r t => ok N1 M1 X (opt w C) t r) (fun c r t => rim N1 M1 X (opt w C) c t r) j → Three (fun r t => ok N1 M1 X (opt w C) t r) (fun c r t => rim N1 M1 X C c t r) j := by
    rintro j ⟨a1, a2, a3, i1, i2, i3, D1, D2, D3, A⟩
    have g : ∀ a i, Dom (fun r t => ok N1 M1 X (opt w C) t r) (fun c r t => rim N1 M1 X (opt w C) c t r) a i j → ∃ a', Dom (fun r t => ok N1 M1 X (opt w C) t r) (fun c r t => rim N1 M1 X C c t r) a' i j := by
      intro a i D
      obtain ⟨a', rfl⟩ := back a ⟨_, _, D.1.1, D.2.1.1⟩
      exact ⟨a', by simpa only [Dom, hf] using D⟩
    obtain ⟨b1, D1⟩ := g _ _ D1
    obtain ⟨b2, D2⟩ := g _ _ D2
    obtain ⟨b3, D3⟩ := g _ _ D3
    exact ⟨b1, b2, b3, i1, i2, i3, D1, D2, D3, A⟩
  rw [← e]
  refine ⟨fun t r h => (ok_opt.1 h).1, fun c t r h => L.rim_ok (f c) t r ((hf c t r).2 h), fun c => ?_, L.row, L.colu, ?_, ?_, L.conn, nb_of S⟩
  · obtain ⟨t, r, o, h⟩ := L.off (f c)
    exact ⟨t, r, o, fun h' => h ((hf c t r).2 h')⟩
  · obtain ⟨j₀, h⟩ := L.dom
    exact ⟨j₀, fun j a b c => d1 j (h j a b c)⟩
  · obtain ⟨j₀, h⟩ := L.dom'
    exact ⟨j₀, fun j a b c => d2 j (h j a b c)⟩

end

end PT4.Cls

namespace PT4.PapLay

open PT4.Arith (Ell pt nn mm col colSet Kap Vtx cap cap0 vec pol ok rim Inc Ix0 TT hgt Cols Layout Exist)
open PT4.Cls (Sys0 layout0 exist Part part_first part_close)
open UniquePolytopes.PairSpan

variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset Ell}

/-- the pair in a space of dimension 5, from the cells of `Q` -/
theorem part_five (hs : System N1 M1 Y C₁) {Q : ZMod (nn N1 Y) → ZMod (mm M1) → Prop} (q : Part N1 M1 Y (fam C₁) Q) {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x : Vtx {w // w ∈ C₁} N1 M1 Y → E} {F : ZMod (nn N1 Y) → ZMod (mm M1) → Dual ℝ E} (hd : finrank ℝ E = 5)
    (hF' : ∀ t r, Q t r → ∀ i, 0 ≤ F t r (x i) ∧ (F t r (x i) = 0 ↔ Inc N1 M1 Y (fam C₁) t r i)) : ∃ Ψ : E ≃ₗ[ℝ] (Fin 5 → ℝ), ∃ l : Vtx {w // w ∈ C₁} N1 M1 Y → ℝ, (∀ i, 0 < l i) ∧ ∀ i, Ψ (x i) = l i • vec N1 M1 Y (fam C₁) i := by
  have L := layout0 (sys0 hs)
  have hg : PT4.Arith.Good N1 Y := hs.hY
  obtain ⟨a₀, hR, Ψ, hΨ⟩ := PT4.Cls.part_first L q (fun k x hx e => (hs.hY x hx).2.2 k (by exact_mod_cast e)) (fun a => ∀ t, a t = pt (col N1 Y t.val))
    (fun a pa ints caps => by
      let α : ℝ → ℝ × ℝ := fun y => a ((PT4.Arith.puCidx N1 Y y : ℕ) : ZMod (nn N1 Y))
      have back : ∀ t < nn N1 Y, α (col N1 Y t) = a (t : ZMod (nn N1 Y)) := by
        intro t ht
        obtain ⟨h1, h2⟩ := PT4.Arith.puCidxSpec L (PT4.Arith.col_mem hg ht)
        show a _ = a _
        rw [PT4.Arith.puColInj L h1 ht h2]
      have aint : ∀ k : ℕ, k ≤ N1 + 100 → α k = ((k : ℝ), (k : ℝ) ^ 2) := by
        intro k hk
        obtain ⟨t, ht, e⟩ := PT4.Arith.col_surj hg (x := (k : ℝ)) (Or.inr ⟨k, hk, rfl⟩)
        rw [← e, back t ht, ints _ k (by rw [vt ht, e]), e]; rfl
      have H := hs.A4 α (by
          intro t ht
          obtain ⟨u, v, w, H⟩ := polygon_of_Poly pa t ht
          refine ⟨u, v, w, fun s hs' => ?_⟩
          have := H s hs'
          simp only [back s hs']
          exact this) aint
        (by
          intro w hw
          obtain ⟨f, g, h⟩ := caps ⟨w, hw⟩
          have val : ∀ t < nn N1 Y, ∀ r < mm M1, PT4.Arith.aff f (α (col N1 Y t)) + (g 0 + g 1 * row r + g 2 * row r ^ 2) =
              PT4.Arith.aff f (a (t : ZMod (nn N1 Y))) + PT4.Arith.aff g (pt (((r : ZMod (mm M1))).val : ℝ)) := by
            intro t ht r hr
            rw [back t ht, vr hr]; rfl
          refine ⟨f, g, fun t ht r hr h0 => ?_, ?_⟩
          · have rm : rim N1 M1 Y (fam C₁) (.inl ⟨w, hw⟩) (t : ZMod (nn N1 Y)) (r : ZMod (mm M1)) := (rim_iff (κ := .inl ⟨w, hw⟩) ht hr).1 h0
            rw [val t ht r hr]
            exact (h _ _ (q.rim_ok _ _ _ rm)).2.2 rm
          · obtain ⟨t, r, o, nr⟩ := q.off (.inl ⟨w, hw⟩)
            refine ⟨t.val, ZMod.val_lt t, r.val, ZMod.val_lt r, ?_⟩
            rw [val _ (ZMod.val_lt t) _ (ZMod.val_lt r), ZMod.natCast_zmod_val t, ZMod.natCast_zmod_val r]
            exact fun e => nr ((h t r o).2.1 e))
      intro t
      have ht : t.val < nn N1 Y := ZMod.val_lt t
      have e : ((t.val : ℕ) : ZMod (nn N1 Y)) = t := ZMod.natCast_zmod_val t
      rcases PT4.Arith.col_mem hg ht with h | ⟨k, _, h⟩
      · have := H _ h
        rw [back _ ht, e] at this
        exact this
      · rw [ints t k h, h]) hd hF'
  obtain ⟨l, h1, h2⟩ := PT4.Cls.part_close (sys0 hs) L q hF' Ψ fun t r o => by rw [← hR t]; exact hΨ t r o
  exact ⟨Ψ, l, h1, h2⟩

/-- **A pair in a larger space, known at the cells of `Q` only.** See the head of the file. -/
theorem part_any (hs : System N1 M1 Y C₁) {Q : ZMod (nn N1 Y) → ZMod (mm M1) → Prop} (q : Part N1 M1 Y (fam C₁) Q) {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x : Vtx {w // w ∈ C₁} N1 M1 Y → E} {F : ZMod (nn N1 Y) → ZMod (mm M1) → Dual ℝ E}
    (hF' : ∀ t r, Q t r → ∀ i, 0 ≤ F t r (x i) ∧ (F t r (x i) = 0 ↔ Inc N1 M1 Y (fam C₁) t r i))
    (Z : ZMod (nn N1 Y) → ZMod (mm M1) → Submodule ℝ E) (dim : ∀ t r, Q t r → finrank ℝ (Z t r) ≤ 4)
    (mem : ∀ t r, Q t r → ∀ i, Inc N1 M1 Y (fam C₁) t r i → x i ∈ Z t r) :
    ∃ g : (Fin 5 → ℝ) →ₗ[ℝ] E, Function.Injective g ∧ ∃ l : Vtx {w // w ∈ C₁} N1 M1 Y → ℝ, (∀ i, 0 < l i) ∧ ∀ i, x i = l i • g (vec N1 M1 Y (fam C₁) i) := by
  have L := layout0 (sys0 hs)
  have hn3 : 3 ≤ nn N1 Y := by simp only [nn]; omega
  have hn : 4 ≤ nn N1 Y := by simp only [nn]; omega
  have hm : 4 ≤ mm M1 := by simp only [mm]; omega
  have hS : PT4.Red.Side (fun t => (x (Sum.inl t))) (fun r => (x (Sum.inr (Sum.inl r))))
      (fun c => (x (Sum.inr (Sum.inr c)))) F Q (rim N1 M1 Y (fam C₁)) :=
    { fv := fun t r o i => hF' t r o (Sum.inl i)
      fu := fun t r o j => hF' t r o (Sum.inr (Sum.inl j))
      fw := fun t r o c => hF' t r o (Sum.inr (Sum.inr c))
      off := q.off
      row := q.row
      dom := q.dom }
  have hS' : PT4.Red.Side (fun r => (x (Sum.inr (Sum.inl r)))) (fun t => (x (Sum.inl t)))
      (fun c => (x (Sum.inr (Sum.inr c)))) (fun r t => F t r) (fun r t => Q t r)
      (fun c r t => rim N1 M1 Y (fam C₁) c t r) :=
    { fv := fun r t o j => hF' t r o (Sum.inr (Sum.inl j))
      fu := fun r t o i => hF' t r o (Sum.inl i)
      fw := fun r t o c => hF' t r o (Sum.inr (Sum.inr c))
      off := fun c => by obtain ⟨t, r, o, nr⟩ := q.off c; exact ⟨r, t, o, nr⟩
      row := q.colu
      dom := q.dom' }
  have z : Sp Q (rim N1 M1 Y (fam C₁)) Z (fun t => x (Sum.inl t)) (fun r => x (Sum.inr (Sum.inl r))) (fun c => x (Sum.inr (Sum.inr c))) :=
    ⟨dim, fun t r o i => mem t r o (Sum.inl i), fun t r o j => mem t r o (Sum.inr (Sum.inl j)), fun t r o c => mem t r o (Sum.inr (Sum.inr c))⟩
  have hr : ∀ c, ∃ t r, Q t r ∧ rim N1 M1 Y (fam C₁) c t r := by
    intro c
    by_contra hc
    push Not at hc
    have no : ∀ t r, ¬ rim N1 M1 Y (fam C₁) c t r := fun t r h => hc t r (q.rim_ok c t r h) h
    obtain ⟨k, hk⟩ := L.ker c ![1, 0, 0, 0, 0] fun t r h => absurd h (no t r)
    obtain ⟨k', hk'⟩ := L.ker c ![0, 1, 0, 0, 0] fun t r h => absurd h (no t r)
    have a0 := congrFun hk 0; have a1 := congrFun hk 1; have b0 := congrFun hk' 0; have b1 := congrFun hk' 1
    simp only [Pi.smul_apply, smul_eq_mul] at a0 a1 b0 b1
    simp at a0 a1 b0 b1
    rcases a1 with h | h
    · rw [h] at a0; simp at a0
    · rw [h] at b1; simp at b1
  obtain ⟨d5, hW⟩ := dim5 hn hm hS hS' q.conn z hr
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range fun t => x (Sum.inl t)) ⊔ Submodule.span ℝ (Set.range fun r => x (Sum.inr (Sum.inl r)))
  have hx : ∀ i, x i ∈ S := by
    rintro (t | r | c)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨t, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨r, rfl⟩)
    · exact hW c
  obtain ⟨Ψ, l, lp, hl⟩ := part_five hs q (E := S) (x := fun i => ⟨x i, hx i⟩) (F := fun t r => (F t r).comp S.subtype) d5 (fun t r o i => hF' t r o i)
  refine ⟨S.subtype.comp Ψ.symm.toLinearMap, S.injective_subtype.comp Ψ.symm.injective, l, lp, fun i => ?_⟩
  have : (⟨x i, hx i⟩ : S) = l i • Ψ.symm (vec N1 M1 Y (fam C₁) i) := by rw [← map_smul, ← hl, LinearEquiv.symm_apply_apply]
  simpa using congrArg S.subtype this

end PT4.PapLay

#print axioms PT4.PapLay.part_any
#print axioms PT4.Cls.part_of
