/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.ShortProofs.Admissible
public import CountingPolytopes.ShortProofs.LinkingCaps
public import CountingPolytopes.ShortProofs.RaysInBox
public import Library.CapsAllDims.Pack

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Lemma 5.5 of "Projective uniqueness and the number of convex polytopes": one vector in each of M disjoint boxes

=== HAND PROOF
Printed: Lemma 5.5. Let Rθ ≤ 1/(10k) and M ≤ ⌊L/(3R)⌋^k. If δ = 1, let also R ≥ 2 and M ≥ 2. We take M of these boxes. For δ = 0 we choose a vector as in Lemma 5.1 in each box. For δ = 1 we take the linking caps b_c in the first two boxes Q(c) and choose a vector as in Lemma 5.2 in each other box. These M vectors are admissible.
Here n ≥ 200 is a prime number, L = ⌊n/16⌋ and h_0 = (n+1)/2. The set Ω_0 consists of the t with t_1 in h_0 + {0, ..., L-1} and t_l in {0, ..., L-1} for l ≥ 2. "These boxes" are ⌊L/(3R)⌋^k disjoint boxes in Ω_0 that are fixed for given n and R.

1. The boxes. Divide {0, ..., L-1} into ⌊L/(3R)⌋ blocks of length 3R. Let the centre of a box have, at each place, the residue number ⌊3R/2⌋ in one of these blocks, and add h_0 at the first place. An integer a with |a| < 3R/2 satisfies 0 ≤ ⌊3R/2⌋ + a < 3R. So all cells of the box are in the chosen blocks, and the box is in Ω_0. Two boxes with a common cell have the same block at each place, so they are equal.

2. Ω_0 is in the free region. For t in Ω_0 and l ≥ 2 the class t_1 - 3 t_l is between h_0 - 3(L-1) ≥ 52 and h_0 + L - 1 ≤ n - 5, because n ≥ 200.

3. The holes. All vectors have h > 0. By Lemmas 5.1, 5.2 and 5.3 the form of the centre is negative at the vector, and each cell with a form ≤ 0 at the vector is over its box. For the linking caps this uses 2 < 3R/2. The boxes are disjoint and in the free region. This is (i) of Definition 3.2.

4. The zero cells are valid. Let the form of a cell be 0 at one of the vectors. By step 3 the cell is over the box of this vector. So it is in the free region, and it is in no hole of a pair cap. If it were in the hole of another vector, then it would be over a second box, which is not possible. It is not in the hole of the vector itself, because the form is 0 there. So the cell is valid.

5. By Lemmas 5.1, 5.2 and 5.3 there are d cells with independent forms that are 0 at the vector. By step 4 they are valid. This is (ii). For a linking cap and each sign, Lemma 5.3 gives 2k such cells with independent forms T_t, u > 0, and y, y' independent for two different centres. This is (iii).

=== STATEMENTS
* families_even_paper : Lemma 5.5 for d = 2k, k = m + 1, R ≥ 1. * families_odd_paper : Lemma 5.5 for d = 2k + 1, R ≥ 2, M ≥ 2 and n odd.
Each statement says: there are ⌊L/(3R)⌋^k centres c with disjoint boxes in Ω_0, such that for each choice of M of them (an injective map σ from the numbers 0, ..., M-1) and each choice of the vectors as in the lemma, the M vectors are admissible. "A vector as in Lemma 5.1" is a vector of the ray `capRay` for a choice of the offsets in `Ch`, and "a vector as in Lemma 5.2" is a vector of the ray `capRayO` for a choice in `ChO`. `Short.Link.cap c` is the linking cap b_c.
The conclusion gives the printed form of Definition 3.2 (`AdmPE`, `AdmPO`) and the equivalent kernel form (`AdmE`, `AdmO`), which Proposition 3.5 and Theorem 4.1 use.
* boxes : step 1. * om0_free : step 2. * adm_even_gen, adm_odd_gen : steps 3 and 4. * link_props : Lemma 5.3 in the form of steps 3 and 5.
* adm_even_boxes, adm_odd_boxes : the lemma for any disjoint boxes in the free region.
Differences from the paper.
1. The paper fixes the boxes. Lean says that boxes with the printed properties exist and proves the lemma for all choices from them.
2. The bound M ≤ ⌊L/(3R)⌋^k is in the injective map σ: such a map exists if and only if the bound holds.
3. The paper has n prime. Lean uses only n ≥ 200, and for odd d that n is odd.
4. For odd d Lean writes a vector (y; u; h) in the coordinates ((y; h - u), 2u). The first two boxes have the numbers 0 and 1.
5. Lean allows k = 1. The paper has k ≥ 2.
-/

open Module

namespace Short.Fam
open PT4.Dim PT4.Cap Short.Box Short.Rays Short.Adm PT4.Dim.DLk

variable {n m : ℕ} {κ : Type}

/-! ## 1. The boxes -/

/-- the set `Ω₀`, with `h₀ = (n+1)/2` and `L = ⌊n/16⌋`: `t_1 ∈ h₀ + {0, …, L-1}` and `t_l ∈ {0, …, L-1}` for `l ≥ 2` -/
def Om0 (t : Ce (m + 1) n) : Prop := (∃ j : ℕ, j < n / 16 ∧ t 0 = (((n + 1) / 2 + j : ℕ) : ZMod n)) ∧ ∀ l : Fin m, ∃ j : ℕ, j < n / 16 ∧ t l.succ = (j : ZMod n)

/-- `Ω₀` is in the free region -/
theorem om0_free (hn : 200 ≤ n) {t : Ce (m + 1) n} (h : Om0 t) : Fr t := by
  obtain ⟨⟨j, hj, h0⟩, h1⟩ := h
  intro l
  obtain ⟨i, hi, h2⟩ := h1 l
  refine ⟨(n + 1) / 2 + j - 3 * i, by omega, by omega, ?_⟩
  rw [h0, h2, Nat.cast_sub (by omega)]
  push_cast; ring

theorem block' {l l' X u u' : ℤ} (h : l * X + u = l' * X + u') (u0 : 0 ≤ u) (u1 : u < X) (v0 : 0 ≤ u') (v1 : u' < X) : l = l' := by
  rcases lt_trichotomy l l' with h1 | h1 | h1
  · exfalso
    have : (l + 1) * X ≤ l' * X := mul_le_mul_of_nonneg_right (by omega) (by linarith)
    linarith
  · exact h1
  · exfalso
    have : (l' + 1) * X ≤ l * X := mul_le_mul_of_nonneg_right (by omega) (by linarith)
    linarith

/-- **the disjoint boxes**: `Ω₀` contains `⌊L/(3R)⌋^k` disjoint boxes -/
theorem boxes (hn : 200 ≤ n) (R : ℕ) : ∃ c : Fin ((n / 16 / (3 * R)) ^ (m + 1)) → Ce (m + 1) n,
    (∀ i t, InBox R (c i) t → Om0 t) ∧ ∀ i j t, InBox R (c i) t → InBox R (c j) t → i = j := by
  obtain ⟨X, hX⟩ : ∃ X, X = 3 * R := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = n / 16 := ⟨_, rfl⟩
  rw [← hX, ← hL]
  let φ : Fin ((L / X) ^ (m + 1)) ≃ (Fin (m + 1) → Fin (L / X)) := Fintype.equivOfCardEq (by simp)
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = ((X / 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  -- an offset of a box, as an integer
  have off : ∀ a : ℤ, |(a : ℝ)| < 3 / 2 * R → 0 ≤ Y + a ∧ Y + a < X := by
    intro a ha
    obtain ⟨a0, a1⟩ := abs_lt.1 ha
    have b0 : -(X : ℤ) < 2 * a := by
      have : -((3 * R : ℕ) : ℝ) < 2 * (a : ℝ) := by push_cast; linarith
      rw [hX]; exact_mod_cast this
    have b1 : 2 * a < (X : ℤ) := by
      have : 2 * (a : ℝ) < ((3 * R : ℕ) : ℝ) := by push_cast; linarith
      rw [hX]; exact_mod_cast this
    omega
  have hl : ∀ l : Fin (L / X), ((l : ℕ) : ℤ) * X + X ≤ L := by
    intro l
    have h1 : ((l : ℕ) + 1) * X ≤ L := (Nat.mul_le_mul_right _ l.2).trans (Nat.div_mul_le_self _ _)
    have h2 : (((l : ℕ) + 1 : ℕ) : ℤ) * X ≤ L := by exact_mod_cast h1
    push_cast at h2; linarith
  let b : Fin (m + 1) → ℤ := fun j => if j = 0 then (((n + 1) / 2 : ℕ) : ℤ) else 0
  let P : Fin ((L / X) ^ (m + 1)) → Fin (m + 1) → ℤ → ℤ := fun i j a => b j + ((((φ i j : Fin (L / X)) : ℕ) : ℤ) * X + (Y + a))
  let c : Fin ((L / X) ^ (m + 1)) → Ce (m + 1) n := fun i j => ((P i j 0 : ℤ) : ZMod n)
  have e : ∀ i j (a : ℤ), c i j + (a : ZMod n) = ((P i j a : ℤ) : ZMod n) := by
    intro i j a; simp only [c, P]; push_cast; ring
  have r : ∀ i j (a : ℤ), |(a : ℝ)| < 3 / 2 * R → 0 ≤ P i j a - b j ∧ P i j a - b j < L := by
    intro i j a ha
    obtain ⟨a0, a1⟩ := off a ha
    have h1 := hl (φ i j)
    have h0 : 0 ≤ (((φ i j : Fin (L / X)) : ℕ) : ℤ) * X := by positivity
    simp only [P]
    constructor <;> linarith
  have hb : ∀ j, 0 ≤ b j ∧ b j + L ≤ n := by
    intro j; simp only [b]; split_ifs <;> constructor <;> omega
  refine ⟨c, fun i t ⟨a, ha, ht⟩ => ⟨?_, fun l => ?_⟩, fun i i' t ⟨a, ha, ht⟩ ⟨a', ha', ht'⟩ => ?_⟩
  · have h0 := r i 0 (a 0) (ha 0)
    have b0 : b 0 = (((n + 1) / 2 : ℕ) : ℤ) := ite_eq_left rfl
    rw [b0] at h0
    refine ⟨(P i 0 (a 0) - (((n + 1) / 2 : ℕ) : ℤ)).toNat, by omega, ?_⟩
    rw [ht, e, Nat.cast_add, ← Int.cast_natCast (_ : ℤ).toNat, Int.toNat_of_nonneg h0.1, Int.cast_sub, Int.cast_natCast]
    ring
  · have h1 := r i l.succ (a l.succ) (ha l.succ)
    have b1 : b l.succ = 0 := ite_eq_right (Fin.succ_ne_zero l)
    rw [b1, sub_zero] at h1
    refine ⟨(P i l.succ (a l.succ)).toNat, by omega, ?_⟩
    rw [ht, e, ← Int.cast_natCast (_ : ℤ).toNat, Int.toNat_of_nonneg h1.1]
  · refine φ.injective (funext fun j => Fin.ext ?_)
    have h := ht' j
    rw [ht, e, e] at h
    have h0 := r i j _ (ha j)
    have h1 := r i' j _ (ha' j)
    have h2 := hb j
    have h3 : P i j (a j) = P i' j (a' j) := DPack.eq_mod h (by linarith) (by linarith) (by linarith) (by linarith)
    obtain ⟨a0, a1⟩ := off _ (ha j)
    obtain ⟨a0', a1'⟩ := off _ (ha' j)
    have h4 : (((φ i j : Fin (L / X)) : ℕ) : ℤ) = (((φ i' j : Fin (L / X)) : ℕ) : ℤ) := by
      refine block' (X := X) (u := Y + a j) (u' := Y + a' j) ?_ a0 a1 a0' a1'
      simp only [P] at h3; linarith
    exact_mod_cast h4

/-! ## 2. One vector in each of some disjoint sets of the free region -/

/-- the argument of the proof, even `d`: the zero cells of a vector are valid -/
theorem adm_even_gen (B : κ → Ce (m + 1) n → Prop) (c1 : ∀ i t, B i t → Fr t) (c2 : ∀ i j t, B i t → B j t → i = j) (w : κ → Sp (m + 1))
    (ht : ∀ i, 0 < (w i).2) (ne : ∀ i, ∃ t : Ce (m + 1) n, TT t (w i) < 0) (box : ∀ i (t : Ce (m + 1) n), TT t (w i) ≤ 0 → B i t)
    (ker : ∀ i (x : Sp (m + 1)), (∀ t : Ce (m + 1) n, TT t (w i) = 0 → TT t x = 0) → ∃ r : ℝ, x = r • w i) : AdmE n w := by
  refine ⟨ht, ne, fun a b t h h' => c2 a b t (box a t h.le) (box b t h'.le), fun a t h => c1 a t (box a t h.le), fun a x h => ker a x fun t h0 => ?_⟩
  have b1 := box a t h0.le
  refine h t ⟨CoreG.fr_fvd (c1 a t b1), fun b => ?_⟩ h0
  by_contra hneg
  have hlt := not_le.1 hneg
  have := c2 a b t b1 (box b t hlt.le)
  subst this
  rw [h0] at hlt
  exact lt_irrefl _ hlt

/-- the argument of the proof, odd `d` -/
theorem adm_odd_gen (B : κ → Ce (m + 1) n → Prop) (c1 : ∀ i t, B i t → Fr t) (c2 : ∀ i j t, B i t → B j t → i = j) (w : κ → Sp (m + 1) × ℝ)
    (ht : ∀ i, 0 < 2 * (w i).1.2 + (w i).2) (ne : ∀ i, ∃ s : Ce (m + 1) n × Bool, TO s (w i) < 0) (box : ∀ i (s : Ce (m + 1) n × Bool), TO s (w i) ≤ 0 → B i s.1)
    (ker : ∀ i (x : Sp (m + 1) × ℝ), (∀ s : Ce (m + 1) n × Bool, TO s (w i) = 0 → TO s x = 0) → ∃ r : ℝ, x = r • w i) (a b : κ)
    (hl : ∀ i, i = a ∨ i = b → (w i).2 ≠ 0 ∧ (∀ x : Sp (m + 1), (∀ t : Ce (m + 1) n, TO (t, false) (w i) = 0 → TT t x = 0) → ∃ r : ℝ, x = r • (w i).1) ∧
      ∀ x : Sp (m + 1), (∀ t : Ce (m + 1) n, TO (t, true) (w i) = 0 → TT t x = 0) → ∃ r : ℝ, x = r • ((w i).1 + (w i).2 • ctrS (m + 1)))
    (hab : ∀ r s : ℝ, r • (w a).1.1 = s • (w b).1.1 → r = 0 ∧ s = 0) : AdmO n w := by
  have val : ∀ i (s : Ce (m + 1) n × Bool), TO s (w i) = 0 → Vlo w s := by
    intro i s hs
    have b1 := box i s hs.le
    refine ⟨CoreG.fr_fvd (c1 i s.1 b1), fun j => ?_⟩
    by_contra hneg
    have hlt := not_le.1 hneg
    have := c2 i j s.1 b1 (box j s hlt.le)
    subst this
    rw [hs] at hlt
    exact lt_irrefl _ hlt
  have lk : ∀ i, i = a ∨ i = b → Lk n w i := fun i hi =>
    ⟨(hl i hi).1, fun x h => (hl i hi).2.1 x fun t h0 => h t (val i _ h0) h0, fun x h => (hl i hi).2.2 x fun t h0 => h t (val i _ h0) h0⟩
  exact ⟨ht, ne, fun i j s h h' => c2 i j s.1 (box i s h.le) (box j s h'.le), fun i s h => c1 i s.1 (box i s h.le),
    fun i x h => ker i x fun s hs => h s (val i s hs) hs, a, b, lk a (.inl rfl), lk b (.inr rfl), hab⟩

/-- what the proof uses of the linking cap `b_c` (Lemma 5.3) -/
theorem link_props [NeZero n] {k R : ℕ} (hk : 1 ≤ k) (hn : 55 ≤ n) (ho : Odd n) (hR : 2 ≤ R) (c : Ce k n) :
    0 < 2 * (Short.Link.cap c).1.2 + (Short.Link.cap c).2 ∧ TO (c, false) (Short.Link.cap c) < 0 ∧ (∀ s : Ce k n × Bool, TO s (Short.Link.cap c) ≤ 0 → InBox R c s.1) ∧
    (∀ x : Sp k × ℝ, (∀ s : Ce k n × Bool, TO s (Short.Link.cap c) = 0 → TO s x = 0) → ∃ r : ℝ, x = r • Short.Link.cap c) ∧ (Short.Link.cap c).2 ≠ 0 ∧
    (∀ x : Sp k, (∀ t : Ce k n, TO (t, false) (Short.Link.cap c) = 0 → TT t x = 0) → ∃ r : ℝ, x = r • (Short.Link.cap c).1) ∧
    ∀ x : Sp k, (∀ t : Ce k n, TO (t, true) (Short.Link.cap c) = 0 → TT t x = 0) → ∃ r : ℝ, x = r • ((Short.Link.cap c).1 + (Short.Link.cap c).2 • ctrS k) := by
  obtain ⟨up, high, -, neg, loc, i2, i1, z, id⟩ := (Short.Link.linking_caps_paper hk hn ho).1 c
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hc : Fintype.card (Fin k × Bool) = 2 * k := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have f1 : finrank ℝ (Sp k) = Fintype.card (Fin k × Bool) + 1 := by rw [hc, CoreG.finrank_Sp]
  have f2 : finrank ℝ (Sp k × ℝ) = Fintype.card (Option (Fin k × Bool)) + 1 := by rw [Module.finrank_prod, f1, Module.finrank_self, Fintype.card_option]
  have n0 : TT c (Short.Link.cap c).1 ≠ 0 := by rw [← TO_false]; exact (neg false).ne
  have n1 : TT c ((Short.Link.cap c).1 + (Short.Link.cap c).2 • ctrS k) ≠ 0 := by rw [Short.Link.minus_projection]; exact (neg true).ne
  refine ⟨high, neg false, ?_, ?_, up.ne', ?_, ?_⟩
  · rintro ⟨t, b⟩ ht
    refine ⟨fun i => (t i - c i).valMinAbs, fun i => ?_, fun i => by simp⟩
    have h : |((t i - c i).valMinAbs : ℝ)| ≤ 2 := by exact_mod_cast loc t b ht i
    linarith
  · intro x hx
    refine ker_line _ f2 id (fun e => (neg false).ne (by rw [e, map_zero])) ?_ x ?_
    · rintro (_ | p)
      · exact (z ⟨0, hk⟩ true).2
      · exact (z p.1 p.2).1
    · rintro (_ | p)
      · exact hx _ (z ⟨0, hk⟩ true).2
      · exact hx _ (z p.1 p.2).1
  · intro x hx
    exact ker_line _ f1 i2 (fun e => n0 (by rw [e, map_zero])) (fun p => by rw [← TO_false]; exact (z p.1 p.2).1) x fun p => hx _ (z p.1 p.2).1
  · intro x hx
    exact ker_line _ f1 i1 (fun e => n1 (by rw [e, map_zero])) (fun p => by rw [Short.Link.minus_projection]; exact (z p.1 p.2).2) x fun p => hx _ (z p.1 p.2).2

/-! ## 3. Lemma 5.5 -/

/-- Lemma 5.5 for any disjoint boxes in the free region, even `d` -/
theorem adm_even_boxes [NeZero n] {R : ℕ} (hR : 1 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * ((m + 1 : ℕ) : ℝ))) (c : κ → Ce (m + 1) n) (c1 : ∀ i t, InBox R (c i) t → Fr t)
    (c2 : ∀ i j t, InBox R (c i) t → InBox R (c j) t → i = j) (w : κ → Sp (m + 1)) (hw : ∀ i, ∃ e ∈ Ch (m + 1) R, w i ∈ capRay R (c i) e) : AdmE n w := by
  choose e he hw using hw
  have props := fun i => (capRay_props (by omega) hR hr (c i) (e i) (he i)).2.2 (w i) (hw i)
  exact adm_even_gen (fun i => InBox R (c i)) c1 c2 w (fun i => (props i).1) (fun i => ⟨c i, (hw i).2⟩) (fun i => (props i).2.1) fun i x hx =>
    (props i).2.2.1 x fun l b => hx _ ((hw i).1 l b)

/-- Lemma 5.5 for any disjoint boxes in the free region, odd `d`; `a` and `b` are the names of the two boxes with the linking caps -/
theorem adm_odd_boxes [NeZero n] (hn : 55 ≤ n) (ho : Odd n) {R : ℕ} (hR : 2 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * ((m + 1 : ℕ) : ℝ))) (c : κ → Ce (m + 1) n)
    (c1 : ∀ i t, InBox R (c i) t → Fr t) (c2 : ∀ i j t, InBox R (c i) t → InBox R (c j) t → i = j) (w : κ → Sp (m + 1) × ℝ) (a b : κ) (hab : a ≠ b)
    (wa : w a = Short.Link.cap (c a)) (wb : w b = Short.Link.cap (c b)) (hw : ∀ i, i ≠ a → i ≠ b → ∃ e ∈ ChO (m + 1) R, w i ∈ capRayO R (c i) e.1 e.2) : AdmO n w := by
  have hk : 1 ≤ m + 1 := by omega
  have lp := fun i => link_props (R := R) hk hn ho hR (c i)
  have all : ∀ i, 0 < 2 * (w i).1.2 + (w i).2 ∧ TO (c i, false) (w i) < 0 ∧ (∀ s : Ce (m + 1) n × Bool, TO s (w i) ≤ 0 → InBox R (c i) s.1) ∧
      ∀ x : Sp (m + 1) × ℝ, (∀ s : Ce (m + 1) n × Bool, TO s (w i) = 0 → TO s x = 0) → ∃ r : ℝ, x = r • w i := by
    intro i
    by_cases ha : i = a
    · subst ha; rw [wa]; exact ⟨(lp i).1, (lp i).2.1, (lp i).2.2.1, (lp i).2.2.2.1⟩
    · by_cases hb : i = b
      · subst hb; rw [wb]; exact ⟨(lp i).1, (lp i).2.1, (lp i).2.2.1, (lp i).2.2.2.1⟩
      · obtain ⟨e, he, hi⟩ := hw i ha hb
        have p := (capRayO_props hk (by omega) hr (c i) e.1 he.1 e.2 he.2).2.2 (w i) hi
        exact ⟨p.1, hi.2, p.2.1, fun x hx => p.2.2.1 x fun o => hx _ (hi.1 o)⟩
  refine adm_odd_gen (fun i => InBox R (c i)) c1 c2 w (fun i => (all i).1) (fun i => ⟨_, (all i).2.1⟩) (fun i => (all i).2.2.1) (fun i => (all i).2.2.2) a b ?_ ?_
  · rintro i (rfl | rfl)
    · rw [wa]; exact (lp i).2.2.2.2
    · rw [wb]; exact (lp i).2.2.2.2
  · rw [wa, wb]
    refine (Short.Link.linking_caps_paper hk hn ho).2 _ _ fun h => hab ?_
    have self : ∀ i, InBox R (c i) (c i) := fun i => (all i).2.2.1 (c i, false) (all i).2.1.le
    exact c2 a b _ (self a) (h ▸ self b)

/-- **Lemma 5.5, even `d = 2k`, `k = m + 1`, for each integer `R ≥ 1` with `Rθ ≤ 1/(10k)`.** -/
theorem families_even_paper [NeZero n] (hn : 200 ≤ n) {R : ℕ} (hR : 1 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * ((m + 1 : ℕ) : ℝ))) :
    ∃ c : Fin ((n / 16 / (3 * R)) ^ (m + 1)) → Ce (m + 1) n,
      (∀ i t, InBox R (c i) t → Om0 t) ∧ (∀ i j t, InBox R (c i) t → InBox R (c j) t → i = j) ∧
      ∀ (M : ℕ) (σ : Fin M → Fin ((n / 16 / (3 * R)) ^ (m + 1))), Function.Injective σ → ∀ w : Fin M → Sp (m + 1),
        (∀ i, ∃ e ∈ Ch (m + 1) R, w i ∈ capRay R (c (σ i)) e) → AdmPE n w ∧ AdmE n w := by
  obtain ⟨c, h1, h2⟩ := boxes (n := n) (m := m) hn R
  refine ⟨c, h1, h2, fun M σ hσ w hw => ?_⟩
  have := adm_even_boxes hR hr (fun i => c (σ i)) (fun i t h => om0_free hn (h1 _ t h)) (fun i j t h h' => hσ (h2 _ _ t h h')) w hw
  exact ⟨(admE_iff w).1 this, this⟩

/-- **Lemma 5.5, odd `d = 2k + 1`, for each integer `R ≥ 2` with `Rθ ≤ 1/(10k)`.** The first two boxes get their linking caps. -/
theorem families_odd_paper [NeZero n] (hn : 200 ≤ n) (ho : Odd n) {R : ℕ} (hR : 2 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * ((m + 1 : ℕ) : ℝ))) :
    ∃ c : Fin ((n / 16 / (3 * R)) ^ (m + 1)) → Ce (m + 1) n,
      (∀ i t, InBox R (c i) t → Om0 t) ∧ (∀ i j t, InBox R (c i) t → InBox R (c j) t → i = j) ∧
      ∀ (M : ℕ) (hM : 2 ≤ M) (σ : Fin M → Fin ((n / 16 / (3 * R)) ^ (m + 1))), Function.Injective σ → ∀ w : Fin M → Sp (m + 1) × ℝ,
        w ⟨0, by omega⟩ = Short.Link.cap (c (σ ⟨0, by omega⟩)) → w ⟨1, by omega⟩ = Short.Link.cap (c (σ ⟨1, by omega⟩)) →
        (∀ i : Fin M, 2 ≤ (i : ℕ) → ∃ e ∈ ChO (m + 1) R, w i ∈ capRayO R (c (σ i)) e.1 e.2) → AdmPO n w ∧ AdmO n w := by
  obtain ⟨c, h1, h2⟩ := boxes (n := n) (m := m) hn R
  refine ⟨c, h1, h2, fun M hM σ hσ w w0 w1 hw => ?_⟩
  have := adm_odd_boxes (by omega) ho hR hr (fun i => c (σ i)) (fun i t h => om0_free hn (h1 _ t h)) (fun i j t h h' => hσ (h2 _ _ t h h')) w ⟨0, by omega⟩ ⟨1, by omega⟩
    (fun h => by simp [Fin.ext_iff] at h) w0 w1 fun i i0 i1 => hw i (by
      have a0 : (i : ℕ) ≠ 0 := fun h => i0 (Fin.ext h)
      have a1 : (i : ℕ) ≠ 1 := fun h => i1 (Fin.ext h)
      omega)
  exact ⟨(admO_iff w).1 this, this⟩

end Short.Fam

#print axioms Short.Fam.families_even_paper
#print axioms Short.Fam.families_odd_paper
