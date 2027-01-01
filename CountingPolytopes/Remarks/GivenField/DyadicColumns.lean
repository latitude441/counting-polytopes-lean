/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CompanionPaper.ManyTypesPerField

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Dyadic columns

=== STATEMENTS
`dyadic_columns`: for each real number field `K` there are `c` and `T` so that each finite set `P` of numbers `z / 2^h` in `(0,1)`, moved by `T`, is contained in the columns of an arithmetic system of the kind of Proposition 11.6 of the companion paper. The system has at most `c (1 + n + h |P|)` rows, columns and caps, `n` free rows, and the least field `K`. `dyadic_polytope`: the same with the 4-polytope of the system.

=== HAND PROOF
Let `s` be in `[0,1)` and `2s = v + b` with `b = 0` or `b = 1` and `0 ≤ v < 1`. If the column `4 + v + 3` is fixed, then six chord caps fix the columns `4 + s`, `4 + s + 1`, `4 + s + 3`: the equal sums of these chords give the value `a(4+s)` as the middle of two fixed columns (`Dy.step`). After `h` steps the column is an integer (`Dy.chain`). All chains together use `h |P|` steps (`Dy.many`). The caps are put in different groups of rows by `placementE`. The new columns are rational, so the field does not change. If the system is made with one free row, its caps are positive from the row `M1 - n` on.

=== FIDELITY
A step of the proof of `even_dimensions` in `GivenFieldCount.lean`, which is Theorem 6.2 of the paper for even `d`. The printed proof takes the same way; nobody has compared this module with it line by line. No published result is assumed.
-/

namespace UniquePolytopes.Strength

open Module PT4.PapSys
open PT4.Fld (pt Ell OK chord lemS lemC)

/-! ### 1. One doubling -/

/-- the state after `m` doublings: the caps `S` force each column of `B` to its place, and all columns of `B` are rational -/
structure Dy (m : ℕ) (S : List Ell) (B : Set ℝ) : Prop where
  fin : B.Finite
  ints : Z0 ⊆ B
  box : ∀ x ∈ B, -30 ≤ x ∧ x ≤ 60
  caps : ∀ w ∈ S, OKB w B
  len : S.length ≤ 6 * m
  cols : ∃ D : Finset ℝ, D.card ≤ 3 * m ∧ ∀ x ∈ B, (∃ k : ℤ, x = k) ∨ x ∈ D
  rat : ∀ x ∈ B, ∃ r : ℚ, x = r
  fix : ∀ A a, Hyp S B A a → ∀ x ∈ B, a x = pt x

theorem Dy.zero : Dy 0 [] Z0 where
  fin := Z0_fin
  ints := subset_rfl
  box := St.zero.box
  caps := by simp
  len := by simp
  cols := ⟨∅, by simp, fun x ⟨k, _, _, h⟩ => .inl ⟨k, h⟩⟩
  rat := by
    rintro x ⟨k, -, -, rfl⟩
    exact ⟨k, by simp⟩
  fix := St.zero.fix

set_option maxHeartbeats 1000000 in
/-- **One doubling.** If the column `4 + v` is forced and `2 s = v + b` with `b = 0` or `b = 1`, then six more caps force `4 + s`. -/
theorem Dy.step {m : ℕ} {S : List Ell} {B : Set ℝ} (I : Dy m S B) {s v b : ℝ} (hs : 0 ≤ s) (hv0 : 0 ≤ v) (hv1 : v < 1) (hb : b = 0 ∨ b = 1)
    (e : 2 * s = v + b) (hq : 4 + v + 3 ∈ B) :
    ∃ S' B', Dy (m + 1) S' B' ∧ B ⊆ B' ∧ 4 + s ∈ B' ∧ 4 + s + 3 ∈ B' := by
  classical
  have s1 : s ≤ 1 := by rcases hb with rfl | rfl <;> linarith
  have zi : ∀ k : ℤ, -30 ≤ k → k ≤ 60 → (k : ℝ) ∈ B := fun k h1 h2 => I.ints ⟨k, h1, h2, rfl⟩
  have zm : (-1 : ℝ) ∈ B := by simpa using zi (-1) (by norm_num) (by norm_num)
  have z0 : (0 : ℝ) ∈ B := by simpa using zi 0 (by norm_num) (by norm_num)
  have z1 : (1 : ℝ) ∈ B := by simpa using zi 1 (by norm_num) (by norm_num)
  have z2 : (2 : ℝ) ∈ B := by simpa using zi 2 (by norm_num) (by norm_num)
  have z3 : (3 : ℝ) ∈ B := by simpa using zi 3 (by norm_num) (by norm_num)
  have zb : 2 + b ∈ B := by
    rcases hb with rfl | rfl
    · simpa using z2
    · rw [show (2 : ℝ) + 1 = 3 by norm_num]; exact z3
  have z60 : ((60 : ℤ) : ℝ) ∈ B := zi 60 (by norm_num) (by norm_num)
  have b0 : 0 ≤ b := by rcases hb with rfl | rfl <;> norm_num
  have b1 : b ≤ 1 := by rcases hb with rfl | rfl <;> norm_num
  obtain ⟨p, hp⟩ : ∃ p, p = 4 + s := ⟨_, rfl⟩
  have p4 : 4 ≤ p := by linarith
  have p5 : p ≤ 5 := by linarith
  obtain ⟨q, hq'⟩ : ∃ q, q = 4 + v + 3 := ⟨_, rfl⟩
  rw [← hq'] at hq
  have epq : p + (p + 1) = q + (2 + b) := by linarith
  let N : Set ℝ := {p, p + 1, p + 3}
  have n0 : p ∈ B ∪ N := .inr (by simp [N])
  have n1 : p + 1 ∈ B ∪ N := .inr (by simp [N])
  have n3 : p + 3 ∈ B ∪ N := .inr (by simp [N])
  have L := fun {x} (h : x ∈ B) => (Or.inl h : x ∈ B ∪ N)
  have sub4 : ∀ {x y u v : ℝ}, x ∈ B ∪ N → y ∈ B ∪ N → u ∈ B ∪ N → v ∈ B ∪ N → ({x, y, u, v} : Set ℝ) ⊆ B ∪ N := by
    rintro x y u v h1 h2 h3 h4 s (rfl | rfl | rfl | rfl) <;> assumption
  have sub5 : ∀ {x y u v t : ℝ}, x ∈ B ∪ N → y ∈ B ∪ N → u ∈ B ∪ N → v ∈ B ∪ N → t ∈ B ∪ N → ({x, y, u, v, t} : Set ℝ) ⊆ B ∪ N := by
    rintro x y u v t h1 h2 h3 h4 h5 s (rfl | rfl | rfl | rfl | rfl) <;> assumption
  -- the caps
  obtain ⟨w0, o0, r0⟩ := chordQ (x := p) (y := 0) (u := -1) (v := p + 1) (by ring) ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (.inr (by linarith))
  obtain ⟨w1, o1, r1⟩ := chordQ (x := p) (y := 1) (u := 0) (v := p + 1) (by ring) ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (.inr (by linarith))
  obtain ⟨w2, o2, r2⟩ := chordQ (x := p) (y := 2) (u := 1) (v := p + 1) (by ring) ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (.inr (by linarith))
  obtain ⟨w3, o3, r3⟩ := chordQ (x := p + 3) (y := 0) (u := p + 1) (v := 2) (by ring) ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ (.inl (by linarith))
  obtain ⟨w4, o4, r4⟩ := chordQ (x := p + 3) (y := -1) (u := p + 1) (v := 1) (by ring) ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ (.inl (by linarith))
  obtain ⟨w5, o5, r5⟩ := chordQ (x := q) (y := 2 + b) (u := p) (v := p + 1) epq.symm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (.inl (by
      have h1 : 4 * (p * (p + 1) - q * (2 + b)) = (q - (2 + b)) ^ 2 - 1 := by linear_combination (p + (p + 1) + (q + (2 + b))) * epq
      have h2 : 4 ≤ q - (2 + b) := by linarith
      nlinarith))
  let S1 : List Ell := [w0, w1, w2, w3, w4, w5]
  refine ⟨S ++ S1, B ∪ N, ⟨I.fin.union (by simp [N]), fun x hx => .inl (I.ints hx), ?_, ?_, ?_, ?_, ?_, ?_⟩, Set.subset_union_left, hp ▸ n0, hp ▸ n3⟩
  · rintro x (hx | rfl | rfl | rfl)
    · exact I.box x hx
    all_goals constructor <;> linarith
  · intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact (I.caps w hw).mono Set.subset_union_left
    simp only [S1, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact o0.mono (sub5 n0 (L z0) (L zm) n1 (L z60))
    · exact o1.mono (sub5 n0 (L z1) (L z0) n1 (L z60))
    · exact o2.mono (sub5 n0 (L z2) (L z1) n1 (L z60))
    · exact o3.mono (sub5 n3 (L z0) n1 (L z2) (L z60))
    · exact o4.mono (sub5 n3 (L zm) n1 (L z1) (L z60))
    · exact o5.mono (sub5 (L hq) (L zb) n0 n1 (L z60))
  · have := I.len
    simp only [S1, List.length_append, List.length_cons, List.length_nil]; omega
  · obtain ⟨D, hD, h⟩ := I.cols
    refine ⟨D ∪ {p, p + 1, p + 3}, ?_, ?_⟩
    · have := Finset.card_union_le D {p, p + 1, p + 3}
      have : ({p, p + 1, p + 3} : Finset ℝ).card ≤ 3 := Finset.card_le_three
      omega
    · rintro x (hx | hx)
      · rcases h x hx with h | h
        · exact .inl h
        · exact .inr (Finset.mem_union_left _ h)
      · refine .inr (Finset.mem_union_right _ ?_)
        simpa [N] using hx
  · obtain ⟨r, hr⟩ := I.rat q hq
    obtain ⟨r', hr'⟩ := I.rat _ zb
    have pr : p = ((r + r' - 1) / 2 : ℚ) := by push_cast; rw [← hr, ← hr']; linarith
    rintro x (hx | rfl | rfl | rfl)
    · exact I.rat x hx
    · exact ⟨_, pr⟩
    · exact ⟨(r + r' - 1) / 2 + 1, by rw [pr]; push_cast; ring⟩
    · exact ⟨(r + r' - 1) / 2 + 3, by rw [pr]; push_cast; ring⟩
  -- the columns are forced
  intro A a H
  have F := I.fix A a (H.mono (List.subset_append_left _ _) Set.subset_union_left)
  have M : ∀ w ∈ S1, LocW A a w := fun w hw => H.2.2.2 w (List.mem_append_right _ hw)
  have inj := fun {x y : ℝ} (hx : x ∈ B ∪ N) (hy : y ∈ B ∪ N) => H.2.1.1 (H.1 hx) (H.1 hy)
  have q0 := r0 A a ((sub4 n0 (L z0) (L zm) n1).trans H.1) (M _ (by simp [S1]))
  have q1 := r1 A a ((sub4 n0 (L z1) (L z0) n1).trans H.1) (M _ (by simp [S1]))
  have q2 := r2 A a ((sub4 n0 (L z2) (L z1) n1).trans H.1) (M _ (by simp [S1]))
  have q3 := r3 A a ((sub4 n3 (L z0) n1 (L z2)).trans H.1) (M _ (by simp [S1]))
  have q4 := r4 A a ((sub4 n3 (L zm) n1 (L z1)).trans H.1) (M _ (by simp [S1]))
  have q5 := r5 A a ((sub4 (L hq) (L zb) n0 n1).trans H.1) (M _ (by simp [S1]))
  rw [F _ z0, F _ zm] at q0
  rw [F _ z0, F _ z1] at q1
  rw [F _ z1, F _ z2] at q2
  obtain ⟨t, e0, e1⟩ : ∃ t, a p = pt t ∧ a (p + 1) = pt (t + 1) := by
    refine ⟨(a p).1, lemC fun j hj => ?_⟩
    rcases hj with rfl | rfl | rfl
    · rw [zero_sub]; linear_combination q0
    · rw [sub_self]; linear_combination q1
    · rw [show (2 : ℝ) - 1 = 1 by norm_num]; linear_combination q2
  rw [F _ z0, F _ z2, e1] at q3
  rw [F _ zm, F _ z1, e1] at q4
  rw [F _ hq, F _ zb, e0, e1] at q5
  have ne1 : t + 1 ≠ 2 := fun h => by
    have := inj n1 (L z2) (by rw [e1, F _ z2, h]); linarith
  have ne0 : t + 1 ≠ 1 := fun h => by
    have := inj n1 (L z1) (by rw [e1, F _ z1, h]); linarith
  have e3 : a (p + 3) = pt (t + 3) := lemS q3 q4 ne1 ne0 (by norm_num) (by ring) (by ring)
  have same : t = p := by
    simp only [pt] at q5
    have h2 : 2 + b - q ≠ 0 := by intro h; linarith
    have h3 : (2 + b - q) * (2 * t + 1 - (q + (2 + b))) = 0 := by linear_combination q5
    have := (mul_eq_zero.1 h3).resolve_left h2
    linarith
  subst same
  rintro x (hx | rfl | rfl | rfl)
  exacts [F x hx, e0, e1, e3]

/-! ### 2. The chain of a dyadic number, and many chains -/

theorem Dy.chain (h : ℕ) : ∀ (s : ℝ) (m : ℕ) (S : List Ell) (B : Set ℝ), Dy m S B → 0 ≤ s → s < 1 → (∃ z : ℤ, 2 ^ h * s = z) →
    ∃ S' B', Dy (m + h) S' B' ∧ B ⊆ B' ∧ 4 + s ∈ B' ∧ 4 + s + 3 ∈ B' := by
  induction h with
  | zero =>
    rintro s m S B I h0 h1 ⟨z, hz⟩
    rw [pow_zero, one_mul] at hz
    have z0 : z = 0 := by
      have a1 : (-1 : ℝ) < z := by linarith
      have a2 : (z : ℝ) < 1 := by linarith
      have a1 : -1 < z := by exact_mod_cast a1
      have a2 : z < 1 := by exact_mod_cast a2
      omega
    have s0 : s = 0 := by rw [hz, z0]; simp
    subst s0
    exact ⟨S, B, I, subset_rfl, I.ints ⟨4, by norm_num, by norm_num, by norm_num⟩, I.ints ⟨7, by norm_num, by norm_num, by norm_num⟩⟩
  | succ h ih =>
    rintro s m S B I h0 h1 ⟨z, hz⟩
    obtain ⟨b, hb, v0, v1, w, hw⟩ : ∃ b : ℝ, (b = 0 ∨ b = 1) ∧ 0 ≤ 2 * s - b ∧ 2 * s - b < 1 ∧ ∃ w : ℤ, 2 ^ h * (2 * s - b) = w := by
      rcases lt_or_ge (2 * s) 1 with c | c
      · exact ⟨0, .inl rfl, by linarith, by linarith, z, by rw [← hz]; ring⟩
      · exact ⟨1, .inr rfl, by linarith, by linarith, z - 2 ^ h, by push_cast; rw [← hz]; ring⟩
    obtain ⟨S1, B1, I1, sub1, -, m3⟩ := ih (2 * s - b) m S B I v0 v1 ⟨w, hw⟩
    obtain ⟨S2, B2, I2, sub2, p1, p3⟩ := I1.step h0 v0 v1 hb (by ring) m3
    exact ⟨S2, B2, I2, sub1.trans sub2, p1, p3⟩

theorem Dy.many (h : ℕ) (P : Finset ℝ) (hP : ∀ s ∈ P, 0 ≤ s ∧ s < 1 ∧ ∃ z : ℤ, 2 ^ h * s = z) :
    ∃ S B, Dy (h * P.card) S B ∧ ∀ s ∈ P, 4 + s ∈ B := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨_, _, by simpa using Dy.zero, by simp⟩
  | insert s P hs ih =>
    obtain ⟨S, B, I, hB⟩ := ih fun s hs => hP s (Finset.mem_insert_of_mem hs)
    obtain ⟨h0, h1, hz⟩ := hP s (Finset.mem_insert_self _ _)
    obtain ⟨S', B', I', sub, m, -⟩ := Dy.chain h s _ S B I h0 h1 hz
    refine ⟨S', B', by rw [Finset.card_insert_of_notMem hs, mul_add, mul_one]; exact I', fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    exacts [m, sub (hB x hx)]

/-! ### 3. The arithmetic system -/

theorem size_aux (R T U l H x n g : ℕ) : ((n + 1) + R + T + U) + (2 * (l + 6 * g) * H + (n + 1)) + (x + 3 * g) + (l + 6 * g) ≤
    ((1 + R + T + U) + (2 * l * H + 1) + x + l + 12 * H + 20) * (1 + n + g) := by
  generalize hz : (1 + R + T + U) + (2 * l * H + 1) + x + l = z
  calc _ = z + 2 * n + (12 * H + 9) * g := by rw [← hz]; ring
    _ ≤ (z + 12 * H + 20) * (1 + n + g) := by nlinarith [Nat.zero_le (z * n), Nat.zero_le (z * g), Nat.zero_le (H * n), Nat.zero_le n, Nat.zero_le g, Nat.zero_le H]

/-- **Dyadic columns.** See the head of the file for the statement, the hand proof and the fidelity. -/
theorem dyadic_columns (K : Subfield ℝ) (hK : FiniteDimensional ℚ K) : ∃ c T : ℕ, ∀ (n h : ℕ) (P : Finset ℝ),
    (∀ s ∈ P, 0 < s ∧ s < 1 ∧ ∃ z : ℤ, 2 ^ h * s = z) →
    ∃ (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell), PT4.PapLay.System N1 M1 Y C₁ ∧ n ≤ N1 ∧ n ≤ M1 ∧ (∀ s ∈ P, s + T ∈ Y) ∧
      N1 + M1 + Y.card + C₁.card ≤ c * (1 + n + h * P.card) ∧ (∀ L : Subfield ℝ, (∀ y ∈ Y, y ∈ L) ↔ K ≤ L) ∧
      ∀ w ∈ C₁, ∀ x z : ℝ, (M1 : ℝ) - n ≤ z → 0 < w.F x z := by
  classical
  obtain ⟨S, B, fin, ok, fix, fld⟩ := base K hK
  obtain ⟨H0, hH⟩ := PT4.Fld.list_bound S (fun w => w.rho / w.mu + 1)
  obtain ⟨R0, hR⟩ := PT4.Fld.list_bound S (fun w => w.rho / w.la + 1 + w.c)
  obtain ⟨lo, hlo⟩ := fin.bddBelow
  obtain ⟨up, hup⟩ := fin.bddAbove
  obtain ⟨T0, hT⟩ := exists_nat_gt (-lo)
  obtain ⟨U0, hU⟩ := exists_nat_gt up
  let T := T0 + 31
  let H := H0 + 1000
  let x0 := (XX fin T).card
  let l := S.length
  refine ⟨(1 + (R0 + 1000) + T + (U0 + 61)) + (2 * l * H + 1) + x0 + l + 12 * H + 20, T + 4, fun n h P hP => ?_⟩
  obtain ⟨S1, B1, I, hB1⟩ := Dy.many h P fun s hs => ⟨(hP s hs).1.le, (hP s hs).2⟩
  have fin' : (B ∪ B1).Finite := fin.union I.fin
  have pl : ∀ N0 : ℕ, 1 ≤ N0 → PT4.PapLay.System (N0 + (R0 + 1000) + T + (U0 + 61)) (2 * (S ++ S1).length * H + N0) (XX fin' T) (PP (S ++ S1) H T) := fun N0 h1 => placementE (S := S ++ S1) fin' ?_ ?_ N0 h1 H (R0 + 1000) T (U0 + 61) ?_ ?_ ?_ ?_
  · refine ⟨_, _, _, _, pl (n + 1) (by omega), by omega, by omega, ?_, ?_, ?_, fun w hw x z hz => (pl 1 le_rfl).A1 w hw x z (.inr (le_trans (by push_cast; linarith) hz))⟩
    · intro s hs
      obtain ⟨h0, h1, -⟩ := hP s hs
      refine (mem_XX _ _ _).2 ⟨4 + s, .inr (hB1 s hs), fun k hk => ?_, by push_cast; ring⟩
      have a1 : (4 : ℝ) < k := by linarith
      have a2 : (k : ℝ) < 5 := by linarith
      have a1 : 4 < k := by exact_mod_cast a1
      have a2 : k < 5 := by exact_mod_cast a2
      omega
    · obtain ⟨D, hD, cov⟩ := I.cols
      have cY : (XX fin' T).card ≤ x0 + 3 * (h * P.card) := by
        have sub : XX fin' T ⊆ XX fin T ∪ D.image (fun b => b + (T : ℝ)) := by
          intro x hx
          obtain ⟨b, hb, hk, rfl⟩ := (mem_XX _ _ _).1 hx
          rcases hb with hb | hb
          · exact Finset.mem_union_left _ ((mem_XX _ _ _).2 ⟨b, hb, hk, rfl⟩)
          · refine Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_)
            rcases cov b hb with ⟨k, e⟩ | e
            exacts [absurd e (hk k), e]
        have := Finset.card_le_card sub
        have := Finset.card_union_le (XX fin T) (D.image (fun b => b + (T : ℝ)))
        have : (D.image (fun b => b + (T : ℝ))).card ≤ D.card := Finset.card_image_le
        omega
      have cC := card_PP (S ++ S1) H T
      have hl : (S ++ S1).length ≤ l + 6 * (h * P.card) := by
        rw [List.length_append]; have := I.len; omega
      have hM : 2 * (S ++ S1).length * H ≤ 2 * (l + 6 * (h * P.card)) * H := by gcongr
      exact le_trans (by omega) (size_aux (R0 + 1000) T (U0 + 61) l H x0 n (h * P.card))
    · intro L
      rw [← fld T L]
      constructor
      · exact fun h b hb hk => h _ ((mem_XX _ _ _).2 ⟨b, .inl hb, hk, rfl⟩)
      · intro h y hy
        obtain ⟨b, hb, hk, rfl⟩ := (mem_XX _ _ _).1 hy
        rcases hb with hb | hb
        · exact h b hb hk
        · obtain ⟨r, rfl⟩ := I.rat b hb
          exact L.add_mem (SubfieldClass.ratCast_mem L r) (natCast_mem L T)
  · intro w hw
    rcases List.mem_append.1 hw with h | h
    · exact (ok w h).mono Set.subset_union_left
    · exact (I.caps w h).1.mono Set.subset_union_right
  · intro A a hy x hx
    rcases hx with hx | hx
    · exact fix A a (hy.mono (List.subset_append_left _ _) Set.subset_union_left) x hx
    · exact I.fix A a (hy.mono (List.subset_append_right _ _) Set.subset_union_right) x hx
  · intro w hw
    rcases List.mem_append.1 hw with h | h
    · have := hH w h; simp only [H]; push_cast; linarith
    · have := (I.caps w h).2.1
      have : (0 : ℝ) ≤ H0 := Nat.cast_nonneg _
      simp only [H]; push_cast; linarith
  · intro w hw
    rcases List.mem_append.1 hw with h | h
    · have := hR w h; push_cast; linarith
    · have := (I.caps w h).2.2
      have : (0 : ℝ) ≤ R0 := Nat.cast_nonneg _
      push_cast; linarith
  · intro x hx
    simp only [T]; push_cast
    rcases hx with hx | hx
    · linarith [hlo hx]
    · have := (I.box x hx).1
      have : (0 : ℝ) ≤ T0 := Nat.cast_nonneg _
      linarith
  · intro x hx
    push_cast
    rcases hx with hx | hx
    · linarith [hup hx]
    · have := (I.box x hx).2
      have : (0 : ℝ) ≤ U0 := Nat.cast_nonneg _
      linarith

open PT4.PapLay PT4.Arith PT4.Cls PT4.Red in
/-- the same, with the polytope of the system -/
theorem dyadic_polytope (K : Subfield ℝ) (hK : FiniteDimensional ℚ K) : ∃ c T : ℕ, ∀ (n h : ℕ) (P : Finset ℝ),
    (∀ s ∈ P, 0 < s ∧ s < 1 ∧ ∃ z : ℤ, 2 ^ h * s = z) →
    ∃ (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell) (hs : PT4.PapLay.System N1 M1 Y C₁), n ≤ N1 ∧ n ≤ M1 ∧ (∀ s ∈ P, s + T ∈ Y) ∧
      Challenge.IsPolytope (pp hs) ∧ Challenge.ProjectivelyUnique (pp hs) ∧
      Fintype.card (Name (nn N1 Y) (mm M1) (CC N1 M1 Y C₁)) ≤ c * (1 + n + h * P.card) ∧
      ∀ L : Subfield ℝ, Challenge.HasRealizationOver (pp hs) L ↔ K ≤ L := by
  obtain ⟨c, T, H⟩ := dyadic_columns K hK
  refine ⟨12 * c + 1320, T, fun n h P hP => ?_⟩
  obtain ⟨N1, M1, Y, C₁, hs, h1, h2, h3, h4, h5⟩ := H n h P hP
  obtain ⟨q1, q2, q3, q4⟩ := pp_props hs
  refine ⟨N1, M1, Y, C₁, hs, h1, h2, h3, q1, q2, q3.trans ?_, fun L => (q4 L).trans (h5.1 L)⟩
  generalize h * P.card = g at *
  calc _ ≤ 12 * (N1 + M1 + Y.card + C₁.card) + 1320 := by omega
    _ ≤ 12 * (c * (1 + n + g)) + 1320 := by gcongr
    _ ≤ _ := by nlinarith

end UniquePolytopes.Strength

#print axioms UniquePolytopes.Strength.dyadic_columns
#print axioms UniquePolytopes.Strength.dyadic_polytope
