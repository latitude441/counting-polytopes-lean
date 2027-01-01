/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GridLayout.Completion

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# A pair of polygons in a larger space

=== STATEMENTS
`dim5`: the span of the vertices of a pair has dimension 5, if the vertices of each cell are in a space of dimension at most 4. `pair_any`: vectors of any space with the table of signs of the pair are, up to positive factors, the image of the vectors of the pair under an injective linear map.

=== HAND PROOF
The span is built along the cells: one cell gives dimension at most 4, a neighbour cell adds at most one dimension, and then all vertices are in the space (`planes4`, `next4`); five vertices are independent by their signs (`ind4`). In the space of dimension 5 the proof of the completion theorem, Theorem 11.4 of the companion paper, applies without a change (`pair_first`, `pair_close`, `pair_five`).

=== FIDELITY
A step of the proof of `even_dimensions` in `GivenFieldCount.lean`, which is Theorem 6.2 of the paper for even `d`. The printed proof takes the same way; nobody has compared this module with it line by line. No published result is assumed. The proofs of `pair_first` and `pair_close` repeat the proofs of `PT4.Cls.first` and `PT4.Cls.finish` for vectors of a space `E` in the place of vectors `(1, w)`.
-/

open Module

namespace UniquePolytopes.PairSpan

open PT4.Red

section
variable {n m : ℕ} {E κ : Type} [AddCommGroup E] [Module ℝ E] {V : ZMod n → E} {U : ZMod m → E} {W : κ → E} {F : ZMod n → ZMod m → Dual ℝ E}
  {ok : ZMod n → ZMod m → Prop} {rim : κ → ZMod n → ZMod m → Prop} {Z : ZMod n → ZMod m → Submodule ℝ E}

/-- the spaces of the valid cells have dimension at most 4 and contain the vectors on the cells -/
structure Sp (ok : ZMod n → ZMod m → Prop) (rim : κ → ZMod n → ZMod m → Prop) (Z : ZMod n → ZMod m → Submodule ℝ E) (V : ZMod n → E) (U : ZMod m → E) (W : κ → E) : Prop where
  dim : ∀ t r, ok t r → finrank ℝ (Z t r) ≤ 4
  mv : ∀ t r, ok t r → ∀ i, (t = i ∨ t = i + 1) → V i ∈ Z t r
  mu : ∀ t r, ok t r → ∀ j, (r = j ∨ r = j + 1) → U j ∈ Z t r
  mw : ∀ t r, ok t r → ∀ c, rim c t r → W c ∈ Z t r

/-- four independent vectors of a space of dimension at most 4 span it -/
theorem span4 [FiniteDimensional ℝ E] {S : Submodule ℝ E} (hS : finrank ℝ S ≤ 4) {a b c d : E} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hi : ∀ p q r s : ℝ, p • a + q • b + r • c + s • d = 0 → p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0) {W : E} (hW : W ∈ S) : ∃ p q r s : ℝ, W = p • a + q • b + r • c + s • d := by
  have li : LinearIndependent ℝ ![a, b, c, d] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_four] at hg
    obtain ⟨a0, a1, a2, a3⟩ := hi _ _ _ _ hg
    intro k
    fin_cases k
    exacts [a0, a1, a2, a3]
  have le : Submodule.span ℝ (Set.range ![a, b, c, d]) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    exacts [ha, hb, hc, hd]
  have e := Submodule.eq_of_le_of_finrank_le le (by rw [finrank_span_eq_card li]; simpa using hS)
  rw [← e] at hW
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hW
  rw [Fin.sum_univ_four] at hg
  exact ⟨g 0, g 1, g 2, g 3, hg.symm⟩

/-- a vector of the space of the cell (i,r) that the form of (i+1,r) kills is a combination of three vertices -/
theorem comb [FiniteDimensional ℝ E] (hn : 4 ≤ n) (hm : 4 ≤ m) (h : Side V U W F ok rim) (z : Sp ok rim Z V U W) (i : ZMod n) (r : ZMod m) (o1 : ok i r) (o2 : ok (i + 1) r) (w : E)
    (w1 : w ∈ Z i r) (w2 : F (i + 1) r w = 0) : ∃ a b c : ℝ, w = a • V i + b • U (r - 1) + c • U r := by
  have n1 := nz1 hn
  have n2 := nz2 hn
  obtain ⟨a, b, c, d, q⟩ := span4 (z.dim i r o1) (z.mv i r o1 (i - 1) (.inr (by ring))) (z.mv i r o1 i (.inl rfl)) (z.mu i r o1 (r - 1) (.inr (by ring))) (z.mu i r o1 r (.inl rfl))
    (fun p q s u e => by
      obtain ⟨a0, a1, _, a3, a4⟩ := ind5 hn hm h i r o1 o2 (a := p) (b := q) (c := 0) (d := s) (e := u) (by rw [← e]; module)
      exact ⟨a0, a1, a3, a4⟩) w1
  have ha : a = 0 := by
    have e1 := congrArg (F (i + 1) r) q
    simp only [map_add, map_smul, smul_eq_mul] at e1
    rw [w2, v0 h o2 (i := i) (.inr rfl), u0 h o2 (j := r - 1) (.inr (by ring)), u0 h o2 (j := r) (.inl rfl)] at e1
    have p1 := vp h o2 (i := i - 1) (fun x => n2 (by linear_combination x)) (fun x => n1 (by linear_combination x))
    have : a * F (i + 1) r (V (i - 1)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right p1.ne'
  exact ⟨b, c, d, by rw [q, ha]; module⟩

/-- if U(j-2), .., U(j+1) are independent and there is a domino cap in row j at column i, then V i is in their span -/
theorem capV4 [FiniteDimensional ℝ E] (hn : 4 ≤ n) (hm : 4 ≤ m) (h : Side V U W F ok rim) (z : Sp ok rim Z V U W) (j : ZMod m)
    (H : ∀ a b c d : ℝ, a • U (j - 2) + b • U (j - 1) + c • U j + d • U (j + 1) = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) (i : ZMod n) (c : κ) (D : Dom ok rim c i j) :
    ∃ x y z u : ℝ, V i = x • U (j - 2) + y • U (j - 1) + z • U j + u • U (j + 1) := by
  obtain ⟨⟨o1, o2, o3, o4⟩, ⟨r1, r2, r3, r4⟩, t, ot, rt, t1, t2⟩ := D
  obtain ⟨a, b, e, q⟩ := comb hn hm h z i (j + 1) o3 o4 (W c) (z.mw _ _ o3 _ r3) (w0 h o4 r4)
  obtain ⟨a', b', e', q'⟩ := comb hn hm h z i (j - 1) o1 o2 (W c) (z.mw _ _ o1 _ r1) (w0 h o2 r2)
  rw [show j + 1 - 1 = j by ring] at q
  rw [show j - 1 - 1 = j - 2 by ring] at q'
  by_cases haa : a = a'
  · exfalso
    have zz : (-b') • U (j - 2) + (-e') • U (j - 1) + b • U j + e • U (j + 1) = 0 := by
      have : a • V i + b • U j + e • U (j + 1) = a • V i + b' • U (j - 2) + e' • U (j - 1) := by rw [← q, q', haa]
      linear_combination (norm := module) this
    obtain ⟨_, _, hb, he⟩ := H _ _ _ _ zz
    have q2 : W c = a • V i := by rw [q, hb, he]; simp
    have w1 := w0 h ot rt
    rw [q2, map_smul, smul_eq_mul] at w1
    have ha : a = 0 := (mul_eq_zero.1 w1).resolve_right (vp h ot t1 t2).ne'
    exact Wne h c (by rw [q2, ha, zero_smul])
  · have hne : a - a' ≠ 0 := sub_ne_zero.2 haa
    have zz : (a - a') • V i = b' • U (j - 2) + e' • U (j - 1) + (-b) • U j + (-e) • U (j + 1) := by
      have : a • V i + b • U j + e • U (j + 1) = a' • V i + b' • U (j - 2) + e' • U (j - 1) := by rw [← q, q']
      linear_combination (norm := module) this
    refine ⟨(a - a')⁻¹ * b', (a - a')⁻¹ * e', (a - a')⁻¹ * (-b), (a - a')⁻¹ * (-e), ?_⟩
    calc V i = (a - a')⁻¹ • ((a - a') • V i) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = _ := by rw [zz]; simp only [smul_add, smul_smul]

/-- the claim of Step 2: this is the place where the three domino caps are used -/
theorem dep4 [FiniteDimensional ℝ E] (hn : 4 ≤ n) (hm : 4 ≤ m) (h : Side V U W F ok rim) (z : Sp ok rim Z V U W) (j : ZMod m) (D : Three ok rim j) :
    ¬ ∀ a b c d : ℝ, a • U (j - 2) + b • U (j - 1) + c • U j + d • U (j + 1) = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  intro H
  obtain ⟨c₁, c₂, c₃, i₁, i₂, i₃, D1, D2, D3, f12, f13, f23⟩ := D
  have pair : ∀ i i' (_ : Apart i i') (_ : ok i (j - 1)) (_ : ok i' (j - 1)), ∀ a b c d a' b' c' d' : ℝ,
      V i = a • U (j - 2) + b • U (j - 1) + c • U j + d • U (j + 1) →
      V i' = a' • U (j - 2) + b' • U (j - 1) + c' • U j + d' • U (j + 1) → d * d' < 0 := by
    intro i i' f o o' a b c d a' b' c' d' q q'
    obtain ⟨f1, f2, f4⟩ := f
    obtain ⟨z1, z2, p1, _⟩ := val hm h j i o
    obtain ⟨z1', z2', p1', _⟩ := val hm h j i' o'
    have e1 := v0 h o (i := i) (.inl rfl)
    have e2 := v0 h o' (i := i') (.inl rfl)
    have g1 := vp h o (i := i') f1 f2
    have g2 := vp h o' (i := i) (fun x => f1 x.symm) f4
    rw [q] at e1 g2
    rw [q'] at e2 g1
    simp only [map_add, map_smul, smul_eq_mul, z1, z2, z1', z2', mul_zero, zero_add] at e1 e2 g1 g2
    exact two p1 p1' e1 e2 g1 g2
  obtain ⟨_, _, _, _, q1⟩ := capV4 hn hm h z j H i₁ c₁ D1
  obtain ⟨_, _, _, _, q2⟩ := capV4 hn hm h z j H i₂ c₂ D2
  obtain ⟨_, _, _, _, q3⟩ := capV4 hn hm h z j H i₃ c₃ D3
  exact three (pair _ _ f12 D1.1.1 D2.1.1 _ _ _ _ _ _ _ _ q1 q2) (pair _ _ f13 D1.1.1 D3.1.1 _ _ _ _ _ _ _ _ q1 q3) (pair _ _ f23 D2.1.1 D3.1.1 _ _ _ _ _ _ _ _ q2 q3)

theorem next4 [FiniteDimensional ℝ E] (hn : 4 ≤ n) (hm : 4 ≤ m) (h : Side V U W F ok rim) (z : Sp ok rim Z V U W) (j : ZMod m) (D : Three ok rim j) :
    ∃ a b c : ℝ, U (j + 1) = a • U (j - 2) + b • U (j - 1) + c • U j := by
  have H := dep4 hn hm h z j D
  push Not at H
  obtain ⟨a, b, c, d, e, hne⟩ := H
  have hd0 : d ≠ 0 := by
    intro hd0
    have q : a • U (j - 1 - 1) + b • U (j - 1) + c • U (j - 1 + 1) = 0 := by
      rw [show j - 1 - 1 = j - 2 by ring, show j - 1 + 1 = j by ring]
      rw [hd0, zero_smul, add_zero] at e
      exact e
    obtain ⟨ha, hb, hc⟩ := ind3 hm h (j - 1) q
    exact hne ha hb hc hd0
  refine ⟨-(d⁻¹ * a), -(d⁻¹ * b), -(d⁻¹ * c), ?_⟩
  have e' : d • U (j + 1) = -(a • U (j - 2) + b • U (j - 1) + c • U j) := by linear_combination (norm := module) e
  calc U (j + 1) = d⁻¹ • (d • U (j + 1)) := by rw [smul_smul, inv_mul_cancel₀ hd0, one_smul]
    _ = _ := by rw [e']; simp only [smul_neg, smul_add, smul_smul, neg_smul, neg_add]

/-! ## 4. Step 3: the planes -/

theorem planes4 [NeZero m] [FiniteDimensional ℝ E] (hn : 4 ≤ n) (hm : 4 ≤ m) (h : Side V U W F ok rim) (z : Sp ok rim Z V U W) (j k : ZMod m) :
    ∃ a b c : ℝ, U k = a • U (j - 1) + b • U j + c • U (j + 1) := by
  obtain ⟨j₀, hj⟩ := h.dom
  let S := Submodule.span ℝ ({U (j₀ + 1), U (j₀ + 2), U (j₀ + 3)} : Set E)
  have key : ∀ u : ℕ, u + 3 ≤ m → U (j₀ + 1 + u) ∈ S ∧ U (j₀ + 2 + u) ∈ S ∧ U (j₀ + 3 + u) ∈ S := by
    intro u
    induction u with
    | zero =>
      intro _
      simp only [Nat.cast_zero, add_zero]
      exact ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
    | succ u ih =>
      intro hu
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have e1 : j₀ + 1 + ((u + 1 : ℕ) : ZMod m) = j₀ + 2 + u := by push_cast; ring
      have e2 : j₀ + 2 + ((u + 1 : ℕ) : ZMod m) = j₀ + 3 + u := by push_cast; ring
      have e3 : j₀ + 3 + ((u + 1 : ℕ) : ZMod m) = j₀ + 3 + u + 1 := by push_cast; ring
      rw [e1, e2, e3]
      refine ⟨h2, h3, ?_⟩
      have k3 : ((u + 3 : ℕ) : ZMod m) ≠ 0 := nz _ (by omega) (by omega)
      have k2 : ((u + 2 : ℕ) : ZMod m) ≠ 0 := nz _ (by omega) (by omega)
      have k1 : ((u + 1 : ℕ) : ZMod m) ≠ 0 := nz _ (by omega) (by omega)
      push_cast at k1 k2 k3
      obtain ⟨a, b, c, q⟩ := next4 hn hm h z (j₀ + 3 + u) (hj _ (fun x => k3 (by linear_combination x)) (fun x => k2 (by linear_combination x)) (fun x => k1 (by linear_combination x)))
      rw [show j₀ + 3 + (u : ZMod m) - 2 = j₀ + 1 + u by ring, show j₀ + 3 + (u : ZMod m) - 1 = j₀ + 2 + u by ring] at q
      rw [q]
      exact S.add_mem (S.add_mem (S.smul_mem _ h1) (S.smul_mem _ h2)) (S.smul_mem _ h3)
  have all : ∀ k, U k ∈ S := by
    intro k
    obtain ⟨w, hw, hk⟩ : ∃ w : ℕ, w < m ∧ k = j₀ + 1 + w := ⟨(k - j₀ - 1).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; ring⟩
    obtain ⟨_, l2, l3⟩ := key (m - 3) (by omega)
    rcases Nat.lt_or_ge w (m - 2) with c | c
    · rw [hk]; exact (key w (by omega)).1
    rcases Nat.lt_or_ge w (m - 1) with c' | c'
    · have : ((w : ℕ) : ZMod m) = 1 + ((m - 3 : ℕ) : ZMod m) := by
        rw [show w = 1 + (m - 3) by omega]; push_cast; ring
      rw [hk, this]
      convert l2 using 2; ring
    · have : ((w : ℕ) : ZMod m) = 2 + ((m - 3 : ℕ) : ZMod m) := by
        rw [show w = 2 + (m - 3) by omega]; push_cast; ring
      rw [hk, this]
      convert l3 using 2; ring
  -- S has dimension at most 3, so three independent vectors of S span it
  have li : LinearIndependent ℝ ![U (j - 1), U j, U (j + 1)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    obtain ⟨a0, a1, a2⟩ := ind3 hm h j hg
    intro k
    fin_cases k
    · exact a0
    · exact a1
    · exact a2
  have le : Submodule.span ℝ (Set.range ![U (j - 1), U j, U (j + 1)]) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact all _
    · exact all _
    · exact all _
  have r1 : finrank ℝ (Submodule.span ℝ (Set.range ![U (j - 1), U j, U (j + 1)])) = 3 := by rw [finrank_span_eq_card li, Fintype.card_fin]
  have r2 : finrank ℝ S ≤ 3 := by
    classical
    have := finrank_span_finset_le_card (R := ℝ) (({U (j₀ + 1), U (j₀ + 2), U (j₀ + 3)} : Finset E))
    have c3 : (({U (j₀ + 1), U (j₀ + 2), U (j₀ + 3)} : Finset E)).card ≤ 3 := Finset.card_le_three
    simp only [Finset.coe_insert, Finset.coe_singleton] at this
    exact this.trans c3
  have eq := Submodule.eq_of_le_of_finrank_le le (by rw [r1]; exact r2)
  have hk : U k ∈ Submodule.span ℝ (Set.range ![U (j - 1), U j, U (j + 1)]) := by rw [eq]; exact all k
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hk
  rw [Fin.sum_univ_three] at hg
  exact ⟨g 0, g 1, g 2, hg.symm⟩

/-! ## The span of a pair has dimension 5 -/

/-- the swapped data -/
theorem Sp.swap (z : Sp ok rim Z V U W) : Sp (fun r t => ok t r) (fun c r t => rim c t r) (fun r t => Z t r) U V W :=
  ⟨fun r t o => z.dim t r o, fun r t o => z.mu t r o, fun r t o => z.mv t r o, fun r t o => z.mw t r o⟩

/-- the span of a polygon has dimension at most 3 -/
theorem dim_le_three [NeZero n] (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1)) : finrank ℝ (Submodule.span ℝ (Set.range V)) ≤ 3 := by
  classical
  have le : Submodule.span ℝ (Set.range V) = Submodule.span ℝ ((({V (0 - 1), V 0, V (0 + 1)} : Finset E)) : Set E) := by
    refine le_antisymm ?_ (Submodule.span_mono ?_)
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      obtain ⟨a, b, c, q⟩ := pV 0 k
      simp only [Finset.coe_insert, Finset.coe_singleton]
      exact Submodule.mem_span_triple.2 ⟨a, b, c, q.symm⟩
    · intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  rw [le]
  exact (finrank_span_finset_le_card _).trans Finset.card_le_three

/-- a common vector of the two spans at which one valid form is zero is zero -/
theorem ne0 [NeZero n] [NeZero m] (hn : 4 ≤ n) (hm : 4 ≤ m) (h : Side V U W F ok rim) (h' : Side U V W (fun r t => F t r) (fun r t => ok t r) (fun c r t => rim c t r)) (conn : Conn ok)
    (pU : ∀ j k : ZMod m, ∃ a b c : ℝ, U k = a • U (j - 1) + b • U j + c • U (j + 1)) (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1)) {y : E}
    (y1 : y ∈ Submodule.span ℝ (Set.range V)) (y2 : y ∈ Submodule.span ℝ (Set.range U)) {t : ZMod n} {r : ZMod m} (o : ok t r) (e : F t r y = 0) : y = 0 := by
  choose a ha using sgn hn h pV y1
  choose b hb using sgn hm h' pU y2
  obtain ⟨s, s1, -⟩ := conn a b fun t r o => (ha t r o).symm.trans (hb r t o)
  have s0 : s = 0 := by rw [← s1 t, ← ha t r o, e, sign_zero]
  exact vzero hn h h' pV y1 fun t' r' o' => sign_eq_zero_iff.1 (by rw [ha t' r' o', s1, s0])

/-- the four vertices on a valid cell are independent -/
theorem ind4 [NeZero n] [NeZero m] (hn : 4 ≤ n) (hm : 4 ≤ m) (h : Side V U W F ok rim) (h' : Side U V W (fun r t => F t r) (fun r t => ok t r) (fun c r t => rim c t r)) (conn : Conn ok)
    (pU : ∀ j k : ZMod m, ∃ a b c : ℝ, U k = a • U (j - 1) + b • U j + c • U (j + 1)) (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1))
    {t : ZMod n} {r : ZMod m} (o : ok t r) (a b c d : ℝ) (e : a • V (t - 1) + b • V t + c • U (r - 1) + d • U r = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have y1 : a • V (t - 1) + b • V t ∈ Submodule.span ℝ (Set.range V) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  have q : a • V (t - 1) + b • V t = (-c) • U (r - 1) + (-d) • U r := by linear_combination (norm := module) e
  have y2 : a • V (t - 1) + b • V t ∈ Submodule.span ℝ (Set.range U) := by
    rw [q]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  have y0 := ne0 hn hm h h' conn pU pV y1 y2 o (by
    simp only [map_add, map_smul, smul_eq_mul]
    rw [v0 h o (i := t - 1) (.inr (by ring)), v0 h o (i := t) (.inl rfl)]; ring)
  obtain ⟨ha, hb, _⟩ := ind3 hn h' t (a := a) (b := b) (c := 0) (by rw [← y0]; module)
  obtain ⟨hc, hd, _⟩ := ind3 hm h r (a := -c) (b := -d) (c := 0) (by rw [← y0, q]; module)
  exact ⟨ha, hb, neg_eq_zero.1 hc, neg_eq_zero.1 hd⟩

/-- **The span of a pair.** See the head of the file. -/
theorem dim5 [NeZero n] [NeZero m] [FiniteDimensional ℝ E] (hn : 4 ≤ n) (hm : 4 ≤ m) (h : Side V U W F ok rim)
    (h' : Side U V W (fun r t => F t r) (fun r t => ok t r) (fun c r t => rim c t r)) (conn : Conn ok) (z : Sp ok rim Z V U W) (hr : ∀ c, ∃ t r, ok t r ∧ rim c t r) :
    finrank ℝ (Submodule.span ℝ (Set.range V) ⊔ Submodule.span ℝ (Set.range U) : Submodule ℝ E) = 5 ∧
      ∀ c, W c ∈ Submodule.span ℝ (Set.range V) ⊔ Submodule.span ℝ (Set.range U) := by
  have pU := planes4 hn hm h z
  have pV := planes4 hm hn h' z.swap
  have n1 := nz1 hm
  have n2 := nz2 hm
  have n3 := nz3 hm
  have mV : ∀ i, V i ∈ Submodule.span ℝ (Set.range V) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have mU : ∀ i, U i ∈ Submodule.span ℝ (Set.range U) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have four : ∀ t r, ok t r → ∀ x ∈ Z t r, ∃ a b c d : ℝ, x = a • V (t - 1) + b • V t + c • U (r - 1) + d • U r := fun t r o x hx =>
    span4 (z.dim t r o) (z.mv t r o (t - 1) (.inr (by ring))) (z.mv t r o t (.inl rfl)) (z.mu t r o (r - 1) (.inr (by ring))) (z.mu t r o r (.inl rfl))
      (ind4 hn hm h h' conn pU pV o) hx
  refine ⟨?_, fun c => ?_⟩
  swap
  · obtain ⟨t, r, o, e⟩ := hr c
    obtain ⟨a, b, c', d, q⟩ := four t r o _ (z.mw t r o c e)
    rw [q, add_assoc]
    exact Submodule.add_mem_sup (Submodule.add_mem _ (Submodule.smul_mem _ _ (mV _)) (Submodule.smul_mem _ _ (mV _)))
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (mU _)) (Submodule.smul_mem _ _ (mU _)))
  obtain ⟨j₀, hj⟩ := h.dom
  obtain ⟨c, _, _, i, _, _, ⟨⟨o1, o2, o3, o4⟩, ⟨r1, r2, r3, r4⟩, t, ot, rt, t1, t2⟩, _⟩ := hj (j₀ + 3) (fun x => n3 (by linear_combination x)) (fun x => n2 (by linear_combination x)) (fun x => n1 (by linear_combination x))
  generalize j₀ + 3 = j at *
  -- the two spans have a common vector
  have meet : Submodule.span ℝ (Set.range V) ⊓ Submodule.span ℝ (Set.range U) ≠ ⊥ := by
    intro hbot
    obtain ⟨a, b, e, q⟩ := comb hn hm h z i (j + 1) o3 o4 (W c) (z.mw _ _ o3 _ r3) (w0 h o4 r4)
    rw [show j + 1 - 1 = j by ring] at q
    obtain ⟨a', b', c', d', q'⟩ := four t j ot _ (z.mw _ _ ot _ rt)
    have e1 : a • V i - (a' • V (t - 1) + b' • V t) = c' • U (j - 1) + d' • U j - (b • U j + e • U (j + 1)) := by
      have := q.symm.trans q'
      linear_combination (norm := module) this
    have e0 : a • V i - (a' • V (t - 1) + b' • V t) = 0 := by
      rw [← Submodule.mem_bot ℝ, ← hbot]
      refine ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ (mV _)) (Submodule.add_mem _ (Submodule.smul_mem _ _ (mV _)) (Submodule.smul_mem _ _ (mV _))), ?_⟩
      show a • V i - (a' • V (t - 1) + b' • V t) ∈ Submodule.span ℝ (Set.range U)
      rw [e1]
      exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (mU _)) (Submodule.smul_mem _ _ (mU _))) (Submodule.add_mem _ (Submodule.smul_mem _ _ (mU _)) (Submodule.smul_mem _ _ (mU _)))
    have ha : a = 0 := by
      have g := congrArg (F t j) e0
      simp only [map_sub, map_add, map_smul, smul_eq_mul, map_zero] at g
      rw [v0 h ot (i := t - 1) (.inr (by ring)), v0 h ot (i := t) (.inl rfl)] at g
      exact (mul_eq_zero.1 (by linarith : a * F t j (V i) = 0)).resolve_right (vp h ot t1 t2).ne'
    have he : e = 0 := by
      have q3 : c' • U (j - 1) + (d' - b) • U j + (-e) • U (j + 1) = 0 := by rw [← e0, e1]; module
      exact neg_eq_zero.1 (ind3 hm h j q3).2.2
    have q2 : W c = b • U j := by rw [q, ha, he]; module
    have g := w0 h o1 r1
    rw [q2, map_smul, smul_eq_mul] at g
    have hb : b = 0 := (mul_eq_zero.1 g).resolve_right (up h o1 (j := j) (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))).ne'
    exact Wne h c (by rw [q2, hb, zero_smul])
  have e := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ (Set.range V)) (Submodule.span ℝ (Set.range U))
  have m1 : 0 < finrank ℝ (Submodule.span ℝ (Set.range V) ⊓ Submodule.span ℝ (Set.range U) : Submodule ℝ E) := by
    rw [Nat.pos_iff_ne_zero]
    exact fun h0 => meet (Submodule.finrank_eq_zero.1 h0)
  have d1 := dim_le_three pV
  have d2 := dim_le_three pU
  have li : LinearIndependent ℝ ![V (i - 1), V i, V (i + 1), U (j + 1 - 1), U (j + 1)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_five] at hg
    obtain ⟨a0, a1, a2, a3, a4⟩ := ind5 hn hm h i (j + 1) o3 o4 hg
    intro k
    fin_cases k
    exacts [a0, a1, a2, a3, a4]
  have le : Submodule.span ℝ (Set.range ![V (i - 1), V i, V (i + 1), U (j + 1 - 1), U (j + 1)]) ≤ Submodule.span ℝ (Set.range V) ⊔ Submodule.span ℝ (Set.range U) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    exacts [Submodule.mem_sup_left (mV _), Submodule.mem_sup_left (mV _), Submodule.mem_sup_left (mV _), Submodule.mem_sup_right (mU _), Submodule.mem_sup_right (mU _)]
  have g5 := Submodule.finrank_mono le
  rw [finrank_span_eq_card li, Fintype.card_fin] at g5
  omega

end

end UniquePolytopes.PairSpan

namespace PT4.Cls

open PT4.Red PT4.Red.Int PT4.Arith UniquePolytopes.PairSpan

section
variable {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell}

set_option maxHeartbeats 1000000 in
/-- the forms of a pair in a space of dimension 5 (the proof of `PT4.Cls.first` for vectors) -/
theorem pair_first (L : Layout N1 M1 X C) (Ex : Exist N1 M1 X C) (hC : ∀ k : ℕ, ∀ x ∈ X, x ≠ k) (R : (ZMod (nn N1 X) → ℝ × ℝ) → Prop)
    (rg : ∀ a : ZMod (nn N1 X) → ℝ × ℝ, Poly a → (∀ t, ∀ k : ℕ, col N1 X t.val = k → a t = pt (k : ℝ)) →
      (∀ i : ι, ∃ f g : Fin 3 → ℝ, ∀ t r, ok N1 M1 X C t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) ∧
        (PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) = 0 ↔ (C i).F (col N1 X t.val) (r.val : ℝ) = 0)) → R a)
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x : Vtx ι N1 M1 X → E} {F : ZMod (nn N1 X) → ZMod (mm M1) → Dual ℝ E} (hd : finrank ℝ E = 5)
    (hF' : ∀ t r, ok N1 M1 X C t r → ∀ i, 0 ≤ F t r (x i) ∧ (F t r (x i) = 0 ↔ Inc N1 M1 X C t r i)) : ∃ a₀ : ZMod (nn N1 X) → ℝ × ℝ, R a₀ ∧ ∃ Ψ : E ≃ₗ[ℝ] (Fin 5 → ℝ), ∀ t r, ok N1 M1 X C t r → ∃ k : ℝ, 0 < k ∧ ∀ x, F t r x = k * T (a₀ t) (pt (r.val : ℝ)) (Ψ x) := by
  have hn3 : 3 ≤ nn N1 X := by simp only [nn]; omega
  have hn : 4 ≤ nn N1 X := by simp only [nn]; omega
  have hm : 4 ≤ mm M1 := by simp only [mm]; omega
  have hS : Side (fun t => (x (Sum.inl t))) (fun r => (x (Sum.inr (Sum.inl r))))
      (fun c => (x (Sum.inr (Sum.inr c)))) F (ok N1 M1 X C) (rim N1 M1 X C) :=
    { fv := fun t r o i => hF' t r o (Sum.inl i)
      fu := fun t r o j => hF' t r o (Sum.inr (Sum.inl j))
      fw := fun t r o c => hF' t r o (Sum.inr (Sum.inr c))
      off := L.off
      row := L.row
      dom := L.dom }
  have hS' : Side (fun r => (x (Sum.inr (Sum.inl r)))) (fun t => (x (Sum.inl t)))
      (fun c => (x (Sum.inr (Sum.inr c)))) (fun r t => F t r) (fun r t => ok N1 M1 X C t r)
      (fun c r t => rim N1 M1 X C c t r) :=
    { fv := fun r t o j => hF' t r o (Sum.inr (Sum.inl j))
      fu := fun r t o i => hF' t r o (Sum.inl i)
      fw := fun r t o c => hF' t r o (Sum.inr (Sum.inr c))
      off := fun c => by obtain ⟨t, r, o, nr⟩ := L.off c; exact ⟨r, t, o, nr⟩
      row := L.colu
      dom := L.dom' }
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
  obtain ⟨a₀, hR, Ψ, hΨ⟩ := completion_set (E := E) (N := (N1 : ℤ) + 100) (M := (M1 : ℤ) + 100) hn hm hd hS hS' L.conn (by omega) (by omega)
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
      exact ⟨j, j1, j2, puLayOf L (fun a b hab => by simp only [Int.rimD, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := L.capX i h1 h2
      exact ⟨j, j1, j2, puLayOf L (fun a b hab => by simp only [Int.rimX, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := L.capD' j h1 h2
      exact ⟨i, i1, i2, puLayOf L (fun a b hab => by simp only [Int.rimD', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := L.capX' j h1 h2
      exact ⟨i, i1, i2, puLayOf L (fun a b hab => by simp only [Int.rimX', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (c := (N1 : ℤ) + 40) (d := (N1 : ℤ) + 48) (c' := (M1 : ℤ) + 45) (c1 := (N1 : ℤ) + 47) (c1' := (M1 : ℤ) + 56)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (puLayOf L (fun a b hab => by simp only [Int.rimL1, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL1)
    (puLayOf L (fun a b hab => by simp only [Int.rimL2, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL2)
    (puLayOf L (fun a b hab => by simp only [Int.rimL3, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL3)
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

/-- the vectors of a pair, when the forms are the forms of the cells (from the proof of `PT4.Cls.finish`) -/
theorem pair_close (L : Layout N1 M1 X C) (Ex : Exist N1 M1 X C) {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x : Vtx ι N1 M1 X → E} {F : ZMod (nn N1 X) → ZMod (mm M1) → Dual ℝ E}
    (hF' : ∀ t r, ok N1 M1 X C t r → ∀ i, 0 ≤ F t r (x i) ∧ (F t r (x i) = 0 ↔ Inc N1 M1 X C t r i)) (Ψ : E ≃ₗ[ℝ] (Fin 5 → ℝ))
    (hΨ : ∀ t r, ok N1 M1 X C t r → ∃ k : ℝ, 0 < k ∧ ∀ x, F t r x = k * T (pt (col N1 X t.val)) (pt (r.val : ℝ)) (Ψ x)) :
    ∃ l : Vtx ι N1 M1 X → ℝ, (∀ i, 0 < l i) ∧ ∀ i, Ψ (x i) = l i • vec N1 M1 X C i := by
  have hker : ∀ i : Vtx ι N1 M1 X, ∃ l : ℝ, Ψ (x i) = l • vec N1 M1 X C i := by
    intro i
    have z : ∀ t r, ok N1 M1 X C t r → Inc N1 M1 X C t r i → TT N1 M1 X t r (Ψ (x i)) = 0 := by
      intro t r o hi
      obtain ⟨k, kp, hk⟩ := hΨ t r o
      have e0 := (hF' t r o i).2.2 hi
      rw [hk] at e0
      exact (mul_eq_zero.1 e0).resolve_left kp.ne'
    rcases i with s | j | c
    · exact puKerV L s _ (fun t r o hi => z t r o hi)
    · exact puKerU L j _ (fun t r o hi => z t r o hi)
    · obtain ⟨l, hl⟩ := L.ker c _ (fun t r hr => z t r (L.rim_ok c t r hr) hr)
      exact ⟨l, hl⟩
  choose l hl using hker
  have lpos : ∀ i, 0 < l i := by
    intro i
    have hv := Ex.pos i
    have nn0 : ∀ t r, ok N1 M1 X C t r → 0 ≤ TT N1 M1 X t r (Ψ (x i)) := by
      intro t r o
      obtain ⟨k, kp, hk⟩ := hΨ t r o
      have := (hF' t r o i).1
      rw [hk] at this
      exact nonneg_of_mul_nonneg_right this kp
    obtain ⟨t0, r0, o0, n0⟩ : ∃ t r, ok N1 M1 X C t r ∧ ¬ Inc N1 M1 X C t r i := by
      rcases i with s | j | c
      · obtain ⟨t, o, h1, h2⟩ := L.row 0 s (s + 1)
        exact ⟨t, 0, o, fun h => h.elim h1 h2⟩
      · obtain ⟨r, o, h1, h2⟩ := L.colu 0 j (j + 1)
        exact ⟨0, r, o, fun h => h.elim h1 h2⟩
      · exact L.off c
    have p0 : 0 < TT N1 M1 X t0 r0 (Ψ (x i)) := by
      refine lt_of_le_of_ne (nn0 t0 r0 o0) (fun e => n0 ?_)
      obtain ⟨k, kp, hk⟩ := hΨ t0 r0 o0
      apply ((hF' t0 r0 o0 i).2).1
      rw [hk]
      have e' : T (pt (col N1 X t0.val)) (pt (r0.val : ℝ)) (Ψ (x i)) = 0 := e.symm
      rw [e', mul_zero]
    have hpos : 0 < hgt N1 M1 X C (Ψ (x i)) := by
      unfold hgt
      apply Finset.sum_pos'
      · intro t _
        apply Finset.sum_nonneg
        intro r _
        split_ifs with o
        · exact nn0 t r o
        · exact le_refl 0
      · refine ⟨t0, Finset.mem_univ _, ?_⟩
        apply Finset.sum_pos'
        · intro r _
          split_ifs with o
          · exact nn0 t0 r o
          · exact le_refl 0
        · refine ⟨r0, Finset.mem_univ _, ?_⟩
          rw [if_pos o0]
          exact p0
    rw [hl i, puHgtSmul] at hpos
    nlinarith
  exact ⟨l, lpos, hl⟩

end

end PT4.Cls

namespace PT4.PapLay

open PT4.Arith (Ell pt nn mm col colSet Kap Vtx cap cap0 vec pol ok rim Inc Ix0 TT hgt Cols Layout Exist)
open PT4.Cls (Sys0 layout0 exist)
open UniquePolytopes.PairSpan

variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset Ell}

/-- the pair in a space of dimension 5 -/
theorem pair_five (hs : System N1 M1 Y C₁) {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x : Vtx {w // w ∈ C₁} N1 M1 Y → E} {F : ZMod (nn N1 Y) → ZMod (mm M1) → Dual ℝ E} (hd : finrank ℝ E = 5)
    (hF' : ∀ t r, ok N1 M1 Y (fam C₁) t r → ∀ i, 0 ≤ F t r (x i) ∧ (F t r (x i) = 0 ↔ Inc N1 M1 Y (fam C₁) t r i)) : ∃ Ψ : E ≃ₗ[ℝ] (Fin 5 → ℝ), ∃ l : Vtx {w // w ∈ C₁} N1 M1 Y → ℝ, (∀ i, 0 < l i) ∧ ∀ i, Ψ (x i) = l i • vec N1 M1 Y (fam C₁) i := by
  have L := layout0 (sys0 hs)
  have E' := exist (sys0 hs)
  have hg : PT4.Arith.Good N1 Y := hs.hY
  obtain ⟨a₀, hR, Ψ, hΨ⟩ := PT4.Cls.pair_first L E' (fun k x hx e => (hs.hY x hx).2.2 k (by exact_mod_cast e)) (fun a => ∀ t, a t = pt (col N1 Y t.val))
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
            exact (h _ _ (L.rim_ok _ _ _ rm)).2.2 rm
          · obtain ⟨t, r, o, nr⟩ := L.off (.inl ⟨w, hw⟩)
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
  obtain ⟨l, h1, h2⟩ := PT4.Cls.pair_close L E' hF' Ψ fun t r o => by rw [← hR t]; exact hΨ t r o
  exact ⟨Ψ, l, h1, h2⟩

/-- **A pair in a larger space.** See the head of the file. -/
theorem pair_any (hs : System N1 M1 Y C₁) {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x : Vtx {w // w ∈ C₁} N1 M1 Y → E} {F : ZMod (nn N1 Y) → ZMod (mm M1) → Dual ℝ E}
    (hF' : ∀ t r, ok N1 M1 Y (fam C₁) t r → ∀ i, 0 ≤ F t r (x i) ∧ (F t r (x i) = 0 ↔ Inc N1 M1 Y (fam C₁) t r i))
    (Z : ZMod (nn N1 Y) → ZMod (mm M1) → Submodule ℝ E) (dim : ∀ t r, ok N1 M1 Y (fam C₁) t r → finrank ℝ (Z t r) ≤ 4)
    (mem : ∀ t r, ok N1 M1 Y (fam C₁) t r → ∀ i, Inc N1 M1 Y (fam C₁) t r i → x i ∈ Z t r) :
    ∃ g : (Fin 5 → ℝ) →ₗ[ℝ] E, Function.Injective g ∧ ∃ l : Vtx {w // w ∈ C₁} N1 M1 Y → ℝ, (∀ i, 0 < l i) ∧ ∀ i, x i = l i • g (vec N1 M1 Y (fam C₁) i) := by
  have L := layout0 (sys0 hs)
  have hn3 : 3 ≤ nn N1 Y := by simp only [nn]; omega
  have hn : 4 ≤ nn N1 Y := by simp only [nn]; omega
  have hm : 4 ≤ mm M1 := by simp only [mm]; omega
  have hS : PT4.Red.Side (fun t => (x (Sum.inl t))) (fun r => (x (Sum.inr (Sum.inl r))))
      (fun c => (x (Sum.inr (Sum.inr c)))) F (ok N1 M1 Y (fam C₁)) (rim N1 M1 Y (fam C₁)) :=
    { fv := fun t r o i => hF' t r o (Sum.inl i)
      fu := fun t r o j => hF' t r o (Sum.inr (Sum.inl j))
      fw := fun t r o c => hF' t r o (Sum.inr (Sum.inr c))
      off := L.off
      row := L.row
      dom := L.dom }
  have hS' : PT4.Red.Side (fun r => (x (Sum.inr (Sum.inl r)))) (fun t => (x (Sum.inl t)))
      (fun c => (x (Sum.inr (Sum.inr c)))) (fun r t => F t r) (fun r t => ok N1 M1 Y (fam C₁) t r)
      (fun c r t => rim N1 M1 Y (fam C₁) c t r) :=
    { fv := fun r t o j => hF' t r o (Sum.inr (Sum.inl j))
      fu := fun r t o i => hF' t r o (Sum.inl i)
      fw := fun r t o c => hF' t r o (Sum.inr (Sum.inr c))
      off := fun c => by obtain ⟨t, r, o, nr⟩ := L.off c; exact ⟨r, t, o, nr⟩
      row := L.colu
      dom := L.dom' }
  have z : Sp (ok N1 M1 Y (fam C₁)) (rim N1 M1 Y (fam C₁)) Z (fun t => x (Sum.inl t)) (fun r => x (Sum.inr (Sum.inl r))) (fun c => x (Sum.inr (Sum.inr c))) :=
    ⟨dim, fun t r o i => mem t r o (Sum.inl i), fun t r o j => mem t r o (Sum.inr (Sum.inl j)), fun t r o c => mem t r o (Sum.inr (Sum.inr c))⟩
  have hr : ∀ c, ∃ t r, ok N1 M1 Y (fam C₁) t r ∧ rim N1 M1 Y (fam C₁) c t r := by
    intro c
    by_contra hc
    push Not at hc
    have no : ∀ t r, ¬ rim N1 M1 Y (fam C₁) c t r := fun t r h => hc t r (L.rim_ok c t r h) h
    obtain ⟨k, hk⟩ := L.ker c ![1, 0, 0, 0, 0] fun t r h => absurd h (no t r)
    obtain ⟨k', hk'⟩ := L.ker c ![0, 1, 0, 0, 0] fun t r h => absurd h (no t r)
    have a0 := congrFun hk 0; have a1 := congrFun hk 1; have b0 := congrFun hk' 0; have b1 := congrFun hk' 1
    simp only [Pi.smul_apply, smul_eq_mul] at a0 a1 b0 b1
    simp at a0 a1 b0 b1
    rcases a1 with h | h
    · rw [h] at a0; simp at a0
    · rw [h] at b1; simp at b1
  obtain ⟨d5, hW⟩ := dim5 hn hm hS hS' L.conn z hr
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range fun t => x (Sum.inl t)) ⊔ Submodule.span ℝ (Set.range fun r => x (Sum.inr (Sum.inl r)))
  have hx : ∀ i, x i ∈ S := by
    rintro (t | r | c)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨t, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨r, rfl⟩)
    · exact hW c
  obtain ⟨Ψ, l, lp, hl⟩ := pair_five hs (E := S) (x := fun i => ⟨x i, hx i⟩) (F := fun t r => (F t r).comp S.subtype) d5 (fun t r o i => hF' t r o i)
  refine ⟨S.subtype.comp Ψ.symm.toLinearMap, S.injective_subtype.comp Ψ.symm.injective, l, lp, fun i => ?_⟩
  have : (⟨x i, hx i⟩ : S) = l i • Ψ.symm (vec N1 M1 Y (fam C₁) i) := by rw [← map_smul, ← hl, LinearEquiv.symm_apply_apply]
  simpa using congrArg S.subtype this

end PT4.PapLay

#print axioms PT4.PapLay.pair_any
