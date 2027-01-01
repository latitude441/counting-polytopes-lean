/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Caps.Levels
public import Library.Caps.Centre

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Lemma 4.4 of "Projective uniqueness and the number of convex polytopes": level functions

=== HAND PROOF
Printed: Lemma 4.4. Scale the forms so that F_(t,r)(o*) = 1. Then F_(t,r)(Y + Z) = ℓ_t(Y) + m_r(Z) for Y in 𝒱 and Z in 𝒰. There are numbers ς_i > 0 with ℓ_t(V_i) = ς_i A(t - i) for all t and i. In the same way m_r(U_j) = ς'_j A(r - j) with ς'_j > 0.

1. The space of level functions. Let 𝒮 be the set of the functions t ↦ ℓ_t(Y) with Y in 𝒱. It contains the constant 1 and the functions L_i(t) = ℓ_t(V_i). Each L_i is not negative and is zero exactly at t = i and t = i + 1. For each i the functions 1, L_(i-1), L_i span 𝒮. So a function in 𝒮 with equal values at i and i + 1 is a combination of 1 and L_i. Write e_i for the difference ℓ_(i+1) - ℓ_i.

2. The recursion. For each i there are caps D(i, j) and X(i, j') in the set, because 3 is invertible modulo n. Let w be one of them and write W_w = Y + Z. The function t ↦ ℓ_t(Y) is not constant, because the row of the centre has a rim pair that is not in the rim of w. The rim of D gives ℓ_(i+2) - ℓ_(i-1) = λ_i e_i, and λ_i > 0 by the value at V_(i-1). The rim of X gives that ℓ_(i+2) - ℓ_(i-2) is a multiple of e_(i-1) + e_i. With the first equation at i - 1 and at i this difference is (λ_(i-1) - 1) e_(i-1) + (λ_i - 1) e_i. The forms e_(i-1) and e_i are independent. So λ_(i-1) = λ_i for all i. Let λ be the common value.

3. Factors. Put κ = √(λ + 1). Define h(0) = 0, h(1) = 1 and h(j+1) + h(j-1) = κ h(j), so h(-1) = -1. Let P_j = h(j) h(j-1). Then P_(j+2) - P_(j-1) = κ (h(j+1)² - h(j-1)²) - (P_(j+1) - P_j) = λ (P_(j+1) - P_j). So P_j and L_i(i + j) satisfy the same recursion. For j = 0, 1, 2 their values are 0, 0, κ and 0, 0, L_i(i + 2). So L_i(i + j) = L_i(i + 2) h(j) h(j-1) / κ for j ≥ 1. The left side is positive for 2 ≤ j ≤ n - 1 and zero for j = n. So h(1), ..., h(n-1) are positive and h(n) = 0.

4. Comparison. Let h'(j) = sin(jθ/2) / sin(θ/2) and κ' = 2 cos(θ/2). This function has the same values at 0, 1 and n, it is positive between, and it satisfies the recursion with κ'. Let ω(j) = h'(j+1) h(j) - h'(j) h(j+1). Then ω(0) = ω(n-1) = 0 and ω(j) - ω(j-1) = (κ' - κ) h(j) h'(j). The sum over j is zero, and all products h(j) h'(j) are positive. So κ = κ' and h = h'. Since A(j) = 2 sin(jθ/2) sin((j-1)θ/2), the value L_i(i + j) is a positive multiple of A(j), and the factor does not depend on j.

5. For the forms m_r interchange the two factors and use the caps D' and X'.

=== STATEMENTS
* levels_short : the first formula of Lemma 4.4. The `example` compares it with the library theorem `PT4.Cap.levels`: the statements are the same. The forms are not scaled, so the formula has the factor F t r o. The second formula is the same theorem with the two factors interchanged; the module on Lemma 4.5 uses it in this way.
* P_rec : the recursion of P_j in part 3. span_dim : 𝒱 has dimension three.
Difference: the statement has the hypothesis that the space has dimension five, as in the library. The proof does not need it.
-/

open Module

namespace Short.Cap
open PT4.Cap

/-- In a space of dimension 3, two forms that kill the same two independent vectors are proportional. -/
theorem line3 {E : Type} [AddCommGroup E] [Module ℝ E] {S : Submodule ℝ E} [FiniteDimensional ℝ S] (hS : finrank ℝ S = 3) {Y o v : E}
    (hY : Y ∈ S) (ho : o ∈ S) (hv : v ∈ S) (ind : ∀ a b : ℝ, a • Y + b • o = 0 → a = 0 ∧ b = 0) {φ ψ : Dual ℝ E} (f1 : φ Y = 0) (f2 : φ o = 0)
    (g1 : ψ Y = 0) (g2 : ψ o = 0) (g3 : ψ v ≠ 0) : ∀ y ∈ S, φ y = φ v / ψ v * ψ y := by
  have li : LinearIndependent ℝ (![⟨Y, hY⟩, ⟨o, ho⟩, ⟨v, hv⟩] : Fin 3 → S) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : g 0 • Y + g 1 • o + g 2 • v = 0 := by
      have := congrArg (Subtype.val) hg
      simpa [Fin.sum_univ_three] using this
    have h2 : g 2 = 0 := by
      have := congrArg ψ h1
      simp only [map_add, map_smul, smul_eq_mul, g1, g2, mul_zero, zero_add, map_zero] at this
      exact (mul_eq_zero.1 this).resolve_right g3
    rw [h2, zero_smul, add_zero] at h1
    obtain ⟨h3, h4⟩ := ind _ _ h1
    intro i; fin_cases i
    · exact h3
    · exact h4
    · exact h2
  have sp := li.span_eq_top_of_card_eq_finrank' (by simp [hS])
  intro y hy
  have : (⟨y, hy⟩ : S) ∈ Submodule.span ℝ (Set.range (![⟨Y, hY⟩, ⟨o, ho⟩, ⟨v, hv⟩] : Fin 3 → S)) := by rw [sp]; trivial
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 this
  have h1 : y = g 0 • Y + g 1 • o + g 2 • v := by
    have := congrArg (Subtype.val) hg
    simpa [Fin.sum_univ_three] using this.symm
  rw [h1]
  simp only [map_add, map_smul, smul_eq_mul, f1, f2, g1, g2, mul_zero, zero_add]
  field_simp

/-- Consecutive products of the sequence `h(0)=0, h(1)=1, h(j+1)+h(j-1)=κ h(j)`, with `h(-1)=-1`: `P 0 = 0`, `P (j+1) = h(j+1) h(j)`. -/
noncomputable def P (κ : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => hs κ (j + 1) * hs κ j

/-- `P_{j+3} - P_j = (κ^2 - 1)(P_{j+2} - P_{j+1})`, by the intermediate difference of squares of the text. -/
theorem P_rec (κ : ℝ) (j : ℕ) : P κ (j + 3) - P κ j = (κ ^ 2 - 1) * (P κ (j + 2) - P κ (j + 1)) := by
  cases j with
  | zero => simp only [P, hs]; ring
  | succ j =>
    have e1 : hs κ (j + 2) = κ * hs κ (j + 1) - hs κ j := rfl
    have e2 : hs κ (j + 3) = κ * hs κ (j + 2) - hs κ (j + 1) := rfl
    have e3 : hs κ (j + 4) = κ * hs κ (j + 3) - hs κ (j + 2) := rfl
    -- with J = j + 2 the middle index: h(J+1)+h(J-1) = κ h(J), h(J)+h(J-2) = κ h(J-1)
    have s1 : (P κ (j + 4) + P κ (j + 3)) - (P κ (j + 2) + P κ (j + 1)) = κ * (hs κ (j + 3) ^ 2 - hs κ (j + 1) ^ 2) := by
      show hs κ (j + 4) * hs κ (j + 3) + hs κ (j + 3) * hs κ (j + 2) - (hs κ (j + 2) * hs κ (j + 1) + hs κ (j + 1) * hs κ j) = _
      linear_combination hs κ (j + 3) * e3 + hs κ (j + 1) * (-1 : ℝ) * e1 
    have s2 : hs κ (j + 3) ^ 2 - hs κ (j + 1) ^ 2 = κ * (P κ (j + 3) - P κ (j + 2)) := by
      show _ = κ * (hs κ (j + 3) * hs κ (j + 2) - hs κ (j + 2) * hs κ (j + 1))
      linear_combination (hs κ (j + 3) - hs κ (j + 1)) * e2
    show P κ (j + 4) - P κ (j + 1) = (κ ^ 2 - 1) * (P κ (j + 3) - P κ (j + 2))
    linear_combination s1 + κ * s2

section
variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {V U : ZMod n → E} {F : ZMod n → ZMod n → Dual ℝ E} {ok : ZMod n → ZMod n → Prop}

/-- the span of the polygon vertices of one factor has dimension 3 -/
theorem span_dim (hn : 10 ≤ n) (h : Side V U F ok) (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1)) :
    finrank ℝ (Submodule.span ℝ (Set.range V)) = 3 := by
  have li : LinearIndependent ℝ ![V (0 - 1), V 0, V (0 + 1)] := by
    rw [Fintype.linearIndependent_iff]
    intro g e
    simp only [Fin.sum_univ_three] at e
    obtain ⟨e0, e1, e2⟩ := Centre.indep3 hn h 0 (a := g 0) (b := g 1) (c := g 2) (by simpa using e)
    intro k
    fin_cases k
    · exact e0
    · exact e1
    · exact e2
  have eq : Submodule.span ℝ (Set.range V) = Submodule.span ℝ (Set.range ![V (0 - 1), V 0, V (0 + 1)]) := by
    refine le_antisymm (fun y hy => ?_) (Submodule.span_mono ?_)
    · obtain ⟨a, b, c, e⟩ := Centre.three 0 (pV 0) hy
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨![a, b, c], by simp [Fin.sum_univ_three, e]⟩
    · rintro _ ⟨k, rfl⟩
      fin_cases k
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  rw [eq, finrank_span_eq_card li]
  rfl

/-- **Lemma 4.4: level functions.** -/
theorem levels_short [NeZero n] [FiniteDimensional ℝ E] (hn : 10 ≤ n) (hd : finrank ℝ E = 5) (h : Side V U F ok) (h' : Side U V (fun r t => F t r) (fun r t => ok t r))
    (pU : ∀ j k : ZMod n, ∃ a b c : ℝ, U k = a • U (j - 1) + b • U j + c • U (j + 1))
    (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1))
    (o : E) (o1 : o ∈ Submodule.span ℝ (Set.range V)) (o2 : o ∈ Submodule.span ℝ (Set.range U)) (o3 : ∀ t r, ok t r → 0 < F t r o)
    (o4 : ∀ x : E, ∃ y ∈ Submodule.span ℝ (Set.range V), ∃ w ∈ Submodule.span ℝ (Set.range U), x = y + w) :
    ∀ i, ∃ s : ℝ, 0 < s ∧ ∀ t r, ok t r → F t r (V i) = F t r o * (s * A (t - i)) := by
  have small : ∀ m : ℕ, 0 < m → m < n → (m : ZMod n) ≠ 0 := fun m h1 h2 h => by
    have := (ZMod.natCast_eq_zero_iff m n).1 h
    exact absurd (Nat.le_of_dvd h1 this) (by omega)
  have n1 : (1 : ZMod n) ≠ 0 := by simpa using small 1 one_pos (by omega)
  -- the level forms `ℓ_t`, `m_r`
  choose ρ hρ using (fun t => Centre.colok h t)
  choose σ hσ using (fun r => Centre.colok h' r)
  set 𝒱 := Submodule.span ℝ (Set.range V) with h𝒱
  have mV : ∀ i, V i ∈ 𝒱 := fun i => Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ZMod n → Dual ℝ E, ∀ t y, l t y = F t (ρ t) y / F t (ρ t) o :=
    ⟨fun t => (F t (ρ t) o)⁻¹ • F t (ρ t), fun t y => by simp [div_eq_inv_mul]⟩
  have cV : ∀ t r, ok t r → ∀ y ∈ 𝒱, F t r y = F t r o * l t y := by
    intro t r h1 y hy
    have a := col_prop h.fv pV o1 t r (ρ t) h1 (hρ t) hy
    have b := (o3 _ _ (hρ t)).ne'
    rw [hl]; field_simp; linarith
  have cU : ∀ t r, ok t r → ∀ y ∈ Submodule.span ℝ (Set.range U), F t r y = F t r o * (F (σ r) r y / F (σ r) r o) := by
    intro t r h1 y hy
    have a : F t r y * F (σ r) r o = F (σ r) r y * F t r o :=
      col_prop (F := fun r t => F t r) (ok := fun r t => ok t r) h'.fv pU o2 r t (σ r) h1 (hσ r) hy
    have b := (o3 _ _ (hσ r)).ne'
    field_simp; linarith
  have lo : ∀ t, l t o = 1 := fun t => by rw [hl]; exact div_self (o3 _ _ (hρ t)).ne'
  have L0 : ∀ k t, 0 ≤ l t (V k) ∧ (l t (V k) = 0 ↔ t = k ∨ t = k + 1) := by
    intro k t
    have a := h.fv t (ρ t) (hρ t) k
    have b := o3 _ _ (hρ t)
    rw [hl]
    exact ⟨div_nonneg a.1 b.le, by rw [div_eq_zero_iff, or_iff_left b.ne', a.2]⟩
  have pos : ∀ i, ∀ m : ℕ, 2 ≤ m → m < n → 0 < l (i + m) (V i) := by
    intro i m h1 h2
    refine lt_of_le_of_ne (L0 i _).1 (fun e => ?_)
    rcases (L0 i _).2.1 e.symm with h | h
    · exact small m (by omega) h2 (by simpa using h)
    · have h4 : (m : ZMod n) = 1 := add_left_cancel h
      have h5 : ((m - 1 : ℕ) : ZMod n) = 0 := by rw [Nat.cast_sub (by omega), Nat.cast_one, h4, sub_self]
      exact small (m - 1) (by omega) (by omega) h5
  have z1 : ∀ i, l i (V i) = 0 := fun i => (L0 i i).2.2 (Or.inl rfl)
  have z2 : ∀ i, l (i + 1) (V i) = 0 := fun i => (L0 i (i + 1)).2.2 (Or.inr rfl)
  have z3 : ∀ i, l i (V (i - 1)) = 0 := fun i => (L0 (i - 1) i).2.2 (Or.inr (by ring))
  have p1 : ∀ i, 0 < l (i + 1) (V (i - 1)) := fun i => by
    have := pos (i - 1) 2 le_rfl (by omega)
    rwa [show i - 1 + ((2 : ℕ) : ZMod n) = i + 1 by push_cast; ring] at this
  have p2 : ∀ i, 0 < l (i + 2) (V (i - 1)) := fun i => by
    have := pos (i - 1) 3 (by omega) (by omega)
    rwa [show i - 1 + ((3 : ℕ) : ZMod n) = i + 2 by push_cast; ring] at this
  have p3 : ∀ i, 0 < l (i - 1) (V i) := fun i => by
    have := pos i (n - 1) (by omega) (by omega)
    rwa [show i + ((n - 1 : ℕ) : ZMod n) = i - 1 by rw [Nat.cast_sub (by omega)]; simp; ring] at this
  have dim : finrank ℝ 𝒱 = 3 := span_dim hn h pV
  -- every cap of row j: its part Y in 𝒱 is independent of o, and rim differences kill Y and o
  have cap : ∀ (W : E) (j a b : ZMod n) (R : ZMod n → ZMod n → Prop), (∀ t r, ok t r → (F t r W = 0 ↔ R t r)) → ok a j → R a j → (∀ t, R t j → t = a ∨ t = b) →
      ∃ Y ∈ 𝒱, (∀ x y : ℝ, x • Y + y • o = 0 → x = 0 ∧ y = 0) ∧
        ∀ t t' r, ok t r → ok t' r → R t r → R t' r → (l t - l t') Y = 0 ∧ (l t - l t') o = 0 := by
    intro W j a b R hW ha hRa hR
    obtain ⟨Y, hY, Z, hZ, e⟩ := o4 W
    have val : ∀ t r, ok t r → (R t r ↔ l t Y + F (σ r) r Z / F (σ r) r o = 0) := by
      intro t r h1
      rw [← hW t r h1, e, map_add, cV t r h1 Y hY, cU t r h1 Z hZ, ← mul_add, mul_eq_zero, or_iff_right (o3 t r h1).ne']
    obtain ⟨t, ht, t1, t2⟩ := third h j a b
    have vary : l t Y ≠ l a Y := by
      intro hh
      have q1 := (val a j ha).1 hRa
      rw [← hh] at q1
      rcases hR t ((val t j ht).2 q1) with q | q
      · exact t1 q
      · exact t2 q
    refine ⟨Y, hY, fun x y hxy => ?_, fun t t' r h1 h2 r1 r2 => ⟨?_, ?_⟩⟩
    · have q1 := congrArg (l t) hxy
      have q2 := congrArg (l a) hxy
      simp only [map_add, map_smul, smul_eq_mul, lo, mul_one, map_zero] at q1 q2
      have q3 : x * (l t Y - l a Y) = 0 := by linarith
      have q4 := (mul_eq_zero.1 q3).resolve_right (sub_ne_zero.2 vary)
      exact ⟨q4, by rw [q4] at q1; linarith⟩
    · have q1 := (val t r h1).1 r1
      have q2 := (val t' r h2).1 r2
      simp only [LinearMap.sub_apply]; linarith
    · simp only [LinearMap.sub_apply, lo, sub_self]
  have nj : ∀ j : ZMod n, ¬ (j = j + 1 ∨ j = j - 1) := by
    rintro j (e | e)
    · exact n1 (left_eq_add.1 e)
    · exact n1 (sub_eq_self.1 e.symm)
  -- the D rim: `ℓ_{i+2} - ℓ_{i-1} = λ_i e_i`, `λ_i > 0`
  have hD : ∀ i, ∃ la : ℝ, 0 < la ∧ ∀ y ∈ 𝒱, l (i + 2) y - l (i - 1) y = la * (l (i + 1) y - l i y) := by
    intro i
    obtain ⟨j, ⟨c1, c2, c3, c4, c5, c6⟩, W, hW⟩ := h.dom1 i
    obtain ⟨Y, hY, ind, rim⟩ := cap W j (i - 1) (i + 2) _ (fun t r h1 => (hW t r h1).2) c1 (Or.inl ⟨rfl, Or.inl rfl⟩) (by
      rintro t (⟨_, q⟩ | ⟨q, _⟩)
      · exact q
      · exact absurd q (nj j))
    obtain ⟨f1, f2⟩ := rim (i + 2) (i - 1) j c2 c1 (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩)
    obtain ⟨g1, g2⟩ := rim (i + 1) i (j + 1) c4 c3 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩) (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)
    have g3 : (l (i + 1) - l i) (V (i - 1)) = l (i + 1) (V (i - 1)) := by simp [z3]
    have key := line3 dim hY o1 (mV (i - 1)) ind f1 f2 g1 g2 (by rw [g3]; exact (p1 i).ne')
    refine ⟨_, ?_, fun y hy => key y hy⟩
    rw [g3]
    refine div_pos ?_ (p1 i)
    rw [LinearMap.sub_apply, z1 (i - 1), sub_zero]
    exact p2 i
  choose la la0 hla using hD
  -- the X rim: the coefficient is the same for i - 1 and i
  have hc : ∀ i, la i = la (i - 1) := by
    intro i
    obtain ⟨j, ⟨c1, c2, c3, c4, c5, c6⟩, W, hW⟩ := h.plus i
    obtain ⟨Y, hY, ind, rim⟩ := cap W j (i - 2) (i + 2) _ (fun t r h1 => (hW t r h1).2) c1 (Or.inl ⟨rfl, Or.inl rfl⟩) (by
      rintro t (⟨_, q⟩ | ⟨q, _⟩)
      · exact q
      · exact absurd q (nj j))
    obtain ⟨f1, f2⟩ := rim (i + 2) (i - 2) j c2 c1 (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩)
    obtain ⟨g1, g2⟩ := rim (i + 1) (i - 1) (j + 1) c4 c3 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩) (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)
    have g3 : (l (i + 1) - l (i - 1)) (V i) = - l (i - 1) (V i) := by simp [z2]
    have key := line3 dim hY o1 (mV i) ind f1 f2 g1 g2 (by rw [g3]; exact neg_ne_zero.2 (p3 i).ne')
    set μ := (l (i + 2) - l (i - 2)) (V i) / (l (i + 1) - l (i - 1)) (V i)
    have a1 := key _ (mV i)
    have a2 := key _ (mV (i - 1))
    have b1 := hla i _ (mV i)
    have b2 := hla i _ (mV (i - 1))
    have b3 := hla (i - 1) _ (mV i)
    have b4 := hla (i - 1) _ (mV (i - 1))
    rw [show i - 1 + 2 = i + 1 by ring, show i - 1 - 1 = i - 2 by ring, show i - 1 + 1 = i by ring] at b3 b4
    simp only [LinearMap.sub_apply] at a1 a2
    rw [z2] at a1 b1 b3
    rw [z1 i] at b1 b3
    rw [z1 (i - 1)] at a2 b4
    rw [z3 i] at b4
    rw [z1 (i - 1), z3 i] at b2
    have k1 : (la (i - 1) - 1 - μ) * l (i - 1) (V i) = 0 := by linear_combination b1 + b3 - a1
    have k2 : (la i - 1 - μ) * l (i + 1) (V (i - 1)) = 0 := by linear_combination a2 - b2 - b4
    have k3 := (mul_eq_zero.1 k1).resolve_right (p3 i).ne'
    have k4 := (mul_eq_zero.1 k2).resolve_right (p1 i).ne'
    linarith
  have hl0 : ∀ i, la i = la 0 := const_of_step la hc
  obtain ⟨ka, hka⟩ : ∃ ka, ka = Real.sqrt (la 0 + 1) := ⟨_, rfl⟩
  have lpos := la0 0
  have ka2 : la 0 = ka ^ 2 - 1 := by rw [hka, Real.sq_sqrt (by linarith)]; ring
  have kap : 0 < ka := by rw [hka]; exact Real.sqrt_pos.2 (by linarith)
  -- the levels are consecutive products: `L_i(i+j) = L_i(i+2)/κ · P_j`
  have form : ∀ i, ∀ m : ℕ, l (i + (m : ZMod n)) (V i) = l (i + 2) (V i) / ka * P ka m := by
    intro i m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      match m, ih with
      | 0, _ => simp [P, z1]
      | 1, _ => simp [P, hs, z2]
      | 2, _ => simp only [P, hs]; push_cast; field_simp; ring
      | m + 3, ih =>
        have r := hla (i + m + 1) _ (mV i)
        rw [show i + (m : ZMod n) + 1 - 1 = i + (m : ZMod n) by ring, show i + (m : ZMod n) + 1 + 2 = i + ((m + 3 : ℕ) : ZMod n) by push_cast; ring,
          show i + (m : ZMod n) + 1 + 1 = i + ((m + 2 : ℕ) : ZMod n) by push_cast; ring, show i + (m : ZMod n) + 1 = i + ((m + 1 : ℕ) : ZMod n) by push_cast; ring,
          hl0, ka2, ih m (by omega), ih (m + 1) (by omega), ih (m + 2) (by omega)] at r
        linear_combination r - l (i + 2) (V i) / ka * P_rec ka m
  have hy : ∀ i, 0 < l (i + 2) (V i) := fun i => by simpa using pos i 2 le_rfl (by omega)
  have hP : ∀ m : ℕ, 2 ≤ m → m < n → 0 < P ka m := fun m h1 h2 => by
    have := pos 0 m h1 h2
    rw [form 0 m] at this
    exact (mul_pos_iff_of_pos_left (div_pos (hy 0) kap)).1 this
  have hpos : ∀ k, k < n - 1 → 0 < hs ka (k + 1) := by
    intro k
    induction k with
    | zero => intro _; simp [hs]
    | succ k ih => intro hk; exact (mul_pos_iff_of_pos_right (ih (by omega))).1 (hP (k + 2) (by omega) (by omega))
  have hzero : hs ka (n - 1 + 1) = 0 := by
    have h1 := form 0 (n - 1 + 1)
    rw [show ((n - 1 + 1 : ℕ) : ZMod n) = 0 by rw [show n - 1 + 1 = n by omega]; exact ZMod.natCast_self n, add_zero, z1 0] at h1
    have h2 : 0 < hs ka (n - 1) := by
      have := hpos (n - 2) (by omega)
      rwa [show n - 2 + 1 = n - 1 by omega] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left (div_pos (hy 0) kap).ne')).resolve_right h2.ne'
  -- comparison with the sine solution by the discrete Wronskian
  obtain ⟨x, hx⟩ : ∃ x, x = th n / 2 := ⟨_, rfl⟩
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hxn : (n : ℝ) * x = Real.pi := by rw [hx, th]; field_simp
  have hx0 : 0 < x := (mul_pos_iff_of_pos_left hnr).1 (by rw [hxn]; exact Real.pi_pos)
  have sinp : ∀ k : ℕ, 0 < k → k < n → 0 < Real.sin (k * x) := by
    intro k h1 h2
    have h1' : (0 : ℝ) < k := by exact_mod_cast h1
    have h2' : (k : ℝ) < n := by exact_mod_cast h2
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [← hxn]; exact mul_lt_mul_of_pos_right h2' hx0)
  have sx : 0 < Real.sin x := by simpa using sinp 1 (by omega) (by omega)
  have hk0 : ka = 2 * Real.cos x := by
    obtain ⟨κ', hκ'⟩ : ∃ κ', κ' = 2 * Real.cos x := ⟨_, rfl⟩
    have bpos : ∀ k, k < n - 1 → 0 < hs κ' (k + 1) := fun k hk => by
      rw [hκ', hs_sin x sx.ne']; exact div_pos (sinp (k + 1) (by omega) (by omega)) sx
    have bzero : hs κ' (n - 1 + 1) = 0 := by rw [hκ', hs_sin x sx.ne', show n - 1 + 1 = n by omega, hxn, Real.sin_pi, zero_div]
    have wr : ∀ k, hs κ' (k + 1) * hs ka k - hs κ' k * hs ka (k + 1) = (κ' - ka) * ∑ j ∈ Finset.range k, hs ka (j + 1) * hs κ' (j + 1) := by
      intro k
      induction k with
      | zero => simp [hs]
      | succ k ih => rw [Finset.sum_range_succ, mul_add, ← ih, hs_two, hs_two]; ring
    have w1 := wr (n - 1)
    rw [hzero, bzero, zero_mul, mul_zero, sub_zero] at w1
    have w2 : 0 < ∑ j ∈ Finset.range (n - 1), hs ka (j + 1) * hs κ' (j + 1) :=
      Finset.sum_pos (fun j hj => mul_pos (hpos j (Finset.mem_range.1 hj)) (bpos j (Finset.mem_range.1 hj))) ⟨0, Finset.mem_range.2 (by omega)⟩
    rw [← hκ']
    linarith [(mul_eq_zero.1 w1.symm).resolve_right w2.ne']
  -- `A(j) = 2 sin(jθ/2) sin((j-1)θ/2)`
  have hA : ∀ m : ℕ, m < n → A (m : ZMod n) = 2 * Real.sin x ^ 2 * P ka m := by
    intro m hm
    have e0 : A (m : ZMod n) = Real.cos x - Real.cos ((m : ℝ) * (2 * x) - x) := by
      have : th n = 2 * x := by rw [hx]; ring
      rw [A, ang, this, ZMod.val_natCast, Nat.mod_eq_of_lt hm]; congr 2 <;> ring
    rw [e0]
    cases m with
    | zero => simp [P]
    | succ m =>
      simp only [P]
      rw [hk0, hs_sin x sx.ne', hs_sin x sx.ne']
      have e1 : ((m + 1 : ℕ) : ℝ) * (2 * x) - x = ((m + 1 : ℕ) : ℝ) * x + (m : ℝ) * x := by push_cast; ring
      have e2 : Real.cos x = Real.cos (((m + 1 : ℕ) : ℝ) * x - (m : ℝ) * x) := by congr 1; push_cast; ring
      rw [e1, e2, Real.cos_add, Real.cos_sub]
      field_simp
      ring
  intro i
  refine ⟨l (i + 2) (V i) / ka / (2 * Real.sin x ^ 2), div_pos (div_pos (hy i) kap) (by positivity), fun t r h1 => ?_⟩
  rw [cV t r h1 _ (mV i)]
  congr 1
  have ht : t - i = (((t - i).val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val _).symm
  have e := form i (t - i).val
  rw [← ht, add_sub_cancel] at e
  rw [e, ht, hA _ (ZMod.val_lt _), ← ht]
  field_simp
end

end Short.Cap

example : type_of% @PT4.Cap.levels := @Short.Cap.levels_short
