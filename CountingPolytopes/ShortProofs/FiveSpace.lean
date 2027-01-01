/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Flat
public import Library.CapsAllDims.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Lemma 4.3 of "Projective uniqueness and the number of convex polytopes": spaces of dimension five

=== HAND PROOF
Printed: Lemma 4.3. In a realization fix one pair of blocks. Let V_i and U_j be the vectors of the two polygons and W_w the vectors of the caps. For each rim pair (t, r) let F_(t,r) be the form of the realization. It is not negative at all these vectors, and it is zero exactly at V_(t-1), V_t, U_(r-1), U_r and at the W_w with (t, r) in the rim of w. Let Z(t, r) be the kernel of the forms of the cross of (t, r). It contains these vectors, and its dimension is at most four (Lemma 4.2). Then the span of all V_i, U_j, W_w has dimension 5. There are spaces 𝒱 and 𝒰 of dimension 3 that contain all V_i and all U_j. Their intersection is a line, spanned by o*. Three consecutive V_i are a basis of 𝒱, and three consecutive U_j are a basis of 𝒰. For a suitable sign of o* all F_(t,r)(o*) are positive.

(a) Put E_t = span(V_(t-1), V_t) and G_r = span(U_(r-1), U_r). On V_(t-1), V_t, V_(t+1) a form with the first index t is positive only at the last vector, and a form with the first index t + 1 is positive only at the first vector. So three consecutive V_i are independent, and likewise three consecutive U_j. No V_i is in G_r: use a form F_(t,r) with t different from i and i + 1. In the same way no U_j is in E_t. Each row and each column has 30 rim pairs, so all these forms exist.

(b) Let w = D(i, j) be one of the caps, and let r = j + 1 or r = j - 1. Then (i, r) and (i + 1, r) are in the rim of w (Lemma 3.1). So W_w is in Z(i, r) and in the kernel of F_(i+1,r). This space is span(V_i) + G_r: it contains these three independent vectors, and its dimension is at most three, because V_(i-1) is in Z(i, r) and F_(i+1,r) is positive at V_(i-1).

(c) Fix j and take the three caps D(i, j) with i - 3j in {0, 5, 10}. The numbers F_(i,j-1)(V_i') for these three i and i' form a matrix with zero diagonal and positive other entries, because no two of the indices are adjacent. Its determinant is the sum of two positive products. The forms are zero on G_(j-1). So the three V_i are independent modulo G_(j-1).
  Suppose that G_(j-1) and G_(j+1) meet only in 0. By (b), W_w has one representation with G_(j-1) and one with G_(j+1). For each of the three i the coefficients of V_i in the two representations are different. Otherwise W_w is a multiple of V_i; but F_(i-1,j) is zero at W_w and positive at V_i. The difference of the two representations puts V_i into G_(j-1) + G_(j+1). This space has dimension only two modulo G_(j-1), but it contains three independent vectors. This is a contradiction. With (a) we get dim(G_(j-1) + G_(j+1)) = 3.

(d) So all triples of consecutive U_j span the same space 𝒰. For the V_i take for each i the three caps D'(i, j) with 3j in i - {18, 23, 28}. The second indices are not adjacent, because 3 is invertible and the differences of the values 3j are 5 or 10 up to sign. Parts (b) and (c) hold with the two factors interchanged. So all triples of consecutive V_i span the same space 𝒱.

(e) By (c), a basis of 𝒱 is independent modulo G_r for each r. So 𝒱 and G_r meet only in 0, and dim(𝒱 ∩ 𝒰) ≤ 1. By Lemma 4.2, Z(t, r) is the direct sum of E_t and G_r for each rim pair. Suppose that 𝒱 ∩ 𝒰 = 0. Then the components of W_w in 𝒱 and 𝒰 are determined. By (b) and the rim pair (i - 1, j) of w = D(i, j), the first component is in span(V_i) ∩ E_(i-1) = 0, and the second is in G_(j-1) ∩ G_j ∩ G_(j+1) = 0. So W_w = 0, a contradiction. So the intersection is a line span(o*), and the sum has dimension 5.

(f) For fixed t the restrictions of the F_(t,r) to 𝒱 have the kernel E_t and are positive at V_(t+1). So they are positive multiples of each other. The same holds for fixed r on 𝒰. The values at o* are not zero by (e). For each t choose r with 3r = t - 2. Then (t, r) and (t + 1, r) have the classes 2 and 3, and both are rim pairs. So all signs at o* are equal, and we choose the sign of o* that makes them positive.

(g) Each cap w has a rim pair (t, r). So W_w is in Z(t, r), and this space is in 𝒱 + 𝒰 by (e).

=== STATEMENTS
* five_short : the printed Lemma 4.3. The family x on the names `V4 n` is the family of all V_i, U_j, W_w. `FB s` says that s is a rim pair, and `I4 s a` says that the form of s is zero at the listed vector a. The hypothesis on F is the property of the forms above. The conclusion has all parts of the lemma: dimension 5; 𝒱 and 𝒰 of dimension 3; three consecutive vectors are independent and span 𝒱 or 𝒰; 𝒱 ∩ 𝒰 = span(o) with o ≠ 0; 𝒱 + 𝒰 is the span of all vectors; all F s o are positive.
* five_core : parts (c) to (g) for the abstract data of (a) and (b).
Differences between the statement and the paper: (1) the spaces Z(t, r) are given as a hypothesis: spaces of dimension at most four that contain the vectors at which the form of (t, r) is zero. This is Lemma 4.2 of the paper, which stands before this lemma; the proof of Theorem 4.1 supplies it. (2) The lemma holds in any real vector space of finite dimension, so the paper's space is one case. (3) The library proves this lemma in several parts and has no single theorem with this complete statement. The last `example` shows that five_short gives the library theorem `PT4.Dim.pair_span` (the dimension of the span).
The setup (`Side`, `Sp4`, and the theorems that fill them for the caps) is Lemma 3.1, Lemma 4.2 and the choice of the caps. It comes from the library.
-/

open Module

namespace Short.Cap
open PT4.Cap PT4.Dim PT4.Cap.Pl PT4.Dim.Flat

section
variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {V U : ZMod n → E} {F : ZMod n → ZMod n → Dual ℝ E} {ok : ZMod n → ZMod n → Prop}
  {Z : ZMod n → ZMod n → Submodule ℝ E}

/-- (a) three consecutive vectors `U_{r-1}, U_r, U_{r+1}` are independent -/
theorem tri (hn : 10 ≤ n) (h : Side V U F ok) (r : ZMod n) {a b c : ℝ} (e : a • U (r - 1) + b • U r + c • U (r + 1) = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have n1 := nz1 hn
  have n2 := nz2 hn
  obtain ⟨t, o⟩ := row h r
  obtain ⟨t', o'⟩ := row h (r + 1)
  obtain ⟨t'', o''⟩ := row h (r - 1)
  have hc : c = 0 := by
    have q := congrArg (F t r) e
    simp only [map_add, map_smul, smul_eq_mul, map_zero, u0 h o (j := r - 1) (.inr (by ring)), u0 h o (j := r) (.inl rfl), mul_zero, zero_add] at q
    exact (mul_eq_zero.1 q).resolve_right (up h o (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))).ne'
  have ha : a = 0 := by
    have q := congrArg (F t' (r + 1)) e
    simp only [map_add, map_smul, smul_eq_mul, map_zero, u0 h o' (j := r + 1) (.inl rfl), u0 h o' (j := r) (.inr rfl), mul_zero, add_zero] at q
    exact (mul_eq_zero.1 q).resolve_right (up h o' (fun x => n2 (by linear_combination x)) (fun x => n1 (by linear_combination x))).ne'
  refine ⟨ha, ?_, hc⟩
  have q := congrArg (F t'' (r - 1)) e
  simp only [ha, hc, zero_smul, zero_add, add_zero, map_smul, smul_eq_mul, map_zero] at q
  exact (mul_eq_zero.1 q).resolve_right (up h o'' (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))).ne'

/-- (a) `V_i` is not in `G_r = ⟨U_{r-1}, U_r⟩` -/
theorem offG (hn : 10 ≤ n) (h : Side V U F ok) (i r : ZMod n) {a b c : ℝ} (e : a • V i + b • U (r - 1) + c • U r = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨t, o, t1, t2⟩ := row2 h r i
  have ha : a = 0 := by
    have q := congrArg (F t r) e
    simp only [map_add, map_smul, smul_eq_mul, map_zero, u0 h o (j := r - 1) (.inr (by ring)), u0 h o (j := r) (.inl rfl), mul_zero, add_zero] at q
    exact (mul_eq_zero.1 q).resolve_right (vp h o t1 t2).ne'
  obtain ⟨hb, hc, _⟩ := tri hn h r (a := b) (b := c) (c := 0) (by rw [← e, ha]; module)
  exact ⟨ha, hb, hc⟩

/-- (b) `Z(i,r) ∩ ker F_{i+1,r} = ⟨V_i⟩ + G_r` -/
theorem rep [FiniteDimensional ℝ E] (hn : 10 ≤ n) (h : Side V U F ok) (z : Sp4 V U F ok Z) {i r : ZMod n} (o1 : ok i r) (o2 : ok (i + 1) r) {W : E}
    (w1 : W ∈ Z i r) (w2 : F (i + 1) r W = 0) : ∃ a b c : ℝ, W = a • V i + b • U (r - 1) + c • U r := by
  have p1 : F (i + 1) r (V (i - 1)) ≠ 0 :=
    (vp h o2 (fun x => nz2 hn (by linear_combination x)) (fun x => nz1 hn (by linear_combination x))).ne'
  have k1 := v0 h o2 (i := i) (.inr rfl)
  have k2 := u0 h o2 (j := r - 1) (.inr (by ring))
  have k3 := u0 h o2 (j := r) (.inl rfl)
  have first : ∀ {p q s u : ℝ} {X : E}, X = p • V (i - 1) + q • V i + s • U (r - 1) + u • U r → F (i + 1) r X = 0 → p = 0 := by
    intro p q s u X e e0
    rw [e] at e0
    simp only [map_add, map_smul, smul_eq_mul, k1, k2, k3, mul_zero, add_zero] at e0
    exact (mul_eq_zero.1 e0).resolve_right p1
  obtain ⟨a, b, c, d, q⟩ := span4 (z.dim i r o1) (z.mv i r o1 (i - 1) (.inr (by ring))) (z.mv i r o1 i (.inl rfl)) (z.mu i r o1 (r - 1) (.inr (by ring))) (z.mu i r o1 r (.inl rfl))
    (fun p q s u e => by
      have hp := first e.symm (map_zero _)
      obtain ⟨a1, a3, a4⟩ := offG hn h i r (a := q) (b := s) (c := u) (by rw [← e, hp]; module)
      exact ⟨hp, a1, a3, a4⟩) w1
  exact ⟨b, c, d, by rw [q, first q w2]; module⟩

/-- a `3 × 3` matrix with zero diagonal and positive other entries has determinant `m12 m23 m31 + m13 m21 m32 > 0`; so its kernel is zero -/
theorem det3 {m12 m13 m21 m23 m31 m32 x y w : ℝ} (h12 : 0 < m12) (h13 : 0 < m13) (h21 : 0 < m21) (h23 : 0 < m23) (h31 : 0 < m31) (h32 : 0 < m32)
    (e1 : y * m12 + w * m13 = 0) (e2 : x * m21 + w * m23 = 0) (e3 : x * m31 + y * m32 = 0) : x = 0 ∧ y = 0 ∧ w = 0 := by
  have D : 0 < m12 * m23 * m31 + m13 * m21 * m32 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · exact (mul_eq_zero.1 (show x * (m12 * m23 * m31 + m13 * m21 * m32) = 0 by linear_combination (-(m23 * m32)) * e1 + m13 * m32 * e2 + m12 * m23 * e3)).resolve_right D.ne'
  · exact (mul_eq_zero.1 (show y * (m12 * m23 * m31 + m13 * m21 * m32) = 0 by linear_combination (m23 * m31) * e1 - m13 * m31 * e2 + m13 * m21 * e3)).resolve_right D.ne'
  · exact (mul_eq_zero.1 (show w * (m12 * m23 * m31 + m13 * m21 * m32) = 0 by linear_combination (m21 * m32) * e1 + m12 * m31 * e2 - m12 * m21 * e3)).resolve_right D.ne'

/-- (c) the three `V_i` of the caps of row `j` are independent modulo `G_{j-1}` -/
theorem modG (h : Side V U F ok) {j i₁ i₂ i₃ : ZMod n} (f12 : Far i₁ i₂) (f13 : Far i₁ i₃) (f23 : Far i₂ i₃)
    (o1 : ok i₁ (j - 1)) (o2 : ok i₂ (j - 1)) (o3 : ok i₃ (j - 1)) {x y w b c : ℝ}
    (e : x • V i₁ + y • V i₂ + w • V i₃ = b • U (j - 2) + c • U (j - 1)) : x = 0 ∧ y = 0 ∧ w = 0 := by
  have k : ∀ {i}, ok i (j - 1) → x * F i (j - 1) (V i₁) + y * F i (j - 1) (V i₂) + w * F i (j - 1) (V i₃) = 0 := by
    intro i o
    have q := congrArg (F i (j - 1)) e
    simpa only [map_add, map_smul, smul_eq_mul, u0 h o (j := j - 2) (.inr (by ring)), u0 h o (j := j - 1) (.inl rfl), mul_zero, add_zero] using q
  have k1 := k o1
  have k2 := k o2
  have k3 := k o3
  rw [v0 h o1 (.inl rfl)] at k1
  rw [v0 h o2 (.inl rfl)] at k2
  rw [v0 h o3 (.inl rfl)] at k3
  exact det3 (vp h o1 f12.1 f12.2.1) (vp h o1 f13.1 f13.2.1) (vp h o2 f12.1.symm f12.2.2.2.1) (vp h o2 f23.1 f23.2.1) (vp h o3 f13.1.symm f13.2.2.2.1)
    (vp h o3 f23.1.symm f23.2.2.2.1) (by linarith) (by linarith) (by linarith)

/-- (c) a cap of row `j` puts `V_i` into `G_{j-1} + G_{j+1}` when `G_{j-1} ∩ G_{j+1} = 0` -/
theorem inGG [FiniteDimensional ℝ E] (hn : 10 ≤ n) (h : Side V U F ok) (z : Sp4 V U F ok Z) {j : ZMod n}
    (H : ∀ a b c d : ℝ, a • U (j - 2) + b • U (j - 1) = c • U j + d • U (j + 1) → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) {i : ZMod n} (D : DomZ F ok Z i j) :
    ∃ a b c d : ℝ, V i = a • U (j - 2) + b • U (j - 1) + (c • U j + d • U (j + 1)) := by
  obtain ⟨⟨o1, _, o3, o4, o5, o6⟩, W, hW, hz⟩ := D
  obtain ⟨a, b, c, q⟩ := rep hn h z o3 o4 (hz _ _ o3 ((hW _ _ o3).2.2 (.inr ⟨.inl rfl, .inl rfl⟩))) ((hW _ _ o4).2.2 (.inr ⟨.inl rfl, .inr rfl⟩))
  obtain ⟨a', b', c', q'⟩ := rep hn h z o5 o6 (hz _ _ o5 ((hW _ _ o5).2.2 (.inr ⟨.inr rfl, .inl rfl⟩))) ((hW _ _ o6).2.2 (.inr ⟨.inr rfl, .inr rfl⟩))
  rw [show j + 1 - 1 = j by ring] at q
  rw [show j - 1 - 1 = j - 2 by ring] at q'
  have hne : a - a' ≠ 0 := by
    intro h0
    have haa : a = a' := sub_eq_zero.1 h0
    obtain ⟨_, _, hb, hc⟩ := H b' c' b c (by
      have : a • V i + b • U j + c • U (j + 1) = a • V i + b' • U (j - 2) + c' • U (j - 1) := by rw [← q, q', haa]
      linear_combination (norm := module) (-1 : ℝ) • this)
    have q2 : W = a • V i := by rw [q, hb, hc]; module
    -- `F_{i-1,j}` kills `W` and is positive at `V_i`
    have e1 := (hW _ _ o1).2.2 (.inl ⟨rfl, .inl rfl⟩)
    rw [q2, map_smul, smul_eq_mul] at e1
    have ha := (mul_eq_zero.1 e1).resolve_right (vp h o1 (i := i) (fun x => nz1 hn (by linear_combination -x)) (fun x => nz2 hn (by linear_combination -x))).ne'
    obtain ⟨t, ht⟩ := row h (j + 2)
    rcases (hW _ _ ht).2.1 (by rw [q2, ha, zero_smul, map_zero]) with ⟨x, _⟩ | ⟨x | x, _⟩
    · exact nz2 hn (by linear_combination x)
    · exact nz1 hn (by linear_combination x)
    · exact nz3 hn (by linear_combination x)
  have z' : (a - a') • V i = b' • U (j - 2) + c' • U (j - 1) + ((-b) • U j + (-c) • U (j + 1)) := by
    have : a • V i + b • U j + c • U (j + 1) = a' • V i + b' • U (j - 2) + c' • U (j - 1) := by rw [← q, q']
    linear_combination (norm := module) this
  refine ⟨(a - a')⁻¹ * b', (a - a')⁻¹ * c', (a - a')⁻¹ * (-b), (a - a')⁻¹ * (-c), ?_⟩
  calc V i = (a - a')⁻¹ • ((a - a') • V i) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = _ := by rw [z']; simp only [smul_add, smul_smul]

/-- (c) `G_{j-1} ∩ G_{j+1} ≠ 0`: three vectors that are independent modulo `G_{j-1}` do not fit into `G_{j-1} + G_{j+1}`, of dimension two modulo `G_{j-1}` -/
theorem meetG [FiniteDimensional ℝ E] (hn : 10 ≤ n) (h : Side V U F ok) (z : Sp4 V U F ok Z) (j : ZMod n) :
    ¬ ∀ a b c d : ℝ, a • U (j - 2) + b • U (j - 1) = c • U j + d • U (j + 1) → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  intro H
  obtain ⟨i₁, i₂, i₃, f12, f13, f23, D1, D2, D3⟩ := z.dom3 j
  obtain ⟨a1, b1, c1, d1, q1⟩ := inGG hn h z H D1
  obtain ⟨a2, b2, c2, d2, q2⟩ := inGG hn h z H D2
  obtain ⟨a3, b3, c3, d3, q3⟩ := inGG hn h z H D3
  -- three vectors `(c_ν, d_ν)` of the plane are dependent
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.mulVecLin !![c1, c2, c3; d1, d2, d3]
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by simp))
  have e0 : c1 * x 0 + c2 * x 1 + c3 * x 2 = 0 := by simpa [f, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (LinearMap.mem_ker.1 hx) 0
  have e1 : d1 * x 0 + d2 * x 1 + d3 * x 2 = 0 := by simpa [f, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (LinearMap.mem_ker.1 hx) 1
  obtain ⟨y0, y1, y2⟩ := modG h f12 f13 f23 D1.1.2.2.2.2.1 D2.1.2.2.2.2.1 D3.1.2.2.2.2.1 (x := x 0) (y := x 1) (w := x 2)
    (b := x 0 * a1 + x 1 * a2 + x 2 * a3) (c := x 0 * b1 + x 1 * b2 + x 2 * b3) (by
      rw [q1, q2, q3]
      linear_combination (norm := module) e0 • U j + e1 • U (j + 1))
  exact hx0 (by funext k; fin_cases k <;> assumption)

/-- (d) all consecutive triples span the same space -/
theorem sameU [NeZero n] [FiniteDimensional ℝ E] (hn : 10 ≤ n) (h : Side V U F ok) (z : Sp4 V U F ok Z) (j : ZMod n) :
    Submodule.span ℝ {U (j - 1), U j, U (j + 1)} = Submodule.span ℝ (Set.range U) := by
  have next : ∀ j, U (j + 1) ∈ Submodule.span ℝ ({U (j - 2), U (j - 1), U j} : Set E) := by
    intro j
    have H := meetG hn h z j
    push Not at H
    obtain ⟨a, b, c, d, e, hne⟩ := H
    have hd0 : d ≠ 0 := by
      intro hd0
      obtain ⟨ha, hb, hc⟩ := tri hn h (j - 1) (a := a) (b := b) (c := -c) (by
        rw [show j - 1 - 1 = j - 2 by ring, show j - 1 + 1 = j by ring, e, hd0]; module)
      exact hne ha hb (neg_eq_zero.1 hc) hd0
    refine Submodule.mem_span_triple.2 ⟨d⁻¹ * a, d⁻¹ * b, d⁻¹ * (-c), ?_⟩
    calc _ = d⁻¹ • (a • U (j - 2) + b • U (j - 1) - c • U j) := by module
      _ = d⁻¹ • (d • U (j + 1)) := by rw [e]; congr 1; module
      _ = _ := by rw [smul_smul, inv_mul_cancel₀ hd0, one_smul]
  refine le_antisymm (Submodule.span_mono (by rintro _ (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩)) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, rfl⟩
  set S := Submodule.span ℝ ({U (j - 1), U j, U (j + 1)} : Set E)
  have key : ∀ m : ℕ, U (j - 1 + m) ∈ S ∧ U (j + m) ∈ S ∧ U (j + 1 + m) ∈ S := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      exact ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
    | succ m ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [show j - 1 + ((m + 1 : ℕ) : ZMod n) = j + m by push_cast; ring, show j + ((m + 1 : ℕ) : ZMod n) = j + 1 + m by push_cast; ring,
        show j + 1 + ((m + 1 : ℕ) : ZMod n) = j + 1 + m + 1 by push_cast; ring]
      refine ⟨h2, h3, ?_⟩
      refine (Submodule.span_le (p := S)).2 ?_ (next (j + 1 + m))
      rw [show j + 1 + (m : ZMod n) - 2 = j - 1 + m by ring, show j + 1 + (m : ZMod n) - 1 = j + m by ring]
      rintro _ (rfl | rfl | rfl) <;> assumption
  have := (key (k - j).val).2.1
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

/-- three independent vectors with a given span: its dimension -/
theorem fr3 {a b c : E} (hi : ∀ p q r : ℝ, p • a + q • b + r • c = 0 → p = 0 ∧ q = 0 ∧ r = 0) :
    LinearIndependent ℝ ![a, b, c] ∧ finrank ℝ (Submodule.span ℝ ({a, b, c} : Set E)) = 3 := by
  have li : LinearIndependent ℝ ![a, b, c] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    obtain ⟨a0, a1, a2⟩ := hi _ _ _ hg
    intro k; fin_cases k <;> assumption
  refine ⟨li, ?_⟩
  have := finrank_span_eq_card li
  rwa [show Set.range ![a, b, c] = {a, b, c} by simp [Matrix.range_cons, Set.insert_comm, Set.union_comm]; try ext; simp; try tauto] at this

/-- (e) `𝒱 ∩ G_r = 0`: a basis of `𝒱` is independent modulo `G_r` -/
theorem VG [NeZero n] [FiniteDimensional ℝ E] (hn : 10 ≤ n) (h : Side V U F ok) (h' : Side U V (fun r t => F t r) (fun r t => ok t r)) (z : Sp4 V U F ok Z)
    (z' : Sp4 U V (fun r t => F t r) (fun r t => ok t r) (fun r t => Z t r)) (r : ZMod n) {b c : ℝ}
    (y : b • U (r - 1) + c • U r ∈ Submodule.span ℝ (Set.range V)) : b • U (r - 1) + c • U r = 0 := by
  obtain ⟨i₁, i₂, i₃, f12, f13, f23, D1, D2, D3⟩ := z.dom3 (r + 1)
  have ind : ∀ x y w b c : ℝ, x • V i₁ + y • V i₂ + w • V i₃ = b • U (r - 1) + c • U r → x = 0 ∧ y = 0 ∧ w = 0 := by
    intro x y w b c e
    refine modG h f12 f13 f23 D1.1.2.2.2.2.1 D2.1.2.2.2.2.1 D3.1.2.2.2.2.1 (b := b) (c := c) ?_
    rw [e, show r + 1 - 2 = r - 1 by ring, show r + 1 - 1 = r by ring]
  have d3 : finrank ℝ (Submodule.span ℝ (Set.range V)) = 3 := by
    rw [← sameU hn h' z' 0]; exact (fr3 fun p q r e => tri hn h' 0 e).2
  have e3 : Submodule.span ℝ ({V i₁, V i₂, V i₃} : Set E) = Submodule.span ℝ (Set.range V) :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (by rintro _ (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩))
      (by rw [d3, (fr3 fun p q r e => ind p q r 0 0 (by rw [e]; module)).2])
  rw [← e3] at y
  obtain ⟨p, q, s, e⟩ := Submodule.mem_span_triple.1 y
  obtain ⟨p0, q0, s0⟩ := ind _ _ _ _ _ e
  rw [← e, p0, q0, s0]; module

/-- **Lemma 4.3, abstract form.** Dimensions, bases, the common line, the signs at `o*`, and the caps. -/
theorem five_core [NeZero n] [FiniteDimensional ℝ E] (hn : 10 ≤ n) (h : Side V U F ok) (h' : Side U V (fun r t => F t r) (fun r t => ok t r)) (z : Sp4 V U F ok Z)
    (z' : Sp4 U V (fun r t => F t r) (fun r t => ok t r) (fun r t => Z t r)) (adj : ∀ t, ∃ r, ok t r ∧ ok (t + 1) r) :
    ((∀ i, LinearIndependent ℝ ![V (i - 1), V i, V (i + 1)] ∧ Submodule.span ℝ {V (i - 1), V i, V (i + 1)} = Submodule.span ℝ (Set.range V)) ∧
      finrank ℝ (Submodule.span ℝ (Set.range V)) = 3) ∧
    ((∀ j, LinearIndependent ℝ ![U (j - 1), U j, U (j + 1)] ∧ Submodule.span ℝ {U (j - 1), U j, U (j + 1)} = Submodule.span ℝ (Set.range U)) ∧
      finrank ℝ (Submodule.span ℝ (Set.range U)) = 3) ∧
    finrank ℝ (Submodule.span ℝ (Set.range V) ⊔ Submodule.span ℝ (Set.range U) : Submodule ℝ E) = 5 ∧
    (∃ o : E, o ≠ 0 ∧ Submodule.span ℝ (Set.range V) ⊓ Submodule.span ℝ (Set.range U) = Submodule.span ℝ {o} ∧ ∀ t r, ok t r → 0 < F t r o) ∧
    ∀ t r, ok t r → ∀ W ∈ Z t r, W ∈ Submodule.span ℝ (Set.range V) ⊔ Submodule.span ℝ (Set.range U) := by
  have n1 := nz1 hn
  have n2 := nz2 hn
  set 𝒱 := Submodule.span ℝ (Set.range V)
  set 𝒰 := Submodule.span ℝ (Set.range U)
  have mV : ∀ i, V i ∈ 𝒱 := fun i => Submodule.subset_span ⟨i, rfl⟩
  have mU : ∀ i, U i ∈ 𝒰 := fun i => Submodule.subset_span ⟨i, rfl⟩
  have tV := fun i => fr3 fun p q r e => tri hn h' i (a := p) (b := q) (c := r) e
  have tU := fun i => fr3 fun p q r e => tri hn h i (a := p) (b := q) (c := r) e
  have dV : finrank ℝ 𝒱 = 3 := by rw [← (tV 0).2, sameU hn h' z' 0]
  have dU : finrank ℝ 𝒰 = 3 := by rw [← (tU 0).2, sameU hn h z 0]
  have vg := fun r => fun {b c : ℝ} => VG hn h h' z z' r (b := b) (c := c)
  -- `Z(t,r) = E_t ⊕ G_r`
  have ZEG : ∀ {t r}, ok t r → ∀ W ∈ Z t r, ∃ a b c d : ℝ, W = a • V (t - 1) + b • V t + c • U (r - 1) + d • U r := by
    intro t r o W hW
    refine span4 (z.dim t r o) (z.mv t r o (t - 1) (.inr (by ring))) (z.mv t r o t (.inl rfl)) (z.mu t r o (r - 1) (.inr (by ring))) (z.mu t r o r (.inl rfl)) ?_ hW
    intro a b c d e
    have q : (-c) • U (r - 1) + (-d) • U r = a • V (t - 1) + b • V t := by linear_combination (norm := module) (-1 : ℝ) • e
    have q0 := vg r (b := -c) (c := -d) (by rw [q]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (mV _)) (Submodule.smul_mem _ _ (mV _)))
    obtain ⟨hc, hd, _⟩ := tri hn h r (a := -c) (b := -d) (c := 0) (by rw [← q0]; module)
    obtain ⟨ha, hb, _⟩ := tri hn h' t (a := a) (b := b) (c := 0) (by rw [← q0, q]; module)
    exact ⟨ha, hb, neg_eq_zero.1 hc, neg_eq_zero.1 hd⟩
  -- the sum is not direct
  have nb : 𝒱 ⊓ 𝒰 ≠ ⊥ := by
    intro hbot
    obtain ⟨i, _, _, _, _, _, ⟨⟨o1, _, o3, o4, o5, o6⟩, W, hW, hz⟩, _⟩ := z.dom3 0
    obtain ⟨a, b, c, q⟩ := rep hn h z o3 o4 (hz _ _ o3 ((hW _ _ o3).2.2 (.inr ⟨.inl rfl, .inl rfl⟩))) ((hW _ _ o4).2.2 (.inr ⟨.inl rfl, .inr rfl⟩))
    obtain ⟨a', b', c', q'⟩ := rep hn h z o5 o6 (hz _ _ o5 ((hW _ _ o5).2.2 (.inr ⟨.inr rfl, .inl rfl⟩))) ((hW _ _ o6).2.2 (.inr ⟨.inr rfl, .inr rfl⟩))
    obtain ⟨p, s, u, v, q''⟩ := ZEG o1 W (hz _ _ o1 ((hW _ _ o1).2.2 (.inl ⟨rfl, .inl rfl⟩)))
    rw [show (0 : ZMod n) + 1 - 1 = 0 by ring] at q
    rw [show (0 : ZMod n) - 1 - 1 = 0 - 2 by ring] at q'
    -- the two components of `W` are unique
    have comp : ∀ {v₁ v₂ u₁ u₂ : E}, v₁ ∈ 𝒱 → v₂ ∈ 𝒱 → u₁ ∈ 𝒰 → u₂ ∈ 𝒰 → v₁ + u₁ = v₂ + u₂ → v₁ = v₂ ∧ u₁ = u₂ := by
      intro v₁ v₂ u₁ u₂ h1 h2 h3 h4 e
      have e' : v₁ - v₂ = u₂ - u₁ := by linear_combination (norm := module) e
      have : v₁ - v₂ ∈ 𝒱 ⊓ 𝒰 := ⟨Submodule.sub_mem _ h1 h2, by rw [e']; exact Submodule.sub_mem _ h4 h3⟩
      rw [hbot, Submodule.mem_bot] at this
      exact ⟨sub_eq_zero.1 this, (sub_eq_zero.1 (e'.symm.trans this)).symm⟩
    have mm : ∀ (S : Submodule ℝ E) {x y : E} (a b : ℝ), x ∈ S → y ∈ S → a • x + b • y ∈ S := fun S x y a b hx hy => S.add_mem (S.smul_mem _ hx) (S.smul_mem _ hy)
    obtain ⟨c1, c2⟩ := comp (𝒱.smul_mem a (mV i)) (mm 𝒱 p s (mV (i - 1 - 1)) (mV (i - 1))) (mm 𝒰 b c (mU 0) (mU (0 + 1))) (mm 𝒰 u v (mU (0 - 1)) (mU 0))
      (by rw [← add_assoc, ← q, q'']; module)
    obtain ⟨_, c3⟩ := comp (𝒱.smul_mem a (mV i)) (𝒱.smul_mem a' (mV i)) (mm 𝒰 b c (mU 0) (mU (0 + 1))) (mm 𝒰 b' c' (mU (0 - 2)) (mU (0 - 1)))
      (by rw [← add_assoc, ← q, q']; module)
    have ha : a = 0 := (tri hn h' (i - 1) (a := -p) (b := -s) (c := a) (by rw [show i - 1 + 1 = i by ring, c1]; module)).2.2
    have hc : c = 0 := neg_eq_zero.1 (tri hn h 0 (a := u) (b := v - b) (c := -c) (by linear_combination (norm := module) (-1 : ℝ) • c2)).2.2
    have hb : b = 0 := (tri hn h (0 - 1) (a := -b') (b := -c') (c := b) (by
      rw [show (0 : ZMod n) - 1 - 1 = 0 - 2 by ring, show (0 : ZMod n) - 1 + 1 = 0 by ring]
      rw [hc] at c3
      linear_combination (norm := module) c3)).2.2
    obtain ⟨t, ht⟩ := row h (0 + 2)
    rcases (hW _ _ ht).2.1 (by rw [q, ha, hb, hc]; simp) with ⟨x, _⟩ | ⟨x | x, _⟩
    · exact n2 (by linear_combination x)
    · exact n1 (by linear_combination x)
    · exact nz3 hn (by linear_combination x)
  -- `𝒱 ∩ 𝒰` has dimension at most one, since `G_0` is a plane in `𝒰` with `𝒱 ∩ G_0 = 0`
  have dG : finrank ℝ (Submodule.span ℝ ({U (0 - 1), U 0} : Set E)) = 2 := by
    have li : LinearIndependent ℝ ![U (0 - 1), U (0 : ZMod n)] := LinearIndependent.pair_iff.2 fun s t e => by
      obtain ⟨a, b, _⟩ := tri hn h 0 (a := s) (b := t) (c := 0) (by rw [← e]; module)
      exact ⟨a, b⟩
    have := finrank_span_eq_card li
    rwa [show Set.range ![U (0 - 1), U (0 : ZMod n)] = {U (0 - 1), U 0} by simp [Matrix.range_cons, Set.pair_comm]] at this
  have d1 : finrank ℝ (𝒱 ⊓ 𝒰 : Submodule ℝ E) = 1 := by
    have lo : 0 < finrank ℝ (𝒱 ⊓ 𝒰 : Submodule ℝ E) := Nat.pos_of_ne_zero fun h0 => nb (Submodule.finrank_eq_zero.1 h0)
    set G := Submodule.span ℝ ({U (0 - 1), U 0} : Set E)
    have i0 : (𝒱 ⊓ 𝒰) ⊓ G = ⊥ := by
      rw [eq_bot_iff]
      rintro y ⟨⟨y1, _⟩, y2⟩
      obtain ⟨b, c, rfl⟩ := Submodule.mem_span_pair.1 y2
      exact (Submodule.mem_bot ℝ).2 (vg 0 y1)
    have s0 : (𝒱 ⊓ 𝒰) ⊔ G ≤ 𝒰 := sup_le inf_le_right (Submodule.span_le.2 (by rintro _ (rfl | rfl) <;> exact mU _))
    have e1 := Submodule.finrank_sup_add_finrank_inf_eq (𝒱 ⊓ 𝒰) G
    have e2 := Submodule.finrank_mono s0
    rw [i0, finrank_bot, dG] at e1
    omega
  have d5 : finrank ℝ (𝒱 ⊔ 𝒰 : Submodule ℝ E) = 5 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq 𝒱 𝒰
    omega
  -- signs at `o*`
  obtain ⟨o, ho, ho0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nb
  have line : 𝒱 ⊓ 𝒰 = Submodule.span ℝ {o} :=
    (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 ho) (by rw [d1, finrank_span_singleton ho0])).symm
  have nz : ∀ t r, ok t r → F t r o ≠ 0 := by
    intro t r hok e
    have := (sameU hn h z r).ge ho.2
    obtain ⟨a, b, c, q⟩ := Submodule.mem_span_triple.1 this
    have hc : c = 0 := by
      rw [← q] at e
      simp only [map_add, map_smul, smul_eq_mul, u0 h hok (j := r - 1) (.inr (by ring)), u0 h hok (j := r) (.inl rfl), mul_zero, zero_add] at e
      exact (mul_eq_zero.1 e).resolve_right (up h hok (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))).ne'
    have q' : o = a • U (r - 1) + b • U r := by rw [← q, hc]; module
    exact ho0 (by rw [q']; exact vg r (by rw [← q']; exact ho.1))
  -- in one column, and in one row, the restrictions are positive multiples of one another
  have col : ∀ {t r r'}, ok t r → ok t r' → 0 < F t r o → 0 < F t r' o := by
    intro t r r' hok hok' p
    have := (sameU hn h' z' t).ge ho.1
    obtain ⟨a, b, c, q⟩ := Submodule.mem_span_triple.1 this
    have ev : ∀ {r}, ok t r → F t r o = c * F t r (V (t + 1)) := fun hk => by
      rw [← q]; simp only [map_add, map_smul, smul_eq_mul, v0 h hk (i := t - 1) (.inr (by ring)), v0 h hk (i := t) (.inl rfl), mul_zero, zero_add]
    have pp : ∀ {r}, ok t r → 0 < F t r (V (t + 1)) := fun hk => vp h hk (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))
    rw [ev hok] at p
    rw [ev hok']
    exact mul_pos ((mul_pos_iff_of_pos_right (pp hok)).1 p) (pp hok')
  have rw' : ∀ {t t' r}, ok t r → ok t' r → 0 < F t r o → 0 < F t' r o := by
    intro t t' r hok hok' p
    have := (sameU hn h z r).ge ho.2
    obtain ⟨a, b, c, q⟩ := Submodule.mem_span_triple.1 this
    have ev : ∀ {t}, ok t r → F t r o = c * F t r (U (r + 1)) := fun hk => by
      rw [← q]; simp only [map_add, map_smul, smul_eq_mul, u0 h hk (j := r - 1) (.inr (by ring)), u0 h hk (j := r) (.inl rfl), mul_zero, zero_add]
    have pp : ∀ {t}, ok t r → 0 < F t r (U (r + 1)) := fun hk => up h hk (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))
    rw [ev hok] at p
    rw [ev hok']
    exact mul_pos ((mul_pos_iff_of_pos_right (pp hok)).1 p) (pp hok')
  have all : ∀ {t₀ r₀}, ok t₀ r₀ → 0 < F t₀ r₀ o → ∀ t r, ok t r → 0 < F t r o := by
    intro t₀ r₀ hok p
    have step : ∀ m : ℕ, ∀ r, ok (t₀ + m) r → 0 < F (t₀ + m) r o := by
      intro m
      induction m with
      | zero => intro r hr; rw [Nat.cast_zero, add_zero] at hr ⊢; exact col hok hr p
      | succ m ih =>
        intro r hr
        obtain ⟨r', a1, a2⟩ := adj (t₀ + m)
        rw [show t₀ + ((m + 1 : ℕ) : ZMod n) = t₀ + m + 1 by push_cast; ring] at hr ⊢
        exact col a2 hr (rw' a1 a2 (ih r' a1))
    intro t r hr
    have := step (t - t₀).val r (by rwa [ZMod.natCast_zmod_val, add_sub_cancel])
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  refine ⟨⟨fun i => ⟨(tV i).1, sameU hn h' z' i⟩, dV⟩, ⟨fun i => ⟨(tU i).1, sameU hn h z i⟩, dU⟩, d5, ?_, ?_⟩
  · obtain ⟨r₀, a1, _⟩ := adj 0
    rcases lt_or_gt_of_ne (nz 0 r₀ a1) with p | p
    · refine ⟨-o, neg_ne_zero.2 ho0, by rw [line, ← Set.neg_singleton, Submodule.span_neg], fun t r hr => ?_⟩
      by_contra hcon
      have p' : 0 < F t r o := lt_of_le_of_ne (by simpa using hcon) (nz t r hr).symm
      exact absurd (all hr p' 0 r₀ a1) (not_lt.2 p.le)
    · exact ⟨o, ho0, line, all a1 p⟩
  · intro t r hr W hW
    obtain ⟨a, b, c, d, q⟩ := ZEG hr W hW
    rw [q, add_assoc]
    exact Submodule.add_mem_sup (𝒱.add_mem (𝒱.smul_mem _ (mV _)) (𝒱.smul_mem _ (mV _))) (𝒰.add_mem (𝒰.smul_mem _ (mU _)) (𝒰.smul_mem _ (mU _)))
end

/-- **Lemma 4.3: spaces of dimension five.** -/
theorem five_short {n : ℕ} [NeZero n] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (x : V4 n → E)
    (F : Cl n → Dual ℝ E) (Z : Cl n → Submodule ℝ E)
    (H : ∀ s, FB s → ∀ a, 0 ≤ F s (x a) ∧ (F s (x a) = 0 ↔ I4 s a)) (hZ : ∀ s, FB s → finrank ℝ (Z s) ≤ 4) (hx : ∀ s, FB s → ∀ a, I4 s a → x a ∈ Z s) :
    finrank ℝ (Submodule.span ℝ (Set.range x)) = 5 ∧
    ∃ (𝒱 𝒰 : Submodule ℝ E) (o : E), finrank ℝ 𝒱 = 3 ∧ finrank ℝ 𝒰 = 3 ∧ (∀ i, x (.inl (.inl i)) ∈ 𝒱) ∧ (∀ j, x (.inl (.inr j)) ∈ 𝒰) ∧
      (∀ i, LinearIndependent ℝ ![x (.inl (.inl (i - 1))), x (.inl (.inl i)), x (.inl (.inl (i + 1)))] ∧
        Submodule.span ℝ {x (.inl (.inl (i - 1))), x (.inl (.inl i)), x (.inl (.inl (i + 1)))} = 𝒱) ∧
      (∀ j, LinearIndependent ℝ ![x (.inl (.inr (j - 1))), x (.inl (.inr j)), x (.inl (.inr (j + 1)))] ∧
        Submodule.span ℝ {x (.inl (.inr (j - 1))), x (.inl (.inr j)), x (.inl (.inr (j + 1)))} = 𝒰) ∧
      o ≠ 0 ∧ 𝒱 ⊓ 𝒰 = Submodule.span ℝ {o} ∧ 𝒱 ⊔ 𝒰 = Submodule.span ℝ (Set.range x) ∧ ∀ s, FB s → 0 < F s o := by
  obtain ⟨S1, S2⟩ := Pair.gsides hn h3 x F H
  obtain ⟨z1, z2⟩ := spaces hn h3 x F Z H hZ hx
  -- the rim classes 2 and 3
  have adj : ∀ t : ZMod n, ∃ r, FB (t, r) ∧ FB (t + 1, r) := by
    intro t
    obtain ⟨r, hr⟩ := PT4.Cap.Gen.col' h3 2 t
    refine ⟨r, ⟨(0, r), (2, 0), by simp [fam, Kind.bd], ?_⟩, ⟨(0, r + 1), (0, -1), by simp [fam, Kind.bd], ?_⟩⟩
    · simp [shift, fce, fam]; simpa using hr
    · simp [shift, fce, fam]; push_cast at hr; linear_combination hr
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, d5, ⟨o, o0, ol, os⟩, caps⟩ := five_core (by omega) S1 S2 z1 z2 adj
  have e : Submodule.span ℝ (Set.range fun i => x (.inl (.inl i))) ⊔ Submodule.span ℝ (Set.range fun j => x (.inl (.inr j))) = Submodule.span ℝ (Set.range x) := by
    refine le_antisymm (sup_le (Submodule.span_mono ?_) (Submodule.span_mono ?_)) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro _ ⟨a, rfl⟩
      rcases a with (i | j) | c
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
      · obtain ⟨e, he⟩ : ∃ e, e ∈ (fam c.1).1.bd := List.exists_mem_of_ne_nil _ (by cases (fam c.1).1 <;> simp [Kind.bd])
        have hs : InBd (fam c.1).1 (fce c) (shift (fce c) e) := ⟨e, he, rfl⟩
        exact caps _ _ ⟨c, hs⟩ _ (hx _ ⟨c, hs⟩ (.inr c) hs)
  exact ⟨e ▸ d5, _, _, o, a2, b2, fun i => Submodule.subset_span ⟨i, rfl⟩, fun j => Submodule.subset_span ⟨j, rfl⟩, a1, b1, o0, ol, e, fun s hs => os s.1 s.2 hs⟩

example : type_of% @PT4.Dim.pair_span := fun hn h3 x F Z H hZ hx => (five_short hn h3 x F Z H hZ hx).1

end Short.Cap
