/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.Incidences
public import CountingPolytopes.Remarks.FiveValues
public import CountingPolytopes.Remarks.RuleOfFour
public import CountingPolytopes.Remarks.LastTwoForms

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 9: the 46 objects of a realization, the rule of four, and the signs

=== HAND PROOF
The 46 vectors. Let a realization of `𝒯₂₁` have the coordinates of Lemma 9.2. The library proves that 44 of the objects are multiples of explicit polynomial vectors; these are equal to the
printed vectors up to the sign (compared coordinate by coordinate). The other two are `F₂₁` and `F₂₂`. The vertices `4, 6, 18, 20` are independent by the pattern `4/F₂₄, 6/F₂₂, 18/F₁₈, 20/F₁₄`, and
`4, 10, 18, 20` by the pattern `4/F₂₃, 10/F₂₄, 18/F₁₆, 20/F₀`. The printed form is `0` at them (expansion), and it is not `0`, because its value at the vertex `8`, or at the vertex `11`, is a product of
factors that are not `0`. So the form of the row is a multiple of the printed form.
Incidences. Expansion of each of the `160` values: `155` are the polynomial `0`, and the other five are the printed products.
Rule of four. If `x_v = s_v V_v` and `h_f = t_f F_f` with factors that are not `0`, then the product of the four positive values `h(v) h(w) h'(w) h'(v)` is `(s_v s_w t t')²` times
`F(v) F(w) F'(w) F'(v)`. So the last product is positive. Each line of Table 9.2 is then: the product of the four values is `A` times the number of the conclusion (or its negative), and `A > 0` by
the lines above it.

=== FIDELITY
(1) Printed text (Section 9.2): "all 46 vectors and forms are polynomial vectors in the four numbers x,u,P,Y. We take the coordinates without common factor. For example, F_5=(-x, x^2-xu+x+u, x(u-x), 0, 0),
F_14=(xu, 0, xu-x-u+P, -xu-P, x+u-xu), v_8=-(xu+P, xu+P, 0, xu, 0), v_10=(2xu-x-u, xu-x, xu-x-u, xu-x-u, xu-x-u). The file table21.txt gives all of them." Lean: `W` is the table of that file, `examples` the
four printed vectors, `objects46` the statement for each realization, in the coordinates and with the numbers of Lemma 9.2, `P = xu(q-1)`, `Y = (u-1)/(1-a)`. "Without common factor" is not stated.
(2) Printed text: "Table 9.1 has 160 incidences. The value F_j(v) is 0 as a polynomial for 155 of them. The other five values are products of polynomials that divide values off the table, times one of
four polynomials R_0,R_1,R_2,R_3 [...] F_19(v_2) and F_23(v_2) give R_0=0, F_19(v_5) gives R_1=0, F_19(v_4) gives R_2=0, F_17(v_20) gives R_3=0. (9.1)" Lean, in Incidences and FiveValues: `incidences` (the count, and the value 0 for all
real `x, u, P, Y`, which is the same as the polynomial 0), `five` (the products in factored form, for the printed `R0` to `R3` of Appendix B), `five_zero` (in each realization the factors are not 0 and `R0 = R1 = R2 = R3 = 0`).
(3) Printed text (Section 9.3): "For vertices v,w and rows F,F' with v and w off both rows, the product F(v)F(w)F'(w)F'(v) does not depend on the signs of the factors. So it is positive by (7.1)." and
Table 9.2 with its twelve lines. Lean, here and in RuleOfFour: `rule_of_four`, `table92` (the 48 printed values), `table92_conclusions` (all conclusions, from the twelve products alone), `signs21` (in each realization).
Reader verdicts:
- `CountingPolytopes.SixPrinted.objects46`: WEAKER, Section 9.2, the 46 objects: Missing: "We take the coordinates without common factor". The part "all 46 are polynomial vectors in x,u,P,Y", up to factors, is complete, and the 46 vectors are those of the file with the data of the paper. `CountingPolytopes.NoCommonFactor.no_common_factor` has this for the same 46 vectors.
- `CountingPolytopes.SixPrinted.five_zero`: SAME, Section 9.2, display (9.1): R_0 = R_1 = R_2 = R_3 = 0 at (x,u,P,Y) in each realization, in the coordinates and with the numbers of Lemma 9.2.
- `CountingPolytopes.SixPrinted.rule_of_four`: SAME, Section 9.3, the rule of four: For any representatives with nonzero factors of either sign.
- `CountingPolytopes.SixPrinted.signs21`: SAME, Section 9.3, Table 9.2 and Lemma 9.5, the signs in each realization: All inequalities of Lemma 9.5 and of the last column of Table 9.2 in each realization, in the coordinates and with the numbers of Lemma 9.2.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/

open Module PT4 PT4.T21 PT4.T21.H Short.Table Short.Six

namespace CountingPolytopes.SixPrinted

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {x : Fin 21 → E5} {h : Fin 25 → Dual ℝ E5} {g : E5 ≃ₗ[ℝ] E5} {p : Numbers}

/-- the form `y ↦ a ⬝ y` -/
def dotF (a : E5) : Dual ℝ E5 where
  toFun y := a ⬝ᵥ y
  map_add' := dotProduct_add a
  map_smul' c y := dotProduct_smul c a y
@[simp] theorem dotF_apply (a y : E5) : dotF a y = a ⬝ᵥ y := rfl

/-- **The rule of four.** The products of the values of the multiples do not depend on the signs of the factors, so they are positive. -/
theorem rule_of_four {V : Fin 21 → E5} {G : Fin 25 → Dual ℝ E5} (R : Realization T21 4 x h) (hV : ∀ v, ∃ s : ℝ, s ≠ 0 ∧ x v = s • V v) (hG : ∀ f, ∃ t : ℝ, t ≠ 0 ∧ h f = t • G f)
    {v w : Fin 21} {f f' : Fin 25} (a : v ∉ T21 f) (b : w ∉ T21 f) (a' : v ∉ T21 f') (b' : w ∉ T21 f') : 0 < G f (V v) * G f (V w) * G f' (V w) * G f' (V v) := by
  obtain ⟨s, hs, e⟩ := hV v
  obtain ⟨s', hs', e'⟩ := hV w
  obtain ⟨t, ht, k⟩ := hG f
  obtain ⟨t', ht', k'⟩ := hG f'
  have m := mul_pos (mul_pos (R.pos f v a) (R.pos f w b)) (mul_pos (R.pos f' w b') (R.pos f' v a'))
  rw [k, k', e, e'] at m
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul] at m
  exact pos_right (a := (s * s' * t * t') ^ 2) m (by positivity) (by ring)

theorem same44 : ((List.range 44).all fun i => let a := ob Cc.KN i; let w := if a < 50 then vtx a else frm (a - 50); eqV (vc Cc.KN i) w || eqV (vc Cc.KN i) (sclV (H.c (-1)) w)) = true := by
  decide +kernel

/-- the printed vector with the number `a` of the list (`50 + f` for the row `F_f`) -/
def num (a : Nat) : HV := if a < 50 then vtx a else frm (a - 50)

theorem known {X : ℕ → E5} {x u P Y : ℝ} (I : Inv Cc.KN Cc.NZ X (at4 x u P Y) 44 22) {a : Nat} (ha : cov a = true) : ∃ s : ℝ, s ≠ 0 ∧ X a = s • evV (at4 x u P Y) (num a) := by
  obtain ⟨i, hi, rfl⟩ := cov_ob ha
  obtain ⟨s, hs, e⟩ := I.1 i hi
  have k := List.all_eq_true.1 same44 i (List.mem_range.2 hi)
  simp only [Bool.or_eq_true] at k
  rcases k with k | k
  · exact ⟨s, hs, by rw [e, ev_eqV k]; rfl⟩
  · refine ⟨-s, neg_ne_zero.2 hs, ?_⟩
    rw [e, ev_eqV k, ev_sclV, smul_smul]
    simp only [ev]; push_cast; rw [mul_neg_one]; rfl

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

/-- a form that is 0 at four independent vectors is a multiple of a printed form that is 0 there -/
theorem extra (R : Realization T21 4 x h) {g0 : E5 ≃ₗ[ℝ] E5} {X U P Y : ℝ} (I : Inv Cc.KN Cc.NZ (pl g0 (all x h)) (at4 X U P Y) 44 22) (f : Fin 25) (a b c d : Fin 21) (p q r : Fin 25)
    (t1 : a ∈ T21 f ∧ b ∈ T21 f ∧ c ∈ T21 f ∧ d ∈ T21 f) (z1 : ((f : ℕ), (a : ℕ)) ∉ others ∧ ((f : ℕ), (b : ℕ)) ∉ others ∧ ((f : ℕ), (c : ℕ)) ∉ others ∧ ((f : ℕ), (d : ℕ)) ∉ others)
    (o1 : a ∉ T21 p ∧ b ∈ T21 p ∧ c ∈ T21 p ∧ d ∈ T21 p) (o2 : b ∉ T21 q ∧ c ∈ T21 q ∧ d ∈ T21 q) (o3 : c ∉ T21 r ∧ d ∈ T21 r) (o4 : ∃ s, d ∉ T21 s) (e : Fin 21) (he : e ∉ T21 f)
    (hv : ∀ v : Fin 21, cov v = true) (n0 : pf f X U P Y ≠ 0) : ∃ s : ℝ, s ≠ 0 ∧ pl g0 (all x h) (50 + f) = s • pf f X U P Y := by
  have hd : ∀ (k : Fin 25) (v : Fin 21), pl g0 (all x h) (50 + k) ⬝ᵥ pl g0 (all x h) v = h k (x v) := fun k v => by rw [pl_f, pl_v, LinearEquiv.apply_symm_apply]
  have z : ∀ {k : Fin 25} {v : Fin 21}, v ∈ T21 k → pl g0 (all x h) (50 + k) ⬝ᵥ pl g0 (all x h) v = 0 := fun m => by rw [hd]; exact R.zero _ _ m
  have n : ∀ {k : Fin 25} {v : Fin 21}, v ∉ T21 k → 0 < pl g0 (all x h) (50 + k) ⬝ᵥ pl g0 (all x h) v := fun m => by rw [hd]; exact R.pos _ _ m
  have w : ∀ v : Fin 21, v ∈ T21 f → ((f : ℕ), (v : ℕ)) ∉ others → pl g0 (all x h) v ⬝ᵥ pf f X U P Y = 0 := by
    intro v m o
    obtain ⟨s, -, k⟩ := known I (hv v)
    have := incidences.2.2.2.2 f f.2 v m o X U P Y
    rw [k, smul_dotProduct, dotProduct_comm, show num v = vtx v by simp [num, show (v : ℕ) < 50 by omega]]
    rw [val, pv] at this; rw [this, smul_zero]
  obtain ⟨s, m4⟩ := o4
  have li := Z.li4 (n o1.1).ne' (z o1.2.1) (z o1.2.2.1) (z o1.2.2.2) (n o2.1).ne' (z o2.2.1) (z o2.2.2) (n o3.1).ne' (z o3.2) (Z.ne_of_dot (n m4))
  refine Z.meet_planes li (w a t1.1 z1.1) (w b t1.2.1 z1.2.1) (w c t1.2.2.1 z1.2.2.1) (w d t1.2.2.2 z1.2.2.2) ?_ ?_ ?_ ?_ n0 (Z.ne_of_dot' (n he))
  · rw [dotProduct_comm]; exact z t1.1
  · rw [dotProduct_comm]; exact z t1.2.1
  · rw [dotProduct_comm]; exact z t1.2.2.1
  · rw [dotProduct_comm]; exact z t1.2.2.2

/-- **The 46 vectors.** In the coordinates of Lemma 9.2, with `P = xu(q-1)` and `Y = (u-1)/(1-a)`, each vector and each form of a realization of `𝒯₂₁` is a multiple, with a factor that is not 0, of
the printed polynomial vector. -/
theorem objects46 (R : Realization T21 4 x h) (hg : Frame g x) (hs : Shape g x h p) :
    (∀ v : Fin 21, ∃ s : ℝ, s ≠ 0 ∧ x v = s • g (pv v p.x p.u (p.x * p.u * (p.q - 1)) ((p.u - 1) / (1 - p.a)))) ∧
      ∀ f : Fin 25, ∃ s : ℝ, s ≠ 0 ∧ ∀ y, h f (g y) = s * (pf f p.x p.u (p.x * p.u * (p.q - 1)) ((p.u - 1) / (1 - p.a)) ⬝ᵥ y) := by
  obtain ⟨g0, c, P, Y, hc, e, hP, hY, -, cl, I, G, hL⟩ := data R hg hs
  rw [← hP, ← hY]
  have hv : ∀ v : Fin 21, cov v = true := by decide
  have hm : mm p.x p.u + P < 0 := by have := cl.s; rw [mm]; linarith
  have h1 := cl.x1; have h2 := cl.xu; have h3 := cl.P0
  have m0 : mm p.x p.u ≠ 0 := by intro z; rw [z] at hm; linarith
  have ux : 0 < p.x * p.u := mul_pos (by linarith) (by linarith)
  have hx : P < p.x := by have := cl.s; have : 0 < p.u * (p.x - 1) := mul_pos (by linarith) (by linarith); linarith
  have fs : ∀ f : Fin 25, ∃ s : ℝ, s ≠ 0 ∧ pl g0 (all x h) (50 + f) = s • pf f p.x p.u P Y := by
    intro f
    by_cases a : cov (50 + f) = true
    · obtain ⟨s, h0, k⟩ := known I a
      exact ⟨s, h0, by rw [k]; simp [num, pf]⟩
    · have : f = 21 ∨ f = 22 := by revert f; decide
      obtain ⟨n1, n2⟩ := last_two p.x p.u P Y
      rcases this with rfl | rfl
      · refine extra R I 21 4 6 18 20 24 22 18 (by decide) (by decide) (by decide) (by decide) (by decide) ⟨14, by decide⟩ 8 (by decide) hv ?_
        intro z
        have n3 : val 21 8 p.x p.u P Y = 0 := by rw [val, show pf 21 p.x p.u P Y = 0 from z, zero_dotProduct]
        rw [n1] at n3
        refine absurd n3 (neg_ne_zero.2 ?_)
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) m0) hm.ne) (neg_ne_zero.2 hL) <;> intro k <;> linarith
      · refine extra R I 22 4 10 18 20 23 24 16 (by decide) (by decide) (by decide) (by decide) (by decide) ⟨0, by decide⟩ 11 (by decide) hv ?_
        intro z
        have n3 : val 22 11 p.x p.u P Y = 0 := by rw [val, show pf 22 p.x p.u P Y = 0 from z, zero_dotProduct]
        rw [n2] at n3
        refine absurd n3 (neg_ne_zero.2 ?_)
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) hm.ne) (neg_ne_zero.2 hL)) (pow_ne_zero _ ?_)) (pow_ne_zero _ m0)
          <;> intro k <;> linarith
  constructor
  · intro v
    obtain ⟨s, h0, k⟩ := known I (hv v)
    rw [show num v = vtx v by simp [num, show (v : ℕ) < 50 by omega]] at k
    refine ⟨s / c, div_ne_zero h0 hc, ?_⟩
    rw [e, smul_smul, div_mul_cancel₀ _ hc]
    rw [pl_v, LinearEquiv.symm_apply_eq, map_smul] at k
    exact k
  · intro f
    obtain ⟨s, h0, k⟩ := fs f
    refine ⟨c * s, mul_ne_zero hc h0, fun y => ?_⟩
    rw [e, map_smul, ← pl_f g0 x h, k, smul_dotProduct, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- **(9.1) in a realization**: the products are at incidences, so they are 0; the cofactors are not 0; so `R0 = R1 = R2 = R3 = 0`. -/
theorem five_zero (R : Realization T21 4 x h) (hg : Frame g x) (hs : Shape g x h p) : R0 p.x p.u (p.x * p.u * (p.q - 1)) ((p.u - 1) / (1 - p.a)) = 0 ∧
    R1 p.x p.u (p.x * p.u * (p.q - 1)) ((p.u - 1) / (1 - p.a)) = 0 ∧ R2 p.x p.u (p.x * p.u * (p.q - 1)) ((p.u - 1) / (1 - p.a)) = 0 ∧
    R3 p.x p.u (p.x * p.u * (p.q - 1)) ((p.u - 1) / (1 - p.a)) = 0 := by
  obtain ⟨g0, c, P, Y, hc, e, hP, hY, -, cl, I, G, hL⟩ := data R hg hs
  rw [← hP, ← hY, ← r0, ← r1, ← r2, ← r3]
  exact ⟨zer_sound G I Cc.z0, zer_sound G I Cc.z3, zer_sound G I Cc.z2, zer_sound G I Cc.z1⟩

/-- **Lemma 9.5 with all conclusions of Table 9.2**, by the rule of four. -/
theorem signs21 (R : Realization T21 4 x h) (hg : Frame g x) (hs : Shape g x h p) {P Y : ℝ} (hP : P = p.x * p.u * (p.q - 1)) (hY : Y = (p.u - 1) / (1 - p.a)) :
    0 < p.x ∧ mm p.x p.u < 0 ∧ mm p.x p.u + P < 0 ∧ 0 < p.x + p.u ∧ 1 < p.x ∧ 1 < p.u ∧ p.x < p.u ∧ 0 < P ∧ P < p.x ∧ 0 < Y ∧ 0 < LL p.x p.u P Y ∧ p.u - 1 < Y := by
  obtain ⟨hv, hf⟩ := objects46 R hg hs
  rw [← hP, ← hY] at hv hf
  have four : ∀ {v w : Fin 21} {f f' : Fin 25}, v ∉ T21 f ∧ w ∉ T21 f ∧ v ∉ T21 f' ∧ w ∉ T21 f' → 0 < prod4 v f w f' p.x p.u P Y := by
    rintro v w f f' ⟨a, b, a', b'⟩
    have k := rule_of_four (V := fun v => g (pv v p.x p.u P Y)) (G := fun f => (dotF (pf f p.x p.u P Y)).comp g.symm.toLinearMap) R hv (fun f => ?_) a b a' b'
    · simpa [prod4, val] using k
    · obtain ⟨t, h0, k⟩ := hf f
      refine ⟨t, h0, LinearMap.ext fun y => ?_⟩
      have := k (g.symm y)
      simpa using this
  refine table92_conclusions fun l hl => ?_
  simp only [lines, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact four (v := 1) (f := 4) (w := 7) (f' := 7) (by decide)
  · exact four (v := 1) (f := 2) (w := 7) (f' := 7) (by decide)
  · exact four (v := 0) (f := 3) (w := 14) (f' := 14) (by decide)
  · exact four (v := 0) (f := 11) (w := 3) (f' := 14) (by decide)
  · exact four (v := 1) (f := 4) (w := 10) (f' := 14) (by decide)
  · exact four (v := 0) (f := 7) (w := 1) (f' := 13) (by decide)
  · exact four (v := 1) (f := 5) (w := 14) (f' := 14) (by decide)
  · exact four (v := 3) (f := 10) (w := 10) (f' := 14) (by decide)
  · exact four (v := 3) (f := 10) (w := 8) (f' := 17) (by decide)
  · exact four (v := 14) (f := 0) (w := 16) (f' := 3) (by decide)
  · exact four (v := 0) (f := 3) (w := 16) (f' := 10) (by decide)
  · exact four (v := 0) (f := 10) (w := 3) (f' := 20) (by decide)

end CountingPolytopes.SixPrinted

#print axioms CountingPolytopes.SixPrinted.rule_of_four
#print axioms CountingPolytopes.SixPrinted.objects46
#print axioms CountingPolytopes.SixPrinted.five_zero
#print axioms CountingPolytopes.SixPrinted.signs21
