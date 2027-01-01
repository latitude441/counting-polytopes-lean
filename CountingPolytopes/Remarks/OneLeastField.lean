/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.CountLaws
public import CountingPolytopes.Remarks.SecondOrder
public import CountingPolytopes.Remarks.HubFieldAllDimensions
public import Library.CompanionPaper.Multiples
public import Library.NumberFields.Down

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# One least field for the types of the count

=== HAND PROOF
Take the polytopes of the proof of Theorem 1.1, for one prime number `n`, and put `θ = 2π/n`, `γ = cos θ`. Let `L` be a subfield of `ℝ`.

1. If a polytope of the type of one of them has all vertex coordinates in `L`, then `γ ∈ L`. This is `Has.cos_mem` of the proof of Theorem 5.7: four consecutive vertices of a forced regular `n`-gon satisfy one linear relation up to a factor, and quotients of its coefficients give `1 + 2γ`.
2. Let `γ ∈ L`. In each plane divide the second coordinate by `sin θ`. This is a linear bijection of the space of the vertex vectors. In the new coordinates each vertex vector is over `L`:
   (a) `cos (tθ)` and `sin (tθ)/sin θ` are in `L` for each integer `t` (`full`). The number `n` is odd, `n = 2j + 1`, so `(t + 1/2) θ = (t + j + 1) θ - π`, and the same holds for the half steps (`half`). So the vertices of the `n`-gons and the pair caps are over `L` (`bs_over`).
   (b) The forms of the cells have coefficients in `L` in the new coordinates. A cap `w` in a box has the value `-1` at the centre cell, and it is determined up to a factor by the cells at which it is zero. Let `π : ℝ → L` be an `L`-linear projection. Apply `π` to
       the coordinates of `w`. The result `w'` is zero at the same cells, so `w' = r w`, and its value at the centre is `π(-1) = -1`, so `r = 1`. So `w = w'` is over `L` (`box_over`, `box_over_odd`). The two linking caps for odd `d` are caps in boxes.
   (c) The two apexes for odd `d` have the coordinates 0, 1, -1.
   Divide each vector by its height (`h` for even `d`, `2h + u` for odd `d`), which is positive and in `L`. This gives a projective image of the polytope with coordinates in `L`, and it has the same combinatorial type (`over_of`, `wrapE`, `wrapO`).
3. So the least field of each type is `ℚ(γ)` (`Rl.least`).
4. The number `ξ = e^(iθ)` has degree `n - 1` over `ℚ`, because `n` is prime. The field `ℚ(γ)` is contained in `ℚ(ξ)`, since `2γ = ξ + 1/ξ`, and it is a proper subfield, since `ξ` is not real. So its degree is a proper divisor of `n - 1`. It is at least `(n - 1)/2`,
   because `ξ` is a zero of `z² - 2γz + 1`. So it is `(n - 1)/2` (`degree_cos`).
5. The number `n` satisfies `N < 2(A + B) n` with `B = 9(⌊d/2⌋ - 1) + 1`, where `A` is a constant for Theorem 5.7 and `A = ⌈log N⌉` for Theorem 5.9. The numbers of types are those of the proofs of Theorems 1.1 and 5.9. Sections 8 and 4 repeat these proofs. The one change is that the identification
   of all vertices with the vectors `x0` and the chosen caps is kept (`Named`); the older text kept it only for the forced vectors.
6. No polytope of one of the types has its vertices on a sphere: this is `Has.not_inscribed` of the proof of Theorem 5.7.

=== STATEMENTS AND FIDELITY
`IsLeastField v K` is the definition of the text: for each subfield `L` of `ℝ`, some polytope of the combinatorial type of `v` has all vertex coordinates in `L` if and only if `K ⊆ L`.
* count_one_field : Theorem 5.7.
* second_one_field : the text after the proof of Theorem 5.9.
The differences from the printed text are in the comments of the two theorems. No published result is assumed.
Reader. A separate AI reader compared each Lean statement, without its proof, with the printed text; SAME, STRONGER, WEAKER are the words of the result. `count_one_field`, `second_one_field`: SAME.
-/

open Module

namespace CountingPolytopes.OneLeast
open PT4.Cap PT4.Dim PT4.Dim.CoreG PT4.Dim.DAr CountingPolytopes.LargeFields CountingPolytopes.HubField

/-! ## 1. Coordinates over a field with `cos (2π/n)` -/

section
variable {n : ℕ} {L : Subfield ℝ}

/-- the factor of the two coordinates of a plane: the second one is divided by `sin (2π/n)` -/
noncomputable def sc (n : ℕ) : Fin 2 → ℝ := ![1, (Real.sin (th n))⁻¹]

theorem sin_th (hn : 7 ≤ n) : 0 < Real.sin (th n) := by
  obtain ⟨t1, t2⟩ := Cnt.th_bd hn
  exact Real.sin_pos_of_pos_of_lt_pi t1 (by linarith [Real.pi_gt_three])

theorem sc_ne (hn : 7 ≤ n) (b : Fin 2) : sc n b ≠ 0 := by
  have := (sin_th hn).ne'
  fin_cases b <;> simp [sc, this]

theorem full (hn : 7 ≤ n) (hc : Real.cos (th n) ∈ L) (t : ℕ) : Real.cos (t * th n) ∈ L ∧ Real.sin (t * th n) * (Real.sin (th n))⁻¹ ∈ L := by
  have := UniquePolytopes.Strength.trig_mem L (th n) (sin_th hn).ne' hc t
  rwa [div_eq_mul_inv] at this

/-- the half steps: `n` is odd -/
theorem half (hn : 7 ≤ n) (ho : Odd n) (hc : Real.cos (th n) ∈ L) (t : ℕ) : Real.cos (t * th n + th n / 2) ∈ L ∧ Real.sin (t * th n + th n / 2) * (Real.sin (th n))⁻¹ ∈ L := by
  obtain ⟨j, hj⟩ := ho
  have e : t * th n + th n / 2 = ((t + j + 1 : ℕ) : ℝ) * th n - Real.pi := by
    have h1 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have h2 : (n : ℝ) * th n = 2 * Real.pi := by unfold th; field_simp
    have h3 : (n : ℝ) = 2 * j + 1 := by exact_mod_cast hj
    rw [h3] at h2
    push_cast; linarith
  obtain ⟨h1, h2⟩ := full hn hc (t + j + 1)
  rw [e, Real.cos_sub_pi, Real.sin_sub_pi, neg_mul]
  exact ⟨L.neg_mem h1, L.neg_mem h2⟩

theorem half0 (hn : 7 ≤ n) (ho : Odd n) (hc : Real.cos (th n) ∈ L) : Real.cos (th n / 2) ∈ L := by
  have := (half hn ho hc 0).1
  simpa using this

/-- a vector of the space of `k` planes and the height is over `L` in the new coordinates -/
def Ov (L : Subfield ℝ) (n : ℕ) {k : ℕ} (x : Sp k) : Prop := x.2 ∈ L ∧ ∀ l b, x.1 l b * sc n b ∈ L

/-- the same for one pair of polygons -/
def Ov5 (L : Subfield ℝ) (n : ℕ) (x : E5) : Prop := x 0 ∈ L ∧ x 1 * (Real.sin (th n))⁻¹ ∈ L ∧ x 2 ∈ L ∧ x 3 * (Real.sin (th n))⁻¹ ∈ L ∧ x 4 ∈ L

theorem Ov5.add {x y : E5} (hx : Ov5 L n x) (hy : Ov5 L n y) : Ov5 L n (x + y) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := hx
  obtain ⟨b0, b1, b2, b3, b4⟩ := hy
  refine ⟨L.add_mem a0 b0, ?_, L.add_mem a2 b2, ?_, L.add_mem a4 b4⟩
  · rw [Pi.add_apply, add_mul]; exact L.add_mem a1 b1
  · rw [Pi.add_apply, add_mul]; exact L.add_mem a3 b3

theorem Ov5.smul {x : E5} (hx : Ov5 L n x) {c : ℝ} (hc : c ∈ L) : Ov5 L n (c • x) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := hx
  refine ⟨L.mul_mem hc a0, ?_, L.mul_mem hc a2, ?_, L.mul_mem hc a4⟩
  · rw [Pi.smul_apply, smul_eq_mul, mul_assoc]; exact L.mul_mem hc a1
  · rw [Pi.smul_apply, smul_eq_mul, mul_assoc]; exact L.mul_mem hc a3

theorem cap_over (hn : 7 ≤ n) (ho : Odd n) (hc : Real.cos (th n) ∈ L) (k : Kind) (c : Cl n) : Ov5 L n (cap k c) := by
  have z := L.zero_mem
  have h0 := half0 hn ho hc
  have hp : p n ∈ L := L.sub_mem L.one_mem hc
  have hq : q n ∈ L := L.sub_mem hc (by simpa using (full hn hc 2).1)
  have hQ : Q n ∈ L := L.sub_mem h0 (by
    have := (half hn ho hc 1).1
    rwa [show ((1 : ℕ) : ℝ) * th n + th n / 2 = 3 * th n / 2 by push_cast; ring] at this)
  have a1 : ∀ i : ZMod n, Ov5 L n (VE i) := fun i => ⟨(half hn ho hc i.val).1, (half hn ho hc i.val).2, z, by simp [VE], h0⟩
  have a2 : ∀ i : ZMod n, Ov5 L n (UE i) := fun i => ⟨z, by simp [UE], (half hn ho hc i.val).1, (half hn ho hc i.val).2, h0⟩
  have a3 : ∀ i : ZMod n, Ov5 L n (VC i) := fun i => ⟨(full hn hc i.val).1, (full hn hc i.val).2, z, by simp [VC], hc⟩
  have a4 : ∀ i : ZMod n, Ov5 L n (UC i) := fun i => ⟨z, by simp [UC], (full hn hc i.val).1, (full hn hc i.val).2, hc⟩
  have a5 : Ov5 L n ctr := ⟨z, by simp [ctr], z, by simp [ctr], L.one_mem⟩
  cases k
  · exact ((a1 _).smul hp).add ((a4 _).smul hQ)
  · exact ((a3 _).smul hQ).add ((a2 _).smul hp)
  · exact ((a3 _).smul hp).add ((a4 _).smul hq)
  · exact ((a3 _).smul hq).add ((a4 _).smul hp)
  · exact ((a3 _).add (a4 _)).add (a5.smul hp)

/-- the forced vectors are over `L` -/
theorem bs_over (hn : 7 ≤ n) (ho : Odd n) (hc : Real.cos (th n) ∈ L) {m : ℕ} (a : Bs m n) : Ov L n (bs a : Sp (m + 1)) := by
  rcases a with ⟨l, j⟩ | ⟨l, a⟩
  · refine ⟨half0 hn ho hc, fun i b => ?_⟩
    show (Pi.single l ![Real.cos (ang j + th n / 2), Real.sin (ang j + th n / 2)] : Fin (m + 1) → Fin 2 → ℝ) i b * sc n b ∈ L
    by_cases h : i = l
    · subst h
      rw [Pi.single_eq_same]
      fin_cases b
      · simpa [sc, ang] using (half hn ho hc j.val).1
      · simpa [sc, ang] using (half hn ho hc j.val).2
    · rw [Pi.single_eq_of_ne h]; simp
  · obtain ⟨b0, b1, b2, b3, b4⟩ := cap_over hn ho hc (fam a.1).1 (fce a)
    refine ⟨b4, fun i b => ?_⟩
    show ((Pi.single 0 ![cap (fam a.1).1 (fce a) 0, cap (fam a.1).1 (fce a) 1] + Pi.single l.succ ![cap (fam a.1).1 (fce a) 2, cap (fam a.1).1 (fce a) 3] : Fin (m + 1) → Fin 2 → ℝ)) i b * sc n b ∈ L
    rw [Pi.add_apply, Pi.add_apply]
    by_cases h : i = 0
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succ_ne_zero l).symm]
      fin_cases b
      · simpa [sc] using b0
      · simpa [sc] using b1
    · rw [Pi.single_eq_of_ne h]
      by_cases h' : i = l.succ
      · subst h'
        rw [Pi.single_eq_same]
        fin_cases b
        · simpa [sc] using b2
        · simpa [sc] using b3
      · rw [Pi.single_eq_of_ne h']; simp

/-- the vector with the projected coordinates -/
noncomputable def pro (π : ℝ → ℝ) (n : ℕ) {k : ℕ} (x : Sp k) : Sp k := (fun l b => π (x.1 l b * sc n b) / sc n b, π x.2)

/-- a projection onto `L` commutes with the forms of the cells -/
theorem pro_TT (hn : 7 ≤ n) (hc : Real.cos (th n) ∈ L) {π : ℝ → ℝ} (p3 : ∀ x y, π (x + y) = π x + π y) (p4 : ∀ a ∈ L, ∀ x, π (x * a) = π x * a) {k : ℕ} (t : Ce k n) (x : Sp k) :
    TT t (pro π n x) = π (TT t x) := by
  let P : ℝ →+ ℝ := AddMonoidHom.mk' π p3
  have ps : ∀ s : Fin k → ℝ, π (∑ j, s j) = ∑ j, π (s j) := fun s => map_sum P s Finset.univ
  have pd : ∀ x y, π (x - y) = π x - π y := fun x y => map_sub P x y
  have s0 := (sin_th hn).ne'
  rw [TT_apply, TT_apply, pd, ps]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun l _ => ?_)
  rw [dt_apply, dt_apply, p3]
  obtain ⟨h1, h2⟩ : Real.cos (ang (t l)) ∈ L ∧ Real.sin (ang (t l)) * (Real.sin (th n))⁻¹ ∈ L := full hn hc (t l).val
  have sq : Real.sin (th n) * Real.sin (th n) ∈ L := by
    have : Real.sin (th n) * Real.sin (th n) = 1 - Real.cos (th n) * Real.cos (th n) := by linear_combination Real.sin_sq_add_cos_sq (th n)
    rw [this]; exact L.sub_mem L.one_mem (L.mul_mem hc hc)
  have e1 : Real.cos (ang (t l)) * x.1 l 0 = x.1 l 0 * sc n 0 * Real.cos (ang (t l)) := by simp [sc]; ring
  have e2 : Real.sin (ang (t l)) * x.1 l 1 = x.1 l 1 * sc n 1 * (Real.sin (ang (t l)) * (Real.sin (th n))⁻¹ * (Real.sin (th n) * Real.sin (th n))) := by
    simp only [sc, Matrix.cons_val_one, Matrix.cons_val_fin_one]; field_simp
  rw [e1, e2, p4 _ h1, p4 _ (L.mul_mem h2 sq)]
  show Real.cos (ang (t l)) * (π (x.1 l 0 * sc n 0) / sc n 0) + Real.sin (ang (t l)) * (π (x.1 l 1 * sc n 1) / sc n 1) = _
  generalize π (x.1 l 0 * sc n 0) = u
  generalize π (x.1 l 1 * sc n 1) = v
  simp only [sc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp

/-- a vector that equals its projection is over `L` -/
theorem over_pro (hn : 7 ≤ n) {π : ℝ → ℝ} (p1 : ∀ x, π x ∈ L) {k : ℕ} {x : Sp k} (h : x = pro π n x) : Ov L n x := by
  rw [h]
  refine ⟨p1 _, fun l b => ?_⟩
  show π (x.1 l b * sc n b) / sc n b * sc n b ∈ L
  rw [div_mul_cancel₀ _ (sc_ne hn b)]; exact p1 _

/-- a cap in a box is over `L`, because its zero cells and the value `-1` at the centre determine it -/
theorem box_over (hn : 7 ≤ n) (hc : Real.cos (th n) ∈ L) {k q : ℕ} {c : Ce k n} {w : Sp k} (h : InBx q c w) : Ov L n w := by
  obtain ⟨π, p1, p2, p3, p4⟩ := PT4.Arith.proj_L L
  have π0 : π 0 = 0 := p2 0 L.zero_mem
  obtain ⟨r, hr⟩ := h.ker (pro π n w) fun t ht => by rw [pro_TT hn hc p3 p4, ht, π0]
  have e := pro_TT hn hc p3 p4 c w
  rw [hr, map_smul, h.ctr, p2 (-1) (L.neg_mem L.one_mem), smul_eq_mul] at e
  have : r = 1 := by linarith
  rw [this, one_smul] at hr
  exact over_pro hn p1 hr.symm

theorem box_over_odd (hn : 7 ≤ n) (hc : Real.cos (th n) ∈ L) {k q : ℕ} {c : Ce k n} {w : Sp k × ℝ} (h : InBxO q c w) : Ov L n w.1 ∧ w.2 ∈ L := by
  obtain ⟨π, p1, p2, p3, p4⟩ := PT4.Arith.proj_L L
  have π0 : π 0 = 0 := p2 0 L.zero_mem
  have key : ∀ s : Ce k n × Bool, TO s (pro π n w.1, π w.2) = π (TO s w) := by
    rintro ⟨t, _ | _⟩
    · rw [TO_false, TO_false, pro_TT hn hc p3 p4]
    · rw [TO_true, TO_true, pro_TT hn hc p3 p4, p3]
  obtain ⟨r, hr⟩ := h.ker (pro π n w.1, π w.2) fun s hs => by rw [key, hs, π0]
  have e := pro_TT hn hc p3 p4 c w.1
  have hr1 : pro π n w.1 = r • w.1 := congrArg Prod.fst hr
  have hr2 : π w.2 = r * w.2 := congrArg Prod.snd hr
  rw [hr1, map_smul, h.ctr, p2 (-1) (L.neg_mem L.one_mem), smul_eq_mul] at e
  have : r = 1 := by linarith
  rw [this, one_smul] at hr1
  rw [this, one_mul] at hr2
  exact ⟨over_pro hn p1 hr1.symm, hr2 ▸ p1 _⟩

end

/-! ## 2. The charts -/

/-- the names of the coordinates for even `d` -/
noncomputable def nam (m : ℕ) : Fin (m + 1) × Fin 2 ≃ Fin (2 * (m + 1)) := Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm])

/-- the chart for even `d`: the height and the coordinates of the planes, with the second one divided by `sin (2π/n)` -/
noncomputable def chE {n : ℕ} (hn : 7 ≤ n) (m : ℕ) : Sp (m + 1) ≃ₗ[ℝ] ℝ × (Fin (2 * (m + 1)) → ℝ) where
  toFun x := (x.2, fun j => x.1 ((nam m).symm j).1 ((nam m).symm j).2 * sc n ((nam m).symm j).2)
  invFun y := (fun l b => y.2 (nam m (l, b)) / sc n b, y.1)
  map_add' x y := Prod.ext rfl (funext fun j => add_mul _ _ _)
  map_smul' c x := Prod.ext rfl (funext fun j => mul_assoc _ _ _)
  left_inv x := by
    refine Prod.ext (funext fun l => funext fun b => ?_) rfl
    simp [mul_div_cancel_right₀ _ (sc_ne hn b)]
  right_inv y := by
    refine Prod.ext rfl (funext fun j => ?_)
    simp [div_mul_cancel₀ _ (sc_ne hn _)]

/-- the chart for odd `d`: the denominator is `2h + u` -/
noncomputable def chO {n : ℕ} (hn : 7 ≤ n) (m : ℕ) : (Sp (m + 1) × ℝ) ≃ₗ[ℝ] ℝ × (Fin (2 * (m + 1) + 1) → ℝ) where
  toFun x := (2 * x.1.2 + x.2, Fin.snoc (α := fun _ => ℝ) (chE hn m x.1).2 x.2)
  invFun y := ((chE hn m).symm ((y.1 - y.2 (Fin.last _)) / 2, fun j => y.2 j.castSucc), y.2 (Fin.last _))
  map_add' x y := by
    refine Prod.ext (by simp; ring) (funext fun j => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  map_smul' c x := by
    refine Prod.ext (by simp; ring) (funext fun j => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  left_inv x := by
    refine Prod.ext ?_ (by simp)
    apply (chE hn m).injective
    rw [LinearEquiv.apply_symm_apply]
    refine Prod.ext ?_ (funext fun j => by simp)
    show (2 * x.1.2 + x.2 - (Fin.snoc (α := fun _ => ℝ) (chE hn m x.1).2 x.2 : Fin (2 * (m + 1) + 1) → ℝ) (Fin.last _)) / 2 = x.1.2
    rw [Fin.snoc_last]; ring
  right_inv y := by
    have e : chE hn m ((chE hn m).symm ((y.1 - y.2 (Fin.last _)) / 2, fun j => y.2 j.castSucc)) = ((y.1 - y.2 (Fin.last _)) / 2, fun j => y.2 j.castSucc) := LinearEquiv.apply_symm_apply _ _
    refine Prod.ext ?_ (funext fun j => ?_)
    · have := congrArg Prod.fst e
      show 2 * (chE hn m ((chE hn m).symm ((y.1 - y.2 (Fin.last _)) / 2, fun j => y.2 j.castSucc))).1 + y.2 (Fin.last _) = y.1
      rw [e]; ring
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · simp only [Fin.snoc_castSucc]; rw [e]

/-- `v` has a projective image with all coordinates in `L`, for each subfield `L` of `ℝ` that contains `cos (2π/n)` -/
def Over (n : ℕ) {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  ∀ L : Subfield ℝ, Real.cos (th n) ∈ L → ∃ y : ι → Fin d → ℝ, (∀ i j, y i j ∈ L) ∧ PU6.IsProjIso v y (Equiv.refl ι)

theorem over_of {ι E : Type} [AddCommGroup E] [Module ℝ E] {d : ℕ} {v : ι → Fin d → ℝ} (Θ Φ : E ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (x : ι → E) (s : ι → ℝ) (hs : ∀ r, 0 < s r ∧ Θ (x r) = s r • (1, v r))
    (L : Subfield ℝ) (h : ∀ r, 0 < (Φ (x r)).1 ∧ (Φ (x r)).1 ∈ L ∧ ∀ j, (Φ (x r)).2 j ∈ L) : ∃ y : ι → Fin d → ℝ, (∀ i j, y i j ∈ L) ∧ PU6.IsProjIso v y (Equiv.refl ι) := by
  refine ⟨fun r j => (Φ (x r)).2 j / (Φ (x r)).1, fun r j => L.div_mem ((h r).2.2 j) (h r).2.1, Θ.symm.trans Φ, fun r => (s r)⁻¹ * (Φ (x r)).1, fun r => ⟨mul_pos (inv_pos.2 (hs r).1) (h r).1, ?_⟩⟩
  have e : ((1, v r) : ℝ × (Fin d → ℝ)) = (s r)⁻¹ • Θ (x r) := by rw [(hs r).2, smul_smul, inv_mul_cancel₀ (hs r).1.ne', one_smul]
  rw [e, map_smul, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, mul_smul]
  congr 1
  refine Prod.ext (by simp) (funext fun j => ?_)
  show _ = (Φ (x r)).1 * ((Φ (x r)).2 j / (Φ (x r)).1)
  rw [mul_div_cancel₀ _ (h r).1.ne']

/-! ## 3. The count of Theorem 1.1, with the identification of all vertices -/

/-- the vectors `x0` and one vector of each place are, up to positive factors, the vectors `(1, v r)` in another chart -/
def Named {d N : ℕ} {E I : Type} [AddCommGroup E] [Module ℝ E] {M S : ℕ} (x0 : I → E) (ζ : Fin M → Fin S → E) (v : Fin N → Fin d → ℝ) : Prop :=
  ∃ (f : Fin M → Fin S) (e : Fin N ≃ I ⊕ Fin M) (Θ : E ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (s : Fin N → ℝ), ∀ r, 0 < s r ∧ Θ (Sum.elim x0 (fun i => ζ i (f i)) (e r)) = s r • (1, v r)

/-- `v` contains the forced vectors, and it has a projective image over each field that contains `cos (2π/n)` -/
def Rl (m n : ℕ) {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop := Has m n v ∧ Over n v

/-- the finite form of the count; each polytope has the property `Rl` -/
def CoreQ (m D B a f C d : ℕ) : Prop := ∀ {n : ℕ} [Fact n.Prime] (_ : 200 ≤ n) (_ : (D + 1).factorial < n) (q M S K : ℕ) (_ : 1 ≤ q) (_ : 6300 * (m + 1) ^ 2 * q ≤ n)
    (_ : C * S ≤ (2 * q + 1) ^ (D * (m + 1))) (_ : M + 2 ≤ (n / 16 / (300 * (m + 1) * q)) ^ (m + 1)) (_ : K * (B * n + a + M * S) ^ f ≤ S ^ M),
    ∃ v : Fin K → Fin (B * n + a + M) → Fin d → ℝ, (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧ ∀ t, Rl m n (v t)

/-- the count with the exponent `c`: for each `ε > 0` there is a constant `P` so that for all large `N` the polytopes have the property `Rl` for one prime `n > N / P` -/
def ManyQ (m : ℕ) (c : ℝ) (d : ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, 0 < P ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (n K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), n.Prime ∧ 200 ≤ n ∧ N < P * n ∧ (N : ℝ) ^ ((c - ε) * N) ≤ K ∧
      (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧ ∀ t, Rl m n (v t)

/-- one configuration of fixed vectors and one of S vectors for each of M places: many classes -/
theorem count_core' {d : ℕ} {E I Fm : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype I] [Fintype Fm] (hd : finrank ℝ E = d + 1)
    (x0 : I → E) (M S K A : ℕ) (hA : Fintype.card I = A) (hA0 : 0 < A) (ζ : Fin M → Fin S → E) (inj : ∀ i, Function.Injective (ζ i))
    (cen : Fin M → Dual ℝ E) (h1 : ∀ i a, cen i (ζ i a) = -1) (h2 : ∀ i j a, j ≠ i → 0 ≤ cen i (ζ j a)) (h0 : ∀ i j, 0 ≤ cen i (x0 j))
    (hP : ∀ f : Fin M → Fin S, PU6.HPoly (Sum.elim x0 fun i => ζ i (f i)) ∧ PU6.HPU (Sum.elim x0 fun i => ζ i (f i)))
    (fr : Fm → I) (frame : ∀ G1 G2 : E →ₗ[ℝ] E, Function.Injective G2 → ∀ C : Fm → ℝ, (∀ q, 0 < C q) → (∀ q, G1 (x0 (fr q)) = C q • G2 (x0 (fr q))) →
      ∃ r : ℝ, 0 < r ∧ ∀ x, G1 x = r • G2 x)
    (hK : K * (A + M * S) ^ Fintype.card Fm ≤ S ^ M) :
    ∃ v : Fin K → Fin (A + M) → Fin d → ℝ, (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧ ∀ t, Named x0 ζ (v t) := by
  classical
  let X : I ⊕ (Fin M × Fin S) → E := Sum.elim x0 fun p => ζ p.1 p.2
  let x : (Fin M → Fin S) → I ⊕ Fin M → E := fun f => Sum.elim x0 fun i => ζ i (f i)
  let em : (Fin M → Fin S) → I ⊕ Fin M → I ⊕ (Fin M × Fin S) := fun f => Sum.map id fun i => (i, f i)
  have hem : ∀ f r, x f r = X (em f r) := by rintro f (i | i) <;> rfl
  -- a vector that is negative at the centre i is a vector of the place i
  have neg : ∀ (e : I ⊕ (Fin M × Fin S)) i, cen i (X e) < 0 → ∃ a, e = .inr (i, a) := by
    rintro (j | ⟨j, a⟩) i h
    · exact absurd h (not_lt.2 (h0 i j))
    · by_cases hj : j = i
      · subst hj; exact ⟨a, rfl⟩
      · exact absurd h (not_lt.2 (h2 i j a hj))
  have hX : ∀ f0 : Fin M → Fin S, ∀ a b, ∀ s t : ℝ, 0 < s → 0 < t → s • X a = t • X b → a = b := by
    intro f0 a b s t hs ht h
    have half : ∀ (a b : I ⊕ (Fin M × Fin S)) (s t : ℝ), 0 < s → 0 < t → s • X a = t • X b → ∀ i y, a = .inr (i, y) → a = b := by
      rintro a b s t hs ht h i y rfl
      have e1 := congrArg (cen i) h
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, show cen i (X (.inr (i, y))) = -1 from h1 i y] at e1
      have h3 : cen i (X b) < 0 := by
        by_contra h4
        have := mul_nonneg ht.le (not_lt.1 h4)
        linarith
      obtain ⟨z, rfl⟩ := neg b i h3
      rw [show cen i (X (.inr (i, z))) = -1 from h1 i z] at e1
      have e2 : s = t := by linarith
      rw [e2] at h
      rw [inj i (smul_right_injective _ ht.ne' h : ζ i y = ζ i z)]
    rcases a with j | ⟨i, y⟩
    · rcases b with j' | ⟨i, y⟩
      · have := Cnt.nonprop (hP f0).1 (.inl j) (.inl j') s t hs ht h
        rw [Sum.inl.inj this]
      · exact (half _ _ t s ht hs h.symm i y rfl).symm
    · exact half _ _ s t hs ht h i y rfl
  have card1 : Fintype.card (I ⊕ Fin M) = A + M := by rw [Fintype.card_sum, hA, Fintype.card_fin]
  have card2 : Fintype.card (I ⊕ (Fin M × Fin S)) = A + M * S := by rw [Fintype.card_sum, hA, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  let e : Fin (A + M) ≃ I ⊕ Fin M := (finCongr card1.symm).trans (Fintype.equivFin _).symm
  choose v Θ t_ ht hQ hU using fun f => Cnt.affine_of_homog' hd (x f ∘ e) (PU6.HPoly_equiv (x f) e (hP f).1) (PU6.HPU_equiv (x f) e (hP f).2)
  -- the classes
  have cls : ∀ f0, Nat.card {f // PU6.CombEquiv (v f0) (v f)} ≤ (A + M * S) ^ Fintype.card Fm := by
    intro f0
    have tr : ∀ f : {f // PU6.CombEquiv (v f0) (v f)}, ∃ (G : E →ₗ[ℝ] E) (τ : I ⊕ Fin M → I ⊕ (Fin M × Fin S)) (ρ : I ⊕ Fin M → ℝ),
        Function.Injective G ∧ (∀ r, 0 < ρ r ∧ G (x f0 r) = ρ r • X (τ r)) ∧ (∀ i, ∃ r, τ r = em f.1 i) ∧ ∀ r, ∃ i, τ r = em f.1 i := by
      rintro ⟨f, σ, hσ⟩
      obtain ⟨g, kk, hg⟩ := hU f0 _ (v f) (hQ f) σ hσ
      refine ⟨((Θ f0).symm.trans (g.trans (Θ f))).toLinearMap, fun r => em f (e (σ (e.symm r))),
        fun r => t_ f0 (e.symm r) * kk (e.symm r) / t_ f (σ (e.symm r)), LinearEquiv.injective _, ?_, ?_, fun r => ⟨_, rfl⟩⟩
      · intro r
        have a1 := ht f0 (e.symm r)
        have a2 := ht f (σ (e.symm r))
        have a3 := hg (e.symm r)
        refine ⟨div_pos (mul_pos a1.1 a3.1) a2.1, ?_⟩
        have b1 : x f0 r = t_ f0 (e.symm r) • Θ f0 (1, v f0 (e.symm r)) := by rw [← a1.2]; simp
        have b2 : X (em f (e (σ (e.symm r)))) = t_ f (σ (e.symm r)) • Θ f (1, v f (σ (e.symm r))) := by rw [← a2.2, ← hem]; rfl
        rw [b2, b1, map_smul]
        show t_ f0 (e.symm r) • Θ f (g ((Θ f0).symm (Θ f0 (1, v f0 (e.symm r))))) = _
        rw [LinearEquiv.symm_apply_apply, a3.2, map_smul, smul_smul, smul_smul, div_mul_cancel₀ _ a2.1.ne']
      · intro i
        exact ⟨e (σ.symm (e.symm i)), by simp⟩
    choose G τ ρ g1 g2 g3 g4 using tr
    have injJ : Function.Injective (fun f : {f // PU6.CombEquiv (v f0) (v f)} => fun q => τ f (.inl (fr q))) := by
      intro f f' hff
      have hτ : τ f = τ f' := by
        obtain ⟨r, hr, key⟩ := frame (G f) (G f') (g1 f') (fun q => ρ f (.inl (fr q)) / ρ f' (.inl (fr q))) (fun q => div_pos (g2 f _).1 (g2 f' _).1) (fun q => by
          have a1 := (g2 f (.inl (fr q))).2
          have a2 := (g2 f' (.inl (fr q))).2
          have a3 : τ f (.inl (fr q)) = τ f' (.inl (fr q)) := congrFun hff q
          have a4 : x f0 (.inl (fr q)) = x0 (fr q) := rfl
          rw [a4] at a1 a2
          rw [a1, a2, a3, smul_smul, div_mul_cancel₀ _ (g2 f' _).1.ne'])
        funext q
        have a1 := key (x f0 q)
        rw [(g2 f _).2, (g2 f' _).2, smul_smul] at a1
        exact hX f0 _ _ _ _ (g2 f _).1 (mul_pos hr (g2 f' _).1) a1
      apply Subtype.ext
      funext i
      obtain ⟨r, hr⟩ := g3 f (.inr i)
      obtain ⟨i', hi'⟩ := g4 f' r
      rw [← hτ, hr] at hi'
      rcases i' with i' | i'
      · cases hi'
      · have h3 := Sum.inr.inj hi'
        obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
        dsimp only at h4 h5
        subst h4; exact h5
    rw [Nat.card_eq_fintype_card]
    refine (Fintype.card_le_of_injective _ injJ).trans (le_of_eq ?_)
    rw [Fintype.card_fun, card2]
  obtain ⟨φ, hφ⟩ := Cnt.classes (fun f f' => PU6.CombEquiv (v f) (v f')) (fun f => Cnt.ce_refl _) (fun _ _ h => Cnt.ce_symm h)
    (fun _ _ _ h h' => Cnt.ce_trans h h') _ (pow_pos (by omega) _) cls K (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact hK)
  refine ⟨fun t => v (φ t), fun t => ⟨hQ _, hU _⟩, hφ, fun t => ⟨φ t, e, (Θ (φ t)).symm, t_ (φ t), fun r => ⟨(ht _ r).1, ?_⟩⟩⟩
  have h : x (φ t) (e r) = t_ (φ t) r • Θ (φ t) (1, v (φ t) r) := by rw [← (ht (φ t) r).2]; simp
  show (Θ (φ t)).symm (x (φ t) (e r)) = _
  rw [h, map_smul, LinearEquiv.symm_apply_apply]


theorem chE_ok {n m : ℕ} (hn : 7 ≤ n) {L : Subfield ℝ} {x : Sp (m + 1)} (h : Ov L n x) (h0 : 0 < x.2) :
    0 < (chE hn m x).1 ∧ (chE hn m x).1 ∈ L ∧ ∀ j, (chE hn m x).2 j ∈ L := ⟨h0, h.1, fun _ => h.2 _ _⟩

theorem chO_ok {n m : ℕ} (hn : 7 ≤ n) {L : Subfield ℝ} {x : Sp (m + 1) × ℝ} (h : Ov L n x.1) (h' : x.2 ∈ L) (h0 : 0 < 2 * x.1.2 + x.2) :
    0 < (chO hn m x).1 ∧ (chO hn m x).1 ∈ L ∧ ∀ j, (chO hn m x).2 j ∈ L := by
  refine ⟨h0, L.add_mem (L.mul_mem (ofNat_mem L 2) h.1) h', fun j => ?_⟩
  show (Fin.snoc (α := fun _ => ℝ) (chE hn m x.1).2 x.2 : Fin (2 * (m + 1) + 1) → ℝ) j ∈ L
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [Fin.snoc_last]; exact h'
  · rw [Fin.snoc_castSucc]; exact h.2 _ _

/-- the property `Rl` from the identification of the vertices, even `d` -/
theorem wrapE {m n q M S K N : ℕ} (hn : 200 ≤ n) (hm : 1 ≤ m) (ho : Odd n) {c : Fin M → Ce (m + 1) n} {ζ : Fin M → Fin S → Sp (m + 1)} (hz : ∀ i a, InBx q (c i) (ζ i a))
    (h : ∃ v : Fin K → Fin N → Fin (2 * (m + 1)) → ℝ, (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧ ∀ t, Named (bs : Bs m n → Sp (m + 1)) ζ (v t)) :
    ∃ v : Fin K → Fin N → Fin (2 * (m + 1)) → ℝ, (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧ ∀ t, Rl m n (v t) := by
  obtain ⟨v, h1, h2, h3⟩ := h
  have hn7 : 7 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  refine ⟨v, h1, h2, fun t => ?_⟩
  obtain ⟨f, e, Θ, s, hs⟩ := h3 t
  refine ⟨⟨fun a => e.symm (.inl a), Θ.toLinearMap, fun a => s (e.symm (.inl a)), Θ.injective, fun a => ?_⟩, fun L hc => over_of Θ (chE hn7 m) _ s hs L fun r => ?_⟩
  · have := hs (e.symm (.inl a))
    rwa [e.apply_symm_apply] at this
  · rcases e r with a | i
    · exact chE_ok hn7 (bs_over hn7 ho hc a) (Krn.bs_height hn7 hm a)
    · exact chE_ok hn7 (box_over hn7 hc (hz i (f i))) (hz i (f i)).ht

/-- the property `Rl` from the identification of the vertices, odd `d` -/
theorem wrapO {m n q M S K N : ℕ} (hn : 200 ≤ n) (hm : 1 ≤ m) (ho : Odd n) {c : Bool ⊕ Fin M → Ce (m + 1) n} {b : Bool → Sp (m + 1) × ℝ} (hb : ∀ β, InBxO q (c (.inl β)) (b β))
    {ζ : Fin M → Fin S → Sp (m + 1) × ℝ} (hz : ∀ i a, InBxO q (c (.inr i)) (ζ i a))
    (h : ∃ v : Fin K → Fin N → Fin (2 * (m + 1) + 1) → ℝ, (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧
      ∀ t, Named (Sum.elim (Sum.elim (ap (m + 1)) fun a : Bs m n => (bs a, 0)) b) ζ (v t)) :
    ∃ v : Fin K → Fin N → Fin (2 * (m + 1) + 1) → ℝ, (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧ ∀ t, Rl m n (v t) := by
  obtain ⟨v, h1, h2, h3⟩ := h
  have hn7 : 7 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  refine ⟨v, h1, h2, fun t => ?_⟩
  obtain ⟨f, e, Θ, s, hs⟩ := h3 t
  refine ⟨⟨fun a => e.symm (.inl (.inl (.inr a))), Θ.toLinearMap.comp (LinearMap.inl ℝ (Sp (m + 1)) ℝ), fun a => s (e.symm (.inl (.inl (.inr a)))), Θ.injective.comp LinearMap.inl_injective, fun a => ?_⟩,
    fun L hc => over_of Θ (chO hn7 m) _ s hs L fun r => ?_⟩
  · have := hs (e.symm (.inl (.inl (.inr a))))
    rwa [e.apply_symm_apply] at this
  · have z := L.zero_mem
    rcases e r with ((β | a) | β) | i
    · cases β
      · exact chO_ok hn7 (x := (0, 1)) ⟨z, fun l b => by simp⟩ L.one_mem (by norm_num)
      · exact chO_ok hn7 (x := (ctrS (m + 1), -1)) ⟨L.one_mem, fun l b => by simp [ctrS]⟩ (L.neg_mem L.one_mem) (by norm_num [ctrS])
    · exact chO_ok hn7 (x := (bs a, 0)) (bs_over hn7 ho hc a) z (by have := Krn.bs_height hn7 hm a; show 0 < 2 * (bs a : Sp (m + 1)).2 + 0; linarith)
    · have := box_over_odd hn7 hc (hb β)
      exact chO_ok hn7 this.1 this.2 (hb β).ht
    · have := box_over_odd hn7 hc (hz i (f i))
      exact chO_ok hn7 this.1 this.2 (hz i (f i)).ht

/-- `core_even` from the statements of the modules PT4DimEven, PT4DimMany, PT4DimPack -/
theorem core_even_of' (m : ℕ) (hm : 1 ≤ m)
    (H6 : ∀ {n : ℕ} [NeZero n] {κ : Type}, 55 ≤ n → IsUnit (3 : ZMod n) → ∀ w : κ → Sp (m + 1), AdmE n w → PU6.HPoly (gd n w) ∧ PU6.HPU (gd n w))
    (H3 : ∀ {n : ℕ} [Fact n.Prime], (2 * (m + 1) + 1).factorial < n → ∀ q : ℕ, 1 ≤ q → 6300 * (m + 1) ^ 2 * q ≤ n → ∀ c : Ce (m + 1) n,
      ∃ W : Finset (Sp (m + 1)), (2 * q + 1) ^ (2 * (m + 1) * (m + 1)) ≤ Cr 1 (m + 1) (2 * (m + 1)) * W.card ∧ ∀ w ∈ W, InBx q c w)
    (H4 : ∀ {n : ℕ}, 200 ≤ n → ∀ q M : ℕ, 1 ≤ q → M ≤ (n / 16 / (300 * (m + 1) * q)) ^ (m + 1) →
      ∃ c : Fin M → Ce (m + 1) n, (∀ i t, Bx q (c i) t → Fr t) ∧ ∀ i j t, Bx q (c i) t → Bx q (c j) t → i = j) :
    CoreQ m (2 * (m + 1)) (9 * m + 1) 0 (3 * (m + 1)) (Cr 1 (m + 1) (2 * (m + 1))) (2 * (m + 1)) := by
  intro n _ hn hf q M S K hq hqn hS hM hK
  have : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  have hodd : Odd n := (Fact.out : n.Prime).odd_of_ne_two (by omega)
  obtain ⟨c, c1, c2⟩ := H4 hn q M hq (by omega)
  choose W hW1 hW2 using fun i => H3 hf q hq hqn (c i)
  have hcard : ∀ i, S ≤ (W i).card := fun i => Nat.le_of_mul_le_mul_left (hS.trans (hW1 i)) (PT4.Dim.CoreG.Cr_pos _ _ _)
  choose ζ inj hz using fun i => pick _ (W i) S (hcard i) (hW2 i)
  have self : ∀ i, Bx q (c i) (c i) := fun i => bx_self (by omega) hq _
  refine wrapE hn hm hodd hz (count_core' (Fm := Fin (m + 1) × Fin 3) (PT4.Dim.CoreG.finrank_Sp (m + 1)) (bs : Bs m n → Sp (m + 1)) M S K ((9 * m + 1) * n + 0) card_Bs (by positivity) ζ inj
    (fun i => TT (c i)) (fun i a => (hz i a).ctr) (fun i j a hj => ?_) (fun i j => bs_nonneg (by omega) hm _ (fr_fvd (c1 i _ (self i))) j)
    (fun f => H6 (by omega) (unit3 (by omega)) _ (adm_even c c1 c2 _ fun i => hz i (f i)))
    (fun q => .inl (q.1, ((q.2 : ℕ) : ZMod n))) (fun G1 G2 hG C hC h => ⟨C (0, 0), hC _, frame_even (n := n) (by omega) hm G1 G2 hG C h⟩) ?_)
  · by_contra hneg
    exact hj (c2 i j _ (self i) ((hz j a).box _ (not_le.1 hneg).le)).symm
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm (m + 1) 3]; exact hK

/-- `core_odd` from the statements of the modules PT4DimOdd, PT4DimManyO, PT4DimPack, PT4DimLink -/
theorem core_odd_of' (m : ℕ) (hm : 1 ≤ m)
    (H7 : ∀ {n : ℕ} [NeZero n] {κ : Type}, 55 ≤ n → IsUnit (3 : ZMod n) → ∀ w : κ → Sp (m + 1) × ℝ, AdmO n w → PU6.HPoly (go n w) ∧ PU6.HPU (go n w))
    (H3 : ∀ {n : ℕ} [Fact n.Prime], (2 * (m + 1) + 2).factorial < n → ∀ q : ℕ, 1 ≤ q → 6300 * (m + 1) ^ 2 * q ≤ n → ∀ c : Ce (m + 1) n,
      ∃ W : Finset (Sp (m + 1) × ℝ), (2 * q + 1) ^ ((2 * (m + 1) + 1) * (m + 1)) ≤ Cr 2 (m + 1) (2 * (m + 1) + 1) * W.card ∧ ∀ w ∈ W, InBxO q c w)
    (H4 : ∀ {n : ℕ}, 200 ≤ n → ∀ q M : ℕ, 1 ≤ q → M ≤ (n / 16 / (300 * (m + 1) * q)) ^ (m + 1) →
      ∃ c : Fin M → Ce (m + 1) n, (∀ i t, Bx q (c i) t → Fr t) ∧ ∀ i j t, Bx q (c i) t → Bx q (c j) t → i = j)
    (H5 : ∀ {n : ℕ} [NeZero n], 64 ≤ n → Odd n → ∀ q : ℕ, 1 ≤ q → ∃ b : Ce (m + 1) n → Sp (m + 1) × ℝ, (∀ c, InBxO q c (b c) ∧
      (∀ x : Sp (m + 1), (∀ t : Ce (m + 1) n, TO (t, false) (b c) = 0 → TT t x = 0) → ∃ r : ℝ, x = r • (b c).1) ∧
      ∀ x : Sp (m + 1), (∀ t : Ce (m + 1) n, TO (t, true) (b c) = 0 → TT t x = 0) → ∃ r : ℝ, x = r • ((b c).1 + (b c).2 • ctrS (m + 1))) ∧
      ∀ c c' : Ce (m + 1) n, c ≠ c' → ∀ r s : ℝ, r • (b c).1.1 = s • (b c').1.1 → r = 0 ∧ s = 0) :
    CoreQ m (2 * (m + 1) + 1) (9 * m + 1) 4 (3 * (m + 1) + 2) (Cr 2 (m + 1) (2 * (m + 1) + 1)) (2 * (m + 1) + 1) := by
  intro n _ hn hf q M S K hq hqn hS hM hK
  have : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  have hodd : Odd n := (Fact.out : n.Prime).odd_of_ne_two (by omega)
  obtain ⟨c0, d1, d2⟩ := H4 hn q (M + 2) hq hM
  obtain ⟨b, hb, hb'⟩ := H5 (n := n) (by omega) hodd q hq
  let e : Bool ⊕ Fin M ≃ Fin (M + 2) := Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, add_comm])
  let c : Bool ⊕ Fin M → Ce (m + 1) n := fun i => c0 (e i)
  have c1 : ∀ i t, Bx q (c i) t → Fr t := fun i t h => d1 _ t h
  have c2 : ∀ i j t, Bx q (c i) t → Bx q (c j) t → i = j := fun i j t h h' => e.injective (d2 _ _ t h h')
  choose W hW1 hW2 using fun i : Fin M => H3 hf q hq hqn (c (.inr i))
  have hcard : ∀ i, S ≤ (W i).card := fun i => Nat.le_of_mul_le_mul_left (hS.trans (hW1 i)) (PT4.Dim.CoreG.Cr_pos _ _ _)
  choose ζ inj hz using fun i => pick _ (W i) S (hcard i) (hW2 i)
  have self : ∀ i, Bx q (c i) (c i) := fun i => bx_self (by omega) hq _
  have pos : ∀ (i j : Bool ⊕ Fin M) (w : Sp (m + 1) × ℝ), InBxO q (c j) w → j ≠ i → 0 ≤ TO (c i, false) w := by
    intro i j w hw hj
    by_contra hneg
    exact hj (c2 i j _ (self i) (hw.box _ (not_le.1 hneg).le)).symm
  let w : (Fin M → Fin S) → Bool ⊕ Fin M → Sp (m + 1) × ℝ := fun f => Sum.elim (fun β => b (c (.inl β))) fun i => ζ i (f i)
  have hw : ∀ f i, InBxO q (c i) (w f i) := by
    rintro f (β | i)
    · exact (hb _).1
    · exact hz i (f i)
  have hA : ∀ f, AdmO n (w f) := by
    intro f
    refine adm_odd c c1 c2 (w f) (hw f) (.inl false) (.inl true) ?_ (hb' _ _ ?_)
    · rintro i (rfl | rfl)
      · exact (hb _).2
      · exact (hb _).2
    · intro h
      have h1 := self (.inl false)
      have := c2 (.inl false) (.inl true) _ h1 (h ▸ self (.inl true))
      cases this
  let x0 : (Bool ⊕ Bs m n) ⊕ Bool → Sp (m + 1) × ℝ := Sum.elim (Sum.elim (ap (m + 1)) fun a => (bs a, 0)) fun β => b (c (.inl β))
  have hx : ∀ f : Fin M → Fin S, (Sum.elim x0 fun i => ζ i (f i)) = go n (w f) ∘ Equiv.sumAssoc (Bool ⊕ Bs m n) Bool (Fin M) := by
    intro f; funext r
    rcases r with (r | β) | i <;> rfl
  have hfr : finrank ℝ (Sp (m + 1) × ℝ) = 2 * (m + 1) + 1 + 1 := by rw [Module.finrank_prod, PT4.Dim.CoreG.finrank_Sp, Module.finrank_self]
  refine wrapO hn hm hodd (b := fun β => b (c (.inl β))) (fun β => (hb _).1) hz (count_core' (Fm := (Fin (m + 1) × Fin 3) ⊕ Bool) hfr x0 M S K ((9 * m + 1) * n + 4) ?_ (by positivity) ζ inj
    (fun i => TO (c (.inr i), false)) (fun i a => by rw [TO_false]; exact (hz i a).ctr) (fun i j a hj => pos _ (.inr j) _ (hz j a) fun h => hj (Sum.inr.inj h)) ?_
    (fun f => ?_) (Sum.elim (fun q => .inl (.inr (.inl (q.1, ((q.2 : ℕ) : ZMod n))))) fun β => .inl (.inl β))
    (fun G1 G2 hG C hC h => ⟨C (.inl (0, 0)), hC _, frame_odd (n := n) (by omega) hm G1 G2 hG (fun q => C (.inl q)) (fun β => C (.inr β)) (fun q => h (.inl q)) fun β => h (.inr β)⟩) ?_)
  · rw [Fintype.card_sum, Fintype.card_sum, card_Bs, Fintype.card_bool]; ring
  · rintro i ((β | a) | β)
    · show 0 ≤ TO (c (.inr i), false) (ap (m + 1) β)
      rw [TO_false]
      cases β
      · show 0 ≤ TT (c (.inr i)) 0
        rw [map_zero]
      · show 0 ≤ TT (c (.inr i)) (ctrS (m + 1))
        rw [TT_ctr]; norm_num
    · show 0 ≤ TO (c (.inr i), false) (bs a, 0)
      rw [TO_false]
      exact bs_nonneg (by omega) hm _ (fr_fvd (c1 _ _ (self _))) a
    · exact pos (.inr i) (.inl β) _ (hb _).1 (by simp)
  · rw [hx f]
    have h := H7 (by omega) (unit3 (by omega)) (w f) (hA f)
    exact ⟨PU6.HPoly_equiv _ _ h.1, PU6.HPU_equiv _ _ h.2⟩
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, mul_comm (m + 1) 3]; exact hK

/-- (N2) module PT4DimArith. Text, Section 7: from the finite form to the exponent D (k - 1). -/
theorem many_of_core' (m D B a f C d : ℕ) (hk : 2 ≤ m + 1) (hD : 1 ≤ D) (hB : 1 ≤ B) (hC : 1 ≤ C) (h : CoreQ m D B a f C d) : ManyQ m ((D : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) d := by
  obtain ⟨k, hkm⟩ : ∃ k, k = m + 1 := ⟨_, rfl⟩
  rw [← hkm] at hk ⊢
  intro ε hε
  obtain ⟨E, hE⟩ : ∃ E, E = D * (k - 1) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact Nat.succ_le_of_lt (Nat.mul_pos hD (by omega))
  have hEr : (D : ℝ) * ((k : ℝ) - 1) = E := by rw [hE, Nat.cast_mul, Nat.cast_sub (by omega)]; simp
  rw [hEr]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min ε 1 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min hε one_pos
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_right _ _
  have hδε : δ ≤ ε := by rw [hδ]; exact min_le_left _ _
  obtain ⟨A0, hA0⟩ := exists_nat_ge (2 * (B * E : ℝ) / δ)
  obtain ⟨A, hA⟩ : ∃ A, A = A0 + 1 := ⟨_, rfl⟩
  have hAB : 2 * (B * E : ℝ) ≤ δ * (A + B) := by
    rw [div_le_iff₀ hδ0] at hA0
    have h1 : (0 : ℝ) ≤ δ * (1 + B) := by positivity
    rw [hA]; push_cast; linarith
  obtain ⟨De, hDe⟩ : ∃ De, De = (2 * (A + B)) ^ E * ((9600 * k) ^ k * (2 * (A + B) + 1)) ^ D * (2 * C) := ⟨_, rfl⟩
  have hD1 : 1 ≤ De := by
    rw [hDe]
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)))) (by omega))
  obtain ⟨N1, hN1⟩ := exists_nat_ge (4 * (((a : ℝ) + f) * E + f + 1) / δ)
  obtain ⟨N2, hN2⟩ := exists_nat_ge (Real.exp (4 * Real.log De / δ))
  refine ⟨2 * (A + B), by omega, max (2 * (A + B) * (C * ((9600 * k) ^ k * (2 * (A + B) + 1)) + 200 + (D + 1).factorial + a + 1)) (max N1 N2), fun N hN => ?_⟩
  have g0 := le_trans (le_max_left _ _) hN
  have g1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have g2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have r1 : 4 * (((a : ℝ) + f) * E + f + 1) ≤ δ * (N : ℝ) := by
    have h : 4 * (((a : ℝ) + f) * E + f + 1) / δ ≤ (N : ℝ) := le_trans hN1 (by exact_mod_cast g1)
    rw [div_le_iff₀ hδ0] at h; linarith
  have r2 : 4 * Real.log De ≤ δ * Real.log N := by
    have h : Real.exp (4 * Real.log De / δ) ≤ (N : ℝ) := le_trans hN2 (by exact_mod_cast g2)
    have h' := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h)).mpr h
    rw [div_le_iff₀ hδ0] at h'; linarith
  obtain ⟨n, q, M, S, hnP, hp, hn, hfa, hq, hqn, hS, hMp, hNM, hAM, hS1, hS4⟩ := params' k D B a C A N hk hD hB hC (by omega) g0
  rw [← hE, ← hDe] at hS4
  have hBn : 1 ≤ B * n := Nat.succ_le_of_lt (Nat.mul_pos hB (by omega))
  have hN2' : 2 ≤ N := by
    have := Nat.le_mul_of_pos_left n hB
    omega
  obtain ⟨hfM, hb⟩ := big E A B a f N M S De δ hδ0 hδ1 hE1 (by omega) hAB hAM hS4 hS1 hD1 hN2' r1 r2
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hE1r : (1 : ℝ) ≤ E := by exact_mod_cast hE1
  have hx : (1 : ℝ) ≤ (N : ℝ) ^ (((E : ℝ) - δ) * N) := Real.one_le_rpow hN1r (mul_nonneg (by linarith) (by linarith))
  have hKr := quot (B * n + a) M S N f _ hNM (by omega) hN2' hS1 hfM hx hb
  have : Fact n.Prime := ⟨hp⟩
  rw [hkm] at hqn hS hMp
  obtain ⟨v, hv, hv', hv''⟩ := h hn hfa q M S (S ^ M / (B * n + a + M * S) ^ f) hq hqn hS hMp (Nat.div_mul_le_self _ _)
  subst hNM
  refine ⟨n, _, v, hp, hn, hnP, le_trans (Real.rpow_le_rpow_of_exponent_le hN1r ?_) hKr, hv, hv', hv''⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)


theorem core_even' (m : ℕ) (hm : 1 ≤ m) : CoreQ m (2 * (m + 1)) (9 * m + 1) 0 (3 * (m + 1)) (Cr 1 (m + 1) (2 * (m + 1))) (2 * (m + 1)) :=
  core_even_of' m hm (fun hn h3 w hw => even_poly hn h3 hm w hw) (fun hn q hq hqn c => many_even (by omega) hn q hq hqn c) (fun hn q M hq hM => packing_dim hn q M hq hM)

theorem core_odd' (m : ℕ) (hm : 1 ≤ m) : CoreQ m (2 * (m + 1) + 1) (9 * m + 1) 4 (3 * (m + 1) + 2) (Cr 2 (m + 1) (2 * (m + 1) + 1)) (2 * (m + 1) + 1) :=
  core_odd_of' m hm (fun hn h3 w hw => odd_poly hn h3 hm w hw) (fun hn q hq hqn c => many_odd (by omega) hn q hq hqn c) (fun hn q M hq hM => packing_dim hn q M hq hM)
    (fun hn ho q hq => link_caps (by omega) hn ho q hq)

/-- the finite form in every dimension `d ≥ 4` -/
theorem core_dim (d : ℕ) (hd : 4 ≤ d) : ∃ a f C : ℕ, 1 ≤ C ∧ CoreQ (d / 2 - 1) d (9 * (d / 2 - 1) + 1) a f C d := by
  obtain ⟨m, hm⟩ : ∃ m, m = d / 2 - 1 := ⟨_, rfl⟩
  rw [← hm]
  rcases (by omega : d = 2 * (m + 1) ∨ d = 2 * (m + 1) + 1) with rfl | rfl
  · exact ⟨_, _, _, PT4.Dim.CoreG.Cr_pos _ _ _, core_even' m (by omega)⟩
  · exact ⟨_, _, _, PT4.Dim.CoreG.Cr_pos _ _ _, core_odd' m (by omega)⟩

/-- **The count, with the identification of all vertices.** -/
theorem count_dim' (d : ℕ) (hd : 4 ≤ d) : ManyQ (d / 2 - 1) ((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1)) d := by
  obtain ⟨a, f, C, hC, h⟩ := core_dim d hd
  have := many_of_core' (d / 2 - 1) d _ a f C d (by omega) (by omega) (by omega) hC h
  rwa [show d / 2 - 1 + 1 = d / 2 by omega] at this

/-! ## 4. The degree of the field -/

open IntermediateField in
/-- for a prime `n ≥ 3` the field `ℚ(cos (2π/n))` has degree `(n - 1)/2` over `ℚ` -/
theorem degree_cos {n : ℕ} (hn : n.Prime) (h3 : 3 ≤ n) : 2 * finrank ℚ ℚ⟮Real.cos (2 * Real.pi / n)⟯ + 1 = n := by
  have n0 : n ≠ 0 := hn.ne_zero
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = Real.cos (2 * Real.pi / n) := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = Complex.exp (2 * Real.pi * Complex.I / n) := ⟨_, rfl⟩
  have prim : IsPrimitiveRoot ζ n := hζ ▸ Complex.isPrimitiveRoot_exp n n0
  have iz : IsIntegral ℚ ζ := (prim.isIntegral hn.pos).tower_top
  have e1 : ζ = Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) := by rw [hζ]; congr 1; push_cast; ring
  have ec : ζ = ((Real.cos (2 * Real.pi / n) : ℝ) : ℂ) + ((Real.sin (2 * Real.pi / n) : ℝ) : ℂ) * Complex.I := by
    rw [e1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hs : 0 < Real.sin (2 * Real.pi / n) := by
    have h3' : (3 : ℝ) ≤ n := by exact_mod_cast h3
    have := Real.pi_pos
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  let ι : ℝ →ₐ[ℚ] ℂ := (Complex.ofRealAm).restrictScalars ℚ
  let L' : IntermediateField ℚ ℂ := (ℚ⟮γ⟯).map ι
  let E : IntermediateField ℚ ℂ := ℚ⟮ζ⟯
  have fE : FiniteDimensional ℚ E := adjoin.finiteDimensional iz
  have dE : finrank ℚ E = n - 1 := by
    rw [adjoin.finrank iz, ← Polynomial.cyclotomic_eq_minpoly_rat prim hn.pos, Polynomial.natDegree_cyclotomic, Nat.totient_prime hn]
  have fr : finrank ℚ L' = finrank ℚ ℚ⟮γ⟯ := ((equivMap ℚ⟮γ⟯ ι).toLinearEquiv.finrank_eq).symm
  have mz : ζ ∈ E := mem_adjoin_simple_self ℚ ζ
  have z0 : ζ ≠ 0 := prim.ne_zero n0
  have mc : ((γ : ℝ) : ℂ) ∈ E := by
    have e2 : ((γ : ℝ) : ℂ) = (ζ + ζ⁻¹) / 2 := by
      have e := Real.sin_sq_add_cos_sq (2 * Real.pi / n)
      have e' : ((Real.sin (2 * Real.pi / n) : ℝ) : ℂ) ^ 2 + ((Real.cos (2 * Real.pi / n) : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast e
      have e3 : ζ⁻¹ = ((Real.cos (2 * Real.pi / n) : ℝ) : ℂ) - ((Real.sin (2 * Real.pi / n) : ℝ) : ℂ) * Complex.I := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [ec]; linear_combination e' - ((Real.sin (2 * Real.pi / n) : ℝ) : ℂ) ^ 2 * Complex.I_sq
      rw [e3, ec, hγ]; ring
    rw [e2]; exact E.div_mem (E.add_mem mz (E.inv_mem mz)) (ofNat_mem E 2)
  have le : L' ≤ E := by
    show (ℚ⟮γ⟯).map ι ≤ E
    rw [adjoin_map, Set.image_singleton, adjoin_simple_le_iff]
    exact mc
  have real : ∀ x ∈ L', x.im = 0 := by
    rintro x ⟨y, -, rfl⟩
    exact Complex.ofReal_im y
  have ne : finrank ℚ L' ≠ finrank ℚ E := fun h => by
    have hz : ζ ∈ L' := by rw [eq_of_le_of_finrank_eq le h]; exact mz
    have := real ζ hz
    rw [ec, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add] at this
    exact hs.ne' this
  have dv : finrank ℚ L' ∣ finrank ℚ E := finrank_dvd_of_le_right le
  have fL : FiniteDimensional ℚ ℚ⟮γ⟯ := by
    have : FiniteDimensional ℚ L' := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).toRingHom.injective
    exact (equivMap ℚ⟮γ⟯ ι).symm.toLinearEquiv.finiteDimensional
  have ge := degree_ge hn ℚ⟮γ⟯ (by rw [← hγ]; exact mem_adjoin_simple_self ℚ γ)
  rw [← hγ]
  rw [fr, dE] at dv ne
  obtain ⟨r, hr⟩ := dv
  have n1 : 2 ≤ n - 1 := by omega
  rcases r with _ | _ | r
  · omega
  · exact absurd (by rw [hr]; ring) ne
  · have : finrank ℚ ℚ⟮γ⟯ * 2 ≤ finrank ℚ ℚ⟮γ⟯ * (r + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
    omega

/-! ## 5. The least field of the polytopes of the count -/

open IntermediateField in
theorem Rl.least {m n N d : ℕ} (hn : 7 ≤ n) {v : Fin N → Fin d → ℝ} (hP : PU6.IsPolytope v) (hu : PU6.ProjectivelyUnique v) (h : Rl m n v) : IsLeastField v ℚ⟮Real.cos (2 * Real.pi / n)⟯ := by
  intro L
  refine Iff.trans ⟨?_, fun c => ?_⟩ CountingPolytopes.LeastField.field_le.symm
  · rintro ⟨κ, _, y, h1, h2, h3⟩
    exact Has.cos_mem hn (Has.transport h.1 hu h1 h2) L h3
  · obtain ⟨y, h1, h2⟩ := h.2 L c
    exact ⟨_, inferInstance, y, PT4.Face.proj_polytope hP h2, ⟨Equiv.refl _, PL.U3.proj_combIso h2⟩, h1⟩

/-! ## 6. The theorems -/

open IntermediateField in
/-- **One least field.** Let `d ≥ 4` and `ε > 0`. There is a number `c > 0` with the following property. For all sufficiently large `N` there is a prime number `n ≥ c N` such that at least `N ^ ((d (⌊d/2⌋ - 1) - ε) N)`
combinatorial types of projectively unique `d`-polytopes with exactly `N` vertices have the least field `ℚ(cos (2π/n))`, which has degree `(n - 1)/2` over `ℚ`, and no polytope of one of these types has all its vertices on a sphere.

HAND PROOF. Take the polytopes of the proof of Theorem 1.1. For given `N` they have one prime number `n` with `N < P n`, where `P` depends only on `d` and `ε`. Each contains the forced vectors and has a projective image over each field with `cos (2π/n)`.
So `Rl.least` gives the least field, `degree_cos` the degree, and `Has.not_inscribed` the last claim. See the steps 1 to 6 at the beginning of this file.

FIDELITY. Printed: "Let d ≥ 4 and ε > 0. There is a number c > 0 with the following property. For all sufficiently large N there is a prime number n ≥ cN such that at least N^((d(⌊d/2⌋-1)-ε)N) combinatorial types of projectively unique d-polytopes with exactly N vertices satisfy:
(a) the least field of the type is ℚ(cos(2π/n)), and it has degree (n-1)/2 over ℚ; (b) no polytope of the type has all its vertices on a sphere." Lean gives the types as a list of `K` polytopes, no two of them combinatorially equivalent, with `K` at least the bound.
The degree `f` is given by `2 f + 1 = n`. The sphere has any centre `z`, and `R` is the square of the radius; Lean admits each real number `R`. -/
theorem count_one_field (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ n : ℕ, n.Prime ∧ c * N ≤ n ∧ 2 * finrank ℚ ℚ⟮Real.cos (2 * Real.pi / n)⟯ + 1 = n ∧
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ K ∧
      (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧
      ∀ t, IsLeastField (v t) ℚ⟮Real.cos (2 * Real.pi / n)⟯ ∧
        ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ), PU6.IsPolytope w → PU6.CombEquiv (v t) w → ∀ (z : Fin d → ℝ) (R : ℝ), ¬ ∀ i, ∑ j, (w i j - z j) ^ 2 = R := by
  obtain ⟨P, hP, N0, h⟩ := count_dim' d hd ε hε
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  refine ⟨1 / P, by positivity, N0, fun N hN => ?_⟩
  obtain ⟨n, K, v, hp, hn, hnP, h1, h2, h3, h4⟩ := h N hN
  refine ⟨n, hp, ?_, degree_cos hp (by omega), K, v, h1, h2, h3, fun t => ⟨(h4 t).least (by omega) (h2 t).1 (h2 t).2, fun κ _ w hw e z R => ?_⟩⟩
  · rw [one_div, inv_mul_le_iff₀ hPr]
    exact_mod_cast hnP.le
  · exact CountingPolytopes.NotInscribed.Has.not_inscribed (by omega) (by omega) (Has.transport (h4 t).1 (h2 t).2 hw e) z R

set_option maxHeartbeats 1600000 in
open IntermediateField in
/-- **One least field, with the second term.** For `d ≥ 4` there are constants `c` and `c' > 0` so that for all large `N` there is a prime number `n ≥ N / (c' log N)` such that at least
`exp (d (⌊d/2⌋ - 1) N log N - d ⌊d/2⌋ N log log N - c N)` combinatorial types of projectively unique `d`-polytopes with exactly `N` vertices have the least field `ℚ(cos (2π/n))`, which has degree `(n - 1)/2` over `ℚ`.
No polytope of one of these types has all its vertices on a sphere.

HAND PROOF. The proof of Theorem 5.9 with `A = ⌈log N⌉` gives a prime number `n` with `N < 2 (A + B) n` and `A + B ≤ (B + 2) log N`. So `c' = 2 (B + 2)` with `B = 9 (⌊d/2⌋ - 1) + 1`. The other claims follow as in `count_one_field`.

FIDELITY. Printed: "There is a constant c' > 0 that depends only on d such that for all sufficiently large N there is a prime number n ≥ N/(c' log N) with the following property. The bound of Theorem 5.9 holds for the number of the types of projectively unique d-polytopes with exactly N vertices that have the
least field ℚ(cos(2π/n)), of degree (n-1)/2 over ℚ, and no realization with all vertices on a sphere." Lean gives the types as a list of `K` polytopes, no two of them combinatorially equivalent, with `K` at least the exponential of the bound.
The constant `c` of the bound is a new one; it depends only on `d`. -/
theorem second_one_field (d : ℕ) (hd : 4 ≤ d) : ∃ c c' : ℝ, 0 < c' ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ n : ℕ, n.Prime ∧ (N : ℝ) / (c' * Real.log N) ≤ n ∧ 2 * finrank ℚ ℚ⟮Real.cos (2 * Real.pi / n)⟯ + 1 = n ∧
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
      Real.exp ((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) * N * Real.log N - (d : ℝ) * ((d / 2 : ℕ) : ℝ) * N * Real.log (Real.log N) - c * N) ≤ K ∧
      (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧
      ∀ t, IsLeastField (v t) ℚ⟮Real.cos (2 * Real.pi / n)⟯ ∧
        ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ), PU6.IsPolytope w → PU6.CombEquiv (v t) w → ∀ (z : Fin d → ℝ) (R : ℝ), ¬ ∀ i, ∑ j, (w i j - z j) ^ 2 = R := by
  obtain ⟨a, f, C, hC, h⟩ := core_dim d hd
  obtain ⟨m, hm⟩ : ∃ m, m = d / 2 - 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = d / 2 := ⟨_, rfl⟩
  have hkm : k = m + 1 := by omega
  obtain ⟨B, hB⟩ : ∃ B, B = 9 * m + 1 := ⟨_, rfl⟩
  rw [← hm, ← hB] at h
  rw [← hk]
  have hk2 : 2 ≤ k := by omega
  obtain ⟨E, hE⟩ : ∃ E, E = d * (k - 1) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have hEr : (d : ℝ) * ((k : ℝ) - 1) = E := by rw [hE, Nat.cast_mul, Nat.cast_sub (by omega)]; simp
  have hF : E + d = d * k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hE, Nat.add_sub_cancel]; ring
  rw [hEr]
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = 2 ^ E * ((9600 * k) ^ k * 3) ^ d * (2 * C) * (B + 2) ^ (d * k) := ⟨_, rfl⟩
  have hc2p : 1 ≤ c2 := by
    rw [hc2]
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)))) (by omega)) (Nat.pow_pos (by omega)))
  obtain ⟨c4, hc4⟩ : ∃ c4, c4 = 2 * (C * ((9600 * k) ^ k * 3) + 200 + (d + 1).factorial + a + 1) * (B + 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (E * B + Real.log c2 + a * E + f * ((d * k + 2 : ℕ) : ℝ)) + 1 := ⟨_, rfl⟩
  obtain ⟨N0, hN0⟩ := CountingPolytopes.SecondOrder.large (E : ℝ) ((d : ℝ) * k) c4 c (by exact_mod_cast (by omega : 0 < E))
  refine ⟨c, 2 * (B + 2 : ℕ), by positivity, max N0 2, fun N hN => ?_⟩
  obtain ⟨l1, l2, l3⟩ := hN0 N (le_trans (le_max_left _ _) hN)
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log N := ⟨_, rfl⟩
  rw [← hL] at l1 l2 l3 ⊢
  have hLN : L ≤ N := by rw [hL]; exact (Real.log_le_sub_one_of_pos hNr).trans (by linarith)
  obtain ⟨A, hA⟩ : ∃ A, A = ⌈L⌉₊ := ⟨_, rfl⟩
  have hA1 : L ≤ A := by rw [hA]; exact Nat.le_ceil _
  have hA2 : (A : ℝ) < L + 1 := by rw [hA]; exact Nat.ceil_lt_add_one (by linarith)
  have hA0 : 1 ≤ A := by exact_mod_cast l1.trans hA1
  have hB1 : 1 ≤ B := by omega
  have hABr : ((A + B : ℕ) : ℝ) ≤ (B + 2 : ℕ) * L := by
    have : (0 : ℝ) ≤ B := by positivity
    push_cast; nlinarith
  have hAB1 : 1 ≤ A + B := by omega
  have g0 : 2 * (A + B) * (C * ((9600 * k) ^ k * (2 * (A + B) + 1)) + 200 + (d + 1).factorial + a + 1) ≤ N := by
    have s1 : 2 * (A + B) * (C * ((9600 * k) ^ k * (2 * (A + B) + 1)) + 200 + (d + 1).factorial + a + 1)
        ≤ 2 * (C * ((9600 * k) ^ k * 3) + 200 + (d + 1).factorial + a + 1) * (A + B) ^ 2 := by
      obtain ⟨X, hX⟩ : ∃ X, X = A + B := ⟨_, rfl⟩
      obtain ⟨Y, hY⟩ : ∃ Y, Y = (9600 * k) ^ k := ⟨_, rfl⟩
      obtain ⟨W, hW⟩ : ∃ W, W = 200 + (d + 1).factorial + a + 1 := ⟨_, rfl⟩
      rw [← hX] at hAB1 ⊢
      rw [← hY]
      have t1 : C * (Y * (2 * X + 1)) ≤ C * (Y * 3) * X := by
        rw [Nat.mul_assoc, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      have t2 : W ≤ W * X := Nat.le_mul_of_pos_right _ hAB1
      calc 2 * X * (C * (Y * (2 * X + 1)) + 200 + (d + 1).factorial + a + 1) = 2 * X * (C * (Y * (2 * X + 1)) + W) := by rw [hW]; ring
        _ ≤ 2 * X * (C * (Y * 3) * X + W * X) := Nat.mul_le_mul_left _ (Nat.add_le_add t1 t2)
        _ = _ := by rw [hW]; ring
    refine s1.trans ?_
    have s2 : ((2 * (C * ((9600 * k) ^ k * 3) + 200 + (d + 1).factorial + a + 1) * (A + B) ^ 2 : ℕ) : ℝ) ≤ c4 * L ^ 2 := by
      rw [hc4, Nat.cast_mul, Nat.cast_mul (_ * _) ((B + 2) ^ 2), Nat.cast_pow, Nat.cast_pow, mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hABr 2) (by positivity)
    exact_mod_cast s2.trans l2
  obtain ⟨n, q, M, S, hnP, hp, hn, hfa, hq, hqn, hS, hMp, hNM, hAM, hS1, hS4⟩ := params' k d B a C A N hk2 (by omega) hB1 hC hA0 g0
  rw [← hE] at hS4
  have hBn : 1 ≤ B * n := Nat.succ_le_of_lt (Nat.mul_pos hB1 (by omega))
  have : Fact n.Prime := ⟨hp⟩
  have hnN : n ≤ N := by have := Nat.le_mul_of_pos_left n hB1; omega
  -- the bound of `S` from above
  have hSN : S ≤ N ^ (d * k) := by
    have h1 : 2 * q + 1 ≤ N := by
      have : 6300 * 1 * q ≤ 6300 * k ^ 2 * q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega)))
      omega
    exact (Nat.le_mul_of_pos_left _ hC).trans (hS.trans (Nat.pow_le_pow_left h1 _))
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = B * n + a + M * S := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by omega
  have hQN : Q ≤ N ^ (d * k + 2) := by
    have h1 : M * S ≤ M * N ^ (d * k) := Nat.mul_le_mul_left _ hSN
    have h2 : 1 ≤ N ^ (d * k) := Nat.one_le_pow _ _ (by omega)
    have h3 : B * n + a ≤ (B * n + a) * N ^ (d * k) := Nat.le_mul_of_pos_right _ h2
    calc Q ≤ (B * n + a) * N ^ (d * k) + M * N ^ (d * k) := by rw [hQ]; exact Nat.add_le_add h3 h1
      _ = N * N ^ (d * k) := by rw [← Nat.add_mul, ← hNM]
      _ ≤ N * (N ^ (d * k) * N) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
      _ = N ^ (d * k + 2) := by ring
  -- logarithms
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS1
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ1
  have hc2r : (1 : ℝ) ≤ c2 := by exact_mod_cast hc2p
  have hL0 : (0 : ℝ) < L := by linarith
  have q1 : (E : ℝ) * L ≤ Real.log c2 + ((d * k : ℕ) : ℝ) * Real.log L + Real.log S := by
    have w1 : (2 * (A + B)) ^ E * ((9600 * k) ^ k * (2 * (A + B) + 1)) ^ d * (2 * C) ≤ 2 ^ E * ((9600 * k) ^ k * 3) ^ d * (2 * C) * (A + B) ^ (d * k) := by
      calc _ ≤ (2 * (A + B)) ^ E * ((9600 * k) ^ k * (3 * (A + B))) ^ d * (2 * C) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _))
        _ = _ := by rw [← hF, pow_add, mul_pow 2, ← Nat.mul_assoc _ 3, mul_pow _ (A + B)]; ring
    have w2 : (N : ℝ) ^ E ≤ c2 * L ^ (d * k) * S := by
      have e1 : ((N ^ E : ℕ) : ℝ) ≤ ((2 ^ E * ((9600 * k) ^ k * 3) ^ d * (2 * C) * (A + B) ^ (d * k) * S : ℕ) : ℝ) := by exact_mod_cast hS4.trans (Nat.mul_le_mul_right _ w1)
      rw [Nat.cast_pow] at e1
      refine e1.trans ?_
      rw [Nat.cast_mul]
      refine mul_le_mul_of_nonneg_right ?_ hSr.le
      rw [Nat.cast_mul, hc2, Nat.cast_mul (2 ^ E * ((9600 * k) ^ k * 3) ^ d * (2 * C)), Nat.cast_pow (A + B), Nat.cast_pow (B + 2), mul_assoc _ _ (L ^ (d * k)), ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hABr _) (by positivity)
    have w3 := Real.log_le_log (by positivity) w2
    rwa [Real.log_pow, ← hL, Real.log_mul (by positivity) hSr.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow] at w3
  have q2 : L * ((N : ℝ) - M - a) ≤ B * N := by
    have e1 : (A : ℝ) * N ≤ (A + B) * (M + a) := by exact_mod_cast hAM
    have e2 : (N : ℝ) = B * n + a + M := by exact_mod_cast hNM
    have e3 : (0 : ℝ) ≤ N - M - a := by rw [e2]; have : (0 : ℝ) ≤ B * n := by positivity
                                        linarith
    have e4 : (0 : ℝ) ≤ B := by positivity
    nlinarith
  have q3 : Real.log Q ≤ ((d * k + 2 : ℕ) : ℝ) * L := by
    have := Real.log_le_log hQr (by exact_mod_cast hQN : (Q : ℝ) ≤ (N : ℝ) ^ (d * k + 2))
    rwa [Real.log_pow, ← hL] at this
  have key := CountingPolytopes.SecondOrder.real_step E ((d * k : ℕ) : ℝ) a B N M (Real.log S) (Real.log Q) f L (Real.log c2) ((d * k + 2 : ℕ) : ℝ) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast (by omega : M ≤ N)) (by positivity) (by positivity) l1 hLN (Real.log_nonneg hc2r) q2 q1 q3
  obtain ⟨y, hy⟩ : ∃ y, y = (E : ℝ) * N * L - (d : ℝ) * k * N * Real.log L - c * N := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; nlinarith [mul_nonneg hNr.le l3]
  have hy1 : y + 1 ≤ M * Real.log S - f * Real.log Q := by
    refine le_trans ?_ key
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    rw [hy, hc]; push_cast; nlinarith
  have hx : Real.exp y + 1 ≤ (S : ℝ) ^ M / (Q : ℝ) ^ f := by
    have e1 : Real.exp (M * Real.log S - f * Real.log Q) = (S : ℝ) ^ M / (Q : ℝ) ^ f := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hSr, Real.exp_log hQr]
    have e2 : Real.exp y + 1 ≤ Real.exp (y + 1) := by
      rw [Real.exp_add]
      nlinarith [Real.one_le_exp hy0, Real.add_one_le_exp (1 : ℝ)]
    exact e2.trans ((Real.exp_le_exp.mpr hy1).trans_eq e1)
  have hK : Real.exp y ≤ ((S ^ M / Q ^ f : ℕ) : ℝ) := by
    have e1 : S ^ M < Q ^ f * (S ^ M / Q ^ f + 1) := Nat.lt_mul_div_succ _ (Nat.pow_pos hQ1)
    have e2 : (S : ℝ) ^ M < (Q : ℝ) ^ f * ((S ^ M / Q ^ f : ℕ) + 1) := by exact_mod_cast e1
    rw [le_div_iff₀ (by positivity)] at hx
    have e3 : (0 : ℝ) < (Q : ℝ) ^ f := by positivity
    have e4 : Real.exp y + 1 < ((S ^ M / Q ^ f : ℕ) : ℝ) + 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_le_mul_of_nonneg_left hcon e3.le]
    linarith
  rw [hkm] at hqn hS hMp
  obtain ⟨v, hv, hv', hv''⟩ := h hn hfa q M S (S ^ M / Q ^ f) hq hqn hS hMp (by rw [hQ]; exact Nat.div_mul_le_self _ _)
  have hn' : (N : ℝ) / (2 * (B + 2 : ℕ) * L) ≤ n := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : (N : ℝ) ≤ 2 * ((A + B : ℕ) : ℝ) * n := by exact_mod_cast hnP.le
    have e2 : (0 : ℝ) ≤ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hABr e2]
  subst hNM
  refine ⟨n, hp, hn', degree_cos hp (by omega), _, v, by rw [← hy]; exact hK, hv, hv', fun t => ⟨(hv'' t).least (by omega) (hv t).1 (hv t).2, fun κ _ w hw e z R => ?_⟩⟩
  exact CountingPolytopes.NotInscribed.Has.not_inscribed (by omega) (by omega) (Has.transport (hv'' t).1 (hv t).2 hw e) z R

end CountingPolytopes.OneLeast
