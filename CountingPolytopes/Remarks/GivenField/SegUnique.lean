/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.GivenField.SegBase

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The product with a segment and two linking caps is projectively unique

=== STATEMENTS
`sph g h`: the function `∑ (x_i - g) ^ 2 + (z - h) ^ 2`. `Link`: two of the further caps are the functions `H - 5/2 - (3/2) s`, where `s` is the sign and `H = sph g h` for two different numbers `h`, and the functions `H - 1` and `H - 4` are known from the cells where they are zero. `hpu`: the polytope of `hpoly` is projectively unique if its further caps contain two linking caps.

=== HAND PROOF
Let `x'` be the vectors of a polytope with the same faces, in a space `E'` of dimension `2m + 4`. Fix a pair `l` and a cell of `Q`. The vertices of the pair on this cell are in the common kernel of `2(m-1)+1` independent forms of the sign `+` (`ker_dim`) and in the kernel of one form of the sign `-`. The end `A_-` of the segment is in the first kernel and not in the second one, so the common kernel has dimension at most 4. By `part_any` there is an injective map `g_l` for the pair. The maps agree on the functions of the row up to a factor (`scale`), so they give one map `G` of `Sp m` to `E'`. The form of a valid cell is, after `G`, a positive multiple of `Phi`, so `G` is injective. Let `a_+`, `a_-` be the images of the two ends. The vector `a_+` is not in the image of `G`, because it is zero at the forms of the sign `-` and not at the others. So `a_- = G Z + γ a_+`, and the values at the two signs give `γ < 0` and `Phi(Z) > 0`. For the sign `-` the form of a valid cell is `q Phi(y)` at `G y + λ a_+`, and for the sign `+` it is `q Phi(y - (λ/γ) Z)`. Let `G X + λ a_+` be the image of a linking cap with the function `H`. The zero cells of the sign `-` give `X = c (H - 1)`, and those of the sign `+` give `X - (λ/γ) Z = d (H - 4)`. Here `λ` is not 0, because the functions `H - 1` and `H - 4` are independent. So `Z` is a combination of 1 and `H`. This holds for both linking caps, and their functions differ by a function that is linear in `z` and not constant. So `Z = κ` is constant, and `κ > 0`. Then the map `(y, s) ↦ G y + s ((-2γ/κ) a_+ - G 1)` carries the two ends to positive multiples of `a_+` and `a_-`, and the form of each valid cell is a positive multiple of `Ps` after it. So it is injective, and each further cap goes to a positive multiple of its image by `ker`.

=== FIDELITY
A step of the proof of `odd_dimensions` in `OddFieldCount.lean`, which is Theorem 6.2 of the paper for odd `d`. The printed proof takes the same way; nobody has compared this module with it line by line. No published result is assumed.
-/

open Module

namespace UniquePolytopes.Seg

open PT4.Red PT4.Arith PT4.PapLay UniquePolytopes.Product
open PT4.Cls (Part)

/-- the function `∑ (x_i - g) ^ 2 + (z - h) ^ 2` -/
def sph (m : ℕ) (g h : ℝ) : Sp m := fun j => match j with
  | none => m * g ^ 2 + h ^ 2
  | some (.inl (_, k)) => if k = 0 then -2 * g else 1
  | some (.inr k) => if k = 0 then -2 * h else 1

theorem Phi_sph {m : ℕ} (x : Fin m → ℝ) (z g h : ℝ) : Phi x z (sph m g h) = ∑ i, (x i - g) ^ 2 + (z - h) ^ 2 := by
  rw [Phi_apply]
  simp only [sph]
  have : ∑ i, (x i - g) ^ 2 = ∑ i : Fin m, ((if (0 : Fin 2) = 0 then -2 * g else 1) * x i + (if (1 : Fin 2) = 0 then -2 * g else 1) * x i ^ 2) + m * g ^ 2 := by
    have e : (m : ℝ) * g ^ 2 = ∑ _i : Fin m, g ^ 2 := by simp
    rw [e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp; ring
  rw [this]; simp; ring

section
variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset PT4.Arith.Ell} {m : ℕ} {B : Type}

variable (N1 M1 Y) in
/-- two linking caps among the further caps -/
structure Link (W : B → Sq m) (b : Bool → B) (g : ℝ) (h : Bool → ℝ) : Prop where
  ne : h true ≠ h false
  eq : ∀ i, W (b i) = (sph m g (h i) - (5 / 2 : ℝ) • one m, -(3 / 2))
  ker1 : ∀ i (X : Sp m), (∀ (t : Fin m → ZMod (nn N1 Y)) (r : ZMod (mm M1)), PhiC N1 Y t r (sph m g (h i)) = 1 → PhiC N1 Y t r X = 0) → ∃ c : ℝ, X = c • (sph m g (h i) - one m)
  ker4 : ∀ i (X : Sp m), (∀ (t : Fin m → ZMod (nn N1 Y)) (r : ZMod (mm M1)), PhiC N1 Y t r (sph m g (h i)) = 4 → PhiC N1 Y t r X = 0) → ∃ c : ℝ, X = c • (sph m g (h i) - (4 : ℝ) • one m)

variable {Q : ZMod (nn N1 Y) → ZMod (mm M1) → Prop} {W : B → Sq m}

/-- one more form with a value that is not zero makes the kernel smaller -/
theorem inf_ker {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (Z : Submodule ℝ E) (f : Dual ℝ E) {u : E} (hu : u ∈ Z) (h : f u ≠ 0) : finrank ℝ (Z ⊓ LinearMap.ker f : Submodule ℝ E) + 1 ≤ finrank ℝ Z := by
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun e => h ?_)
  have : u ∈ Z ⊓ LinearMap.ker f := by rw [e]; exact hu
  exact LinearMap.mem_ker.1 this.2

/-- a function that is a combination of 1 and `sph g h` for two numbers `h` is constant -/
theorem two_sph {g h h' : ℝ} (hh : h ≠ h') {Z : Sp m} {a b a' b' : ℝ} (e : Z = a • one m + b • sph m g h) (e' : Z = a' • one m + b' • sph m g h') : Z = a • one m := by
  have f := e.symm.trans e'
  have f1 := congrFun f (some (.inr 0))
  have f2 := congrFun f (some (.inr 1))
  simp [one, sph] at f1 f2
  have : b * (h - h') = 0 := by rw [← f2] at f1; linear_combination f1 / 2
  have b0 := (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hh)
  rw [e, b0, zero_smul, add_zero]

set_option maxHeartbeats 3200000 in
/-- **The product with the segment and two linking caps is projectively unique.** -/
theorem hpu (hs : System N1 M1 Y C₁) (hm0 : 0 < m) (q : Part N1 M1 Y (fam C₁) Q) (hW : Adm N1 M1 Y C₁ Q W) {bl : Bool → B} {γ₀ : ℝ} {h₀ : Bool → ℝ} (hL : Link N1 M1 Y W bl γ₀ h₀) :
    PU6.HPU (XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) W) := by
  classical
  intro E' _ _ _ hdim x' H
  have hdE : finrank ℝ E' = 2 * m + 4 := by rw [hdim, finrank_Sq]
  have HF : ∀ t r s, Vd N1 M1 Y C₁ W t r s → ∃ F : Dual ℝ E', ∀ a, 0 ≤ F (x' a) ∧ (F (x' a) = 0 ↔ Ps N1 Y t r s (XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) W a) = 0) :=
    fun t r s h => H _ fun a => all_nonneg hs hm0 h a
  choose! F hF using HF
  have tab : ∀ t r s, Vd N1 M1 Y C₁ W t r s → ∀ l (v : Vtx {w // w ∈ C₁} N1 M1 Y), 0 ≤ F t r s (x' (.inl (.inl (pr l v)))) ∧ (F t r s (x' (.inl (.inl (pr l v)))) = 0 ↔ Inc N1 M1 Y (fam C₁) (t l) r v) :=
    fun t r s h l v => ⟨(hF t r s h _).1, (hF t r s h _).2.trans (fix_val' hs h.1 s l v).2⟩
  have tabA : ∀ t r s, Vd N1 M1 Y C₁ W t r s → ∀ s', 0 ≤ F t r s (x' (.inl (.inr s'))) ∧ (F t r s (x' (.inl (.inr s'))) = 0 ↔ s ≠ s') := by
    intro t r s h s'
    refine ⟨(hF t r s h _).1, (hF t r s h _).2.trans ?_⟩
    show Ps N1 Y t r s (y0 (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) (.inr s')) = 0 ↔ _
    rw [Ps_end]; by_cases e : s = s' <;> simp [e]
  choose c c' o1 o2 o3 n1 n2 using q.nb
  -- the pairs
  have pairs : ∀ l : Fin m, ∃ g : (Fin 5 → ℝ) →ₗ[ℝ] E', Function.Injective g ∧ ∃ k : Vtx {w // w ∈ C₁} N1 M1 Y → ℝ, (∀ i, 0 < k i) ∧ ∀ v, x' (.inl (.inl (pr l v))) = k v • g (vec N1 M1 Y (fam C₁) v) := by
    intro l
    have V0 : ∀ t r, Q t r → ∀ s, Vd N1 M1 Y C₁ W (cx l t (c r)) r s := fun t r o s => (cell_Q q hW l s o (o1 r)).1
    have V1 : ∀ t r, Q t r → ∀ i, i ≠ l → ∀ d, (d = c r + 1 ∨ d = c' r) → Vd N1 M1 Y C₁ W (Function.update (cx l t (c r)) i d) r true := by
      intro t r o i hi d hd
      have od : Q d r := by rcases hd with rfl | rfl; exacts [o2 r, o3 r]
      refine (hW.big (i := i) true (fun j => ?_) (by rw [Function.update_self]; exact od)).1
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact q.sub _ _ od
      · rw [Function.update_of_ne hj]; exact (V0 t r o true).1 j
    let J := {i : Fin m // i ≠ l}
    have cJ : Fintype.card J = m - 1 := by
      simp [J]
    have KZ : ∀ t r, Q t r → ∃ Z : Submodule ℝ E', finrank ℝ Z ≤ 4 ∧ ∀ v, Inc N1 M1 Y (fam C₁) t r v → x' (.inl (.inl (pr l v))) ∈ Z := by
      intro t r o
      have nn1 := nz1 (n := nn N1 Y) (by simp only [nn]; omega)
      have nn2 := nz2 (n := nn N1 Y) (by simp only [nn]; omega)
      have mm1 := nz1 (n := mm M1) (by simp only [mm]; omega)
      have mm2 := nz2 (n := mm M1) (by simp only [mm]; omega)
      have c0 : ∀ i : J, cx l t (c r) i.1 = c r := fun i => by simp only [cx, i.2, ite_false]
      have cu : ∀ (i j : J) d, Function.update (cx l t (c r)) i.1 d j.1 = if j = i then d else c r := by
        intro i j d
        by_cases h : j = i
        · subst h; simp
        · rw [Function.update_of_ne (fun e => h (Subtype.ext e)), ite_eq_right h]; exact c0 j
      -- the values at the two sides at the column c r of the place j
      obtain ⟨Z, dZ, mZ⟩ := ker_dim (J := J) (F (cx l t (c r)) r true) (fun i => F (Function.update (cx l t (c r)) i.1 (c r + 1)) r true) (fun i => F (Function.update (cx l t (c r)) i.1 (c' r)) r true)
        (x' (.inl (.inl (pr l (.inr (.inl (r + 1))))))) (fun i => x' (.inl (.inl (pr i.1 (.inl (c r)))))) (fun i => x' (.inl (.inl (pr i.1 (.inl (c r - 1))))))
        (fun h => by
          rcases (tab _ _ _ (V0 t r o true) l (.inr (.inl (r + 1)))).2.1 h with h | h
          · exact mm1 (by linear_combination -h)
          · exact mm2 (by linear_combination -h))
        (fun i => (tab _ _ _ (V0 t r o true) i.1 (.inl (c r))).2.2 (.inl (c0 i)))
        (fun i => (tab _ _ _ (V0 t r o true) i.1 (.inl (c r - 1))).2.2 (.inr (by rw [c0 i]; ring)))
        (fun i j => (tab _ _ _ (V1 t r o i.1 i.2 _ (.inl rfl)) j.1 (.inl (c r))).2.2 (by
          show _ = _ ∨ _ = _
          rw [cu]; split_ifs
          exacts [.inr rfl, .inl rfl]))
        (fun i j hij => (tab _ _ _ (V1 t r o i.1 i.2 _ (.inr rfl)) j.1 (.inl (c r))).2.2 (.inl (by rw [cu, ite_eq_right (Ne.symm hij)])))
        (fun i h => by
          rcases (tab _ _ _ (V1 t r o i.1 i.2 _ (.inr rfl)) i.1 (.inl (c r))).2.1 h with h | h
          · rw [cu, ite_eq_left rfl] at h; exact n1 r h
          · rw [cu, ite_eq_left rfl] at h; exact n2 r h)
        (fun i j hij => (tab _ _ _ (V1 t r o i.1 i.2 _ (.inl rfl)) j.1 (.inl (c r - 1))).2.2 (.inr (by rw [cu, ite_eq_right (Ne.symm hij)]; ring)))
        (fun i h => by
          rcases (tab _ _ _ (V1 t r o i.1 i.2 _ (.inl rfl)) i.1 (.inl (c r - 1))).2.1 h with h | h
          · rw [cu, ite_eq_left rfl] at h; exact nn2 (by linear_combination h)
          · rw [cu, ite_eq_left rfl] at h; exact nn1 (by linear_combination h))
        (fun i j hij => (tab _ _ _ (V1 t r o i.1 i.2 _ (.inr rfl)) j.1 (.inl (c r - 1))).2.2 (.inr (by rw [cu, ite_eq_right (Ne.symm hij)]; ring)))
      have uZ : x' (.inl (.inr false)) ∈ Z := (mZ _).2 ⟨(tabA _ _ _ (V0 t r o true) false).2.2 (by simp), fun i => (tabA _ _ _ (V1 t r o i.1 i.2 _ (.inl rfl)) false).2.2 (by simp),
        fun i => (tabA _ _ _ (V1 t r o i.1 i.2 _ (.inr rfl)) false).2.2 (by simp)⟩
      have uF : F (cx l t (c r)) r false (x' (.inl (.inr false))) ≠ 0 := fun h => (tabA _ _ _ (V0 t r o false) false).2.1 h rfl
      have dZ' := inf_ker Z (F (cx l t (c r)) r false) uZ uF
      refine ⟨Z ⊓ LinearMap.ker (F (cx l t (c r)) r false), by rw [cJ, hdE] at dZ; omega, fun v hv => ⟨(mZ _).2 ⟨?_, fun i => ?_, fun i => ?_⟩, ?_⟩⟩
      · exact (tab _ _ _ (V0 t r o true) l v).2.2 (by simpa [cx] using hv)
      · exact (tab _ _ _ (V1 t r o i.1 i.2 _ (.inl rfl)) l v).2.2 (by rw [Function.update_of_ne (Ne.symm i.2)]; simpa [cx] using hv)
      · exact (tab _ _ _ (V1 t r o i.1 i.2 _ (.inr rfl)) l v).2.2 (by rw [Function.update_of_ne (Ne.symm i.2)]; simpa [cx] using hv)
      · exact LinearMap.mem_ker.2 ((tab _ _ _ (V0 t r o false) l v).2.2 (by simpa [cx] using hv))
    choose! Z hZ1 hZ2 using KZ
    exact part_any hs q (x := fun v => x' (.inl (.inl (pr l v)))) (F := fun t r => F (cx l t (c r)) r true)
      (fun t r o v => by have := tab _ _ _ (V0 t r o true) l v; simpa [cx] using this) Z hZ1 hZ2
  choose g gi k kp hk using pairs
  let l0 : Fin m := ⟨0, hm0⟩
  -- the maps agree on the functions of the row up to a factor
  have sc : ∀ l, ∃ ρ : ℝ, 0 < ρ ∧ ∀ e : Fin 5 → ℝ, e 1 = 0 → e 2 = 0 → g l e = ρ • g l0 e := by
    intro l
    refine ⟨k l0 (.inr (.inl ((0 : ℕ) : ZMod (mm M1)))) / k l (.inr (.inl ((0 : ℕ) : ZMod (mm M1)))), div_pos (kp _ _) (kp _ _), ?_⟩
    refine scale (N1 := N1) (M1 := M1) (X := Y) (C := fam C₁) (g l) (g l0) (gi l0) (fun r => k l0 (.inr (.inl (r : ZMod (mm M1)))) / k l (.inr (.inl (r : ZMod (mm M1))))) fun r _ => ?_
    have e1 := hk l (.inr (.inl (r : ZMod (mm M1))))
    have e2 := hk l0 (.inr (.inl (r : ZMod (mm M1))))
    have e3 : (pr l (.inr (.inl (r : ZMod (mm M1)))) : Fx N1 M1 Y C₁ m) = pr l0 (.inr (.inl (r : ZMod (mm M1)))) := rfl
    rw [e3, e2] at e1
    have p := (kp l (.inr (.inl (r : ZMod (mm M1))))).ne'
    calc g l _ = (k l (.inr (.inl (r : ZMod (mm M1)))))⁻¹ • (k l (.inr (.inl (r : ZMod (mm M1)))) • g l (vec N1 M1 Y (fam C₁) (.inr (.inl (r : ZMod (mm M1)))))) := by
          rw [smul_smul, inv_mul_cancel₀ p, one_smul]
      _ = _ := by rw [← e1, smul_smul, div_eq_inv_mul]
  choose ρ ρp hρ using sc
  let g' : Fin m → (Fin 5 → ℝ) →ₗ[ℝ] E' := fun l => (ρ l)⁻¹ • g l
  let G : Sp m →ₗ[ℝ] E' := glue l0 g'
  have hG : ∀ l e, G (emb l e) = (ρ l)⁻¹ • g l e := by
    refine glue_emb l0 g' fun l e e1 e2 => ?_
    have a := hρ l e e1 e2
    have b := hρ l0 e e1 e2
    show (ρ l)⁻¹ • g l e = (ρ l0)⁻¹ • g l0 e
    rw [a, smul_smul, inv_mul_cancel₀ (ρp l).ne', one_smul]
    conv_rhs => rw [b]
    rw [smul_smul, inv_mul_cancel₀ (ρp l0).ne', one_smul]
  have xG : ∀ l v, x' (.inl (.inl (pr l v))) = (k l v * ρ l) • G (x0 (pr l v)) := by
    intro l v
    rw [x0_pr, hG, smul_smul, mul_assoc, mul_inv_cancel₀ (ρp l).ne', mul_one]; exact hk l v
  -- the forms of the cells on the image of G
  have forms : ∀ t r s, Vd N1 M1 Y C₁ W t r s → ∃ p : ℝ, 0 < p ∧ ∀ y, F t r s (G y) = p * PhiC N1 Y t r y := by
    intro t r s h
    have z := form_eq hs hm0 ((F t r s).comp G) t r fun l v hv => by
      have e := (tab t r s h l v).2.2 hv
      rw [xG, map_smul, smul_eq_mul] at e
      exact (mul_eq_zero.1 e).resolve_left (mul_pos (kp l v) (ρp l)).ne'
    refine ⟨_, ?_, fun y => by have := congrArg (fun ψ : Dual ℝ (Sp m) => ψ y) z; simpa using this⟩
    obtain ⟨v, hv⟩ : ∃ v : Vtx {w // w ∈ C₁} N1 M1 Y, ¬ Inc N1 M1 Y (fam C₁) (t l0) r v := by
      refine ⟨.inr (.inl (r + 1)), ?_⟩
      rintro (h | h)
      · exact nz1 (n := mm M1) (by simp only [mm]; omega) (by linear_combination -h)
      · exact nz2 (n := mm M1) (by simp only [mm]; omega) (by linear_combination -h)
    have a1 := tab t r s h l0 v
    have a2 := fix_val hs h.1 l0 v
    have p1 : 0 < F t r s (x' (.inl (.inl (pr l0 v)))) := lt_of_le_of_ne a1.1 fun e => hv (a1.2.1 e.symm)
    have p2 : 0 < PhiC N1 Y t r (x0 (pr l0 v)) := lt_of_le_of_ne a2.1 fun e => hv (a2.2.1 e.symm)
    rw [xG, map_smul, smul_eq_mul] at p1
    have p3 := (mul_pos_iff_of_pos_left (mul_pos (kp l0 v) (ρp l0))).1 p1
    have := congrArg (fun ψ : Dual ℝ (Sp m) => ψ (x0 (pr l0 v))) z
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at this
    rw [this] at p3
    exact (mul_pos_iff_of_pos_right p2).1 p3
  have Ginj : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    refine sepQ hs hm0 q y fun l t c r h1 h2 => ?_
    obtain ⟨p, p0, hp⟩ := forms _ _ _ (cell_Q q hW l true h1 h2).1
    have := hp y
    rw [hy, map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left p0.ne'
  -- the two ends
  obtain ⟨ap, hap⟩ : ∃ a, a = x' (.inl (.inr true)) := ⟨_, rfl⟩
  obtain ⟨am, ham⟩ : ∃ a, a = x' (.inl (.inr false)) := ⟨_, rfl⟩
  have apm : ∀ t r, Vd N1 M1 Y C₁ W t r false → F t r false ap = 0 := fun t r h => by rw [hap]; exact (tabA t r false h true).2.2 (by simp)
  have amp : ∀ t r, Vd N1 M1 Y C₁ W t r true → F t r true am = 0 := fun t r h => by rw [ham]; exact (tabA t r true h false).2.2 (by simp)
  have app : ∀ t r, Vd N1 M1 Y C₁ W t r true → 0 < F t r true ap := fun t r h => by
    rw [hap]; exact lt_of_le_of_ne (tabA t r true h true).1 fun e => (tabA t r true h true).2.1 e.symm rfl
  have amm : ∀ t r, Vd N1 M1 Y C₁ W t r false → 0 < F t r false am := fun t r h => by
    rw [ham]; exact lt_of_le_of_ne (tabA t r false h false).1 fun e => (tabA t r false h false).2.1 e.symm rfl
  obtain ⟨d1, hd1⟩ : ∃ d1, Q d1 0 := ⟨_, o1 0⟩
  have Vp := (cell_Q q hW l0 true hd1 hd1).1
  have Vm := (cell_Q q hW l0 false hd1 hd1).1
  have apG : ∀ y, G y ≠ ap := by
    intro y hy
    have y0 : y = 0 := by
      refine sepQ hs hm0 q y fun l t c r h1 h2 => ?_
      have V := (cell_Q q hW l false h1 h2).1
      obtain ⟨p, p0, hp⟩ := forms _ _ _ V
      have := hp y
      rw [hy, apm _ _ V] at this
      exact (mul_eq_zero.1 this.symm).resolve_left p0.ne'
    have := app _ _ Vp
    rw [← hy, y0, map_zero, map_zero] at this
    exact lt_irrefl _ this
  -- each vector is a sum of a vector of the image and a multiple of the first end
  let Γ : Sq m →ₗ[ℝ] E' := G.comp (LinearMap.fst ℝ (Sp m) ℝ) + (LinearMap.toSpanSingleton ℝ E' ap).comp (LinearMap.snd ℝ (Sp m) ℝ)
  have hΓ : ∀ y : Sq m, Γ y = G y.1 + y.2 • ap := fun y => rfl
  have Γinj : Function.Injective Γ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    rw [hΓ] at hy
    have y2 : y.2 = 0 := by
      by_contra h0
      refine apG (-(y.2)⁻¹ • y.1) ?_
      have : G y.1 = -(y.2 • ap) := eq_neg_of_add_eq_zero_left hy
      rw [map_smul, this, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ h0, one_smul]
    rw [y2, zero_smul, add_zero] at hy
    exact Prod.ext (Ginj (hy.trans (map_zero G).symm)) y2
  have Γsur : ∀ e : E', ∃ y : Sp m, ∃ s : ℝ, e = G y + s • ap := by
    intro e
    obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.symm).1 Γinj e
    exact ⟨y.1, y.2, by rw [← hy, hΓ]⟩
  obtain ⟨Z0, γ, hZ0⟩ := Γsur am
  -- the values of the forms
  have Fm : ∀ t r, Vd N1 M1 Y C₁ W t r false → ∃ p : ℝ, 0 < p ∧ ∀ (y : Sp m) (s : ℝ), F t r false (G y + s • ap) = p * PhiC N1 Y t r y := by
    intro t r V
    obtain ⟨p, p0, hp⟩ := forms t r false V
    exact ⟨p, p0, fun y s => by rw [map_add, map_smul, apm t r V, hp]; simp⟩
  have Zp : 0 < PhiC N1 Y (cx l0 d1 d1) (0 : ZMod (mm M1)) Z0 := by
    obtain ⟨p, p0, hp⟩ := Fm _ _ Vm
    have := amm _ _ Vm
    rw [hZ0, hp] at this
    exact (mul_pos_iff_of_pos_left p0).1 this
  have γn : γ < 0 := by
    obtain ⟨p, p0, hp⟩ := forms _ _ _ Vp
    have e := amp _ _ Vp
    rw [hZ0, map_add, map_smul, hp, smul_eq_mul] at e
    have a := mul_pos p0 Zp
    have b := app _ _ Vp
    by_contra h
    have := mul_nonneg (not_lt.1 h) b.le
    linarith
  have Fp : ∀ t r, Vd N1 M1 Y C₁ W t r true → ∃ p : ℝ, 0 < p ∧ ∀ (y : Sp m) (s : ℝ), F t r true (G y + s • ap) = p * PhiC N1 Y t r (y - (s / γ) • Z0) := by
    intro t r V
    obtain ⟨p, p0, hp⟩ := forms t r true V
    refine ⟨p, p0, fun y s => ?_⟩
    have e := amp t r V
    rw [hZ0, map_add, map_smul, hp, smul_eq_mul] at e
    have e2 : F t r true ap = -(p * PhiC N1 Y t r Z0) / γ := by
      rw [eq_div_iff γn.ne]; linear_combination e
    rw [map_add, map_smul, hp, e2, map_sub, map_smul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  -- the zero cells of a further cap are valid
  have capV : ∀ b t r s, Ps N1 Y t r s (W b) = 0 → Vd N1 M1 Y C₁ W t r s := by
    intro b t r s h0
    obtain ⟨u1, -, u3⟩ := hW.box b t r s h0.le
    exact ⟨u1, fun b' => by
      by_cases hb : b' = b
      · subst hb; exact h0.ge
      · exact (u3 b' hb).le⟩
  -- the linking caps
  have link : ∀ i, ∃ a b : ℝ, Z0 = a • one m + b • sph m γ₀ (h₀ i) := by
    intro i
    obtain ⟨X, lam, hX⟩ := Γsur (x' (.inr (bl i)))
    have val : ∀ (t : Fin m → ZMod (nn N1 Y)) (r : ZMod (mm M1)) (s : Bool), Ps N1 Y t r s (W (bl i)) = PhiC N1 Y t r (sph m γ₀ (h₀ i)) - 5 / 2 - sg s * (3 / 2) := by
      intro t r s
      rw [Ps_apply, hL.eq i]
      have : PhiC N1 Y t r (one m) = 1 := Phi_one _ _
      simp only [map_sub, map_smul, this, smul_eq_mul]; ring
    obtain ⟨c1, hc1⟩ := hL.ker1 i X fun t r h => by
      have z : Ps N1 Y t r false (W (bl i)) = 0 := by rw [val, h, sg_false]; norm_num
      have V := capV _ _ _ _ z
      obtain ⟨p, p0, hp⟩ := Fm t r V
      have := (hF t r false V (.inr (bl i))).2.2 z
      rw [hX, hp] at this
      exact (mul_eq_zero.1 this).resolve_left p0.ne'
    obtain ⟨c4, hc4⟩ := hL.ker4 i (X - (lam / γ) • Z0) fun t r h => by
      have z : Ps N1 Y t r true (W (bl i)) = 0 := by rw [val, h, sg_true]; norm_num
      have V := capV _ _ _ _ z
      obtain ⟨p, p0, hp⟩ := Fp t r V
      have := (hF t r true V (.inr (bl i))).2.2 z
      rw [hX, hp] at this
      exact (mul_eq_zero.1 this).resolve_left p0.ne'
    have lam0 : lam ≠ 0 := by
      intro h
      rw [h, zero_div, zero_smul, sub_zero, hc1] at hc4
      have f1 := congrFun hc4 none
      have f2 := congrFun hc4 (some (.inr 1))
      simp [sph, one] at f1 f2
      have c10 : c1 = 0 := by rw [← f2] at f1; linarith
      have x0 : x' (.inr (bl i)) = 0 := by rw [hX, h, hc1, c10]; simp
      obtain ⟨-, p⟩ := cell_Q q hW l0 true hd1 hd1
      have := (hF _ _ _ Vp (.inr (bl i))).2.1 (by rw [x0, map_zero])
      exact (p (bl i)).ne' this
    refine ⟨(γ / lam) * (4 * c4 - c1), (γ / lam) * (c1 - c4), ?_⟩
    have e : (lam / γ) • Z0 = (4 * c4 - c1) • one m + (c1 - c4) • sph m γ₀ (h₀ i) := by
      have : (lam / γ) • Z0 = X - c4 • (sph m γ₀ (h₀ i) - (4 : ℝ) • one m) := by rw [← hc4]; module
      rw [this, hc1]; module
    calc Z0 = (γ / lam) • ((lam / γ) • Z0) := by rw [smul_smul, div_mul_div_comm, mul_comm γ lam, div_self (mul_ne_zero lam0 γn.ne), one_smul]
      _ = _ := by rw [e]; module
  obtain ⟨a1, b1, z1⟩ := link true
  obtain ⟨a2, b2, z2⟩ := link false
  have hZ := two_sph hL.ne z1 z2
  have κp : 0 < a1 := by
    have := Zp
    rw [hZ, map_smul, smul_eq_mul, show PhiC N1 Y (cx l0 d1 d1) (0 : ZMod (mm M1)) (one m) = 1 from Phi_one _ _, mul_one] at this
    exact this
  -- the map of the whole space
  let p1 : ℝ := -2 * γ / a1
  have p1p : 0 < p1 := div_pos (by linarith) κp
  let v : E' := p1 • ap - G (one m)
  let Θ : Sq m →ₗ[ℝ] E' := G.comp (LinearMap.fst ℝ (Sp m) ℝ) + (LinearMap.toSpanSingleton ℝ E' v).comp (LinearMap.snd ℝ (Sp m) ℝ)
  have hΘ : ∀ y : Sq m, Θ y = G (y.1 - y.2 • one m) + (y.2 * p1) • ap := by
    intro y
    show G y.1 + y.2 • (p1 • ap - G (one m)) = _
    rw [map_sub, map_smul]; module
  have forms' : ∀ t r s, Vd N1 M1 Y C₁ W t r s → ∃ p : ℝ, 0 < p ∧ ∀ y, F t r s (Θ y) = p * Ps N1 Y t r s y := by
    intro t r s V
    have o : PhiC N1 Y t r (one m) = 1 := Phi_one _ _
    cases s
    · obtain ⟨p, p0, hp⟩ := Fm t r V
      refine ⟨p, p0, fun y => ?_⟩
      rw [hΘ, hp, Ps_apply, map_sub, map_smul, o, sg_false, smul_eq_mul]; ring
    · obtain ⟨p, p0, hp⟩ := Fp t r V
      refine ⟨p, p0, fun y => ?_⟩
      rw [hΘ, hp, Ps_apply, hZ]
      simp only [map_sub, map_smul, o, smul_eq_mul, sg_true, p1]
      have := γn.ne
      field_simp
      ring
  have Θinj : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    refine sep hs hm0 q hW y fun t r s h => ?_
    obtain ⟨p, p0, hp⟩ := forms' t r s h
    have := hp y
    rw [hy, map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left p0.ne'
  let Ge : Sq m ≃ₗ[ℝ] E' := LinearMap.linearEquivOfInjective Θ Θinj hdim.symm
  have hGe : ∀ y, Ge y = Θ y := fun y => LinearMap.linearEquivOfInjective_apply Θinj hdim.symm y
  have caps : ∀ b, ∃ p : ℝ, 0 < p ∧ x' (.inr b) = p • Θ (W b) := by
    intro b
    obtain ⟨p, hp⟩ := hW.ker b (Ge.symm (x' (.inr b))) fun t r s h0 => by
      have V := capV b t r s h0
      obtain ⟨p, p0, hp⟩ := forms' t r s V
      have e := (hF t r s V (.inr b)).2.2 h0
      have := hp (Ge.symm (x' (.inr b)))
      rw [← hGe, LinearEquiv.apply_symm_apply, e] at this
      exact (mul_eq_zero.1 this.symm).resolve_left p0.ne'
    have e1 : x' (.inr b) = p • Θ (W b) := by rw [← hGe, ← map_smul, ← hp, LinearEquiv.apply_symm_apply]
    refine ⟨p, ?_, e1⟩
    obtain ⟨-, pb⟩ := cell_Q q hW l0 true hd1 hd1
    obtain ⟨p', p0', hp'⟩ := forms' _ _ _ Vp
    have a1 := hF _ _ _ Vp (.inr b)
    have p2 : 0 < F _ _ _ (x' (.inr b)) := lt_of_le_of_ne a1.1 fun e => (pb b).ne' (a1.2.1 e.symm)
    rw [e1, map_smul, hp', smul_eq_mul] at p2
    exact (mul_pos_iff_of_pos_right (mul_pos p0' (pb b))).1 p2
  have all : ∀ a, ∃ p : ℝ, 0 < p ∧ x' a = p • Ge (XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) W a) := by
    rintro ((a | s) | b)
    · obtain ⟨l, v, rfl⟩ := pr_surj hm0 a
      refine ⟨_, mul_pos (kp l v) (ρp l), ?_⟩
      rw [hGe, hΘ]
      show _ = _ • (G (x0 (pr l v) - (0 : ℝ) • one m) + ((0 : ℝ) * p1) • ap)
      rw [zero_smul, sub_zero, zero_mul, zero_smul, add_zero]; exact xG l v
    · cases s
      · refine ⟨a1 / 2, by linarith, ?_⟩
        rw [hGe, hΘ, ← ham, hZ0, hZ]
        show _ = _ • (G (one m - (sg false) • one m) + (sg false * p1) • ap)
        have : one m - (sg false) • one m = (2 : ℝ) • one m := by rw [sg_false]; module
        rw [this, map_smul, map_smul, smul_add, smul_smul, smul_smul, sg_false]
        congr 2
        · ring
        · simp only [p1]; field_simp
      · refine ⟨p1⁻¹, inv_pos.2 p1p, ?_⟩
        rw [hGe, hΘ, ← hap]
        show _ = _ • (G (one m - (sg true) • one m) + (sg true * p1) • ap)
        rw [sg_true, one_smul, sub_self, map_zero, zero_add, one_mul, smul_smul, inv_mul_cancel₀ p1p.ne', one_smul]
    · obtain ⟨p, p0, e⟩ := caps b
      exact ⟨p, p0, by rw [hGe]; exact e⟩
  choose p p0 hp using all
  exact ⟨Ge, p, fun a => ⟨p0 a, hp a⟩⟩

end

end UniquePolytopes.Seg

#print axioms UniquePolytopes.Seg.hpu
