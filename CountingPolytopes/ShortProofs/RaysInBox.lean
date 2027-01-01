/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.ShortProofs.BoxCapsOdd
public import Library.CapsAllDims.ManyOdd

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Lemma 5.4 of "Projective uniqueness and the number of convex polytopes": the number of rays in one box

=== HAND PROOF
Printed: Lemma 5.4. Let n be a prime number with n > (d+1)!, let R and c be as above, and let q̄ = ⌊ηR⌋. The (2q̄+1)^(kd) choices of the d vectors a_(m,±) (and a' if δ = 1) in Lemma 5.1 or Lemma 5.2 give at least (2q̄+1)^(kd) / C_d different rays. The number C_d depends only on d.
Here R ≥ 1 is an integer with Rθ ≤ 1/(10k), and η = 1/(100k).

1. The choices. An integer has absolute value at most ηR if and only if it has absolute value at most q̄. There are 2q̄ + 1 such integers. A choice consists of d vectors with k entries, so there are (2q̄+1)^(kd) choices.

2. Different choices give different d-tuples of cells. The bound Rθ ≤ 1/(10k) gives 2q̄ < n. So two different entries of absolute value at most q̄ are different modulo n.

3. Few cells on one ray. Let w be a vector of a ray, from the cells s_1, ..., s_d. There is a set D of residues such that all t_m are in D for each cell (t, σ) with t in Q(c) and T_(t,σ)(w) = 0, and |D| ≤ (5((d+1)!)²)^k. The proof is the printed one. For such a cell s the square matrix of the rows (1, σ, ξ^(t_1), ξ^(-t_1), ..., ξ^(t_k), ξ^(-t_k)) of s_1, ..., s_d, s kills a vector that is not 0, so its determinant is 0. Its terms are ± powers of the root of unity ξ. There are (d+1)! < n terms and n is prime, so the terms with equal exponent have the sum 0. Start with D_0 = {0}, and let D_(i+1) be D_i together with all numbers ±(±x + E'(π') - E'(π)) with x in D_i. Let Λ_i be the set of the places m with t_m in D_i. For some i ≤ k we have Λ_i = Λ_(i+1). Then the terms for which the last row meets a column of a place outside Λ_i do not mix with the other terms. So their sum is 0, and it is a multiple, not 0, of the sum of a_(t_m) · y_m over the places m outside Λ_i. Each of these numbers is positive by Lemma 5.1 (b) and Lemma 5.2. So there is no place outside Λ_i.

4. The count. If a choice gives the ray of w, then its d cells are in the box, because R + ηR < 3R/2, and T is 0 at w for them. By step 3 all their coordinates are in D. By step 2 the cells determine the choice. So at most (|D|^k)^d ≤ C_d choices give the ray of w, with C_d = (((5((d+1)!)²)^k)^k)^d. This number depends only on d, because k = ⌊d/2⌋. So there are at least (2q̄+1)^(kd) / C_d different rays.

=== STATEMENTS
* rays_even_paper : Lemma 5.4 for d = 2k. * rays_odd_paper : Lemma 5.4 for d = 2k + 1.
Each statement has three parts. (i) The number of the choices is (2q̄+1)^(kd). (ii) Each choice gives a ray {r w : r > 0}. (iii) The number of the different rays of all choices is at least (2q̄+1)^(kd) / C_d. This is an inequality of real numbers.
* Ch k R, ChO k R : the sets of the choices. The entries are integers of absolute value at most ηR. * qb k R : the number q̄ = ⌊ηR⌋. * Cd d : the number C_d. It is a function of d only.
* capRay R c e, capRayO R c e e' : the ray of the choice, that is, the set of all vectors with the conditions of Lemma 5.1 or Lemma 5.2.
Differences from the paper.
1. The number C_d is explicit in Lean. The printed proof has C_d = B_d^d with B_d = 2 (5((d+1)!)²)^(k²). Lean counts cells without the factor 2, because the sign of each of the d cells is given. So the number in Lean is smaller.
2. For odd d Lean writes a vector (y; u; h) in the coordinates ((y; h - u), 2u).
3. Lean allows k = 1. The paper has k ≥ 2.
The proof takes step 3 from the library.
-/

open Module

namespace Short.Rays
open PT4.Dim PT4.Cap Short.Box PT4.Dim.ManyG

variable {n k R : ℕ}

/-- the number `q̄ = ⌊ηR⌋` with `η = 1/(100k)` -/
noncomputable def qb (k R : ℕ) : ℕ := ⌊1 / (100 * (k : ℝ)) * R⌋₊
/-- the choices of the `2k` vectors `a_(m,±)`: integer vectors with entries of absolute value at most `ηR` -/
def Ch (k R : ℕ) : Set (Of k) := {e | ∀ l b i, |(e l b i : ℝ)| ≤ 1 / (100 * k) * R}
/-- the choices of the `2k + 1` vectors `a_(m,±)` and `a'` -/
def ChO (k R : ℕ) : Set (Of k × (Fin k → ℤ)) := {e | e.1 ∈ Ch k R ∧ ∀ i, |(e.2 i : ℝ)| ≤ 1 / (100 * k) * R}
/-- the number `C_d`; it depends only on `d` -/
def Cd (d : ℕ) : ℕ := (((5 * (d + 1).factorial ^ 2) ^ (d / 2)) ^ (d / 2)) ^ d

theorem Cd_pos (d : ℕ) : 0 < Cd d := by unfold Cd; positivity

theorem Cd_even (k : ℕ) : Cd (2 * k) = Cr 1 k (2 * k) := by
  have h : 2 * k / 2 = k := by omega
  rw [Cd, Cr, Cst, h, add_comm 1 (2 * k)]

theorem Cd_odd (k : ℕ) : Cd (2 * k + 1) = Cr 2 k (2 * k + 1) := by
  have h : (2 * k + 1) / 2 = k := by omega
  rw [Cd, Cr, Cst, h, add_comm 2 (2 * k)]

theorem small_iff (x : ℤ) : |(x : ℝ)| ≤ 1 / (100 * (k : ℝ)) * R ↔ |x| ≤ (qb k R : ℤ) := by
  have h : |(x : ℝ)| = (x.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [h, Int.abs_eq_natAbs, Nat.cast_le, qb, Nat.le_floor_iff (by positivity)]

theorem mem_Ch (e : Of k) : e ∈ Ch k R ↔ Small (qb k R) e := forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => small_iff _

theorem two_qb [NeZero n] (hk : 1 ≤ k) (hr : (R : ℝ) * th n ≤ 1 / (10 * k)) : 2 * qb k R < n := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht := Ker.th_pos (n := n)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 : (qb k R : ℝ) ≤ 1 / (100 * (k : ℝ)) * R := Nat.floor_le (by positivity)
  have h2 : 1 / (100 * (k : ℝ)) * R ≤ R := by
    refine mul_le_of_le_one_left (Nat.cast_nonneg R) ?_
    rw [div_le_one (by positivity)]; linarith
  have h3 : (R : ℝ) * th n ≤ 1 := hr.trans (by rw [div_le_one (by positivity)]; linarith)
  have h4 : (2 * qb k R : ℝ) * th n < n * th n := by
    rw [Ker.n_th]
    have := mul_le_mul_of_nonneg_right (h1.trans h2) ht.le
    linarith [Real.pi_gt_three]
  exact_mod_cast lt_of_mul_lt_mul_right h4 ht.le

/-- the points `p_(m,±)` are in the box -/
theorem pt_box (hk : 1 ≤ k) (hR : 1 ≤ R) (c : Ce k n) (e : Of k) (he : e ∈ Ch k R) (l : Fin k) (b : Bool) : InBox R c (pt R c e l b) := by
  refine ⟨place R e l b, fun i => ?_, fun i => rfl⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h2 : 1 / (100 * (k : ℝ)) * R ≤ 1 / 100 * R := by gcongr; linarith
  have h1 := abs_le.1 ((he l b i).trans h2)
  rw [abs_lt]
  unfold place
  split_ifs <;> push_cast <;> constructor <;> linarith

/-- the point `p'` is in the box -/
theorem last_box' (hk : 1 ≤ k) (hR : 1 ≤ R) (c : Ce k n) (e' : Fin k → ℤ) (he : ∀ i, |(e' i : ℝ)| ≤ 1 / (100 * k) * R) : InBox R c fun i => c i + (e' i : ZMod n) := by
  refine ⟨e', fun i => (he i).trans_lt ?_, fun i => rfl⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h2 : 1 / (100 * (k : ℝ)) * R ≤ 1 / 100 * R := by gcongr; linarith
  linarith

/-- the points determine the choice -/
theorem pt_inj {q : ℕ} (h2 : 2 * q < n) (c : Ce k n) (e e' : Of k) (he : Small q e) (he' : Small q e') (h : ∀ l b i, pt R c e l b i = pt R c e' l b i) : e = e' := by
  funext l b i
  exact off_inj h2 _ _ _ _ (he l b i) (he' l b i) (h l b i)

theorem coe_Ch : Ch k R = ↑(offs k (qb k R)) := Set.ext fun e => by rw [mem_Ch, Finset.mem_coe, mem_offs]
theorem coe_ChO : ChO k R = ↑(offs k (qb k R) ×ˢ off1 k (qb k R)) := Set.ext fun e => by
  rw [Finset.mem_coe, Finset.mem_product, mem_offs, mem_off1, ← mem_Ch]
  exact and_congr Iff.rfl (forall_congr' fun _ => small_iff _)

/-- the number of the choices, even `d` -/
theorem card_Ch (k R : ℕ) : (Ch k R).ncard = (2 * qb k R + 1) ^ (k * (2 * k)) := by
  rw [coe_Ch, Set.ncard_coe_finset, card_offs]; congr 1; ring
/-- the number of the choices, odd `d` -/
theorem card_ChO (k R : ℕ) : (ChO k R).ncard = (2 * qb k R + 1) ^ (k * (2 * k + 1)) := by
  rw [coe_ChO, Set.ncard_coe_finset, Finset.card_product, card_offs, card_off1, ← pow_add]; congr 1; ring

/-- **Lemma 5.4, even `d = 2k`, for each integer `R ≥ 1`.** -/
theorem rays_even_paper [Fact n.Prime] (hk : 1 ≤ k) (hn : (2 * k + 1).factorial < n) (hR : 1 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * k)) (c : Ce k n) :
    (Ch k R).ncard = (2 * qb k R + 1) ^ (k * (2 * k)) ∧
    (∀ e ∈ Ch k R, ∃ w, capRay R c e = {x | ∃ r : ℝ, 0 < r ∧ x = r • w}) ∧
    ((2 * qb k R + 1 : ℕ) : ℝ) ^ (k * (2 * k)) / Cd (2 * k) ≤ (((fun e => capRay R c e) '' Ch k R).ncard : ℝ) := by
  classical
  have : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  refine ⟨card_Ch k R, fun e he => (capRay_props hk hR hr c e he).1, ?_⟩
  have hc : (2 * qb k R + 1) ^ (k * (2 * k)) = (offs k (qb k R)).card := by rw [← card_Ch, coe_Ch, Set.ncard_coe_finset]
  rw [coe_Ch, ← Finset.coe_image, Set.ncard_coe_finset, div_le_iff₀ (by exact_mod_cast Cd_pos _), mul_comm _ (Cd _ : ℝ), ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, hc, Cd_even]
  let ε : Fin (2 * k) ≃ Fin k × Bool := Fintype.equivOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, mul_comm])
  refine Finset.card_le_mul_card_image (f := fun e => capRay R c e) (offs k (qb k R)) _ fun ρ hρ => ?_
  obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 hρ
  obtain ⟨_, ⟨w, hw⟩, props⟩ := capRay_props hk hR hr c e0 ((mem_Ch e0).2 ((mem_offs e0).1 he0))
  obtain ⟨_, _, ker, pos⟩ := props w hw
  obtain ⟨D, hD, hD'⟩ := few_even hn w (InBox R c) pos (fun a => pt R c e0 (ε a).1 (ε a).2) (fun a => hw.1 _ _) fun x hx => ker x fun l b => by
    have h := hx (ε.symm (l, b))
    simpa using h
  calc ((offs k (qb k R)).filter fun e => capRay R c e = capRay R c e0).card ≤ (Fintype.piFinset fun _ : Fin k × Bool => Fintype.piFinset fun _ : Fin k => D).card := by
        refine Finset.card_le_card_of_injOn (fun e a => pt R c e a.1 a.2) (fun e he => ?_) (fun e he e' he' h => ?_)
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
          have h3 := (mem_Ch e).2 ((mem_offs e).1 h1)
          refine Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.2 fun i => hD' _ (pt_box hk hR c e h3 _ _) ?_ i
          have h4 : w ∈ capRay R c e := by rw [h2]; exact hw
          exact h4.1 _ _
        · exact pt_inj (two_qb hk hr) c e e' ((mem_offs e).1 (Finset.mem_filter.1 he).1) ((mem_offs e').1 (Finset.mem_filter.1 he').1) fun l b i => congrFun (congrFun h (l, b)) i
    _ = (D.card ^ k) ^ (2 * k) := by
        simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        rw [mul_comm k 2]
    _ ≤ Cr 1 k (2 * k) := Nat.pow_le_pow_left (Nat.pow_le_pow_left hD k) _

/-- **Lemma 5.4, odd `d = 2k + 1`, for each integer `R ≥ 1`.** -/
theorem rays_odd_paper [Fact n.Prime] (hk : 1 ≤ k) (hn : (2 * k + 2).factorial < n) (hR : 1 ≤ R) (hr : (R : ℝ) * th n ≤ 1 / (10 * k)) (c : Ce k n) :
    (ChO k R).ncard = (2 * qb k R + 1) ^ (k * (2 * k + 1)) ∧
    (∀ e ∈ ChO k R, ∃ w, capRayO R c e.1 e.2 = {x | ∃ r : ℝ, 0 < r ∧ x = r • w}) ∧
    ((2 * qb k R + 1 : ℕ) : ℝ) ^ (k * (2 * k + 1)) / Cd (2 * k + 1) ≤ (((fun e : Of k × (Fin k → ℤ) => capRayO R c e.1 e.2) '' ChO k R).ncard : ℝ) := by
  classical
  have : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  refine ⟨card_ChO k R, fun e he => (capRayO_props hk hR hr c e.1 he.1 e.2 he.2).1, ?_⟩
  have hc : (2 * qb k R + 1) ^ (k * (2 * k + 1)) = (offs k (qb k R) ×ˢ off1 k (qb k R)).card := by rw [← card_ChO, coe_ChO, Set.ncard_coe_finset]
  have hmem : ∀ e : Of k × (Fin k → ℤ), e ∈ offs k (qb k R) ×ˢ off1 k (qb k R) ↔ e ∈ ChO k R := fun e => by rw [coe_ChO, Finset.mem_coe]
  rw [coe_ChO, ← Finset.coe_image, Set.ncard_coe_finset, div_le_iff₀ (by exact_mod_cast Cd_pos _), mul_comm _ (Cd _ : ℝ), ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, hc, Cd_odd]
  let ε : Fin (2 * k + 1) ≃ Option (Fin k × Bool) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, mul_comm])
  refine Finset.card_le_mul_card_image (f := fun e : Of k × (Fin k → ℤ) => capRayO R c e.1 e.2) (offs k (qb k R) ×ˢ off1 k (qb k R)) _ fun ρ hρ => ?_
  obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 hρ
  have m0 := (hmem e0).1 he0
  obtain ⟨_, ⟨w, hw⟩, props⟩ := capRayO_props hk hR hr c e0.1 m0.1 e0.2 m0.2
  obtain ⟨_, _, ker, pos⟩ := props w hw
  obtain ⟨D, hD, hD'⟩ := few_odd hn w (InBox R c) pos (fun a => ptO R c e0.1 e0.2 (ε a)) (fun a => hw.1 _) fun x hx => ker x fun o => by
    have h := hx (ε.symm o)
    simpa using h
  calc ((offs k (qb k R) ×ˢ off1 k (qb k R)).filter fun e : Of k × (Fin k → ℤ) => capRayO R c e.1 e.2 = capRayO R c e0.1 e0.2).card
      ≤ (Fintype.piFinset fun _ : Option (Fin k × Bool) => Fintype.piFinset fun _ : Fin k => D).card := by
        refine Finset.card_le_card_of_injOn (fun e o => (ptO R c e.1 e.2 o).1) (fun e he => ?_) (fun e he e' he' h => ?_)
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
          have h3 := (hmem e).1 h1
          have h4 : w ∈ capRayO R c e.1 e.2 := by rw [h2]; exact hw
          refine Fintype.mem_piFinset.2 fun o => Fintype.mem_piFinset.2 fun i => hD' _ ?_ (h4.1 o) i
          rcases o with _ | a
          · exact last_box' hk hR c e.2 h3.2
          · exact pt_box hk hR c e.1 h3.1 a.1 a.2
        · have s1 := Finset.mem_product.1 (Finset.mem_filter.1 he).1
          have s2 := Finset.mem_product.1 (Finset.mem_filter.1 he').1
          have hsn := two_qb (n := n) hk hr
          refine Prod.ext (pt_inj hsn c e.1 e'.1 ((mem_offs _).1 s1.1) ((mem_offs _).1 s2.1) fun l b i => congrFun (congrFun h (some (l, b))) i) (funext fun i => ?_)
          have h4 : c i + (e.2 i : ZMod n) = c i + (e'.2 i : ZMod n) := congrFun (congrFun h none) i
          exact off_inj hsn (c i) 0 _ _ ((mem_off1 _).1 s1.2 i) ((mem_off1 _).1 s2.2 i) (by simpa using h4)
    _ = (D.card ^ k) ^ (2 * k + 1) := by
        simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        rw [mul_comm k 2]
    _ ≤ Cr 2 k (2 * k + 1) := Nat.pow_le_pow_left (Nat.pow_le_pow_left hD k) _

end Short.Rays

#print axioms Short.Rays.rays_even_paper
#print axioms Short.Rays.rays_odd_paper
