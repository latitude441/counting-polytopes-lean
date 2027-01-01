/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.GivenField.BoxSystem

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Many caps for one box

=== STATEMENTS
`many_caps`: the columns can be chosen in given finite sets near the points of the clusters so that each box has `S` different caps, for each `S` with `S (2m+2)^(m(2m+2)) ≤ q^(m(2m+2))`. `cap_sft`: the same caps in other rows.

=== HAND PROOF
Use `generic_columns` with the sphere as the form at the centres of the clusters, and `few_choices` for the number of tuples with one cap. A shift of the rows is a linear bijection of the forms.

=== FIDELITY
A step of the proof of `even_dimensions` in `GivenFieldCount.lean`, which is Theorem 6.2 of the paper for even `d`. The printed proof takes the same way; nobody has compared this module with it line by line. No published result is assumed.
-/

open Module

namespace UniquePolytopes.Product

open PT4.Red PT4.Arith PT4.PapLay UniquePolytopes.Generic Matrix

section
variable {m R K q : ℕ} {c : Fin K → ℝ} {ρ : ℝ} {z0 : ℕ} {t : Col m q (Fin K × Fin 3) → ℝ}

/-- the vector of the form `w · - 1` -/
def yv (e : ℝ) (w : Generic.Pl m 2 → ℝ) : Sp m
  | none => e
  | some p => w p

theorem Phi_yv (e : ℝ) (w : Generic.Pl m 2 → ℝ) (x : Fin m → ℝ) (z : ℝ) : Phi x z (yv e w) = w ⬝ᵥ rowv x ![z, z ^ 2] + e := by
  rw [Phi_apply]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, rowv, Sum.elim_inl, Sum.elim_inr, yv]
  simp
  ring

/-- the sphere of a box -/
noncomputable def sph (c : Fin m → ℝ) (ρ z : ℝ) : Sp m
  | none => ∑ i, (c i / ρ) ^ 2 + z ^ 2 - 1
  | some (.inl (i, k)) => if k = 0 then -2 * c i / ρ ^ 2 else 1 / ρ ^ 2
  | some (.inr k) => if k = 0 then -2 * z else 1

theorem Phi_sph (c x : Fin m → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (z0 z : ℝ) : Phi x z (sph c ρ z0) = ∑ i, ((x i - c i) / ρ) ^ 2 + (z - z0) ^ 2 - 1 := by
  rw [Phi_apply]
  have : ∀ i, ((x i - c i) / ρ) ^ 2 = (c i / ρ) ^ 2 + (-2 * c i / ρ ^ 2 * x i + 1 / ρ ^ 2 * x i ^ 2) := fun i => by field_simp; ring
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib (f := fun i => (c i / ρ) ^ 2)]
  have u : ∑ i, (sph c ρ z0 (some (.inl (i, 0))) * x i + sph c ρ z0 (some (.inl (i, 1))) * x i ^ 2) = ∑ i, (-2 * c i / ρ ^ 2 * x i + 1 / ρ ^ 2 * x i ^ 2) := Finset.sum_congr rfl fun i _ => by simp [sph]
  have u0 : sph c ρ z0 none = ∑ i, (c i / ρ) ^ 2 + z0 ^ 2 - 1 := rfl
  have u1 : sph c ρ z0 (some (.inr 0)) = -2 * z0 := by simp [sph]
  have u2 : sph c ρ z0 (some (.inr 1)) = 1 := by simp [sph]
  rw [u, u0, u1, u2]
  ring

/-- the functions of the row of a designated cell -/
def gg (z0 : ℕ) (b : Bx m R K) (a : Generic.Pl m 2) : Fin 2 → ℝ := ![(rwz z0 b a : ℝ), (rwz z0 b a : ℝ) ^ 2]

/-- the functions of all rows of the boxes -/
def gh (z0 : ℕ) (h : Fin R × Fin 3) : Fin 2 → ℝ := ![((z0 + 4 * h.1 + h.2 : ℕ) : ℝ), ((z0 + 4 * h.1 + h.2 : ℕ) : ℝ) ^ 2]

/-- the points of the clusters -/
noncomputable def cl (c : Fin K → ℝ) (ρ : ℝ) (z : Fin K × Fin 3) : ℝ := c z.1 + sh z.2 * ρ

/-- the sphere is zero at the ends of the axes -/
theorem sph_zero (hρ : ρ ≠ 0) (b : Bx m R K) (a : Generic.Pl m 2) :
    Phi (fun i => cl c ρ (zz b a i)) (rwz z0 b a) (sph (fun i => c (b.2 i)) ρ ((z0 + 4 * b.1 + 1 : ℕ) : ℝ)) = 0 := by
  classical
  rw [Phi_sph _ _ hρ]
  have e : ∀ i, (cl c ρ (zz b a i) - c (b.2 i)) / ρ = sh (zz b a i).2 := fun i => by simp only [cl, zz]; field_simp; ring
  simp only [e]
  rcases a with ⟨i, s⟩ | s
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [zz, hj, sh]) (by simp)]
    fin_cases s <;> simp [zz, sh, rwz] <;> norm_num
  · rw [Finset.sum_eq_zero fun j _ => by simp [zz, sh]]
    fin_cases s <;> simp [rwz] <;> ring

variable (m R K q z0) in
/-- the number of points for each column that is sufficient for the genericity -/
def thr : ℕ := (Fintype.card (Bx m R K) * (q ^ m) ^ (2 * m + 2) * ((Fintype.card (Fin K × Fin 3) * q) ^ m * Fintype.card (Fin R × Fin 3) + 1)) * (2 * (2 * m + 2 + 1))

/-- **Many caps for each box.** The columns can be chosen in given finite sets near the points of the clusters so that each box has `S` caps. -/
theorem many_caps (hρ : 0 < ρ) (hz : 1 ≤ z0) (A : Col m q (Fin K × Fin 3) → Finset ℝ) (hA : ∀ i z n, ∀ x ∈ A (i, z, n), |x - cl c ρ z| ≤ 1 / (48 * (m + 1) ^ 2) * ρ) (hS : ∀ x, thr m R K q < (A x).card) :
    ∃ t : Col m q (Fin K × Fin 3) → ℝ, (∀ x, t x ∈ A x) ∧ BoxN m K q c ρ t ∧ ∀ (b : Bx m R K) (S : ℕ), S * (2 * m + 2) ^ (m * (2 * m + 2)) ≤ (q ^ m) ^ (2 * m + 2) →
      ∃ ζ : Fin S → Sp m, Function.Injective ζ ∧ ∀ a, Cap c z0 t b (ζ a) := by
  classical
  let s0 : Bx m R K → Sp m := fun b => sph (fun i => c (b.2 i)) ρ ((z0 + 4 * b.1 + 1 : ℕ) : ℝ)
  have n0 : ∀ b, 0 < s0 b none := by
    intro b
    show 0 < ∑ i, _ + _ - 1
    have h1 : 0 ≤ ∑ i, (c (b.2 i) / ρ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h2 : (2 : ℝ) ≤ ((z0 + 4 * b.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ z0 + 4 * (b.1 : ℕ) + 1)
    nlinarith
  let w0 : Bx m R K → Generic.Pl m 2 → ℝ := fun b p => -(s0 b none)⁻¹ * s0 b (some p)
  have yw : ∀ b, yv (-1) (w0 b) = (-(s0 b none)⁻¹) • s0 b := by
    intro b; funext j
    rcases j with _ | p
    · show (-1 : ℝ) = -(s0 b none)⁻¹ * s0 b none
      rw [neg_mul, inv_mul_cancel₀ (n0 b).ne']
    · rfl
  have cs : ∀ b, cv c z0 b (s0 b) = -1 := by
    intro b
    rw [cv, Phi_sph _ _ hρ.ne']; simp
  -- the columns of the sphere
  have N0 : BoxN m K 1 c ρ (fun x => cl c ρ x.2.1) := ⟨hρ, fun i k j n => by
    show |cl c ρ (k, j) - _| ≤ _
    simp only [cl, sub_self, abs_zero]; positivity⟩
  obtain ⟨t, ht, gen⟩ := generic_columns (n := q) (zz (m := m) (R := R) (K := K)) (gg z0) (gh z0) (cl c ρ) w0
    (fun b a => by
      have e := Phi_yv (-1) (w0 b) (fun i => cl c ρ (zz b a i)) (rwz z0 b a)
      rw [yw, map_smul, sph_zero hρ.ne', smul_zero] at e
      exact (sub_eq_zero.1 (e.symm.trans (by ring) : w0 b ⬝ᵥ rowv (fun i => cl c ρ (zz b a i)) (gg z0 b a) - 1 = 0) ▸ rfl))
    (fun b i => mul_ne_zero (neg_ne_zero.2 (inv_ne_zero (n0 b).ne')) (by show (if (1 : Fin 2) = 0 then _ else 1 / ρ ^ 2) ≠ (0 : ℝ); simp [hρ.ne']))
    (fun b v hv => by
      have z1 : ∀ a, Phi (fun i => cl c ρ (zz b a i)) (rwz z0 b a) (yv 0 v) = 0 := fun a => by
        rw [Phi_yv, add_zero]; exact hv a
      have e := N0.zero (z0 := z0) (b := b) (f := fun _ _ => 0) (y := yv 0 v + cv c z0 b (yv 0 v) • s0 b) (fun a => by
          rw [map_add, map_smul]
          have h1 := z1 a
          have h2 := sph_zero (c := c) (z0 := z0) hρ.ne' b a
          show Phi (fun i => cl c ρ (zz b a i)) _ _ + _ • Phi (fun i => cl c ρ (zz b a i)) _ _ = 0
          rw [h1, h2, smul_zero, add_zero])
        (by rw [map_add, map_smul, cs, smul_eq_mul]; ring)
      have e0 := congrFun e none
      have l0 : cv c z0 b (yv 0 v) = 0 := by
        have : (0 : ℝ) + cv c z0 b (yv 0 v) * s0 b none = 0 := e0
        rw [zero_add] at this
        exact (mul_eq_zero.1 this).resolve_right (n0 b).ne'
      rw [l0, zero_smul, add_zero] at e
      funext p
      exact congrFun e (some p))
    A hS
  have N : BoxN m K q c ρ t := ⟨hρ, fun i k j n => hA i (k, j) n _ (ht _)⟩
  refine ⟨t, ht, N, fun b S hSq => ?_⟩
  choose w hw using fun f => (gen b f).1.exists
  have D1 : ∀ f, Dz z0 t b f (yv (-1) (w f)) := fun f a => by
    rw [Phi_yv]
    have := hw f a
    show w f ⬝ᵥ rowv (t ∘ cel zz b f a) (gg z0 b a) + -1 = 0
    rw [this]; ring
  have v0 : ∀ f, cv c z0 b (yv (-1) (w f)) ≠ 0 := fun f h => by
    have := congrFun (N.zero (D1 f) h) none
    have : (-1 : ℝ) = 0 := this
    norm_num at this
  let F : (Generic.Pl m 2 → Fin m → Fin q) → Sp m := fun f => (-(cv c z0 b (yv (-1) (w f)))⁻¹) • yv (-1) (w f)
  have FC : ∀ f, Cap c z0 t b (F f) := fun f => ⟨by rw [map_smul, smul_eq_mul, neg_mul, inv_mul_cancel₀ (v0 f)], f, fun a => by rw [map_smul, D1 f a, smul_zero]⟩
  have Fw : ∀ f f', F f = F f' → w f = w f' := by
    intro f f' h
    have h1 : -(cv c z0 b (yv (-1) (w f)))⁻¹ * (-1) = -(cv c z0 b (yv (-1) (w f')))⁻¹ * (-1) := congrFun h none
    have h2 : (cv c z0 b (yv (-1) (w f)))⁻¹ = (cv c z0 b (yv (-1) (w f')))⁻¹ := by linarith
    funext p
    have h3 : -(cv c z0 b (yv (-1) (w f)))⁻¹ * w f p = -(cv c z0 b (yv (-1) (w f')))⁻¹ * w f' p := congrFun h (some p)
    rw [h2] at h3
    exact mul_left_cancel₀ (neg_ne_zero.2 (inv_ne_zero (v0 f'))) h3
  have fib : ∀ y ∈ Finset.univ.image F, (Finset.univ.filter fun f => F f = y).card ≤ (2 * m + 2) ^ (m * (2 * m + 2)) := by
    intro y hy
    obtain ⟨f0, -, rfl⟩ := Finset.mem_image.1 hy
    refine le_trans ?_ (few_choices (z := zz) (g := gg z0) (gq := gh z0) (t := t) (b := b) (fun a => ?_) (fun f => (gen b f).2) (w f0))
    · rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      refine Nat.card_le_card_of_injective (fun f => ⟨f.1, fun a => ?_⟩) fun f f' h => Subtype.ext (by simpa using h)
      rw [← Fw f.1 f0 f.2]; exact hw f.1 a
    · rcases a with a | s
      · exact ⟨(b.1, 1), rfl⟩
      · refine ⟨(b.1, ⟨2 * s, by have := s.2; omega⟩), rfl⟩
  have cnt := Finset.card_le_mul_card_image Finset.univ _ fib
  have ct : (Finset.univ : Finset (Generic.Pl m 2 → Fin m → Fin q)).card = (q ^ m) ^ (2 * m + 2) := by
    rw [Finset.card_univ]; simp [mul_comm]
  rw [ct, mul_comm ((2 * m + 2) ^ (m * (2 * m + 2))) _] at cnt
  have cS : S ≤ (Finset.univ.image F).card := Nat.le_of_mul_le_mul_right (hSq.trans cnt) (by positivity)
  obtain ⟨I, hI⟩ : ∃ I : Finset (Sp m), I = Finset.univ.image F := ⟨_, rfl⟩
  rw [← hI] at cS
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := Fin S) (β := I) (by simpa using cS)
  refine ⟨fun a => (em a).1, fun a a' h => em.injective (Subtype.ext h), fun a => ?_⟩
  obtain ⟨f, -, hf⟩ := Finset.mem_image.1 (hI ▸ (em a).2 : (em a).1 ∈ Finset.univ.image F)
  show Cap c z0 t b (em a).1
  rw [← hf]; exact FC f

/-- the shift of the rows -/
def sft (s : ℝ) (y : Sp m) : Sp m
  | none => y none - y (some (.inr 0)) * s + y (some (.inr 1)) * s ^ 2
  | some (.inl p) => y (some (.inl p))
  | some (.inr k) => if k = 0 then y (some (.inr 0)) - 2 * s * y (some (.inr 1)) else y (some (.inr 1))

theorem Phi_sft (s : ℝ) (y : Sp m) (x : Fin m → ℝ) (z : ℝ) : Phi x (z + s) (sft s y) = Phi x z y := by
  rw [Phi_apply, Phi_apply]; simp [sft]; ring

theorem sft_inj (s : ℝ) : Function.Injective (sft (m := m) s) := by
  intro a b h
  have h1 : a (some (.inr 1)) = b (some (.inr 1)) := congrFun h (some (.inr 1))
  have h0 : a (some (.inr 0)) - 2 * s * a (some (.inr 1)) = b (some (.inr 0)) - 2 * s * b (some (.inr 1)) := congrFun h (some (.inr 0))
  rw [h1] at h0
  have h0 : a (some (.inr 0)) = b (some (.inr 0)) := by linarith
  have h2 : a none - a (some (.inr 0)) * s + a (some (.inr 1)) * s ^ 2 = b none - b (some (.inr 0)) * s + b (some (.inr 1)) * s ^ 2 := congrFun h none
  rw [h0, h1] at h2
  funext j
  rcases j with _ | p | k
  · linarith
  · exact congrFun h (some (.inl p))
  · fin_cases k
    exacts [h0, h1]

/-- the caps of the boxes in other rows -/
theorem cap_sft {b : Bx m R K} {y : Sp m} (h : Cap c z0 t b y) (s : ℕ) : Cap c (z0 + s) t b (sft s y) := by
  obtain ⟨h1, f, h2⟩ := h
  refine ⟨?_, f, fun a => ?_⟩
  · rw [cv, show ((z0 + s + 4 * b.1 + 1 : ℕ) : ℝ) = ((z0 + 4 * b.1 + 1 : ℕ) : ℝ) + s by push_cast; ring, Phi_sft]; exact h1
  · rw [show ((rwz (z0 + s) b a : ℕ) : ℝ) = (rwz z0 b a : ℕ) + s by rcases a with a | a <;> simp only [rwz] <;> push_cast <;> ring, Phi_sft]; exact h2 a

end

end UniquePolytopes.Product

#print axioms UniquePolytopes.Product.many_caps
#print axioms UniquePolytopes.Product.cap_sft
