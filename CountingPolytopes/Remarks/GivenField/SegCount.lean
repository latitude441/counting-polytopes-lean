/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.GivenField.SegBox
public import CountingPolytopes.Remarks.GivenField.BoxPoly

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Many caps for one box, and the finite count

=== STATEMENTS
`many_caps`: the columns can be chosen in given finite sets near the points of the clusters so that each box has `S` different caps, for each `S` with `S (2m+3)^(m(2m+3)) ≤ q^(m(2m+3))`. `cap_sft`: the same caps in other rows. `box_count`: `S` caps for each of `M` boxes and `A` fixed vertices, the two ends of the segment and the two linking caps among them, give `J` pairwise inequivalent projectively unique polytopes with `A + M` vertices, if `J (A + M S)^(4(m+1)+2) ≤ S^M`. Such a polytope has a realization over `L` if and only if `L` contains the columns.

=== HAND PROOF
`many_caps`: use `generic_columns` with three functions `z`, `z ^ 2` and the sign at the places without a free column. The form at the centres of the clusters is the sphere plus `1/2 - s/2`, where `s` is the sign: it is `-1` at the centre with the sign `+` and `0` at the centre with the sign `-`. Then `few_choices` bounds the number of tuples with one cap. `box_count`: use `count_core'` of `Remarks/OneLeastField.lean`, the counting step of Theorem 1.1 that keeps the names of the vertices, with `hpoly`, `hpu` and `frame`. The form of the centre cell of a box is `-1` at the caps of the box and not negative at all other vertices. The field: `cols_in` and `chart_L`.

=== FIDELITY
A step of the proof of `odd_dimensions` in `OddFieldCount.lean`, which is Theorem 6.2 of the paper for odd `d`. The printed proof takes the same way; nobody has compared this module with it line by line. No published result is assumed.
-/

open Module

namespace UniquePolytopes.Seg

open PT4.Red PT4.Arith PT4.PapLay UniquePolytopes.Generic Matrix
open UniquePolytopes.Product (Sp Phi Phi_apply PhiC Fx x0 Bx BoxN BoxD cv sh zz rwz cl pr_surj)
open CountingPolytopes.OneLeast (over_of Named count_core')
open PT4.Cls (Part)

section
variable {m R K q : ℕ} {c : Fin K → ℝ} {ρ : ℝ} {z0 : ℕ} {t : Col m q (Fin K × Fin 3) → ℝ}

/-- the vector of the form `w · + e` -/
def yq (e : ℝ) (w : Generic.Pl m 3 → ℝ) : Sq m := (fun j => match j with
  | none => e
  | some (.inl p) => w (.inl p)
  | some (.inr k) => w (.inr k.castSucc), w (.inr 2))

theorem Phi_yq (e : ℝ) (w : Generic.Pl m 3 → ℝ) (x : Fin m → ℝ) (z σ : ℝ) : Phi x z (yq e w).1 + σ * (yq e w).2 = w ⬝ᵥ rowv x ![z, z ^ 2, σ] + e := by
  rw [Phi_apply]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, rowv, Sum.elim_inl, Sum.elim_inr, yq]
  simp
  ring

/-- the coordinates of `yq` -/
theorem yq_eq {e e' : ℝ} {w w' : Generic.Pl m 3 → ℝ} (h : yq e w = yq e' w') : e = e' ∧ w = w' := by
  have h1 := congrArg Prod.fst h
  refine ⟨congrFun h1 none, funext fun p => ?_⟩
  rcases p with p | k
  · exact congrFun h1 (some (.inl p))
  · fin_cases k
    exacts [congrFun h1 (some (.inr 0)), congrFun h1 (some (.inr 1)), congrArg Prod.snd h]

/-- the form at the centres of the clusters -/
noncomputable def s0 (c : Fin K → ℝ) (ρ : ℝ) (z0 : ℕ) (b : Bx m R K) : Sq m := (Product.sph (fun i => c (b.2 i)) ρ ((z0 + 4 * b.1 + 1 : ℕ) : ℝ) + (1 / 2 : ℝ) • one m, -(1 / 2))

theorem s0_cs (hρ : ρ ≠ 0) (b : Bx m R K) : cs c z0 b (s0 c ρ z0 b) = -1 := by
  rw [cs_apply]
  simp only [s0, cv, map_add, map_smul, Phi_one, Product.Phi_sph _ _ hρ]
  simp

/-- it is zero at the designated cells -/
theorem s0_zero (hρ : ρ ≠ 0) (b : Bx m R K) (a : Generic.Pl m 3) :
    Phi (fun i => cl c ρ (zs b a i)) (rws z0 b a) (s0 c ρ z0 b).1 + sg (sgn a) * (s0 c ρ z0 b).2 = 0 := by
  have e : Phi (fun i => cl c ρ (zs b a i)) (rws z0 b a) (s0 c ρ z0 b).1 = Phi (fun i => cl c ρ (zs b a i)) (rws z0 b a) (Product.sph (fun i => c (b.2 i)) ρ ((z0 + 4 * b.1 + 1 : ℕ) : ℝ)) + 1 / 2 := by
    simp only [s0, map_add, map_smul, Phi_one, smul_eq_mul, mul_one]
  have e2 : (s0 c ρ z0 b).2 = -(1 / 2) := rfl
  rw [e, e2]
  have go : ∀ a' : Generic.Pl m 2, Phi (fun i => cl c ρ (zz b a' i)) (rwz z0 b a') (Product.sph (fun i => c (b.2 i)) ρ ((z0 + 4 * b.1 + 1 : ℕ) : ℝ)) + 1 / 2 + 1 * -(1 / 2) = 0 := fun a' => by
    rw [Product.sph_zero hρ b a']; norm_num
  rcases a with a | s
  · exact go (.inl a)
  · fin_cases s
    · exact go (.inr 0)
    · exact go (.inr 1)
    · have e3 : Phi (fun i => cl c ρ (zs b (.inr 2) i)) (rws z0 b (.inr 2)) (Product.sph (fun i => c (b.2 i)) ρ ((z0 + 4 * b.1 + 1 : ℕ) : ℝ)) = -1 := by
        rw [Product.Phi_sph _ _ hρ]
        simp [zs, cl, sh, rws]
      show Phi (fun i => cl c ρ (zs b (.inr 2) i)) (rws z0 b (.inr 2)) (Product.sph (fun i => c (b.2 i)) ρ ((z0 + 4 * b.1 + 1 : ℕ) : ℝ)) + 1 / 2 + (-1) * -(1 / 2) = 0
      rw [e3]; norm_num

/-- the functions of the row and the sign of a designated cell -/
def gg (z0 : ℕ) (b : Bx m R K) (a : Generic.Pl m 3) : Fin 3 → ℝ := ![(rws z0 b a : ℝ), (rws z0 b a : ℝ) ^ 2, sg (sgn a)]

/-- the functions of all rows of the boxes and the two signs -/
def gh (z0 : ℕ) (h : (Fin R × Fin 3) × Bool) : Fin 3 → ℝ := ![((z0 + 4 * h.1.1 + h.1.2 : ℕ) : ℝ), ((z0 + 4 * h.1.1 + h.1.2 : ℕ) : ℝ) ^ 2, sg h.2]

variable (m R K q) in
/-- the number of points for each column that is sufficient for the genericity -/
def thr : ℕ := (Fintype.card (Bx m R K) * (q ^ m) ^ (2 * m + 3) * ((Fintype.card (Fin K × Fin 3) * q) ^ m * Fintype.card ((Fin R × Fin 3) × Bool) + 1)) * (2 * (2 * m + 3 + 1))

/-- **Many caps for each box.** The columns can be chosen in given finite sets near the points of the clusters so that each box has `S` caps. -/
theorem many_caps (hρ : 0 < ρ) (hz : 1 ≤ z0) (A : Col m q (Fin K × Fin 3) → Finset ℝ) (hA : ∀ i z n, ∀ x ∈ A (i, z, n), |x - cl c ρ z| ≤ 1 / (48 * (m + 1) ^ 2) * ρ) (hS : ∀ x, thr m R K q < (A x).card) :
    ∃ t : Col m q (Fin K × Fin 3) → ℝ, (∀ x, t x ∈ A x) ∧ BoxN m K q c ρ t ∧ ∀ (b : Bx m R K) (S : ℕ), S * (2 * m + 3) ^ (m * (2 * m + 3)) ≤ (q ^ m) ^ (2 * m + 3) →
      ∃ ζ : Fin S → Sq m, Function.Injective ζ ∧ ∀ a, Cap c z0 t b (ζ a) := by
  classical
  obtain ⟨s1, hs1⟩ : ∃ s1 : Bx m R K → Sq m, s1 = s0 c ρ z0 := ⟨_, rfl⟩
  have sz : ∀ b a, Phi (fun i => cl c ρ (zs b a i)) (rws z0 b a) (s1 b).1 + sg (sgn a) * (s1 b).2 = 0 := fun b a => by rw [hs1]; exact s0_zero hρ.ne' b a
  have cs1 : ∀ b, cs c z0 b (s1 b) = -1 := fun b => by rw [hs1]; exact s0_cs hρ.ne' b
  have n0 : ∀ b, 0 < (s1 b).1 none := by
    intro b
    rw [hs1]
    show 0 < (∑ i, (c (b.2 i) / ρ) ^ 2 + ((z0 + 4 * b.1 + 1 : ℕ) : ℝ) ^ 2 - 1) + (1 / 2 : ℝ) * one m none
    have h1 : 0 ≤ ∑ i, (c (b.2 i) / ρ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h2 : (2 : ℝ) ≤ ((z0 + 4 * b.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ z0 + 4 * (b.1 : ℕ) + 1)
    have h3 : one m none = 1 := by simp [one]
    rw [h3]; nlinarith
  have sq1 : ∀ b i, (s1 b).1 (some (.inl (i, 1))) ≠ 0 := by
    intro b i
    rw [hs1]
    show (if (1 : Fin 2) = 0 then _ else 1 / ρ ^ 2) + (1 / 2 : ℝ) * one m (some (.inl (i, 1))) ≠ 0
    simp [one, hρ.ne']
  let co : Sq m → Generic.Pl m 3 → ℝ := fun y p => match p with
    | .inl p => y.1 (some (.inl p))
    | .inr k => if k = 0 then y.1 (some (.inr 0)) else if k = 1 then y.1 (some (.inr 1)) else y.2
  have yco : ∀ y : Sq m, yq (y.1 none) (co y) = y := by
    intro y
    refine Prod.ext (funext fun j => ?_) rfl
    rcases j with _ | p | k
    · rfl
    · rfl
    · fin_cases k <;> rfl
  let w0 : Bx m R K → Generic.Pl m 3 → ℝ := fun b => co ((-((s1 b).1 none)⁻¹) • s1 b)
  have yw : ∀ b, yq (-1) (w0 b) = (-((s1 b).1 none)⁻¹) • s1 b := by
    intro b
    have := yco ((-((s1 b).1 none)⁻¹) • s1 b)
    rwa [show ((-((s1 b).1 none)⁻¹) • s1 b).1 none = -1 by show -((s1 b).1 none)⁻¹ * (s1 b).1 none = -1; rw [neg_mul, inv_mul_cancel₀ (n0 b).ne']] at this
  -- the columns of the sphere
  have N0 : BoxN m K 1 c ρ (fun x => cl c ρ x.2.1) := ⟨hρ, fun i k j n => by
    show |cl c ρ (k, j) - _| ≤ _
    simp only [cl, sub_self, abs_zero]; positivity⟩
  obtain ⟨t, ht, gen⟩ := generic_columns (n := q) (zs (m := m) (R := R) (K := K)) (gg z0) (gh z0) (cl c ρ) w0
    (fun b a => by
      have e := Phi_yq (-1) (w0 b) (fun i => cl c ρ (zs b a i)) (rws z0 b a) (sg (sgn a))
      rw [yw] at e
      have e2 : Phi (fun i => cl c ρ (zs b a i)) (rws z0 b a) ((-((s1 b).1 none)⁻¹) • s1 b).1 + sg (sgn a) * ((-((s1 b).1 none)⁻¹) • s1 b).2 = 0 := by
        show Phi (fun i => cl c ρ (zs b a i)) (rws z0 b a) ((-((s1 b).1 none)⁻¹) • (s1 b).1) + sg (sgn a) * ((-((s1 b).1 none)⁻¹) * (s1 b).2) = 0
        rw [map_smul, smul_eq_mul]
        linear_combination (-((s1 b).1 none)⁻¹) * sz b a
      rw [e2] at e
      show w0 b ⬝ᵥ rowv (fun i => cl c ρ (zs b a i)) ![(rws z0 b a : ℝ), (rws z0 b a : ℝ) ^ 2, sg (sgn a)] = 1
      linarith)
    (fun b i => mul_ne_zero (neg_ne_zero.2 (inv_ne_zero (n0 b).ne')) (sq1 b i))
    (fun b v hv => by
      have z1 : ∀ a, Phi (fun i => cl c ρ (zs b a i)) (rws z0 b a) (yq 0 v).1 + sg (sgn a) * (yq 0 v).2 = 0 := fun a => by
        rw [Phi_yq, add_zero]; exact hv a
      have e := zero N0 (z0 := z0) (b := b) (f := fun _ _ => 0) (y := yq 0 v + cs c z0 b (yq 0 v) • s1 b) (fun a => by
          show Phi (fun i => cl c ρ (zs b a i)) _ ((yq 0 v).1 + cs c z0 b (yq 0 v) • (s1 b).1) + sg (sgn a) * ((yq 0 v).2 + cs c z0 b (yq 0 v) * (s1 b).2) = 0
          rw [map_add, map_smul, smul_eq_mul]
          linear_combination z1 a + cs c z0 b (yq 0 v) * sz b a)
        (by rw [map_add, map_smul, cs1, smul_eq_mul]; ring)
      have e0 := congrFun (congrArg Prod.fst e) none
      have l0 : cs c z0 b (yq 0 v) = 0 := by
        have : (0 : ℝ) + cs c z0 b (yq 0 v) * (s1 b).1 none = 0 := e0
        rw [zero_add] at this
        exact (mul_eq_zero.1 this).resolve_right (n0 b).ne'
      rw [l0, zero_smul, add_zero] at e
      have z : (0 : Sq m) = yq 0 0 := by
        refine Prod.ext (funext fun j => ?_) rfl
        rcases j with _ | p | k <;> rfl
      exact (yq_eq (e.trans z)).2)
    A hS
  have N : BoxN m K q c ρ t := ⟨hρ, fun i k j n => hA i (k, j) n _ (ht _)⟩
  refine ⟨t, ht, N, fun b S hSq => ?_⟩
  choose w hw using fun f => (gen b f).1.exists
  have D1 : ∀ f, Dz z0 t b f (yq (-1) (w f)) := fun f a => by
    rw [Phi_yq]
    have := hw f a
    show w f ⬝ᵥ rowv (t ∘ cel zs b f a) (gg z0 b a) + -1 = 0
    rw [this]; ring
  have v0 : ∀ f, cs c z0 b (yq (-1) (w f)) ≠ 0 := fun f h => by
    have := congrFun (congrArg Prod.fst (zero N (D1 f) h)) none
    have : (-1 : ℝ) = 0 := this
    norm_num at this
  let F : (Generic.Pl m 3 → Fin m → Fin q) → Sq m := fun f => (-(cs c z0 b (yq (-1) (w f)))⁻¹) • yq (-1) (w f)
  have FC : ∀ f, Cap c z0 t b (F f) := fun f => ⟨by rw [map_smul, smul_eq_mul, neg_mul, inv_mul_cancel₀ (v0 f)], f, fun a => by
    show Phi _ _ ((-(cs c z0 b (yq (-1) (w f)))⁻¹) • (yq (-1) (w f)).1) + sg (sgn a) * ((-(cs c z0 b (yq (-1) (w f)))⁻¹) * (yq (-1) (w f)).2) = 0
    rw [map_smul, smul_eq_mul]
    linear_combination (-(cs c z0 b (yq (-1) (w f)))⁻¹) * D1 f a⟩
  have Fw : ∀ f f', F f = F f' → w f = w f' := by
    intro f f' h
    have h1 : -(cs c z0 b (yq (-1) (w f)))⁻¹ * (-1) = -(cs c z0 b (yq (-1) (w f')))⁻¹ * (-1) := congrFun (congrArg Prod.fst h) none
    have h2 : -(cs c z0 b (yq (-1) (w f)))⁻¹ = -(cs c z0 b (yq (-1) (w f')))⁻¹ := by linarith
    have h3 : (-(cs c z0 b (yq (-1) (w f)))⁻¹) • yq (-1) (w f) = (-(cs c z0 b (yq (-1) (w f')))⁻¹) • yq (-1) (w f') := h
    rw [h2] at h3
    exact (yq_eq (smul_right_injective _ (neg_ne_zero.2 (inv_ne_zero (v0 f'))) h3)).2
  have fib : ∀ y ∈ Finset.univ.image F, (Finset.univ.filter fun f => F f = y).card ≤ (2 * m + 3) ^ (m * (2 * m + 3)) := by
    intro y hy
    obtain ⟨f0, -, rfl⟩ := Finset.mem_image.1 hy
    refine le_trans ?_ (few_choices (z := zs) (g := gg z0) (gq := gh z0) (t := t) (b := b) (fun a => ?_) (fun f => (gen b f).2) (w f0))
    · rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      refine Nat.card_le_card_of_injective (fun f => ⟨f.1, fun a => ?_⟩) fun f f' h => Subtype.ext (by simpa using h)
      rw [← Fw f.1 f0 f.2]; exact hw f.1 a
    · rcases a with a | s
      · exact ⟨((b.1, 1), true), rfl⟩
      · fin_cases s
        exacts [⟨((b.1, 0), true), rfl⟩, ⟨((b.1, 2), true), rfl⟩, ⟨((b.1, 1), false), rfl⟩]
  have cnt := Finset.card_le_mul_card_image Finset.univ _ fib
  have ct : (Finset.univ : Finset (Generic.Pl m 3 → Fin m → Fin q)).card = (q ^ m) ^ (2 * m + 3) := by
    rw [Finset.card_univ]; simp [mul_comm]
  rw [ct, mul_comm ((2 * m + 3) ^ (m * (2 * m + 3))) _] at cnt
  have cS : S ≤ (Finset.univ.image F).card := Nat.le_of_mul_le_mul_right (hSq.trans cnt) (by positivity)
  obtain ⟨I, hI⟩ : ∃ I : Finset (Sq m), I = Finset.univ.image F := ⟨_, rfl⟩
  rw [← hI] at cS
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := Fin S) (β := I) (by simpa using cS)
  refine ⟨fun a => (em a).1, fun a a' h => em.injective (Subtype.ext h), fun a => ?_⟩
  obtain ⟨f, -, hf⟩ := Finset.mem_image.1 (hI ▸ (em a).2 : (em a).1 ∈ Finset.univ.image F)
  show Cap c z0 t b (em a).1
  rw [← hf]; exact FC f

/-- the shift of the rows -/
def sft (s : ℝ) (y : Sq m) : Sq m := (Product.sft s y.1, y.2)

theorem sft_inj (s : ℝ) : Function.Injective (sft (m := m) s) := fun a b h =>
  Prod.ext (Product.sft_inj s (congrArg Prod.fst h)) (congrArg Prod.snd h : (sft s a).2 = (sft s b).2)

/-- the caps of the boxes in other rows -/
theorem cap_sft {b : Bx m R K} {y : Sq m} (h : Cap c z0 t b y) (s : ℕ) : Cap c (z0 + s) t b (sft s y) := by
  obtain ⟨h1, f, h2⟩ := h
  refine ⟨?_, f, fun a => ?_⟩
  · show Phi _ ((z0 + s + 4 * b.1 + 1 : ℕ) : ℝ) (Product.sft s y.1) + y.2 = -1
    rw [show ((z0 + s + 4 * b.1 + 1 : ℕ) : ℝ) = ((z0 + 4 * b.1 + 1 : ℕ) : ℝ) + s by push_cast; ring, Product.Phi_sft]; exact h1
  · show Phi _ _ (Product.sft s y.1) + sg (sgn a) * y.2 = 0
    rw [show ((rws (z0 + s) b a : ℕ) : ℝ) = (rws z0 b a : ℕ) + s by rcases a with a | a <;> simp only [rws] <;> push_cast <;> ring, Product.Phi_sft]; exact h2 a

/-! ## The finite count -/

variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset PT4.Arith.Ell} {T zf : ℕ}

/-- **The finite count.** `S` caps for each of `M` boxes give many types; the least field of each is generated by the columns. -/
theorem box_count [Fintype (Fs N1 M1 Y C₁ m ⊕ Bool)] (hs : System N1 M1 Y C₁) (hm : 0 < m) (D : SegD m R K q N1 M1 Y C₁ c ρ z0 t T zf) {S M J A : ℕ} (hA : Fintype.card (Fs N1 M1 Y C₁ m ⊕ Bool) = A) (hS : 0 < S)
    (ζ : Bx m R K → Fin S → Sq m) (inj : ∀ b, Function.Injective (ζ b)) (cap : ∀ b a, Cap c z0 t b (ζ b a)) (β : Fin M → Bx m R K) (hβ : Function.Injective β)
    (hJ : J * (A + M * S) ^ (4 * (m + 1) + 2) ≤ S ^ M) :
    ∃ v : Fin J → Fin (A + M) → Fin (2 * m + 3) → ℝ, (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ ∀ y ∈ Y, y ∈ L) ∧
      ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t') := by
  classical
  obtain ⟨w, pt, hw⟩ := D.phantom hs
  have adm := fun f : Fin M → Fin S => D.adm hs hw β hβ (fun i => ζ (β i) (f i)) fun i => cap _ _
  let x1 : Fs N1 M1 Y C₁ m ⊕ Bool → Sq m := Sum.elim y0 (lk m T z0 R)
  let as : (Fs N1 M1 Y C₁ m ⊕ Bool) ⊕ Fin M ≃ Fs N1 M1 Y C₁ m ⊕ (Bool ⊕ Fin M) := Equiv.sumAssoc _ _ _
  have asX : ∀ f : Fin M → Fin S, (Sum.elim x1 fun i => ζ (β i) (f i)) = XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) (WW T z0 R fun i => ζ (β i) (f i)) ∘ as := by
    intro f; funext a
    rcases a with (a | s) | i <;> rfl
  -- the centre cell of a box
  have cen : ∀ (f : Fin M → Fin S) (i : Fin M), ∀ a, a ≠ .inr (.inr i) → 0 ≤ cs c z0 (β i) (XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) (WW T z0 R fun i => ζ (β i) (f i)) a) := by
    intro f i a ha
    have rr := D.rows
    have := (β i).1.2
    obtain ⟨s, r, e⟩ := cell_of hs (x := fun j => c ((β i).2 j)) (fun j => .inl (D.cY _)) (r := z0 + 4 * (β i).1 + 1) (by simp only [mm]; omega)
    have e' : ∀ y, Ps N1 Y s r true y = cs c z0 (β i) y := fun y => by rw [Ps_apply, e, sg_true, one_mul]; rfl
    have ng : Ps N1 Y s r true (WW T z0 R (fun i => ζ (β i) (f i)) (.inr i)) ≤ 0 := by
      rw [e']; show cs c z0 (β i) (ζ (β i) (f i)) ≤ 0
      rw [(cap _ _).1]; norm_num
    obtain ⟨o1, -, o3⟩ := (adm f).box (.inr i) s r true ng
    rw [← e']
    rcases a with (a | s') | b
    · obtain ⟨l, u, rfl⟩ := pr_surj hm a
      exact (fix_val' hs o1 true l u).1
    · show 0 ≤ Ps N1 Y s r true (y0 (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) (.inr s'))
      rw [Ps_end]; split_ifs <;> norm_num
    · exact (o3 b fun h => ha (by rw [h])).le
  have A0 : 0 < A := by
    rw [← hA]; exact Fintype.card_pos_iff.2 ⟨.inr true⟩
  obtain ⟨v, h1, h2, h3⟩ := count_core' (d := 2 * m + 3) (Fm := ((Fin m ⊕ Unit) × Fin 4) ⊕ Bool) (finrank_Sq m) x1 M S J A hA A0 (fun i => ζ (β i)) (fun i => inj _)
    (fun i => cs c z0 (β i)) (fun i a => (cap _ _).1)
    (fun i j a hj => cen (fun _ => a) i (.inr (.inr j)) (by simpa using hj))
    (fun i j => by
      have := cen (fun _ => ⟨0, hS⟩) i (as (.inl j)) (by rcases j with j | j <;> simp [as])
      rcases j with j | j <;> exact this)
    (fun f => by
      rw [asX f]
      exact ⟨PU6.HPoly_equiv _ as (hpoly hs hm pt (adm f)), PU6.HPU_equiv _ as (hpu hs hm pt (adm f) (D.link hs _))⟩)
    (fun u => .inl (frs N1 M1 Y C₁ m u))
    (fun G1 G2 hG C hC h => frame hs hm G1 G2 hG C hC h) (by
      have : Fintype.card (((Fin m ⊕ Unit) × Fin 4) ⊕ Bool) = 4 * (m + 1) + 2 := by simp; ring
      rw [this]; exact hJ)
  refine ⟨v, fun u => ⟨(h1 u).1, (h1 u).2, fun L => ⟨?_, fun hL => ?_⟩⟩, h2⟩
  · rintro ⟨κ, _, w, w1, ⟨σ, w2⟩, w3⟩
    obtain ⟨f, e, Θ, s, hs1⟩ := h3 u
    obtain ⟨g, k, hg⟩ := (h1 u).2 κ w w1 σ w2
    refine cols_in hs hm ((Θ.trans g).toLinearMap) (Θ.trans g).injective L (fun a => (s (e.symm (.inl (.inl a))) * k (e.symm (.inl (.inl a))))⁻¹) (fun a => inv_pos.2 (mul_pos (hs1 _).1 (hg _).1)) fun a => ?_
    have a1 := (hs1 (e.symm (.inl (.inl a)))).2
    rw [Equiv.apply_symm_apply] at a1
    have a2 : (Θ.trans g).toLinearMap (y0 a) = (s (e.symm (.inl (.inl a))) * k (e.symm (.inl (.inl a)))) • ((1, w (σ (e.symm (.inl (.inl a))))) : ℝ × (Fin (2 * m + 3) → ℝ)) := by
      show g (Θ (y0 a)) = _
      have a3 : Θ (y0 a) = s (e.symm (.inl (.inl a))) • (1, v u (e.symm (.inl (.inl a)))) := a1
      rw [a3, map_smul, (hg _).2, smul_smul]
    rw [a2, smul_smul, inv_mul_cancel₀ (mul_pos (hs1 _).1 (hg _).1).ne', one_smul]
    exact ⟨L.one_mem, fun j => w3 _ _⟩
  · obtain ⟨f, e, Θ, s, hs1⟩ := h3 u
    obtain ⟨Φ, s', hΦ⟩ := chart_L hs hm pt (adm f) L hL (by
      rintro (b | b)
      exacts [lk_L L T b, D.cap_L L hL (cap _ _)]) rfl
    obtain ⟨y, y1, y2⟩ := over_of (v := v u) Θ Φ (fun r => s' (as (e r)) • XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) (WW T z0 R fun i => ζ (β i) (f i)) (as (e r))) (fun r => s' (as (e r)) * s r)
      (fun r => ⟨mul_pos (hΦ _).1 (hs1 r).1, by
        have := (hs1 r).2
        rw [show (Sum.elim x1 fun i => ζ (β i) (f i)) (e r) = XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) (WW T z0 R fun i => ζ (β i) (f i)) (as (e r)) from congrFun (asX f) _] at this
        rw [map_smul, mul_smul]; exact congrArg _ this⟩) L (fun r => (hΦ (as (e r))).2)
    exact ⟨_, inferInstance, y, PT4.Face.proj_polytope (h1 u).1 y2, ⟨Equiv.refl _, PL.U3.proj_combIso y2⟩, y1⟩

end

end UniquePolytopes.Seg

#print axioms UniquePolytopes.Seg.many_caps
#print axioms UniquePolytopes.Seg.cap_sft
#print axioms UniquePolytopes.Seg.box_count
