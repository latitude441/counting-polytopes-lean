/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.HubFieldAllDimensions
public import Library.CompanionPaper.FieldCountFour

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Many types with one given least field, in each dimension `d ≥ 4`

=== HAND PROOF
Let `r = d - 4`. We can suppose that `ε ≤ 1`.
1. Proposition 11.6 of the companion paper (`UniquePolytopes.Strength.field_count_four`), with `ε/2` in the place of `ε`, gives for all large `M` at least `M^((4 - ε/2) M)` pairwise
   inequivalent projectively unique 4-polytopes with exactly `M` vertices and with the least field `F`. Each type has a polytope with all coordinates in `F`, and it is projectively unique (`good_of`).
2. The pyramid over a projectively unique polytope with coordinates in its least field `F` has the same three properties (`good_pyr`). If the pyramids over `P` and `P'` are combinatorially equivalent, then so are `P` and `P'`
   (`PL.U1.lem_pyramid_b`). So `r` pyramids in succession give the same number of pairwise inequivalent types of dimension `d` with `M + r` vertices (`family_step`, `family_dim`).
3. Take `M = N - r`. For `N ≥ 2r`, `N ≥ 16 r/ε` and `log N ≥ 16/ε` we have `log (N - r) ≥ log N - 1`, and so
   `(4 - ε/2)(N - r) log (N - r) - (4 - ε) N log N ≥ (ε/2) N log N - 4N - 4r log N ≥ 0` (`base_bound`).
4. The least field is `ℚ`, the smallest subfield of `ℝ`, if and only if some polytope of the type has rational coordinates (`rational_types`).

=== STATEMENTS AND FIDELITY
Printed text: "Let d ≥ 4, let F ⊂ ℝ be a number field and let ε > 0. For all sufficiently large N there are at least N^((4-ε)N) combinatorial types of projectively unique d-polytopes with exactly N vertices and with the least field F.
For F = ℚ each of these types has a realization with rational coordinates."
* `types_with_field` : the first sentence. A number field in `ℝ` is a subfield `F` of `ℝ` of finite degree over `ℚ`. The types are given as a list of `k ≥ N^((4-ε)N)` polytopes with the vertex set `Fin N`, no two of them combinatorially
  equivalent. The least field is written out as in Section 2: for each subfield `L` of `ℝ`, some polytope that is combinatorially equivalent to `v t` has all vertex coordinates in `L` if and only if `F ⊆ L`.
  `N0` depends on `d`, `F` and `ε`. No difference from the text.
* `rational_types` : the second sentence, as a count: at least `N^((4-ε)N)` types with a polytope whose coordinates are rational numbers.
No published result is assumed.
Reader. A separate AI reader compared each Lean statement, without its proof, with the printed text; SAME, STRONGER, WEAKER are the words of the result. `types_with_field`, `rational_types`: SAME.
-/

open Module CountingPolytopes.HubField

namespace CountingPolytopes.FieldTypes

/-- `k` polytopes of dimension `d` with `M` vertices, projectively unique, with coordinates in their least field `K`, and pairwise not combinatorially equivalent -/
def Family (k M d : ℕ) (K : IntermediateField ℚ ℝ) : Prop :=
  ∃ v : Fin k → Fin M → Fin d → ℝ, (∀ t, Good (v t) K) ∧ ∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')

/-- new names of the vertices give an equivalent configuration -/
theorem ce_rename {V W : Type} {d : ℕ} (e : W ≃ V) (v : V → Fin d → ℝ) : PU6.CombEquiv v (v ∘ e) :=
  ⟨_, PL.U3.proj_combIso (show PU6.IsProjIso v (v ∘ e) e.symm from ⟨LinearEquiv.refl ℝ _, fun _ => 1, fun i => ⟨one_pos, by simp⟩⟩)⟩

/-- the pyramid with the apex `(0, …, 0, 1)` is a pyramid -/
theorem pyr_over {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : PL.U1.IsPyramidOver v (PT4.G.pyr v) := by
  let A : (Fin d → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    { toFun := fun x => Fin.snoc (α := fun _ => ℝ) x 0
      map_add' := fun x y => by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c x => by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }
  refine ⟨A.toAffineMap, fun x y h => ?_, fun i => rfl, ?_⟩
  · funext j
    have := congrFun h j.castSucc
    simpa [A] using this
  · rintro ⟨x, h⟩
    have := congrFun h (Fin.last d)
    simp [A, PT4.G.pyr] at this

/-- one pyramid -/
theorem family_step {k M d : ℕ} {K : IntermediateField ℚ ℝ} (h : Family k M d K) : Family k (M + 1) (d + 1) K := by
  obtain ⟨v, h1, h2⟩ := h
  refine ⟨fun t => PT4.G.pyr (v t) ∘ finSuccEquiv M, fun t => good_rename _ (good_pyr (h1 t)), fun t t' ne c => h2 t t' ne ?_⟩
  exact PL.U1.lem_pyramid_b (pyr_over _) (pyr_over _)
    (PT4.Cap.Cnt.ce_trans (ce_rename _ _) (PT4.Cap.Cnt.ce_trans c (PT4.Cap.Cnt.ce_symm (ce_rename _ _))))

/-- `r` pyramids in succession -/
theorem family_dim {k M d : ℕ} {K : IntermediateField ℚ ℝ} (h : Family k M d K) (r : ℕ) : Family k (M + r) (d + r) K := by
  induction r with
  | zero => exact h
  | succ r ih => exact family_step ih

/-- the bound for `N - r` vertices with the exponent `4 - δ/2` gives the bound for `N` vertices with the exponent `4 - δ` -/
theorem base_bound (r : ℕ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) : ∃ N0 : ℕ, ∀ M : ℕ, N0 ≤ M + r → 1 ≤ M ∧
    ((M + r : ℕ) : ℝ) ^ ((4 - δ) * ((M + r : ℕ) : ℝ)) ≤ (M : ℝ) ^ ((4 - δ / 2) * M) := by
  obtain ⟨N1, hN1⟩ := exists_nat_ge (16 * r / δ)
  obtain ⟨N2, hN2⟩ := exists_nat_ge (Real.exp (16 / δ))
  refine ⟨max (2 * r + 2) (max N1 N2), fun M hM => ?_⟩
  have g0 : 2 * r + 2 ≤ M + r := le_trans (le_max_left _ _) hM
  have g1 : N1 ≤ M + r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have g2 : N2 ≤ M + r := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  refine ⟨by omega, ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((M + r : ℕ) : ℝ) := ⟨_, rfl⟩
  have e : (M : ℝ) = x - r := by rw [hx]; push_cast; ring
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have x2 : 2 * (r : ℝ) + 2 ≤ x := by rw [hx]; exact_mod_cast g0
  have x0 : 0 < x := by linarith
  have M0 : 0 < x - r := by linarith
  have a1 : 16 * r ≤ δ * x := by
    have : 16 * r / δ ≤ x := hN1.trans (by rw [hx]; exact_mod_cast g1)
    rw [div_le_iff₀ h0] at this; linarith
  have a2 : 16 ≤ δ * Real.log x := by
    have : Real.exp (16 / δ) ≤ x := hN2.trans (by rw [hx]; exact_mod_cast g2)
    have := (Real.le_log_iff_exp_le x0).2 this
    rw [div_le_iff₀ h0] at this; linarith
  have l0 : 0 < Real.log x := by
    by_contra h
    have := mul_nonneg h0.le (neg_nonneg.2 (not_lt.1 h))
    linarith
  have a3 : Real.log x - 1 ≤ Real.log (x - r) := by
    have h2 : Real.log (x / 2) ≤ Real.log (x - r) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_div x0.ne' two_ne_zero] at h2
    have := Real.log_two_lt_d9
    linarith
  rw [← hx, e, Real.rpow_def_of_pos x0, Real.rpow_def_of_pos M0]
  refine Real.exp_le_exp.2 ?_
  have b1 : (4 - δ / 2) * (x - r) * (Real.log x - 1) ≤ (4 - δ / 2) * (x - r) * Real.log (x - r) :=
    mul_le_mul_of_nonneg_left a3 (mul_nonneg (by linarith) M0.le)
  have b2 : 16 * r * Real.log x ≤ δ * x * Real.log x := mul_le_mul_of_nonneg_right a1 l0.le
  have b3 : 16 * x ≤ δ * Real.log x * x := mul_le_mul_of_nonneg_right a2 x0.le
  have b4 : 0 ≤ δ * (r * Real.log x) := by positivity
  have b5 : 0 ≤ δ * x := by positivity
  have b6 : 0 ≤ (4 - δ / 2) * r := mul_nonneg (by linarith) r0
  nlinarith

/-- **Many types with one given least field.** Let `d ≥ 4`, let `F ⊂ ℝ` be a number field and let `ε > 0`. For all sufficiently large `N` there are at least `N^((4-ε)N)` combinatorial types of projectively unique `d`-polytopes with exactly
`N` vertices and with the least field `F`.

HAND PROOF. Steps 1 to 3 at the head of the file: `d - 4` pyramids in succession over the 4-polytopes with `N - (d - 4)` vertices of Proposition 11.6 of the companion paper.

FIDELITY. No difference from the text; the last line of the statement of the properties is the definition of the least field in Section 2. -/
theorem types_with_field (d : ℕ) (hd : 4 ≤ d) (F : Subfield ℝ) (hF : FiniteDimensional ℚ F) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (k : ℕ) (v : Fin k → Fin N → Fin d → ℝ), (N : ℝ) ^ ((4 - ε) * N) ≤ k ∧
      (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t) ∧
        ∀ L : Subfield ℝ, (∃ (κ : Type) (_ : Fintype κ) (y : κ → Fin d → ℝ), PU6.IsPolytope y ∧ PU6.CombEquiv (v t) y ∧ ∀ i j, y i j ∈ L) ↔ F ≤ L) ∧
      ∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t') := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min ε 1 := ⟨_, rfl⟩
  have d0 : 0 < δ := by rw [hδ]; exact lt_min hε one_pos
  have d1 : δ ≤ 1 := by rw [hδ]; exact min_le_right _ _
  have dε : δ ≤ ε := by rw [hδ]; exact min_le_left _ _
  let K : IntermediateField ℚ ℝ := F.toIntermediateField fun q => by simp
  have hK : K.toSubfield = F := rfl
  obtain ⟨N1, h1⟩ := UniquePolytopes.Strength.field_count_four F hF (δ / 2) (by positivity)
  obtain ⟨N2, h2⟩ := base_bound r d0 d1
  refine ⟨max (N1 + r) N2, fun N hN => ?_⟩
  obtain ⟨hN1, hN2⟩ := max_le_iff.1 hN
  obtain ⟨M, rfl⟩ : ∃ M, N = M + r := ⟨N - r, by omega⟩
  obtain ⟨M1, est⟩ := h2 M hN2
  obtain ⟨k, V, _, v, hk, hv, ne⟩ := h1 M (by omega)
  have ex : ∀ t, ∃ y : Fin M → Fin 4 → ℝ, Good y K ∧ PU6.CombEquiv (v t) y := by
    intro t
    obtain ⟨p, u, c, fld⟩ := hv t
    have lf : IsLeastField (v t) K := fun L => fld L
    obtain ⟨κ, _, y, y1, y2, y3⟩ := (lf K.toSubfield).2 le_rfl
    obtain ⟨σ, hσ⟩ := y2
    have g : Good y K := ⟨y1, PL.U3.proj_unique (u κ y y1 σ hσ) u, y3, least_congr ⟨σ, hσ⟩ lf⟩
    let e : Fin M ≃ κ := ((finCongr c.symm).trans (Fintype.equivFin (V t)).symm).trans σ
    exact ⟨y ∘ e, good_rename e g, PT4.Cap.Cnt.ce_trans ⟨σ, hσ⟩ (ce_rename e y)⟩
  choose y y1 y2 using ex
  have base : Family k M 4 K := ⟨y, y1, fun t t' h c => ne t t' h (PT4.Cap.Cnt.ce_trans (y2 t) (PT4.Cap.Cnt.ce_trans c (PT4.Cap.Cnt.ce_symm (y2 t'))))⟩
  obtain ⟨w, w1, w2⟩ := family_dim base r
  refine ⟨k, w, le_trans (le_trans ?_ est) hk, fun t => ⟨(w1 t).1, (w1 t).2.1, fun L => (w1 t).2.2.2 L⟩, w2⟩
  have : (1 : ℝ) ≤ ((M + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M + r)
  exact Real.rpow_le_rpow_of_exponent_le this (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- **Many rational types.** Let `d ≥ 4` and `ε > 0`. For all sufficiently large `N` there are at least `N^((4-ε)N)` combinatorial types of projectively unique `d`-polytopes with exactly `N` vertices that have a realization with rational
coordinates.

HAND PROOF. Use `types_with_field` for `F = ℚ`, the smallest subfield of `ℝ`: some polytope of each type has all its coordinates in `ℚ`.

FIDELITY. The sentence on `F = ℚ`. The coordinates are elements `q i j` of `ℚ`. -/
theorem rational_types (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (k : ℕ) (v : Fin k → Fin N → Fin d → ℝ), (N : ℝ) ^ ((4 - ε) * N) ≤ k ∧
      (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t) ∧
        ∃ (κ : Type) (_ : Fintype κ) (q : κ → Fin d → ℚ), PU6.IsPolytope (fun i j => (q i j : ℝ)) ∧ PU6.CombEquiv (v t) (fun i j => (q i j : ℝ))) ∧
      ∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t') := by
  have mem : ∀ x : ℝ, x ∈ (⊥ : Subfield ℝ) → ∃ r : ℚ, (r : ℝ) = x := fun x hx => by
    have : (⊥ : Subfield ℝ) ≤ (Rat.castHom ℝ).fieldRange := bot_le
    exact this hx
  have fin : FiniteDimensional ℚ (⊥ : Subfield ℝ) := by
    let f : ℚ →ₗ[ℚ] (⊥ : Subfield ℝ) :=
      { toFun := fun r => (r : (⊥ : Subfield ℝ))
        map_add' := fun x y => by simp
        map_smul' := fun r x => by simp [Rat.smul_def] }
    refine Module.Finite.of_surjective f fun x => ?_
    obtain ⟨r, hr⟩ := mem x.1 x.2
    exact ⟨r, Subtype.ext (by simpa [f] using hr)⟩
  obtain ⟨N0, h⟩ := types_with_field d hd ⊥ fin ε hε
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨k, v, h1, h2, h3⟩ := h N hN
  refine ⟨k, v, h1, fun t => ?_, h3⟩
  obtain ⟨p, u, fld⟩ := h2 t
  obtain ⟨κ, _, y, y1, y2, y3⟩ := (fld ⊥).2 le_rfl
  choose q hq using fun i j => mem (y i j) (y3 i j)
  have e : (fun i j => (q i j : ℝ)) = y := funext fun i => funext fun j => hq i j
  exact ⟨p, u, κ, inferInstance, q, by rw [e]; exact y1, by rw [e]; exact y2⟩

end CountingPolytopes.FieldTypes
