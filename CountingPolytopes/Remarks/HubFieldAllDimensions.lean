/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.HubLeastField
public import Library.PaperForms.Pyramids

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

The least fields for all dimensions `d ≥ 4` and all numbers of vertices `N ≥ d + 17`

=== HAND PROOF
1. Let v be a projectively unique polytope whose least field is K. For L = K there is a polytope of its type with coordinates in K. It is projectively equivalent to v, so it is projectively unique and has the least field K
   (`good_of`). So we can take v with coordinates in K.
2. Let v be a d-polytope as in step 1. The pyramid over v with the apex (0, …, 0, 1) is projectively unique and has coordinates in K. So each L ⊇ K contains the coordinates of a polytope of its type (`good_pyr`).
3. Conversely let y be a (d+1)-polytope over L of the type of the pyramid (`base_over`). There is a linear bijection g of ℝ × ℝ^(d+1) that maps the vectors of the pyramid to positive multiples of the vectors (1, y_i). Let W be
   the image of the hyperplane of the base. It has dimension d + 1 and contains a vector with the first coordinate 1. So some unit vector e_j of ℝ^(d+1) is not in W; otherwise W is the whole space. So the projection that
   omits the coordinate j is injective on W. It maps the vectors (1, y_i) of the base to vectors (1, z_i) with z_i ∈ L^d. The composition is a linear bijection of ℝ × ℝ^d, so z is projectively equivalent to v. So K ⊆ L.
4. Take d - 4 pyramids over the 4-polytopes with N - (d - 4) ≥ 21 vertices: with 21 and 22 vertices from Proposition 9.9, with at least 23 vertices from `least_field_hub` (`good_dim`, `good_all`).

=== STATEMENTS AND FIDELITY
Reader verdicts. `least_fields`: STRONGER than part (c): it adds N = d + 17 and d + 18. The existence of the number u is `existsUnique_u` in the module LeastField.
The statements and their definitions were read alone and then compared with the text of the proposition. The paper prints this text as Proposition 9.11.
Source: Proposition 9.11, the least field of the polytopes `ℋ_n` of Section 8, part (c).
Printed text of part (c): "For each d ≥ 4 and each N ≥ d + 19 there is a projectively unique d-polytope with exactly N vertices whose least field is ℚ(ω)." Section 2 defines the least field, and `IsLeastField` writes this definition out.
* IsLeastField v K : for each subfield L of ℝ, some polytope of the same dimension that is combinatorially equivalent to v has all vertex coordinates in L if and only if K ⊆ L.
* least_fields : ℚ(u) has degree 10 and ℚ(ω) has degree 55. For each d ≥ 4: for N = d + 17 and N = d + 18 there is a projectively unique d-polytope with exactly N vertices and the least field ℚ(u); for each N ≥ d + 19 there
  is one with the least field ℚ(ω). The case N ≥ d + 19 is part (c); the case of ℚ(u) is Proposition 9.9 for d = 4 and is new for d > 4.
  Each number u with `IsU u` and w with `IsOmega w` is allowed; there is exactly one of each (`existsUnique_u`, `existsUnique_omega`).
-/

open Module PT4 PT4.HubN CountingPolytopes.PrintedTables CountingPolytopes.LeastField

namespace CountingPolytopes.HubField

/-! ## 1. The least field of a type, and pyramids -/

/-- `K` is the least field of the type of `v`: for each subfield `L` of `ℝ`, some polytope that is combinatorially equivalent to `v` has all vertex coordinates in `L` if and only if `K ⊆ L` -/
def IsLeastField {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (K : IntermediateField ℚ ℝ) : Prop :=
  ∀ L : Subfield ℝ, (∃ (κ : Type) (_ : Fintype κ) (y : κ → Fin d → ℝ), PU6.IsPolytope y ∧ PU6.CombEquiv v y ∧ ∀ i j, y i j ∈ L) ↔ K.toSubfield ≤ L

/-- `v` is a projectively unique polytope with coordinates in its least field `K` -/
def Good {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (K : IntermediateField ℚ ℝ) : Prop :=
  PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ (∀ i j, v i j ∈ K) ∧ IsLeastField v K

theorem least_congr {V W : Type} {d : ℕ} {v : V → Fin d → ℝ} {w : W → Fin d → ℝ} (c : PU6.CombEquiv v w) {K : IntermediateField ℚ ℝ} (h : IsLeastField v K) : IsLeastField w K := by
  intro L
  rw [← h L]
  constructor
  · rintro ⟨κ, i, y, h1, h2, h3⟩
    exact ⟨κ, i, y, h1, PT4.Cap.Cnt.ce_trans c h2, h3⟩
  · rintro ⟨κ, i, y, h1, h2, h3⟩
    exact ⟨κ, i, y, h1, PT4.Cap.Cnt.ce_trans (PT4.Cap.Cnt.ce_symm c) h2, h3⟩

/-- a projectively unique polytope with the least field `K` has an equivalent polytope over `K` -/
theorem good_of {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (hu : PU6.ProjectivelyUnique v) {K : IntermediateField ℚ ℝ} (h : IsLeastField v K) :
    ∃ (κ : Type) (_ : Fintype κ) (y : κ → Fin d → ℝ), Nonempty (V ≃ κ) ∧ Good y K := by
  obtain ⟨κ, i, y, h1, ⟨σ, h2⟩, h3⟩ := (h K.toSubfield).2 le_rfl
  exact ⟨κ, i, y, ⟨σ⟩, h1, PL.U3.proj_unique (hu κ y h1 σ h2) hu, h3, least_congr ⟨σ, h2⟩ h⟩

theorem good_rename {V W : Type} {d : ℕ} (e : W ≃ V) {v : V → Fin d → ℝ} {K : IntermediateField ℚ ℝ} (h : Good v K) : Good (v ∘ e) K := by
  have p : PU6.IsProjIso v (v ∘ e) e.symm := ⟨LinearEquiv.refl ℝ _, fun _ => 1, fun i => ⟨one_pos, by simp⟩⟩
  exact ⟨⟨by rw [e.surjective.range_comp]; exact h.1.1, h.1.2.comp_embedding e.toEmbedding⟩, PL.U3.proj_unique p h.2.1, fun i j => h.2.2.1 _ _,
    least_congr ⟨_, PL.U3.proj_combIso p⟩ h.2.2.2⟩

/-- the hyperplane of the base of the pyramid -/
noncomputable def baseMap (d : ℕ) : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ × (Fin (d + 1) → ℝ) where
  toFun p := (p.1, Fin.snoc (α := fun _ => ℝ) p.2 0)
  map_add' p q := by
    refine Prod.ext rfl (funext fun i => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' c p := by
    refine Prod.ext rfl (funext fun i => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem baseMap_inj (d : ℕ) : Function.Injective (baseMap d) := by
  rintro ⟨a, x⟩ ⟨b, y⟩ h
  have h1 : (baseMap d (a, x)).1 = (baseMap d (b, y)).1 := by rw [h]
  have h2 : (baseMap d (a, x)).2 = (baseMap d (b, y)).2 := by rw [h]
  refine Prod.ext h1 (funext fun j => ?_)
  have := congrFun h2 j.castSucc
  simpa [baseMap] using this

/-- the projection that omits the coordinate `j` -/
def drop {d : ℕ} (j : Fin (d + 1)) : (ℝ × (Fin (d + 1) → ℝ)) →ₗ[ℝ] ℝ × (Fin d → ℝ) where
  toFun p := (p.1, fun k => p.2 (j.succAbove k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The base of a pyramid over `L` is over `L`.** Let `v` be a projectively unique polytope. If a polytope of the type of the pyramid over `v` has all coordinates in `L`, then so has a polytope of the type of `v`. -/
theorem base_over {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} (hv : PU6.IsPolytope v) (hu : PU6.ProjectivelyUnique (PT4.G.pyr v)) {L : Subfield ℝ} {κ : Type} [Fintype κ]
    {y : κ → Fin (d + 1) → ℝ} (h1 : PU6.IsPolytope y) (h2 : PU6.CombEquiv (PT4.G.pyr v) y) (h3 : ∀ i j, y i j ∈ L) :
    ∃ (κ : Type) (_ : Fintype κ) (z : κ → Fin d → ℝ), PU6.IsPolytope z ∧ PU6.CombEquiv v z ∧ ∀ i j, z i j ∈ L := by
  obtain ⟨σ, h2⟩ := h2
  obtain ⟨g, k, hk⟩ := hu κ y h1 σ h2
  obtain ⟨i0⟩ : Nonempty V := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have := hv.1
    rw [Set.range_eq_empty, AffineSubspace.span_empty] at this
    exact bot_ne_top this
  let G : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ × (Fin (d + 1) → ℝ) := g.toLinearMap ∘ₗ baseMap d
  have Gi : Function.Injective G := g.injective.comp (baseMap_inj d)
  have Gv : ∀ i, G (1, v i) = k (some i) • (1, y (σ (some i))) := fun i => (hk (some i)).2
  -- a coordinate direction that is not in the hyperplane of the base
  obtain ⟨j, hj⟩ : ∃ j : Fin (d + 1), ((0, Pi.single j 1) : ℝ × (Fin (d + 1) → ℝ)) ∉ LinearMap.range G := by
    by_contra hn
    push Not at hn
    have all : ∀ u : Fin (d + 1) → ℝ, ((0, u) : ℝ × (Fin (d + 1) → ℝ)) ∈ LinearMap.range G := by
      intro u
      have : ((0, u) : ℝ × (Fin (d + 1) → ℝ)) = ∑ j, u j • ((0, Pi.single j 1) : ℝ × (Fin (d + 1) → ℝ)) := by
        refine Prod.ext (by simp [Prod.fst_sum]) (funext fun l => ?_)
        simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [this]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hn j)
    have top : LinearMap.range G = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨a, u⟩ -
      have m1 : ((1, y (σ (some i0))) : ℝ × (Fin (d + 1) → ℝ)) ∈ LinearMap.range G := by
        have := Submodule.smul_mem _ (k (some i0))⁻¹ (LinearMap.mem_range_self G (1, v i0))
        rwa [Gv, smul_smul, inv_mul_cancel₀ (hk _).1.ne', one_smul] at this
      have := Submodule.add_mem _ (Submodule.smul_mem _ a m1) (all (u - a • y (σ (some i0))))
      convert this using 1
      refine Prod.ext (by simp) (funext fun l => by simp)
    have := LinearMap.finrank_range_add_finrank_ker G
    rw [top, finrank_top] at this
    simp only [finrank_prod, finrank_self, finrank_fin_fun] at this
    omega
  let M0 := drop j ∘ₗ G
  have inj : Function.Injective M0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have a1 : (G p).1 = 0 := congrArg Prod.fst hp
    have a2 : ∀ l, (G p).2 (j.succAbove l) = 0 := fun l => congrFun (congrArg Prod.snd hp) l
    have e : G p = (G p).2 j • ((0, Pi.single j 1) : ℝ × (Fin (d + 1) → ℝ)) := by
      refine Prod.ext (by simp [a1]) (funext fun l => ?_)
      rcases Fin.eq_self_or_eq_succAbove j l with rfl | ⟨l, rfl⟩
      · simp
      · simp [a2]
    generalize (G p).2 j = t at e
    by_cases c : t = 0
    · rw [c, zero_smul] at e
      exact Gi (by rw [e, map_zero])
    · refine absurd ?_ hj
      have := Submodule.smul_mem _ t⁻¹ (LinearMap.mem_range_self G p)
      rwa [e, smul_smul, inv_mul_cancel₀ c, one_smul] at this
  let M := LinearMap.linearEquivOfInjective M0 inj rfl
  have w : PU6.IsProjIso v (fun i => fun l => y (σ (some i)) (j.succAbove l)) (Equiv.refl V) := by
    refine ⟨M, fun i => k (some i), fun i => ⟨(hk _).1, ?_⟩⟩
    show drop j (G (1, v i)) = _
    rw [Gv, map_smul]; rfl
  exact ⟨V, inferInstance, _, PT4.Face.proj_polytope hv w, ⟨_, PL.U3.proj_combIso w⟩, fun i l => h3 _ _⟩

/-- **The pyramid has the same least field.** -/
theorem good_pyr {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} {K : IntermediateField ℚ ℝ} (h : Good v K) : Good (PT4.G.pyr v) K := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have pyrA : PL.U1.IsPyramidOver v (PT4.G.pyr v) := by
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
  obtain ⟨g1, g2⟩ := PL.U1.lem_pyramid_a h1 h2 pyrA
  have g3 : ∀ i j, PT4.G.pyr v i j ∈ K := by
    intro i j
    rcases i with _ | k
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [PT4.G.pyr]
      · simp [PT4.G.pyr]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [PT4.G.pyr]
      · simpa [PT4.G.pyr] using h3 k j
  refine ⟨g1, g2, g3, fun L => ⟨?_, fun hL => ⟨_, inferInstance, _, g1, PT4.Cap.Cnt.ce_refl _, fun i j => hL (g3 i j)⟩⟩⟩
  rintro ⟨κ, _, y, y1, y2, y3⟩
  exact (h4 L).1 (base_over h1 g2 y1 y2 y3)

/-- iterated pyramids -/
theorem good_dim {K : IntermediateField ℚ ℝ} {M : ℕ} (h : ∃ v : Fin M → Fin 4 → ℝ, Good v K) (r : ℕ) : ∃ v : Fin (M + r) → Fin (4 + r) → ℝ, Good v K := by
  induction r with
  | zero => exact h
  | succ r ih =>
    obtain ⟨v, hv⟩ := ih
    exact ⟨_, good_rename (finSuccEquiv (M + r)) (good_pyr hv)⟩

/-- a polytope of dimension four with `M` vertices and the least field `K` gives one for each `d ≥ 4` -/
theorem good_all {K : IntermediateField ℚ ℝ} {V : Type} {v : V → Fin 4 → ℝ} (hu : PU6.ProjectivelyUnique v) (hK : IsLeastField v K) {d N : ℕ} (hd : 4 ≤ d) (hN : d ≤ N + 4)
    (e : Fin (N + 4 - d) ≃ V) : ∃ v : Fin N → Fin d → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ IsLeastField v K := by
  obtain ⟨κ, _, y, ⟨σ⟩, hy⟩ := good_of hu hK
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨z, hz⟩ := good_dim ⟨_, good_rename (e.trans σ) hy⟩ r
  have hz' := good_rename (finCongr (show N = N + 4 - (4 + r) + r by omega)) hz
  exact ⟨_, hz'.1, hz'.2.1, hz'.2.2.2⟩

/-! ## 2. All dimensions from four on -/

open IntermediateField in
/-- **The least fields for all `d ≥ 4` and all `N ≥ d + 17`.** Let `u` be the zero of the polynomial (9.5) in `(1, 5/4)` and `ω` the positive zero of `R55`. The fields `ℚ(u)` and `ℚ(ω)` have the degrees 10
and 55. For `N = d + 17` and `N = d + 18` there is a projectively unique `d`-polytope with exactly `N` vertices and with the least field `ℚ(u)`. For each `N ≥ d + 19` there is one with the least field `ℚ(ω)`. -/
theorem least_fields {u w : ℝ} (hu : IsU u) (hw : IsOmega w) : finrank ℚ ℚ⟮u⟯ = 10 ∧ finrank ℚ ℚ⟮w⟯ = 55 ∧ ∀ d, 4 ≤ d →
    (∀ N, N = d + 17 ∨ N = d + 18 → ∃ v : Fin N → Fin d → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ IsLeastField v ℚ⟮u⟯) ∧
    ∀ N, d + 19 ≤ N → ∃ v : Fin N → Fin d → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ IsLeastField v ℚ⟮w⟯ := by
  refine ⟨LeastField.degree hu, degree hw.2, fun d hd => ⟨?_, fun N hN => ?_⟩⟩
  · rintro N (rfl | rfl)
    · obtain ⟨⟨v, hv⟩, k⟩ := least_field_21 hu
      exact good_all (k v hv).1 (k v hv).2 hd (by omega) ((finCongr (by omega)).trans (Fin.equivSubtype (n := 21)))
    · obtain ⟨⟨v, hv⟩, k⟩ := least_field_22 hu
      exact good_all (k v hv).1 (k v hv).2 hd (by omega) ((finCongr (by omega)).trans (Fin.equivSubtype (n := 22)))
  · obtain ⟨n, hn⟩ : ∃ n, N + 4 - d = n + 17 := ⟨N + 4 - d - 17, by omega⟩
    have hn6 : 6 ≤ n := by omega
    obtain ⟨⟨v, hv⟩, k⟩ := least_field_hub hw hn6
    have card := (hub_table hn6).1
    have fV : Finite {v // Ok n v} := Nat.finite_of_card_ne_zero (by rw [card]; omega)
    exact good_all (k v hv).1 (k v hv).2 hd (by omega) (Finite.equivFinOfCardEq (card.trans hn.symm)).symm

end CountingPolytopes.HubField
