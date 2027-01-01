/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.ShortPaper.NewVertexCount

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Example 2.1 of the short counting paper: the new polytope has 25 vertices and 143 facets
-/

namespace CountingPolytopes.ShortPaper.TwelveGons

open Module PT4.Cap PT4.Dim CountingPolytopes.ShortPaper.NewVertex

/-- the vector `cos 15° · (x, 1)` of a point `x` of `ℝ⁴ = ℝ² × ℝ²`. FIDELITY. A point is a vector with one more coordinate, up to a positive factor. -/
noncomputable def lift (x : Fin 4 → ℝ) : Sp 2 := (![![Real.cos (Real.pi / 12) * x 0, Real.cos (Real.pi / 12) * x 1], ![Real.cos (Real.pi / 12) * x 2, Real.cos (Real.pi / 12) * x 3]], Real.cos (Real.pi / 12))

/-- the old vertices in the printed position: the point of the plane `l` at the angle `30° j + 15°` and the distance `1 / cos 15°` from the centre. FIDELITY. These are the vertices of the regular 12-gon whose edges touch the unit circle at the angles `30° s`. -/
noncomputable def old (i : Fin 2 × ZMod 12) : Fin 4 → ℝ :=
  let u := Real.cos (Real.pi * (i.2.val : ℝ) / 6 + Real.pi / 12) / Real.cos (Real.pi / 12)
  let v := Real.sin (Real.pi * (i.2.val : ℝ) / 6 + Real.pi / 12) / Real.cos (Real.pi / 12)
  if i.1 = 0 then ![u, v, 0, 0] else ![0, 0, u, v]

/-- the points of the new polytope: the 24 old vertices and the new vertex `w'` -/
noncomputable def pts (w' : Fin 4 → ℝ) : Option (Fin 2 × ZMod 12) → Fin 4 → ℝ := fun i => i.elim w' old

theorem h0 : 0 < Real.cos (Real.pi / 12) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem th12 : th 12 = Real.pi / 6 := by unfold th; push_cast; ring

/-- HAND PROOF. Multiply the coordinates by `cos 15°`. FIDELITY. The vertices of `facets_sum` for `n = 12` are the printed vertices, in the printed position: no turn. -/
theorem lift_old (i : Fin 2 × ZMod 12) : lift (old i) = NewVertex.vx i := by
  obtain ⟨l, j⟩ := i
  have e : ang j + Real.pi / 12 = Real.pi * (j.val : ℝ) / 6 + Real.pi / 12 := by unfold ang; rw [th12]; ring
  have e2 : th 12 / 2 = Real.pi / 12 := by rw [th12]; ring
  have hh := h0.ne'
  simp only [NewVertex.vx, pv, e, e2]
  refine Prod.ext (funext fun i => funext fun r => ?_) rfl
  fin_cases l <;> fin_cases i <;> fin_cases r <;> simp [lift, old, mul_div_cancel₀, hh] <;> field_simp

theorem lift_pts (w' : Fin 4 → ℝ) (i) : lift (pts w' i) = ext (NewVertex.vx (n := 12)) (lift w') i := by
  rcases i with _ | i
  · rfl
  · exact lift_old i

/-- HAND PROOF. `TT c` is the height minus the two products with the vectors at the angles `30° c l`. FIDELITY. The form of the cell `c` in the library is the printed form `T_(t,r)`, `(t, r) = (c 0, c 1)`, up to the factor `cos 15°`. -/
theorem TT_lift (c : Ce 2 12) (x : Fin 4 → ℝ) : TT c (lift x) = Real.cos (Real.pi / 12) * T (c 0, c 1) x := by
  have e : ∀ j : ZMod 12, ang j = Real.pi * (j.val : ℝ) / 6 := fun j => by unfold ang; rw [th12]; ring
  have e0 : ((c 0).val : ℝ) = ((show Fin 12 from c 0 : ℕ) : ℝ) := rfl
  have e1 : ((c 1).val : ℝ) = ((show Fin 12 from c 1 : ℕ) : ℝ) := rfl
  rw [TT_apply, Fin.sum_univ_two, dt_apply, dt_apply, e, e]
  simp only [T, nor, a, lift, dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [e0, e1]
  ring

/-- the neighbours of a cell -/
def nbc (c : Ce 2 12) : Fin 4 → Ce 2 12 := ![![c 0 + 1, c 1], ![c 0 - 1, c 1], ![c 0, c 1 + 1], ![c 0, c 1 - 1]]

theorem adj_nbc (c c' : Ce 2 12) : Adj c c' ↔ ∃ k, c' = nbc c k := by
  constructor
  · rintro ⟨l, h, e⟩
    fin_cases l
    · have h1 : c' 1 = c 1 := h 1 (by decide)
      rcases e with e | e
      · exact ⟨0, funext fun i => by fin_cases i; exacts [e, h1]⟩
      · exact ⟨1, funext fun i => by fin_cases i; exacts [eq_sub_of_add_eq e.symm, h1]⟩
    · have h1 : c' 0 = c 0 := h 0 (by decide)
      rcases e with e | e
      · exact ⟨2, funext fun i => by fin_cases i; exacts [h1, e]⟩
      · exact ⟨3, funext fun i => by fin_cases i; exacts [h1, eq_sub_of_add_eq e.symm]⟩
  · rintro ⟨k, rfl⟩
    fin_cases k
    · exact ⟨0, fun i hi => by fin_cases i; exacts [absurd rfl hi, rfl], .inl rfl⟩
    · exact ⟨0, fun i hi => by fin_cases i; exacts [absurd rfl hi, rfl], .inr (sub_add_cancel _ _).symm⟩
    · exact ⟨1, fun i hi => by fin_cases i; exacts [rfl, absurd rfl hi], .inl rfl⟩
    · exact ⟨1, fun i hi => by fin_cases i; exacts [rfl, absurd rfl hi], .inr (sub_add_cancel _ _).symm⟩

/-- the negative cells, as a finite test -/
def Ng (c : Ce 2 12) : Prop := Neg (t2 (c 0, c 1))
instance (c : Ce 2 12) : Decidable (Ng c) := by unfold Ng; infer_instance

theorem count_pos : (Finset.univ.filter fun c : Ce 2 12 => ¬Ng c).card = 123 := by decide +kernel
theorem count_neg : (Finset.univ.filter fun c : Ce 2 12 => Ng c).card = 21 := by decide +kernel
theorem count_sides : ((Finset.univ.filter fun e : Ce 2 12 × Fin 4 => Ng e.1 ∧ ¬Ng (nbc e.1 e.2)).image fun e => (e.1, nbc e.1 e.2)).card = 20 := by decide +kernel
theorem old_cell : ∀ i : Fin 2 × ZMod 12, ∃ c : Ce 2 12, ¬Ng c ∧ (i.2 = c i.1 ∨ i.2 = c i.1 - 1) := by decide +kernel
theorem one_side : ∃ e : Ce 2 12 × Fin 4, Ng e.1 ∧ ¬Ng (nbc e.1 e.2) := by decide +kernel

/-- **Example 2.1, the last part.** For each new vertex `w'` on no hyperplane of the 144 cells, let `H` be the set of the cells with `T_(t,r)(w') < 0`.
1. The facets of the polytope with the 24 old vertices and `w'` are the old facets outside `H` and one tetrahedron for each side between a cell in `H` and a cell outside `H`, with the apex `w'` and the three common vertices of the two cells; different sides give different tetrahedra; each facet is a tetrahedron.
2. A cell is in `H` if and only if its four vertices are no longer the vertices of a facet.
3. If `s > 0` is small and `w'` is close enough to `(1-s) w`, then `w'` is on no hyperplane of a cell, `H` has 21 cells and 20 sides, the polytope has exactly 143 facets, and each of the 25 points is a vertex, and they are different.
HAND PROOF. Parts 1 and 2 are `facets_count` for `n = 12`. Part 3: by `example_twelve`, part 4, the forms are negative at `w'` at the 21 cells and positive at the other 123; these cells have 20 sides (a finite count in `ℤ[√3]`), so there are 123 + 20 = 143 facets. Each old vertex is a vertex of a cell outside `H`, and the new vertex is on the facet of each side. A point of a facet that is a tetrahedron is a vertex (`vertex_of_facet`).
FIDELITY. The points are those of the printed example, in the printed position (`old`, `w'`), and `T` is the printed form. A point `x` is written as the vector `lift x = cos 15° (x, 1)`; a facet is the set of the names of its vertices (`Facets`), given by a linear form on `ℝ⁵` that is not 0, is nonnegative at all 25 vectors, and whose zeros among them span a space of dimension 4. "Vertex" is `IsVertex`: some supporting hyperplane meets the polytope only in this point. The word "general position" is here only: on no hyperplane of a cell. -/
theorem example_count :
    (∀ w' : Fin 4 → ℝ, (∀ c, T c w' ≠ 0) →
      Facets (fun i => lift (pts w' i)) = Zc '' {c : Ce 2 12 | 0 < T (c 0, c 1) w'} ∪ (fun s => Zs s.1 s.2) '' {s : Ce 2 12 × Ce 2 12 | Adj s.1 s.2 ∧ T (s.1 0, s.1 1) w' < 0 ∧ 0 < T (s.2 0, s.2 1) w'} ∧
      Set.InjOn (fun s : Ce 2 12 × Ce 2 12 => Zs s.1 s.2) {s | Adj s.1 s.2 ∧ T (s.1 0, s.1 1) w' < 0 ∧ 0 < T (s.2 0, s.2 1) w'} ∧
      (∀ S ∈ Facets (fun i => lift (pts w' i)), S.ncard = 4 ∧ LinearIndependent ℝ (fun i : S => lift (pts w' i))) ∧
      ∀ c : Ce 2 12, T (c 0, c 1) w' < 0 ↔ Zc c ∉ Facets (fun i => lift (pts w' i))) ∧
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s < s₀ → ∀ᶠ w' in nhds ((1 - s) • w), (∀ c, T c w' ≠ 0) ∧
      {c : Ce 2 12 | T (c 0, c 1) w' < 0}.ncard = 21 ∧ {s : Ce 2 12 × Ce 2 12 | Adj s.1 s.2 ∧ T (s.1 0, s.1 1) w' < 0 ∧ 0 < T (s.2 0, s.2 1) w'}.ncard = 20 ∧
      (Facets (fun i => lift (pts w' i))).ncard = 143 ∧
      (∀ i, IsVertex (fun i => lift (pts w' i)) i) ∧ Function.Injective (pts w') ∧ (Set.range (pts w')).ncard = 25 := by
  have sg : ∀ (w' : Fin 4 → ℝ) (c : Ce 2 12), (TT c (lift w') < 0 ↔ T (c 0, c 1) w' < 0) ∧ (0 < TT c (lift w') ↔ 0 < T (c 0, c 1) w') := fun w' c => by
    rw [TT_lift]; exact ⟨⟨fun h => (mul_neg_iff.1 h).elim (fun q => q.2) (fun q => absurd q.1 (not_lt.2 h0.le)), fun h => mul_neg_of_pos_of_neg h0 h⟩, mul_pos_iff_of_pos_left h0⟩
  have ex : ∀ w', (fun i => lift (pts w' i)) = ext (NewVertex.vx (n := 12)) (lift w') := fun w' => funext (lift_pts w')
  have nz : ∀ w', (∀ c, T c w' ≠ 0) → ∀ c : Ce 2 12, TT c (lift w') ≠ 0 := fun w' h c => by rw [TT_lift]; exact mul_ne_zero h0.ne' (h _)
  have sd : ∀ w', Sides (lift w') = {s : Ce 2 12 × Ce 2 12 | Adj s.1 s.2 ∧ T (s.1 0, s.1 1) w' < 0 ∧ 0 < T (s.2 0, s.2 1) w'} := fun w' => by
    ext s; exact and_congr Iff.rfl (and_congr (sg w' _).1 (sg w' _).2)
  have ps : ∀ w', {c : Ce 2 12 | 0 < TT c (lift w')} = {c : Ce 2 12 | 0 < T (c 0, c 1) w'} := fun w' => by ext c; exact (sg w' c).2
  refine ⟨fun w' hw => ?_, ?_⟩
  · obtain ⟨q1, ⟨-, q2, -⟩, q3, -, q5, -⟩ := facets_count (n := 12) (by norm_num) (lift w') (nz w' hw)
    rw [ex]
    rw [sd] at q1 q2
    rw [ps] at q1
    exact ⟨q1, q2, fun S hS => ⟨(q3 S hS).1, by simpa only [lift_pts] using (q3 S hS).2⟩, fun c => by rw [← q5 c]; exact ((sg w' c).1).symm⟩
  · obtain ⟨-, -, -, -, -, -, -, -, ⟨s₀, s0, hs⟩, -⟩ := example_twelve
    refine ⟨s₀, s0, fun s s1 s2 => ?_⟩
    filter_upwards [hs s s1 s2] with w' hw'
    have ng : ∀ c : Ce 2 12, T (c 0, c 1) w' < 0 ↔ Ng c := fun c => by
      rw [Ng, ← neg_iff]
      refine ⟨fun h => ?_, (hw' _).1⟩
      by_contra q
      exact absurd ((hw' _).2 (not_lt.1 q)) (not_lt.2 h.le)
    have pg : ∀ c : Ce 2 12, 0 < T (c 0, c 1) w' ↔ ¬Ng c := fun c => by
      rw [← ng]
      refine ⟨fun h => not_lt.2 h.le, fun h => ?_⟩
      refine (hw' _).2 (not_lt.1 fun q => h ((hw' _).1 q))
    have hw : ∀ c, T c w' ≠ 0 := fun c e => by
      have a1 := ng ![c.1, c.2]
      have a2 := pg ![c.1, c.2]
      change T c w' < 0 ↔ _ at a1
      change 0 < T c w' ↔ _ at a2
      rw [e] at a1 a2
      exact absurd (a2.2 fun q => absurd (a1.2 q) (lt_irrefl _)) (lt_irrefl _)
    have n1 : {c : Ce 2 12 | T (c 0, c 1) w' < 0}.ncard = 21 := by
      rw [show {c : Ce 2 12 | T (c 0, c 1) w' < 0} = ((Finset.univ.filter fun c : Ce 2 12 => Ng c : Finset (Ce 2 12)) : Set (Ce 2 12)) by ext c; simp [ng], Set.ncard_coe_finset, count_neg]
    have n2 : {c : Ce 2 12 | 0 < T (c 0, c 1) w'}.ncard = 123 := by
      rw [show {c : Ce 2 12 | 0 < T (c 0, c 1) w'} = ((Finset.univ.filter fun c : Ce 2 12 => ¬Ng c : Finset (Ce 2 12)) : Set (Ce 2 12)) by ext c; simp [pg], Set.ncard_coe_finset, count_pos]
    have se : {s : Ce 2 12 × Ce 2 12 | Adj s.1 s.2 ∧ T (s.1 0, s.1 1) w' < 0 ∧ 0 < T (s.2 0, s.2 1) w'} =
        (((Finset.univ.filter fun e : Ce 2 12 × Fin 4 => Ng e.1 ∧ ¬Ng (nbc e.1 e.2)).image fun e => (e.1, nbc e.1 e.2) : Finset (Ce 2 12 × Ce 2 12)) : Set (Ce 2 12 × Ce 2 12)) := by
      ext ⟨c, c'⟩
      simp only [Set.mem_setOf_eq, ng, pg, adj_nbc, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨k, rfl⟩, h1, h2⟩; exact ⟨(c, k), ⟨h1, h2⟩, rfl, rfl⟩
      · rintro ⟨⟨d, k⟩, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨⟨k, rfl⟩, h1, h2⟩
    have n3 : {s : Ce 2 12 × Ce 2 12 | Adj s.1 s.2 ∧ T (s.1 0, s.1 1) w' < 0 ∧ 0 < T (s.2 0, s.2 1) w'}.ncard = 20 := by
      rw [se, Set.ncard_coe_finset, count_sides]
    obtain ⟨q1, -, -, q4, -, q6⟩ := facets_count (n := 12) (by norm_num) (lift w') (nz w' hw)
    have ve : ∀ i, IsVertex (fun i => lift (pts w' i)) i := by
      intro i
      rw [ex]
      rcases i with _ | i
      · obtain ⟨⟨c, k⟩, h1, h2⟩ := one_side
        refine q6 (Zs c (nbc c k)) ?_ none (Set.mem_insert _ _)
        rw [q1, sd]
        exact .inr ⟨(c, nbc c k), ⟨(adj_nbc _ _).2 ⟨k, rfl⟩, (ng _).2 h1, (pg _).2 h2⟩, rfl⟩
      · obtain ⟨c, h1, h2⟩ := old_cell i
        refine q6 (Zc c) ?_ (some i) ((mem_Zc c i).2 h2)
        rw [q1, ps]
        exact .inl ⟨c, (pg _).2 h1, rfl⟩
    have inj : Function.Injective (pts w') := by
      intro i j e
      by_contra ne
      obtain ⟨F, f1, f2⟩ := ve i
      have := f2 j (Ne.symm ne)
      simp only at f1 this
      rw [← e, f1] at this; exact lt_irrefl _ this
    refine ⟨hw, n1, n3, ?_, ve, inj, ?_⟩
    · rw [ex, q4, ps, n2, sd, n3]
    · rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ, Nat.card_eq_fintype_card]
      simp [ZMod.card]

/-- **The old vertices with their names and the face lattice determine `H`.** If two new vertices give the same sets of vertices of facets, then the forms of the cells have the same signs at both.
HAND PROOF. Part 2 of `example_count`: the facets determine the negative cells. FIDELITY. The printed sentence "Hence they determine the region between the hyperplanes in which `w'` lies". -/
theorem same_region (w' w'' : Fin 4 → ℝ) (h' : ∀ c, T c w' ≠ 0) (h'' : ∀ c, T c w'' ≠ 0) (h : Facets (fun i => lift (pts w' i)) = Facets (fun i => lift (pts w'' i))) (c : Fin 12 × Fin 12) :
    (T c w' < 0 ↔ T c w'' < 0) ∧ (0 < T c w' ↔ 0 < T c w'') := by
  have k : T c w' < 0 ↔ T c w'' < 0 := by
    have a1 := (example_count.1 w' h').2.2.2 ![c.1, c.2]
    have a2 := (example_count.1 w'' h'').2.2.2 ![c.1, c.2]
    rw [h] at a1
    exact a1.trans a2.symm
  refine ⟨k, ?_⟩
  have p : ∀ x : ℝ, x ≠ 0 → (0 < x ↔ ¬x < 0) := fun x hx => ⟨fun h => not_lt.2 h.le, fun h => lt_of_le_of_ne (not_lt.1 h) (Ne.symm hx)⟩
  rw [p _ (h' c), p _ (h'' c), k]

end CountingPolytopes.ShortPaper.TwelveGons
