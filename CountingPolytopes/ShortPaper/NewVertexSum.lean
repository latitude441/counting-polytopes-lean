/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.SimplicialPolygons
public import CountingPolytopes.ShortPaper.NewVertex

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The facets of the sum of two regular polygons with one more vertex (the end of Example 2.1 of the short counting paper)
-/

namespace CountingPolytopes.ShortPaper.NewVertex

open Module PT4.Cap PT4.Cap.Level PT4.Cap.Ker PT4.Dim PT4.Dim.CoreG CountingPolytopes.Simplicial

variable {n : ℕ} [NeZero n]

/-- two cells are neighbours: they are equal in one coordinate, and the other coordinates differ by 1. FIDELITY. The cells on the two sides of a side of the grid, which is closed up in both directions. -/
def Adj (c c' : Ce 2 n) : Prop := ∃ l, (∀ i, i ≠ l → c' i = c i) ∧ (c' l = c l + 1 ∨ c l = c' l + 1)

/-- the vertices of the two polygons -/
noncomputable def vx (i : Fin 2 × ZMod n) : Sp 2 := pv i.1 i.2

/-- **The new facets for two regular polygons with `n ≥ 7` vertices each.** `TT c`, `c = (t, r)`, are the forms of the cells. For each new vertex `w` on no hyperplane of a cell, the facets of the sum with the vertex `w` are the cells with `TT c w > 0` and one new facet for each side between a cell with a negative and a cell with a positive sign.
HAND PROOF. `new_facets`. A form that is nonnegative at the vertices has its zeros on one cell (`cover`), so the facets are the cells. The four vertices of a cell are linearly independent, by the forms of near cells. So three zeros of a form are three vertices of a cell, and the fourth vertex is replaced in exactly one neighbour.
FIDELITY. `n = 12` is the printed example; the polygons of the library have the vertices on a circle and the last coordinate `cos (π / n)`, so after division by it the edges touch the unit circle, as printed. The cell `c` lies on the edges at the angles `2π c_l / n`; this is the printed position, with no turn (`TwelveGons.TT_lift`, `TwelveGons.lift_old`). The numbers 144, 21, 20 and 143 = 144 - 21 + 20 are in `TwelveGons.example_twelve`, and the 143 facets and 25 vertices of the polytope are in `TwelveGons.example_count`. The vectors are `(point, height)` in dimension 5. -/
theorem facets_sum (hn : 7 ≤ n) (w : Sp 2) (hw : ∀ c : Ce 2 n, TT c w ≠ 0) (G : Dual ℝ (Sp 2)) :
    FacetForm (ext (vx (n := n)) w) G ↔ (∃ c : Ce 2 n, 0 < TT c w ∧ ∃ r : ℝ, 0 < r ∧ G = r • TT c) ∨
      ∃ c c' : Ce 2 n, Adj c c' ∧ TT c w < 0 ∧ 0 < TT c' w ∧ ∃ r : ℝ, 0 < r ∧ G = r • (TT c' w • TT c - TT c w • TT c') := by
  have cast0 : ∀ m : ℕ, 0 < m → m < n → (m : ZMod n) ≠ 0 := fun m m0 m1 h => by
    rw [ZMod.natCast_eq_zero_iff] at h; exact absurd (Nat.le_of_dvd m0 h) (by omega)
  have o1 : (1 : ZMod n) ≠ 0 := by simpa using cast0 1 (by omega) (by omega)
  have o2 : (2 : ZMod n) ≠ 0 := by simpa using cast0 2 (by omega) (by omega)
  have o3 : (3 : ZMod n) ≠ 0 := by simpa using cast0 3 (by omega) (by omega)
  have A0 : A (0 : ZMod n) = 0 := (A_sign hn 0).2.2 (.inl rfl)
  have A1 : A (1 : ZMod n) = 0 := (A_sign hn 1).2.2 (.inr rfl)
  have A2 : A (2 : ZMod n) ≠ 0 := fun h => by
    rcases (A_sign hn 2).2.1 h with e | e
    · exact o2 e
    · exact o1 (by linear_combination e)
  have A3 : A (3 : ZMod n) ≠ 0 := fun h => by
    rcases (A_sign hn 3).2.1 h with e | e
    · exact o3 e
    · exact o2 (by linear_combination e)
  have Am : A (-1 : ZMod n) ≠ 0 := fun h => by
    rcases (A_sign hn (-1)).2.1 h with e | e
    · exact o1 (by linear_combination -e)
    · exact o2 (by linear_combination -e)
  have hd : finrank ℝ (Sp 2) = 3 + 2 := by simp [Sp, Module.finrank_pi_fintype]
  have other : ∀ l : Fin 2, ∃ l', l' ≠ l ∧ ∀ i, i = l ∨ i = l' := by decide
  have zr : ∀ (c : Ce 2 n) i, TT c (vx i) = 0 ↔ i.2 = c i.1 ∨ i.2 = c i.1 - 1 := fun c i => by
    rw [vx, TT_pv, (A_sign hn _).2]
    constructor
    · rintro (e | e)
      · left; linear_combination -e
      · right; linear_combination -e
    · rintro (e | e)
      · left; rw [e]; ring
      · right; rw [e]; ring
  have nn : ∀ (c : Ce 2 n) i, 0 ≤ TT c (vx i) := fun c i => by rw [vx, TT_pv]; exact (A_sign hn _).1
  -- one more vector
  have ins : ∀ (s : Set (Sp 2)) (v : Sp 2) (f : Dual ℝ (Sp 2)), (∀ y ∈ s, f y = 0) → f v ≠ 0 → finrank ℝ (Submodule.span ℝ (insert v s)) = finrank ℝ (Submodule.span ℝ s) + 1 := by
    intro s v f h1 h2
    rw [Submodule.span_insert, sup_comm]
    exact up _ v f (Submodule.span_le.2 h1) h2
  have d3 : ∀ (l l' : Fin 2), l' ≠ l → ∀ a b : ZMod n, finrank ℝ (Submodule.span ℝ ({pv l' (b - 1), pv l' b, pv l a} : Set (Sp 2))) = 3 := by
    intro l l' hl a b
    let m : ZMod n → ZMod n → Ce 2 n := fun p q i => if i = l then p else q
    have m1 : ∀ p q j, TT (m p q) (pv l j) = A (p - j) := fun p q j => by rw [TT_pv]; simp [m]
    have m2 : ∀ p q j, TT (m p q) (pv l' j) = A (q - j) := fun p q j => by rw [TT_pv]; simp [m, hl]
    rw [ins _ _ (TT (m a (b + 1))), ins _ _ (TT (m a (b + 3))), finrank_span_singleton]
    · intro h
      have := m1 (a + 3) b a
      rw [h, map_zero, add_sub_cancel_left] at this; exact A3 this.symm
    · rintro y rfl; rw [m1, sub_self, A0]
    · rw [m2, add_sub_cancel_left]; exact A3
    · rintro y (rfl | rfl)
      · rw [m2, add_sub_cancel_left, A1]
      · rw [m1, sub_self, A0]
    · rw [m2, show b + 1 - (b - 1) = 2 by ring]; exact A2
  have d4 : ∀ (l l' : Fin 2), l' ≠ l → ∀ a b : ZMod n, finrank ℝ (Submodule.span ℝ ({pv l (a - 1), pv l' (b - 1), pv l' b, pv l a} : Set (Sp 2))) = 4 := by
    intro l l' hl a b
    let m : ZMod n → ZMod n → Ce 2 n := fun p q i => if i = l then p else q
    have m1 : ∀ p q j, TT (m p q) (pv l j) = A (p - j) := fun p q j => by rw [TT_pv]; simp [m]
    have m2 : ∀ p q j, TT (m p q) (pv l' j) = A (q - j) := fun p q j => by rw [TT_pv]; simp [m, hl]
    rw [ins _ _ (TT (m (a + 1) b)), d3 l l' hl]
    · rintro y (rfl | rfl | rfl)
      · rw [m2, show b - (b - 1) = 1 by ring, A1]
      · rw [m2, sub_self, A0]
      · rw [m1, add_sub_cancel_left, A1]
    · rw [m1, show a + 1 - (a - 1) = 2 by ring]; exact A2
  -- four zeros
  have four : ∀ (H : Dual ℝ (Sp 2)) (l l' : Fin 2), l' ≠ l → ∀ a b : ZMod n, H (pv l a) = 0 → H (pv l (a - 1)) = 0 → H (pv l' b) = 0 → H (pv l' (b - 1)) = 0 →
      4 ≤ finrank ℝ (Submodule.span ℝ (vx '' {i : Fin 2 × ZMod n | H (vx i) = 0})) := by
    intro H l l' hl a b h1 h2 h3 h4
    rw [← d4 l l' hl a b]
    refine Submodule.finrank_mono (Submodule.span_mono ?_)
    rintro y (rfl | rfl | rfl | rfl)
    · exact ⟨(l, a - 1), h2, rfl⟩
    · exact ⟨(l', b - 1), h4, rfl⟩
    · exact ⟨(l', b), h3, rfl⟩
    · exact ⟨(l, a), h1, rfl⟩
  have sk : ∀ G : Dual ℝ (Sp 2), Submodule.span ℝ (vx '' {i : Fin 2 × ZMod n | G (vx i) = 0}) ≤ LinearMap.ker G := fun G => Submodule.span_le.2 (by rintro _ ⟨i, hi, rfl⟩; exact hi)
  have ne0 : ∀ c : Ce 2 n, TT c ≠ 0 := fun c h => by
    have := TT_pv c 0 (c 0 - 2)
    rw [h, LinearMap.zero_apply, show c 0 - (c 0 - 2) = 2 by ring] at this; exact A2 this.symm
  have kd : ∀ G : Dual ℝ (Sp 2), G ≠ 0 → finrank ℝ (LinearMap.ker G) = 4 := fun G hG => by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero hG; omega
  have fz : ∀ c : Ce 2 n, 4 ≤ finrank ℝ (Submodule.span ℝ (vx '' {i : Fin 2 × ZMod n | TT c (vx i) = 0})) := fun c =>
    four _ 0 1 (by decide) (c 0) (c 1) ((zr c (0, _)).2 (.inl rfl)) ((zr c (0, _)).2 (.inr rfl)) ((zr c (1, _)).2 (.inl rfl)) ((zr c (1, _)).2 (.inr rfl))
  refine new_facets hd vx TT Adj ?_ ?_ ?_ ?_ ?_ w hw G
  · rintro c c' ⟨l, h, e⟩; exact ⟨l, fun i hi => (h i hi).symm, e.symm⟩
  · intro c
    exact ⟨ne0 c, nn c, Submodule.eq_of_le_of_finrank_le (sk _) (by rw [kd _ (ne0 c)]; exact fz c)⟩
  · rintro H ⟨h0, h1, h2⟩
    obtain ⟨c, hc⟩ := cover hn H h0 fun l j => h1 (l, j)
    have h3 : LinearMap.ker H ≤ LinearMap.ker (TT c) := by
      rw [← h2]; exact Submodule.span_le.2 (by rintro _ ⟨i, hi, rfl⟩; exact hc i.1 i.2 hi)
    have h4 : LinearMap.ker H = LinearMap.ker (TT c) := Submodule.eq_of_le_of_finrank_eq h3 (by rw [kd _ h0, kd _ (ne0 c)])
    let i : Fin 2 × ZMod n := (0, c 0 - 2)
    have ti : 0 < TT c (vx i) := lt_of_le_of_ne (nn c i) (fun e => A2 (by
      have := TT_pv c 0 (c 0 - 2)
      rw [show c 0 - (c 0 - 2) = 2 by ring] at this; rw [← this]; exact e.symm))
    have hi : 0 < H (vx i) := lt_of_le_of_ne (h1 i) (fun e => ti.ne' (h3 (show vx i ∈ LinearMap.ker H from e.symm)))
    refine ⟨c, H (vx i) / TT c (vx i), div_pos hi ti, ?_⟩
    refine LinearMap.ext fun y => ?_
    have h5 : y - (TT c y / TT c (vx i)) • vx i ∈ LinearMap.ker H := by
      rw [h4, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ ti.ne', sub_self]
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h5
    rw [h5, LinearMap.smul_apply, smul_eq_mul]; ring
  · intro H h1 h2
    have h0 : H ≠ 0 := by
      rintro rfl
      have := four 0 0 1 (by decide) 0 0 rfl rfl rfl rfl
      rw [h2] at this; omega
    obtain ⟨c, hc⟩ := cover hn H h0 fun l j => h1 (l, j)
    have h5 : ∃ l, H (pv l (c l)) ≠ 0 ∨ H (pv l (c l - 1)) ≠ 0 := by
      by_contra h
      push Not at h
      have := four H 0 1 (by decide) (c 0) (c 1) (h 0).1 (h 0).2 (h 1).1 (h 1).2
      omega
    obtain ⟨l, h | h⟩ := h5
    · refine ⟨c, Function.update c l (c l - 1), ⟨l, fun i hi => Function.update_of_ne hi _ _, .inr (by simp)⟩, fun i hi => ?_⟩
      have z := hc i.1 i.2 hi
      refine ⟨z, (zr _ i).2 ?_⟩
      have z' := (zr c i).1 z
      by_cases e : i.1 = l
      · rw [e] at z' ⊢
        rcases z' with z' | z'
        · exact absurd (by rw [← z', ← e]; exact hi) h
        · left; rw [z']; simp
      · rwa [Function.update_of_ne e]
    · refine ⟨c, Function.update c l (c l + 1), ⟨l, fun i hi => Function.update_of_ne hi _ _, .inl (by simp)⟩, fun i hi => ?_⟩
      have z := hc i.1 i.2 hi
      refine ⟨z, (zr _ i).2 ?_⟩
      have z' := (zr c i).1 z
      by_cases e : i.1 = l
      · rw [e] at z' ⊢
        rcases z' with z' | z'
        · right; rw [z']; simp
        · exact absurd (by rw [← z', ← e]; exact hi) h
      · rwa [Function.update_of_ne e]
  · rintro c c' ⟨l, h, e⟩
    obtain ⟨l', hl, hc⟩ := other l
    have hl2 := h l' hl
    have key : ∀ a : ZMod n, (∀ j, (j = c l ∨ j = c l - 1) ∧ (j = c' l ∨ j = c' l - 1) ↔ j = a) →
        finrank ℝ (Submodule.span ℝ (vx '' {i : Fin 2 × ZMod n | TT c (vx i) = 0 ∧ TT c' (vx i) = 0})) = 3 := by
      intro a ha
      suffices es : vx '' {i : Fin 2 × ZMod n | TT c (vx i) = 0 ∧ TT c' (vx i) = 0} = {pv l' (c l' - 1), pv l' (c l'), pv l a} by rw [es]; exact d3 l l' hl a (c l')
      ext y; constructor
      · rintro ⟨⟨i, j⟩, ⟨h1, h2⟩, rfl⟩
        rw [zr] at h1 h2
        rcases hc i with rfl | rfl
        · have := (ha j).1 ⟨h1, h2⟩
          subst this; exact .inr (.inr rfl)
        · rcases h1 with h1 | h1
          · simp only at h1; subst h1; exact .inr (.inl rfl)
          · simp only at h1; subst h1; exact .inl rfl
      · rintro (rfl | rfl | rfl)
        · exact ⟨(l', c l' - 1), ⟨(zr _ _).2 (.inr rfl), (zr _ _).2 (.inr (by simp [hl2]))⟩, rfl⟩
        · exact ⟨(l', c l'), ⟨(zr _ _).2 (.inl rfl), (zr _ _).2 (.inl (by simp [hl2]))⟩, rfl⟩
        · have := (ha a).2 rfl
          exact ⟨(l, a), ⟨(zr _ _).2 this.1, (zr _ _).2 this.2⟩, rfl⟩
    rcases e with e | e
    · refine ⟨key (c l) fun j => ?_, (l, c l - 1), (zr _ _).2 (.inr rfl), lt_of_le_of_ne (nn _ _) fun z => A2 ?_⟩
      · rw [e]; constructor
        · rintro ⟨rfl | rfl, h2⟩
          · rfl
          · rcases h2 with h2 | h2
            · exact absurd (by linear_combination -h2) o2
            · exact absurd (by linear_combination -h2) o1
        · rintro rfl; exact ⟨.inl rfl, .inr (by ring)⟩
      · have := TT_pv c' l (c l - 1)
        rw [e, show c l + 1 - (c l - 1) = 2 by ring] at this
        rw [← this]; exact z.symm
    · refine ⟨key (c' l) fun j => ?_, (l, c l), (zr _ _).2 (.inl rfl), lt_of_le_of_ne (nn _ _) fun z => Am ?_⟩
      · rw [e]; constructor
        · rintro ⟨h1, rfl | rfl⟩
          · rfl
          · rcases h1 with h1 | h1
            · exact absurd (by linear_combination -h1) o2
            · exact absurd (by linear_combination -h1) o1
        · rintro rfl; exact ⟨.inr (by ring), .inl rfl⟩
      · have := TT_pv c' l (c l)
        rw [e, show c' l - (c' l + 1) = -1 by ring] at this
        rw [← this, ← e]; exact z.symm

end CountingPolytopes.ShortPaper.NewVertex

#print axioms CountingPolytopes.ShortPaper.NewVertex.facets_sum
