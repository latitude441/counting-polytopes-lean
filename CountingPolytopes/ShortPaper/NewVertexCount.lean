/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.ShortPaper.NewVertexSum
public import CountingPolytopes.ShortPaper.TwelveGons

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The number of facets and of vertices of the sum of two regular polygons with one more vertex (Example 2.1 of the short counting paper)
-/

namespace CountingPolytopes.ShortPaper.NewVertex

open Module PT4.Cap PT4.Cap.Level PT4.Cap.Ker PT4.Dim PT4.Dim.CoreG CountingPolytopes.Simplicial

section general
variable {E J : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- the sets of the vertices of the facets. FIDELITY. A facet of a polytope is given by the set of the names of its vertices; `FacetForm` is the definition of a form of a facet. -/
def Facets (x : J → E) : Set (Set J) := {S | ∃ G : Dual ℝ E, FacetForm x G ∧ S = {i | G (x i) = 0}}

/-- `x i` is a vertex: some form is 0 at `x i` and positive at all other points. FIDELITY. For `x i = (1, p i)` this says that `{p i}` is the intersection of the convex hull with a supporting hyperplane, and that no other `p j` is this point. -/
def IsVertex (x : J → E) (i : J) : Prop := ∃ F : Dual ℝ E, F (x i) = 0 ∧ ∀ j, j ≠ i → 0 < F (x j)

/-- HAND PROOF. Let `S` be the zeros of the facet form `G`. The vectors of `S` are independent, so there is a form `f` that is 0 at `x i` and 1 at the other vectors of `S`. For large `N` the form `N G + f` is positive at all `x j`, `j ≠ i`. FIDELITY. A help lemma: a point of a facet that is a simplex is a vertex. -/
theorem vertex_of_facet [Fintype J] (x : J → E) (G : Dual ℝ E) (h : ∀ i, 0 ≤ G (x i)) (li : LinearIndependent ℝ (fun j : {i | G (x i) = 0} => x j)) (i : J) (hi : G (x i) = 0) : IsVertex x i := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : Dual ℝ E, ∀ j : {i | G (x i) = 0}, f (x j) = if (j : J) = i then 0 else 1 := by
    obtain ⟨f, hf⟩ := LinearMap.exists_extend ((Basis.span li).constr ℝ fun j : {i | G (x i) = 0} => (if (j : J) = i then (0 : ℝ) else 1))
    refine ⟨f, fun j => ?_⟩
    have h1 := congrArg (fun g => g (Basis.span li j)) hf
    simp only [Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply] at h1
    rw [Basis.span_apply] at h1
    exact h1
  set N : ℝ := ∑ j, |f (x j)| / G (x j) + 1
  refine ⟨N • G + f, ?_, fun j hj => ?_⟩
  · have := hf ⟨i, hi⟩
    simp only [if_true] at this
    simp [hi, this]
  · by_cases e : G (x j) = 0
    · have := hf ⟨j, e⟩
      simp only [if_neg hj] at this
      simp [e, this]
    · have p : 0 < G (x j) := lt_of_le_of_ne (h j) (Ne.symm e)
      have h1 : |f (x j)| / G (x j) ≤ ∑ j, |f (x j)| / G (x j) := Finset.single_le_sum (f := fun j => |f (x j)| / G (x j)) (fun k _ => div_nonneg (abs_nonneg _) (h k)) (Finset.mem_univ j)
      have h2 : |f (x j)| < N * G (x j) := by rw [← div_lt_iff₀ p]; linarith
      have h3 := neg_abs_le (f (x j))
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; linarith

end general

variable {n : ℕ} [NeZero n]

/-- the four vertices of a cell -/
def Zc (c : Ce 2 n) : Set (Option (Fin 2 × ZMod n)) := {some (0, c 0), some (0, c 0 - 1), some (1, c 1), some (1, c 1 - 1)}

/-- the new vertex and the common vertices of two cells -/
def Zs (c c' : Ce 2 n) : Set (Option (Fin 2 × ZMod n)) := insert none (Zc c ∩ Zc c')

/-- the sides between a cell with a negative sign and a cell with a positive sign -/
def Sides (w : Sp 2) : Set (Ce 2 n × Ce 2 n) := {s | Adj s.1 s.2 ∧ TT s.1 w < 0 ∧ 0 < TT s.2 w}

theorem mem_Zc (c : Ce 2 n) (i : Fin 2 × ZMod n) : some i ∈ Zc c ↔ i.2 = c i.1 ∨ i.2 = c i.1 - 1 := by
  obtain ⟨l, j⟩ := i
  fin_cases l <;> simp [Zc]

theorem none_Zc (c : Ce 2 n) : none ∉ Zc c := by simp [Zc]

theorem tz (hn : 7 ≤ n) (c : Ce 2 n) (i : Fin 2 × ZMod n) : TT c (vx i) = 0 ↔ some i ∈ Zc c := by
  rw [mem_Zc, vx, TT_pv, (A_sign hn _).2]
  constructor
  · rintro (e | e)
    · left; linear_combination -e
    · right; linear_combination -e
  · rintro (e | e)
    · left; rw [e]; ring
    · right; rw [e]; ring

theorem small (hn : 7 ≤ n) : (1 : ZMod n) ≠ 0 ∧ (2 : ZMod n) ≠ 0 := by
  have cast0 : ∀ m : ℕ, 0 < m → m < n → (m : ZMod n) ≠ 0 := fun m m0 m1 h => by
    rw [ZMod.natCast_eq_zero_iff] at h; exact absurd (Nat.le_of_dvd m0 h) (by omega)
  exact ⟨by simpa using cast0 1 (by omega) (by omega), by simpa using cast0 2 (by omega) (by omega)⟩

/-- HAND PROOF. `{p, p-1} = {q, q-1}` gives `p = q`, as `2 ≠ 0` modulo `n`. FIDELITY. Different cells have different sets of vertices. -/
theorem Zc_inj (hn : 7 ≤ n) : Function.Injective (Zc (n := n)) := by
  obtain ⟨-, o2⟩ := small hn
  intro c d h
  funext l
  have h1 := (mem_Zc d (l, c l)).1 (h ▸ (mem_Zc c (l, c l)).2 (.inl rfl))
  have h2 := (mem_Zc c (l, d l)).1 (h ▸ (mem_Zc d (l, d l)).2 (.inl rfl))
  simp only at h1 h2
  rcases h1 with h1 | h1
  · exact h1
  · rcases h2 with h2 | h2
    · exact h2.symm
    · exact absurd (by linear_combination h1 + h2) o2

/-- the numbers that two neighbouring cells have in common in the coordinate in which they differ -/
theorem common (hn : 7 ≤ n) {p q : ZMod n} (h : q = p + 1 ∨ p = q + 1) : ∃ a, ({p, q} : Set (ZMod n)) = {a, a + 1} ∧ ∀ j, ((j = p ∨ j = p - 1) ∧ (j = q ∨ j = q - 1)) ↔ j = a := by
  obtain ⟨o1, o2⟩ := small hn
  rcases h with rfl | rfl
  · refine ⟨p, rfl, fun j => ⟨?_, ?_⟩⟩
    · rintro ⟨rfl | rfl, h2 | h2⟩
      · rfl
      · rfl
      · exact absurd (by linear_combination -h2) o2
      · exact absurd (by linear_combination -h2) o1
    · rintro rfl; exact ⟨.inl rfl, .inr (by ring)⟩
  · refine ⟨q, Set.pair_comm _ _, fun j => ⟨?_, ?_⟩⟩
    · rintro ⟨h2 | h2, rfl | rfl⟩
      · rfl
      · exact absurd (by linear_combination -h2) o2
      · rfl
      · exact absurd (by linear_combination -h2) o1
    · rintro rfl; exact ⟨.inr (by ring), .inl rfl⟩

/-- HAND PROOF. Two neighbours have in common the two vertices of one polygon with the numbers `p, p-1`, and one vertex of the other polygon. So the common vertices determine the direction of the side, the number `p`, and the two numbers `a, a+1` of the cells in the other direction. FIDELITY. The set of the common vertices of the two cells of a side determines the side. -/
theorem side_inj (hn : 7 ≤ n) {c c' d d' : Ce 2 n} (h : Adj c c') (k : Adj d d') (e : Zc c ∩ Zc c' = Zc d ∩ Zc d') : (d = c ∧ d' = c') ∨ (d = c' ∧ d' = c) := by
  obtain ⟨o1, o2⟩ := small hn
  obtain ⟨l, hl, el⟩ := h
  obtain ⟨m, hm, em⟩ := k
  have E : ∀ (i : Fin 2) (j : ZMod n), ((j = c i ∨ j = c i - 1) ∧ (j = c' i ∨ j = c' i - 1)) ↔ ((j = d i ∨ j = d i - 1) ∧ (j = d' i ∨ j = d' i - 1)) := by
    intro i j
    have := Set.ext_iff.1 e (some (i, j))
    simpa only [Set.mem_inter_iff, mem_Zc] using this
  obtain ⟨a, a1, a2⟩ := common hn el
  obtain ⟨b, b1, b2⟩ := common hn em
  have lm : l = m := by
    by_contra ne
    have h1 := hm l ne
    have h2 := (a2 (d l)).1 ((E l _).2 ⟨.inl rfl, .inl h1.symm⟩)
    have h3 := (a2 (d l - 1)).1 ((E l _).2 ⟨.inr rfl, .inr (by rw [h1])⟩)
    exact o1 (by linear_combination h2 - h3)
  subst lm
  have ab : a = b := (b2 a).1 ((E l a).1 ((a2 a).2 rfl))
  subst ab
  have pr : ({c l, c' l} : Set (ZMod n)) = {d l, d' l} := a1.trans b1.symm
  have o : ∀ i, i ≠ l → d i = c i ∧ d' i = c' i ∧ c' i = c i := by
    intro i hi
    have h1 := hl i hi
    have h2 := hm i hi
    have h3 := (E i (c i)).1 ⟨.inl rfl, .inl h1.symm⟩
    have h4 := (E i (d i)).2 ⟨.inl rfl, .inl h2.symm⟩
    have h5 : d i = c i := by
      rcases h3.1 with h | h
      · exact h.symm
      · rcases h4.1 with h' | h'
        · exact h'
        · exact absurd (by linear_combination h + h') o2
    exact ⟨h5, by rw [h2, h1, h5], h1⟩
  rcases Set.pair_eq_pair_iff.1 pr with ⟨p1, p2⟩ | ⟨p1, p2⟩
  · left; constructor <;> funext i <;> by_cases hi : i = l
    · subst hi; exact p1.symm
    · exact (o i hi).1
    · subst hi; exact p2.symm
    · exact (o i hi).2.1
  · right; constructor <;> funext i <;> by_cases hi : i = l
    · subst hi; exact p2.symm
    · rw [(o i hi).1, (o i hi).2.2]
    · subst hi; exact p1.symm
    · rw [(o i hi).2.1, (o i hi).2.2]

theorem Zc_card (hn : 7 ≤ n) (c : Ce 2 n) : (Zc c).ncard = 4 := by
  classical
  obtain ⟨o1, -⟩ := small hn
  have e : Zc c = ((({some (0, c 0), some (0, c 0 - 1), some (1, c 1), some (1, c 1 - 1)} : Finset (Option (Fin 2 × ZMod n)))) : Set _) := by simp [Zc]
  rw [e, Set.ncard_coe_finset]
  have h : ∀ p : ZMod n, p ≠ p - 1 := fun p h => o1 (by linear_combination h)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h]

theorem Zs_card (hn : 7 ≤ n) {c c' : Ce 2 n} (h : Adj c c') : (Zs c c').ncard = 4 := by
  classical
  obtain ⟨o1, -⟩ := small hn
  obtain ⟨l, hl, el⟩ := h
  obtain ⟨a, -, a2⟩ := common hn el
  obtain ⟨l', l1, l2⟩ : ∃ l' : Fin 2, l' ≠ l ∧ ∀ i, i = l ∨ i = l' := (by decide : ∀ l : Fin 2, ∃ l', l' ≠ l ∧ ∀ i, i = l ∨ i = l') l
  have q := hl l' l1
  have e : Zs c c' = ((({none, some (l', c l'), some (l', c l' - 1), some (l, a)} : Finset (Option (Fin 2 × ZMod n)))) : Set _) := by
    ext i
    rcases i with _ | ⟨i, j⟩
    · simp [Zs]
    · simp only [Zs, Set.mem_insert_iff, reduceCtorEq, false_or, Set.mem_inter_iff, mem_Zc, Finset.coe_insert, Finset.coe_singleton, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq]
      rcases l2 i with rfl | rfl
      · rw [a2]; simp [l1.symm]
      · rw [q]; simp [l1]
  have h : ∀ p : ZMod n, p ≠ p - 1 := fun p h => o1 (by linear_combination h)
  rw [e, Set.ncard_coe_finset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h, l1]

/-- **The facets, their number and their vertices, for two regular polygons with `n ≥ 7` vertices each and one more vertex `w` on no hyperplane of a cell.**
1. The facets are the cells with `TT c w > 0` and the sides between a negative and a positive cell; the vertices of the facet of a side are `w` and the three common vertices of the two cells.
2. Different cells give different facets, different sides give different facets, and no facet is of both kinds.
3. Each facet has exactly 4 vertices, and they are linearly independent: the facet is a tetrahedron.
4. The number of facets is the number of the positive cells plus the number of the sides.
5. A cell is negative if and only if its four vertices are not the vertices of a facet.
6. Each point of a facet is a vertex of the new polytope.
HAND PROOF. Part 1 is `facets_sum`: the form of a side is a combination of the forms of its two cells with two positive coefficients, so its zeros among the old vertices are the common zeros. Part 2: a cell is determined by its vertices (`Zc_inj`), and two neighbours by their three common vertices (`side_inj`); the signs give the order of the two. Only the facet of a side has the vertex `w`. Part 3: count. The zeros span a space of dimension 4, and there are 4 of them.
Part 4 and 5 follow from 1 and 2. Part 6 is `vertex_of_facet`.
FIDELITY. The printed sentences on the new facets, for all `n ≥ 7`; `n = 12` is `example_count`. For `n = 12` the polygons have the printed position, with the vectors `(point, height)` scaled by `cos (π / n)`. -/
theorem facets_count (hn : 7 ≤ n) (w : Sp 2) (hw : ∀ c : Ce 2 n, TT c w ≠ 0) :
    Facets (ext (vx (n := n)) w) = Zc '' {c | 0 < TT c w} ∪ (fun s => Zs s.1 s.2) '' Sides w ∧
    (Function.Injective (Zc (n := n)) ∧ Set.InjOn (fun s : Ce 2 n × Ce 2 n => Zs s.1 s.2) (Sides w) ∧ Disjoint (Zc '' {c : Ce 2 n | 0 < TT c w}) ((fun s => Zs s.1 s.2) '' Sides w)) ∧
    (∀ S ∈ Facets (ext (vx (n := n)) w), S.ncard = 4 ∧ LinearIndependent ℝ (fun i : S => ext (vx (n := n)) w i)) ∧
    (Facets (ext (vx (n := n)) w)).ncard = {c : Ce 2 n | 0 < TT c w}.ncard + (Sides (n := n) w).ncard ∧
    (∀ c : Ce 2 n, TT c w < 0 ↔ Zc c ∉ Facets (ext (vx (n := n)) w)) ∧
    ∀ S ∈ Facets (ext (vx (n := n)) w), ∀ i ∈ S, IsVertex (ext (vx (n := n)) w) i := by
  classical
  have nn : ∀ (c : Ce 2 n) i, 0 ≤ TT c (vx i) := fun c i => by rw [vx, TT_pv]; exact (A_sign hn _).1
  have p1 : Facets (ext (vx (n := n)) w) = Zc '' {c | 0 < TT c w} ∪ (fun s => Zs s.1 s.2) '' Sides w := by
    have z1 : ∀ (c : Ce 2 n) (r : ℝ), 0 < r → 0 < TT c w → {i | (r • TT c) (ext (vx (n := n)) w i) = 0} = Zc c := by
      intro c r r0 p
      ext i
      rcases i with _ | i
      · simp only [Set.mem_setOf_eq, LinearMap.smul_apply, smul_eq_mul, none_Zc, iff_false]
        exact (mul_pos r0 p).ne'
      · rw [← tz hn c i]
        show r * TT c (vx i) = 0 ↔ _
        simp [r0.ne']
    have z2 : ∀ (c c' : Ce 2 n) (r : ℝ), 0 < r → TT c w < 0 → 0 < TT c' w → {i | (r • (TT c' w • TT c - TT c w • TT c')) (ext (vx (n := n)) w i) = 0} = Zs c c' := by
      intro c c' r r0 m p
      ext i
      rcases i with _ | i
      · simp only [Set.mem_setOf_eq, Zs, Set.mem_insert_iff, true_or, iff_true]
        show r * (TT c' w * TT c w - TT c w * TT c' w) = 0
        ring
      · show r * (TT c' w * TT c (vx i) - TT c w * TT c' (vx i)) = 0 ↔ _
        simp only [Zs, Set.mem_insert_iff, reduceCtorEq, false_or, Set.mem_inter_iff, ← tz hn]
        rw [mul_eq_zero, or_iff_right r0.ne']
        have a1 := mul_nonneg p.le (nn c i)
        have a2 := mul_nonneg (neg_pos.2 m).le (nn c' i)
        constructor
        · intro h
          have b1 : TT c' w * TT c (vx i) = 0 := by linarith
          have b2 : -TT c w * TT c' (vx i) = 0 := by linarith
          exact ⟨(mul_eq_zero.1 b1).resolve_left p.ne', (mul_eq_zero.1 b2).resolve_left (neg_pos.2 m).ne'⟩
        · rintro ⟨h1, h2⟩; rw [h1, h2]; ring
    ext S
    constructor
    · rintro ⟨G, hG, rfl⟩
      rcases (facets_sum hn w hw G).1 hG with ⟨c, p, r, r0, rfl⟩ | ⟨c, c', a, m, p, r, r0, rfl⟩
      · exact .inl ⟨c, p, (z1 c r r0 p).symm⟩
      · exact .inr ⟨(c, c'), ⟨a, m, p⟩, (z2 c c' r r0 m p).symm⟩
    · rintro (⟨c, p, rfl⟩ | ⟨⟨c, c'⟩, ⟨a, m, p⟩, rfl⟩)
      · exact ⟨(1 : ℝ) • TT c, (facets_sum hn w hw _).2 (.inl ⟨c, p, 1, one_pos, rfl⟩), (z1 c 1 one_pos p).symm⟩
      · exact ⟨(1 : ℝ) • (TT c' w • TT c - TT c w • TT c'), (facets_sum hn w hw _).2 (.inr ⟨c, c', a, m, p, 1, one_pos, rfl⟩), (z2 c c' 1 one_pos m p).symm⟩
  have i2 : Set.InjOn (fun s : Ce 2 n × Ce 2 n => Zs s.1 s.2) (Sides w) := by
    rintro ⟨c, c'⟩ ⟨a, m, p⟩ ⟨d, d'⟩ ⟨a', m', p'⟩ e
    have e' : Zc c ∩ Zc c' = Zc d ∩ Zc d' := by
      ext i
      rcases i with _ | i
      · simp [none_Zc]
      · have := Set.ext_iff.1 e (some i)
        simpa [Zs] using this
    rcases side_inj hn a a' e' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1.symm h2.symm
    · have q : d = c' := h1
      rw [q] at m'; exact absurd p (not_lt.2 (le_of_lt m'))
  have dj : Disjoint (Zc '' {c : Ce 2 n | 0 < TT c w}) ((fun s => Zs s.1 s.2) '' Sides w) := by
    rw [Set.disjoint_left]
    rintro _ ⟨c, -, rfl⟩ ⟨s, -, e⟩
    exact none_Zc c (e ▸ Set.mem_insert _ _)
  have p3 : ∀ S ∈ Facets (ext (vx (n := n)) w), S.ncard = 4 ∧ LinearIndependent ℝ (fun i : S => ext (vx (n := n)) w i) := by
    intro S hS
    have h4 : S.ncard = 4 := by
      rw [p1] at hS
      rcases hS with ⟨c, -, rfl⟩ | ⟨s, hs, rfl⟩
      · exact Zc_card hn c
      · exact Zs_card hn hs.1
    refine ⟨h4, ?_⟩
    obtain ⟨G, ⟨g0, g1, g2⟩, rfl⟩ := hS
    rw [linearIndependent_iff_card_eq_finrank_span, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, h4, Set.finrank]
    have r : Set.range (fun i : {i | G (ext (vx (n := n)) w i) = 0} => ext (vx (n := n)) w i) = ext (vx (n := n)) w '' {i | G (ext (vx (n := n)) w i) = 0} := by
      rw [Set.image_eq_range]
    rw [r, g2]
    have hd : finrank ℝ (Sp 2) = 3 + 2 := by simp [Sp, Module.finrank_pi_fintype]
    have := Module.Dual.finrank_ker_add_one_of_ne_zero g0; omega
  refine ⟨p1, ⟨Zc_inj hn, i2, dj⟩, p3, ?_, fun c => ?_, ?_⟩
  · rw [p1, Set.ncard_union_eq dj (Set.toFinite _) (Set.toFinite _), Set.ncard_image_of_injective _ (Zc_inj hn), i2.ncard_image]
  · rw [p1]
    constructor
    · rintro m (⟨d, p, e⟩ | ⟨s, -, e⟩)
      · rw [Zc_inj hn e] at p; exact absurd m (not_lt.2 (le_of_lt p))
      · exact none_Zc c (e ▸ Set.mem_insert _ _)
    · intro h
      by_contra q
      exact h (.inl ⟨c, lt_of_le_of_ne (not_lt.1 q) (Ne.symm (hw c)), rfl⟩)
  · intro S hS i hi
    have li := (p3 S hS).2
    obtain ⟨G, ⟨g0, g1, g2⟩, rfl⟩ := hS
    exact vertex_of_facet _ G g1 li i hi

end CountingPolytopes.ShortPaper.NewVertex
