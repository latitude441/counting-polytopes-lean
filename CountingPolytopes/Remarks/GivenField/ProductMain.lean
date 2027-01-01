/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.GivenField.ProductBase
public import Library.DimSix.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The product: the vertices and the cells

=== STATEMENTS
`x0`: the fixed vertices, `Adm`: the conditions on the further caps; `sep`: the valid cells separate the vectors; `known`: a vertex is known from its facets.

=== HAND PROOF
A cell with a column that is at least `N1` is in no hole of a further cap. So a valid cell of one pair can be completed by large columns at the other places. Two vertices of one pair are separated in the pair (the four-dimensional case). A vertex of another pair is zero at no three large columns of one row, unless it is a side of the row polygon. A further cap is known from its zero cells by the condition `ker`, and the hole cell shows that no other vertex has the same facets.

=== FIDELITY
A step of the proof of `even_dimensions` in `GivenFieldCount.lean`, which is Theorem 6.2 of the paper for even `d`. The printed proof takes the same way; nobody has compared this module with it line by line. No published result is assumed.
-/

open Module

namespace UniquePolytopes.Product

open PT4.Red PT4.Arith PT4.PapLay

section
variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset PT4.Arith.Ell} {m : ℕ} {B : Type}

variable (m N1 M1 Y C₁) in
/-- the names of the fixed vertices: the sides of the `m` column polygons, the sides of the row polygon, the caps of the `m` pairs -/
abbrev Fx : Type := (Fin m × ZMod (nn N1 Y)) ⊕ ZMod (mm M1) ⊕ (Fin m × Kap {w // w ∈ C₁} N1 M1 Y)

/-- the fixed vertices -/
noncomputable def x0 : Fx N1 M1 Y C₁ m → Sp m
  | .inl (l, t) => emb l (vec N1 M1 Y (fam C₁) (.inl t))
  | .inr (.inl r) => fun j => match j with
    | none => vec N1 M1 Y (fam C₁) (.inr (.inl r)) 0
    | some (.inl _) => 0
    | some (.inr k) => if k = 0 then vec N1 M1 Y (fam C₁) (.inr (.inl r)) 3 else vec N1 M1 Y (fam C₁) (.inr (.inl r)) 4
  | .inr (.inr (l, c)) => emb l (vec N1 M1 Y (fam C₁) (.inr (.inr c)))

/-- the names of the pair `l` -/
def pr (l : Fin m) : Vtx {w // w ∈ C₁} N1 M1 Y → Fx N1 M1 Y C₁ m
  | .inl t => .inl (l, t)
  | .inr (.inl r) => .inr (.inl r)
  | .inr (.inr c) => .inr (.inr (l, c))

theorem x0_pr (l : Fin m) (v : Vtx {w // w ∈ C₁} N1 M1 Y) : x0 (pr l v) = emb l (vec N1 M1 Y (fam C₁) v) := by
  rcases v with t | r | c
  · rfl
  · funext j
    rcases j with _ | ⟨i, k⟩ | k
    · rfl
    · show (0 : ℝ) = if i = l then (if k = 0 then vec N1 M1 Y (fam C₁) (.inr (.inl r)) 1 else vec N1 M1 Y (fam C₁) (.inr (.inl r)) 2) else 0
      simp [vec]
    · rfl
  · rfl

theorem pr_surj (hm : 0 < m) (a : Fx N1 M1 Y C₁ m) : ∃ l v, a = pr l v := by
  rcases a with ⟨l, t⟩ | r | ⟨l, c⟩
  exacts [⟨l, .inl t, rfl⟩, ⟨⟨0, hm⟩, .inr (.inl r), rfl⟩, ⟨l, .inr (.inr c), rfl⟩]

variable (N1 Y) in
/-- the form of a cell of the product -/
noncomputable def PhiC (t : Fin m → ZMod (nn N1 Y)) (r : ZMod (mm M1)) : Dual ℝ (Sp m) := Phi (fun i => col N1 Y (t i).val) (r.val : ℝ)

theorem PhiC_emb (t : Fin m → ZMod (nn N1 Y)) (r : ZMod (mm M1)) (l : Fin m) (e : Fin 5 → ℝ) : PhiC N1 Y t r (emb l e) = TT N1 M1 Y (t l) r e := Phi_emb _ _ _ _

theorem PhiC_pr (t : Fin m → ZMod (nn N1 Y)) (r : ZMod (mm M1)) (l : Fin m) (v : Vtx {w // w ∈ C₁} N1 M1 Y) :
    PhiC N1 Y t r (x0 (pr l v)) = TT N1 M1 Y (t l) r (vec N1 M1 Y (fam C₁) v) := by rw [x0_pr, PhiC_emb]

variable (N1 M1 Y C₁) in
/-- the valid cells: in no hole of a cap of a pair and in no hole of a further cap -/
def Vd (W : B → Sp m) (t : Fin m → ZMod (nn N1 Y)) (r : ZMod (mm M1)) : Prop := (∀ l, ok N1 M1 Y (fam C₁) (t l) r) ∧ ∀ b, 0 ≤ PhiC N1 Y t r (W b)

variable (N1 M1 Y C₁) in
/-- the conditions on the further caps `W b`: each has a hole cell; where it is not positive, all pairs of the cell are valid, all columns are smaller than `N1`, and the other further caps are positive;
and it is known from its zero cells, up to a factor -/
structure Adm (W : B → Sp m) : Prop where
  neg : ∀ b, ∃ t : Fin m → ZMod (nn N1 Y), ∃ r : ZMod (mm M1), PhiC N1 Y t r (W b) < 0
  box : ∀ b (t : Fin m → ZMod (nn N1 Y)) (r : ZMod (mm M1)), PhiC N1 Y t r (W b) ≤ 0 →
    (∀ l, ok N1 M1 Y (fam C₁) (t l) r) ∧ (∀ l, col N1 Y (t l).val < N1) ∧ ∀ b', b' ≠ b → 0 < PhiC N1 Y t r (W b')
  ker : ∀ b (y : Sp m), (∀ (t : Fin m → ZMod (nn N1 Y)) (r : ZMod (mm M1)), PhiC N1 Y t r (W b) = 0 → PhiC N1 Y t r y = 0) → ∃ c : ℝ, y = c • W b

variable {W : B → Sp m}

/-- a cell with a column that is at least `N1` is valid, and all further caps are positive there -/
theorem Adm.big (hW : Adm N1 M1 Y C₁ W) {t : Fin m → ZMod (nn N1 Y)} {r : ZMod (mm M1)} (h : ∀ l, ok N1 M1 Y (fam C₁) (t l) r) {i : Fin m} (hi : (N1 : ℝ) ≤ col N1 Y (t i).val) :
    Vd N1 M1 Y C₁ W t r ∧ ∀ b, 0 < PhiC N1 Y t r (W b) := by
  have p : ∀ b, 0 < PhiC N1 Y t r (W b) := fun b => by
    by_contra hc
    exact absurd ((hW.box b t r (not_lt.1 hc)).2.1 i) (not_lt.2 hi)
  exact ⟨⟨h, fun b => (p b).le⟩, p⟩

/-- a cell of a pair, completed with large columns at the other places -/
def cx (l : Fin m) (t c : ZMod (nn N1 Y)) : Fin m → ZMod (nn N1 Y) := fun i => if i = l then t else c

/-- the fixed vertices and the further caps -/
noncomputable def XX (W : B → Sp m) : Fx N1 M1 Y C₁ m ⊕ B → Sp m := Sum.elim x0 W

theorem fix_val (hs : System N1 M1 Y C₁) {t : Fin m → ZMod (nn N1 Y)} {r : ZMod (mm M1)} (h : ∀ l, ok N1 M1 Y (fam C₁) (t l) r) (l : Fin m) (v : Vtx {w // w ∈ C₁} N1 M1 Y) :
    0 ≤ PhiC N1 Y t r (x0 (pr l v)) ∧ (PhiC N1 Y t r (x0 (pr l v)) = 0 ↔ Inc N1 M1 Y (fam C₁) (t l) r v) := by
  rw [PhiC_pr]; exact PT4.Cls.form_val (sys0 hs) (h l) v

/-- at each place and in each row three large columns are valid; the other places have a large column -/
theorem three_big (hs : System N1 M1 Y C₁) (hm : 2 ≤ m) (hW : Adm N1 M1 Y C₁ W) (l : Fin m) (r : ZMod (mm M1)) :
    ∃ c1 c2 c3 c : ZMod (nn N1 Y), c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 ∧ (∀ d, (d = c1 ∨ d = c2 ∨ d = c3) → ok N1 M1 Y (fam C₁) d r) ∧
      (∀ t, ok N1 M1 Y (fam C₁) t r → Vd N1 M1 Y C₁ W (cx l t c) r ∧ ∀ b, 0 < PhiC N1 Y (cx l t c) r (W b)) := by
  obtain ⟨c, c', o1, o2, o3, n1, n2, g1, g2, g3⟩ := big (sys0 hs) r
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  obtain ⟨i, hi⟩ := exists_ne l
  refine ⟨c, c + 1, c', c, ?_, n1.symm, n2.symm, ?_, fun t ht => ?_⟩
  · intro h
    exact nz1 (n := nn N1 Y) (by simp only [nn]; omega) (by linear_combination -h)
  · rintro d (rfl | rfl | rfl) <;> assumption
  · refine hW.big (i := i) (fun j => ?_) (by simp only [cx, hi, ite_false]; exact g1)
    simp only [cx]; split_ifs
    exacts [ht, o1]

/-- the valid cells separate the vectors -/
theorem sep (hs : System N1 M1 Y C₁) (hm : 2 ≤ m) (hW : Adm N1 M1 Y C₁ W) (y : Sp m) (h : ∀ t r, Vd N1 M1 Y C₁ W t r → PhiC N1 Y t r y = 0) : y = 0 := by
  have hg : PT4.Arith.Good N1 Y := hs.hY
  have colz : ∀ l : Fin m, y (some (.inl (l, 0))) = 0 ∧ y (some (.inl (l, 1))) = 0 := by
    intro l
    obtain ⟨c1, c2, c3, c, n1, n2, n3, o, v⟩ := three_big hs hm hW l 0
    obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ d : ZMod (nn N1 Y), PhiC (M1 := M1) N1 Y (cx l d c) 0 y = A + y (some (.inl (l, 0))) * col N1 Y d.val + y (some (.inl (l, 1))) * col N1 Y d.val ^ 2 := by
      refine ⟨y none + ∑ i ∈ {l}ᶜ, (y (some (.inl (i, 0))) * col N1 Y c.val + y (some (.inl (i, 1))) * col N1 Y c.val ^ 2) + y (some (.inr 0)) * ((0 : ZMod (mm M1)).val : ℝ) + y (some (.inr 1)) * ((0 : ZMod (mm M1)).val : ℝ) ^ 2, fun d => ?_⟩
      rw [PhiC, Phi_apply, Fintype.sum_eq_add_sum_compl l]
      have : ∀ i ∈ ({l}ᶜ : Finset (Fin m)), y (some (.inl (i, 0))) * col N1 Y (cx l d c i).val + y (some (.inl (i, 1))) * col N1 Y (cx l d c i).val ^ 2 =
          y (some (.inl (i, 0))) * col N1 Y c.val + y (some (.inl (i, 1))) * col N1 Y c.val ^ 2 := by
        intro i hi
        have : i ≠ l := by simpa using hi
        simp only [cx, this, ite_false]
      rw [Finset.sum_congr rfl this]
      simp only [cx, ite_true]; ring
    have ne : ∀ a b : ZMod (nn N1 Y), a ≠ b → col N1 Y a.val - col N1 Y b.val ≠ 0 := fun a b hab h0 =>
      hab (ZMod.val_injective _ (col_inj hg (ZMod.val_lt a) (ZMod.val_lt b) (sub_eq_zero.1 h0)))
    have e1 := (hA c1).symm.trans (h _ _ (v c1 (o c1 (.inl rfl))).1)
    have e2 := (hA c2).symm.trans (h _ _ (v c2 (o c2 (.inr (.inl rfl)))).1)
    have e3 := (hA c3).symm.trans (h _ _ (v c3 (o c3 (.inr (.inr rfl)))).1)
    have f1 : y (some (.inl (l, 0))) + y (some (.inl (l, 1))) * (col N1 Y c1.val + col N1 Y c2.val) = 0 := mul_left_cancel₀ (ne _ _ n1) (by linear_combination e1 - e2)
    have f2 : y (some (.inl (l, 0))) + y (some (.inl (l, 1))) * (col N1 Y c1.val + col N1 Y c3.val) = 0 := mul_left_cancel₀ (ne _ _ n2) (by linear_combination e1 - e3)
    have f3 : y (some (.inl (l, 1))) = 0 := mul_left_cancel₀ (ne _ _ n3) (by linear_combination f1 - f2)
    exact ⟨by rw [f3] at f1; linarith, f3⟩
  have rz : ∀ r : ℕ, r < mm M1 → y none + y (some (.inr 0)) * r + y (some (.inr 1)) * (r : ℝ) ^ 2 = 0 := by
    intro r hr
    obtain ⟨c1, _, _, c, _, _, _, o, v⟩ := three_big hs hm hW ⟨0, by omega⟩ (r : ZMod (mm M1))
    have e := h _ _ (v c1 (o c1 (.inl rfl))).1
    rw [PhiC, Phi_apply, vr hr] at e
    simp only [colz, zero_mul, add_zero, Finset.sum_const_zero] at e
    exact e
  have r0 := rz 0 (by simp only [mm]; omega)
  have r1 := rz 1 (by simp only [mm]; omega)
  have r2 := rz 2 (by simp only [mm]; omega)
  push_cast at r0 r1 r2
  funext j
  rcases j with _ | ⟨i, k⟩ | k
  · show y none = 0; linarith
  · fin_cases k
    exacts [(colz i).1, (colz i).2]
  · fin_cases k
    · show y (some (.inr 0)) = 0; linarith
    · show y (some (.inr 1)) = 0; linarith

/-- each valid cell has values at least 0 at all vertices -/
theorem all_nonneg (hs : System N1 M1 Y C₁) (hm : 2 ≤ m) {t : Fin m → ZMod (nn N1 Y)} {r : ZMod (mm M1)} (h : Vd N1 M1 Y C₁ W t r) (a : Fx N1 M1 Y C₁ m ⊕ B) :
    0 ≤ PhiC N1 Y t r (XX W a) := by
  rcases a with a | b
  · obtain ⟨l, v, rfl⟩ := pr_surj (by omega) a
    exact (fix_val hs h.1 l v).1
  · exact h.2 b

/-- each vertex is positive at some valid cell at which all further caps are positive -/
theorem some_pos (hs : System N1 M1 Y C₁) (hm : 2 ≤ m) (hW : Adm N1 M1 Y C₁ W) (a : Fx N1 M1 Y C₁ m ⊕ B) :
    ∃ t r, Vd N1 M1 Y C₁ W t r ∧ 0 < PhiC N1 Y t r (XX W a) ∧ ∀ b, 0 < PhiC N1 Y t r (W b) := by
  rcases a with a | b
  · obtain ⟨l, v, rfl⟩ := pr_surj (by omega) a
    obtain ⟨t, r, o, ni⟩ := PT4.Cls.out (sys0 hs) v
    obtain ⟨_, _, _, c, _, _, _, _, h⟩ := three_big hs hm hW l r
    obtain ⟨h1, h2⟩ := h t o
    have e := fix_val hs h1.1 l v
    refine ⟨_, r, h1, lt_of_le_of_ne e.1 fun h0 => ni ?_, h2⟩
    have := e.2.1 h0.symm
    simpa [cx] using this
  · obtain ⟨c1, _, _, c, _, _, _, o, h⟩ := three_big hs hm hW ⟨0, by omega⟩ 0
    obtain ⟨h1, h2⟩ := h c1 (o c1 (.inl rfl))
    exact ⟨_, 0, h1, h2 b, h2⟩

/-- each fixed vertex of a pair has a valid cell of the pair in its facets -/
theorem some_zero (hs : System N1 M1 Y C₁) (v : Vtx {w // w ∈ C₁} N1 M1 Y) : ∃ t r, ok N1 M1 Y (fam C₁) t r ∧ Inc N1 M1 Y (fam C₁) t r v := by
  have L := PT4.Cls.layout0 (sys0 hs)
  rcases v with i | j | c
  · obtain ⟨r, o, -⟩ := L.colu i 0 0
    exact ⟨i, r, o, .inl rfl⟩
  · obtain ⟨t, o, -⟩ := L.row j 0 0
    exact ⟨t, j, o, .inl rfl⟩
  · by_contra hc
    push Not at hc
    have no : ∀ t r, ¬ rim N1 M1 Y (fam C₁) c t r := fun t r h => hc t r (L.rim_ok c t r h) h
    obtain ⟨k, hk⟩ := L.ker c ![1, 0, 0, 0, 0] fun t r h => absurd h (no t r)
    obtain ⟨k', hk'⟩ := L.ker c ![0, 1, 0, 0, 0] fun t r h => absurd h (no t r)
    have a0 := congrFun hk 0; have a1 := congrFun hk 1; have b1 := congrFun hk' 1
    simp only [Pi.smul_apply, smul_eq_mul] at a0 a1 b1
    simp at a0 a1 b1
    rcases a1 with h | h
    · rw [h] at a0; simp at a0
    · rw [h] at b1; simp at b1

/-- a vertex is known from its facets -/
theorem known (hs : System N1 M1 Y C₁) (hm : 2 ≤ m) (hW : Adm N1 M1 Y C₁ W) (a j : Fx N1 M1 Y C₁ m ⊕ B)
    (h : ∀ t r, Vd N1 M1 Y C₁ W t r → PhiC N1 Y t r (XX W a) = 0 → PhiC N1 Y t r (XX W j) = 0) : j = a := by
  rcases a with a | b
  · obtain ⟨l, v, rfl⟩ := pr_surj (by omega) a
    -- the cells of the pair l
    have cell : ∀ t r, ok N1 M1 Y (fam C₁) t r → Inc N1 M1 Y (fam C₁) t r v → ∃ c, (∀ i, i ≠ l → cx l t c i = c) ∧ Vd N1 M1 Y C₁ W (cx l t c) r ∧
        PhiC N1 Y (cx l t c) r (XX W j) = 0 ∧ ∀ b, 0 < PhiC N1 Y (cx l t c) r (W b) := by
      intro t r o i
      obtain ⟨_, _, _, c, _, _, _, _, g⟩ := three_big hs hm hW l r
      obtain ⟨g1, g2⟩ := g t o
      refine ⟨c, fun i hi => by simp [cx, hi], g1, h _ _ g1 ?_, g2⟩
      refine (fix_val hs g1.1 l v).2.2 ?_
      simpa [cx] using i
    rcases j with j | b
    · obtain ⟨l', v', rfl⟩ := pr_surj (by omega) j
      have same : ∀ v'', (pr l' v' : Fx N1 M1 Y C₁ m) = pr l v'' → (Sum.inl (pr l' v') : Fx N1 M1 Y C₁ m ⊕ B) = Sum.inl (pr l v) := by
        intro v'' e
        rw [e] at cell ⊢
        rw [PT4.Cls.known (sys0 hs) v v'' fun t r o i => ?_]
        obtain ⟨c, -, g1, g2, -⟩ := cell t r o i
        have := (fix_val hs g1.1 l v'').2.1 g2
        simpa [cx] using this
      by_cases hl : l' = l
      · exact same v' (by rw [hl])
      by_cases nr : ∃ q, v' = .inr (.inl q)
      · obtain ⟨q, rfl⟩ := nr
        exact same (.inr (.inl q)) rfl
      push Not at nr
      · exfalso
        obtain ⟨t, r, o, i⟩ := some_zero hs v
        obtain ⟨c1, c2, o1, o2, o3, n1, n2, g1, g2, g3⟩ := big (sys0 hs) r
        have n0 : c1 ≠ c1 + 1 := fun h => nz1 (n := nn N1 Y) (by simp only [nn]; omega) (by linear_combination -h)
        -- the pair l' can have three large columns in the row r
        have inc : ∀ d, ok N1 M1 Y (fam C₁) d r → (N1 : ℝ) ≤ col N1 Y d.val → Inc N1 M1 Y (fam C₁) d r v' := by
          intro d od gd
          let s : Fin m → ZMod (nn N1 Y) := fun i => if i = l' then d else if i = l then t else c1
          have sl' : s l' = d := by simp [s]
          have sl : s l = t := by simp [s, Ne.symm hl]
          have os : ∀ i, ok N1 M1 Y (fam C₁) (s i) r := by
            intro i; simp only [s]; split_ifs
            exacts [od, o, o1]
          have V := (hW.big (i := l') os (by rw [sl']; exact gd)).1
          have e := (fix_val hs V.1 l' v').2.1 (h _ _ V ((fix_val hs V.1 l v).2.2 (by rw [sl]; exact i)))
          rwa [sl'] at e
        have i1 := inc _ o1 g1
        have i2 := inc _ o2 g2
        have i3 := inc _ o3 g3
        rcases v' with q | q | q
        · rcases i1 with a1 | a1 <;> rcases i2 with a2 | a2 <;> rcases i3 with a3 | a3
          · exact n0 (a1.trans a2.symm)
          · exact n0 (a1.trans a2.symm)
          · exact n1 (a3.trans a1.symm)
          · exact n2 (a3.trans a2.symm)
          · exact n2 (a3.trans a2.symm)
          · exact n1 (a3.trans a1.symm)
          · exact n0 (a1.trans a2.symm)
          · exact n0 (a1.trans a2.symm)
        · exact nr q rfl
        · have hg : PT4.Arith.Good N1 Y := hs.hY
          have ne : ∀ a b : ZMod (nn N1 Y), a ≠ b → col N1 Y a.val - col N1 Y b.val ≠ 0 := fun a b hab h0 =>
            hab (ZMod.val_injective _ (col_inj hg (ZMod.val_lt a) (ZMod.val_lt b) (sub_eq_zero.1 h0)))
          have la := (PT4.Cls.cap_pos (sys0 hs) q).1
          simp only [Inc, rim, PT4.Arith.val, PT4.Arith.Ell.F] at i1 i2 i3
          have f1 : (cap N1 M1 Y (fam C₁) q).la * (col N1 Y c1.val + col N1 Y (c1 + 1).val - 2 * (cap N1 M1 Y (fam C₁) q).c) = 0 := mul_left_cancel₀ (ne _ _ n0) (by linear_combination i1 - i2)
          have f2 : (cap N1 M1 Y (fam C₁) q).la * (col N1 Y c1.val + col N1 Y c2.val - 2 * (cap N1 M1 Y (fam C₁) q).c) = 0 := mul_left_cancel₀ (ne _ _ n1.symm) (by linear_combination i1 - i3)
          have f3 := (mul_eq_zero.1 f1).resolve_left la.ne'
          have f4 := (mul_eq_zero.1 f2).resolve_left la.ne'
          exact ne _ _ n2 (by linarith)
    · exfalso
      obtain ⟨t, r, o, i⟩ := some_zero hs v
      obtain ⟨c, -, -, g2, g3⟩ := cell t r o i
      exact (g3 b).ne' g2
  · obtain ⟨c, hc⟩ := hW.ker b (XX W j) fun t r h0 => by
      obtain ⟨o1, -, o3⟩ := hW.box b t r h0.le
      refine h t r ⟨o1, fun b' => ?_⟩ h0
      by_cases hb : b' = b
      · subst hb; exact h0.ge
      · exact (o3 b' hb).le
    by_contra ne
    obtain ⟨t, r, h1, h2, h3⟩ := some_pos hs hm hW j
    have cpos : 0 < c := by
      rw [hc, map_smul, smul_eq_mul] at h2
      exact (mul_pos_iff_of_pos_right (h3 b)).1 h2
    obtain ⟨t', r', h4⟩ := hW.neg b
    obtain ⟨o1, -, o3⟩ := hW.box b t' r' h4.le
    have h5 : 0 ≤ PhiC N1 Y t' r' (XX W j) := by
      rcases j with j | b'
      · obtain ⟨l, v, rfl⟩ := pr_surj (by omega) j
        exact (fix_val hs o1 l v).1
      · exact (o3 b' fun e => ne (by rw [e])).le
    rw [hc, map_smul, smul_eq_mul] at h5
    nlinarith

end

end UniquePolytopes.Product
