/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.GivenField.PairPart
public import CountingPolytopes.Remarks.GivenField.ProductUnique

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The product with a segment: the vertices and the cells

=== STATEMENTS
`Sq m`: the space of the functions of `m` columns, one row and one sign, of dimension `2m + 4`; `Ps t r s`: the form of a cell with the sign `s`; `y0`: the fixed vertices, that is the vertices of the product of the polygons and the two ends of the segment; `Adm`: the conditions on the further caps; `sep`: the valid cells separate the vectors; `known`: a vertex is known from its facets; `hpoly`: the vertices are the vertex vectors of a polytope of dimension `2m + 3`.

=== HAND PROOF
Let `Q` be a set of valid cells of the pair with the properties of `Part`, such that no further cap is `<= 0` at a cell of the product with one pair in `Q`. A cell of the product is valid if all its pairs are valid and one of them is in `Q`, for both signs. The two signs separate the segment coordinate. For the product the proof of the even case applies with cells of `Q` in place of the large columns: in each row `Q` has three columns, two of them neighbours. So two fixed vertices have different facets. An end of the segment is zero at all cells of one sign, and no other vertex is. A further cap is known from its zero cells by `ker`, and its hole cell shows that no other vertex has the same facets. The sum of the forms of the valid cells is positive at all vertices, and the sum of the forms that are zero at a vertex is positive at all others.

=== FIDELITY
A step of the proof of `odd_dimensions` in `OddFieldCount.lean`, which is Theorem 6.2 of the paper for odd `d`. The printed proof takes the same way; nobody has compared this module with it line by line. No published result is assumed.
-/

open Module

namespace UniquePolytopes.Seg

open PT4.Red PT4.Arith PT4.PapLay UniquePolytopes.Product
open PT4.Cls (Part)

/-- the functions of the columns, the row and the sign -/
abbrev Sq (m : ℕ) : Type := Sp m × ℝ

/-- the two signs -/
def sg (s : Bool) : ℝ := if s then 1 else -1

@[simp] theorem sg_true : sg true = 1 := rfl
@[simp] theorem sg_false : sg false = -1 := rfl

/-- the constant function 1 -/
def one (m : ℕ) : Sp m := Pi.single none 1

theorem Phi_one {m : ℕ} (x : Fin m → ℝ) (z : ℝ) : Phi x z (one m) = 1 := by
  rw [Phi_apply]; simp [one]

theorem finrank_Sq (m : ℕ) : finrank ℝ (Sq m) = 2 * m + 4 := by rw [Module.finrank_prod, finrank_Sp]; simp

section
variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset PT4.Arith.Ell} {m : ℕ} {B : Type}

variable (N1 Y) in
/-- the form of a cell of the product with the segment -/
noncomputable def Ps (t : Fin m → ZMod (nn N1 Y)) (r : ZMod (mm M1)) (s : Bool) : Dual ℝ (Sq m) :=
  (PhiC N1 Y t r).comp (LinearMap.fst ℝ (Sp m) ℝ) + sg s • LinearMap.snd ℝ (Sp m) ℝ

theorem Ps_apply (t : Fin m → ZMod (nn N1 Y)) (r : ZMod (mm M1)) (s : Bool) (y : Sq m) : Ps N1 Y t r s y = PhiC N1 Y t r y.1 + sg s * y.2 := rfl

variable (m N1 M1 Y C₁) in
/-- the names of the fixed vertices -/
abbrev Fs : Type := Fx N1 M1 Y C₁ m ⊕ Bool

/-- the fixed vertices: those of the product, and the two ends of the segment -/
noncomputable def y0 : Fs N1 M1 Y C₁ m → Sq m
  | .inl a => (x0 a, 0)
  | .inr s => (one m, sg s)

theorem Ps_fix (t : Fin m → ZMod (nn N1 Y)) (r : ZMod (mm M1)) (s : Bool) (a : Fx N1 M1 Y C₁ m) : Ps N1 Y t r s (y0 (.inl a)) = PhiC N1 Y t r (x0 a) := by
  rw [Ps_apply]; simp [y0]

theorem Ps_end (t : Fin m → ZMod (nn N1 Y)) (r : ZMod (mm M1)) (s s' : Bool) : Ps N1 Y t r s (y0 (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) (.inr s')) = if s = s' then 2 else 0 := by
  rw [Ps_apply]
  simp only [y0, PhiC, Phi_one]
  cases s <;> cases s' <;> norm_num

variable (N1 M1 Y C₁) in
/-- the valid cells -/
def Vd (W : B → Sq m) (t : Fin m → ZMod (nn N1 Y)) (r : ZMod (mm M1)) (s : Bool) : Prop := (∀ l, ok N1 M1 Y (fam C₁) (t l) r) ∧ ∀ b, 0 ≤ Ps N1 Y t r s (W b)

variable (N1 M1 Y C₁) in
/-- the conditions on the further caps `W b`: each has a hole cell; where it is not positive, all pairs of the cell are valid, none of them is in `Q`, and the other further caps are positive;
and it is known from its zero cells, up to a factor -/
structure Adm (Q : ZMod (nn N1 Y) → ZMod (mm M1) → Prop) (W : B → Sq m) : Prop where
  neg : ∀ b, ∃ t : Fin m → ZMod (nn N1 Y), ∃ r : ZMod (mm M1), ∃ s, Ps N1 Y t r s (W b) < 0
  box : ∀ b (t : Fin m → ZMod (nn N1 Y)) (r : ZMod (mm M1)) s, Ps N1 Y t r s (W b) ≤ 0 →
    (∀ l, ok N1 M1 Y (fam C₁) (t l) r) ∧ (∀ l, ¬ Q (t l) r) ∧ ∀ b', b' ≠ b → 0 < Ps N1 Y t r s (W b')
  ker : ∀ b (y : Sq m), (∀ (t : Fin m → ZMod (nn N1 Y)) (r : ZMod (mm M1)) s, Ps N1 Y t r s (W b) = 0 → Ps N1 Y t r s y = 0) → ∃ c : ℝ, y = c • W b

variable {Q : ZMod (nn N1 Y) → ZMod (mm M1) → Prop} {W : B → Sq m}

/-- a cell with one pair in `Q` is valid, and all further caps are positive there -/
theorem Adm.big (hW : Adm N1 M1 Y C₁ Q W) {t : Fin m → ZMod (nn N1 Y)} {r : ZMod (mm M1)} (s : Bool) (h : ∀ l, ok N1 M1 Y (fam C₁) (t l) r) {i : Fin m} (hi : Q (t i) r) :
    Vd N1 M1 Y C₁ W t r s ∧ ∀ b, 0 < Ps N1 Y t r s (W b) := by
  have p : ∀ b, 0 < Ps N1 Y t r s (W b) := fun b => by
    by_contra hc
    exact (hW.box b t r s (not_lt.1 hc)).2.1 i hi
  exact ⟨⟨h, fun b => (p b).le⟩, p⟩

theorem fix_val' (hs : System N1 M1 Y C₁) {t : Fin m → ZMod (nn N1 Y)} {r : ZMod (mm M1)} (h : ∀ l, ok N1 M1 Y (fam C₁) (t l) r) (s : Bool) (l : Fin m) (v : Vtx {w // w ∈ C₁} N1 M1 Y) :
    0 ≤ Ps N1 Y t r s (y0 (.inl (pr l v))) ∧ (Ps N1 Y t r s (y0 (.inl (pr l v))) = 0 ↔ Inc N1 M1 Y (fam C₁) (t l) r v) := by
  rw [Ps_fix]; exact fix_val hs h l v

/-- a cell of `Q` at the place `l` and a cell of `Q` at the other places -/
theorem cell_Q (q : Part N1 M1 Y (fam C₁) Q) (hW : Adm N1 M1 Y C₁ Q W) (l : Fin m) {t c : ZMod (nn N1 Y)} {r : ZMod (mm M1)} (s : Bool) (ht : Q t r) (hc : Q c r) :
    Vd N1 M1 Y C₁ W (cx l t c) r s ∧ ∀ b, 0 < Ps N1 Y (cx l t c) r s (W b) := by
  refine hW.big (i := l) s (fun j => ?_) (by simpa [cx] using ht)
  simp only [cx]; split_ifs
  exacts [q.sub _ _ ht, q.sub _ _ hc]

/-- the cells with all pairs in `Q` separate the functions of the product -/
theorem sepQ (hs : System N1 M1 Y C₁) (hm : 0 < m) (q : Part N1 M1 Y (fam C₁) Q) (y : Sp m) (h : ∀ l t c r, Q t r → Q c r → PhiC N1 Y (cx l t c) r y = 0) : y = 0 := by
  have hg : PT4.Arith.Good N1 Y := hs.hY
  have colz : ∀ l : Fin m, y (some (.inl (l, 0))) = 0 ∧ y (some (.inl (l, 1))) = 0 := by
    intro l
    obtain ⟨c1, c3, o1, o2, o3, n1, n2⟩ := q.nb 0
    obtain ⟨c2, hc2⟩ : ∃ c2, c2 = c1 + 1 := ⟨_, rfl⟩
    rw [← hc2] at o2 n2
    have n0 : c1 ≠ c2 := fun h => nz1 (n := nn N1 Y) (by simp only [nn]; omega) (by linear_combination -hc2 - h)
    obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ d : ZMod (nn N1 Y), PhiC (M1 := M1) N1 Y (cx l d c1) 0 y = A + y (some (.inl (l, 0))) * col N1 Y d.val + y (some (.inl (l, 1))) * col N1 Y d.val ^ 2 := by
      refine ⟨y none + ∑ i ∈ {l}ᶜ, (y (some (.inl (i, 0))) * col N1 Y c1.val + y (some (.inl (i, 1))) * col N1 Y c1.val ^ 2) + y (some (.inr 0)) * ((0 : ZMod (mm M1)).val : ℝ) + y (some (.inr 1)) * ((0 : ZMod (mm M1)).val : ℝ) ^ 2, fun d => ?_⟩
      rw [PhiC, Phi_apply, Fintype.sum_eq_add_sum_compl l]
      have : ∀ i ∈ ({l}ᶜ : Finset (Fin m)), y (some (.inl (i, 0))) * col N1 Y (cx l d c1 i).val + y (some (.inl (i, 1))) * col N1 Y (cx l d c1 i).val ^ 2 =
          y (some (.inl (i, 0))) * col N1 Y c1.val + y (some (.inl (i, 1))) * col N1 Y c1.val ^ 2 := by
        intro i hi
        have : i ≠ l := by simpa using hi
        simp only [cx, this, ite_false]
      rw [Finset.sum_congr rfl this]
      simp only [cx, ite_true]; ring
    have ne : ∀ a b : ZMod (nn N1 Y), a ≠ b → col N1 Y a.val - col N1 Y b.val ≠ 0 := fun a b hab h0 =>
      hab (ZMod.val_injective _ (col_inj hg (ZMod.val_lt a) (ZMod.val_lt b) (sub_eq_zero.1 h0)))
    have e1 := (hA c1).symm.trans (h l c1 c1 0 o1 o1)
    have e2 := (hA c2).symm.trans (h l c2 c1 0 o2 o1)
    have e3 := (hA c3).symm.trans (h l c3 c1 0 o3 o1)
    have f1 : y (some (.inl (l, 0))) + y (some (.inl (l, 1))) * (col N1 Y c1.val + col N1 Y c2.val) = 0 := mul_left_cancel₀ (ne _ _ n0) (by linear_combination e1 - e2)
    have f2 : y (some (.inl (l, 0))) + y (some (.inl (l, 1))) * (col N1 Y c1.val + col N1 Y c3.val) = 0 := mul_left_cancel₀ (ne _ _ n1.symm) (by linear_combination e1 - e3)
    have f3 : y (some (.inl (l, 1))) = 0 := mul_left_cancel₀ (ne _ _ n2.symm) (by linear_combination f1 - f2)
    exact ⟨by rw [f3] at f1; linarith, f3⟩
  have rz : ∀ r : ℕ, r < mm M1 → y none + y (some (.inr 0)) * r + y (some (.inr 1)) * (r : ℝ) ^ 2 = 0 := by
    intro r hr
    obtain ⟨c1, _, o1, _⟩ := q.nb (r : ZMod (mm M1))
    have e := h ⟨0, hm⟩ c1 c1 _ o1 o1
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

/-- the valid cells separate the vectors -/
theorem sep (hs : System N1 M1 Y C₁) (hm : 0 < m) (q : Part N1 M1 Y (fam C₁) Q) (hW : Adm N1 M1 Y C₁ Q W) (y : Sq m) (h : ∀ t r s, Vd N1 M1 Y C₁ W t r s → Ps N1 Y t r s y = 0) : y = 0 := by
  have a : ∀ l t c r, Q t r → Q c r → PhiC N1 Y (cx l t c) r y.1 = 0 ∧ y.2 = 0 := by
    intro l t c r h1 h2
    have e1 := h _ _ _ (cell_Q q hW l true h1 h2).1
    have e2 := h _ _ _ (cell_Q q hW l false h1 h2).1
    rw [Ps_apply] at e1 e2
    simp only [sg_true, sg_false] at e1 e2
    constructor <;> linarith
  obtain ⟨c1, _, o1, _⟩ := q.nb 0
  exact Prod.ext (sepQ hs hm q y.1 fun l t c r h1 h2 => (a l t c r h1 h2).1) (a ⟨0, hm⟩ _ _ _ o1 o1).2

/-- the fixed vertices and the further caps -/
noncomputable def XX (W : B → Sq m) : Fs N1 M1 Y C₁ m ⊕ B → Sq m := Sum.elim y0 W

/-- each valid cell has values at least 0 at all vertices -/
theorem all_nonneg (hs : System N1 M1 Y C₁) (hm : 0 < m) {t : Fin m → ZMod (nn N1 Y)} {r : ZMod (mm M1)} {s : Bool} (h : Vd N1 M1 Y C₁ W t r s) (a : Fs N1 M1 Y C₁ m ⊕ B) :
    0 ≤ Ps N1 Y t r s (XX W a) := by
  rcases a with (a | s') | b
  · obtain ⟨l, v, rfl⟩ := pr_surj hm a
    exact (fix_val' hs h.1 s l v).1
  · show 0 ≤ Ps N1 Y t r s (y0 (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) (.inr s'))
    rw [Ps_end]; split_ifs <;> norm_num
  · exact h.2 b

/-- each vertex of the pair is not on some cell of `Q` -/
theorem outQ (q : Part N1 M1 Y (fam C₁) Q) (v : Vtx {w // w ∈ C₁} N1 M1 Y) : ∃ t r, Q t r ∧ ¬ Inc N1 M1 Y (fam C₁) t r v := by
  rcases v with i | j | c
  · obtain ⟨t, o, h1, h2⟩ := q.row 0 i (i + 1)
    exact ⟨t, 0, o, fun h => h.elim h1 h2⟩
  · obtain ⟨r, o, h1, h2⟩ := q.colu 0 j (j + 1)
    exact ⟨0, r, o, fun h => h.elim h1 h2⟩
  · exact q.off c

/-- each vertex is positive at some valid cell at which all further caps are positive -/
theorem some_pos (hs : System N1 M1 Y C₁) (hm : 0 < m) (q : Part N1 M1 Y (fam C₁) Q) (hW : Adm N1 M1 Y C₁ Q W) (a : Fs N1 M1 Y C₁ m ⊕ B) :
    ∃ t r s, Vd N1 M1 Y C₁ W t r s ∧ 0 < Ps N1 Y t r s (XX W a) ∧ ∀ b, 0 < Ps N1 Y t r s (W b) := by
  rcases a with (a | s) | b
  · obtain ⟨l, v, rfl⟩ := pr_surj hm a
    obtain ⟨t, r, o, ni⟩ := outQ q v
    obtain ⟨h1, h2⟩ := cell_Q q hW l true o o
    have e := fix_val' hs h1.1 true l v
    refine ⟨_, r, true, h1, lt_of_le_of_ne e.1 fun h0 => ni ?_, h2⟩
    simpa [cx] using e.2.1 h0.symm
  · obtain ⟨c1, _, o1, _⟩ := q.nb 0
    obtain ⟨h1, h2⟩ := cell_Q q hW ⟨0, hm⟩ s o1 o1
    refine ⟨_, 0, s, h1, ?_, h2⟩
    show 0 < Ps N1 Y _ _ s (y0 (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) (.inr s))
    rw [Ps_end]; norm_num
  · obtain ⟨c1, _, o1, _⟩ := q.nb 0
    obtain ⟨h1, h2⟩ := cell_Q q hW ⟨0, hm⟩ true o1 o1
    exact ⟨_, 0, true, h1, h2 b, h2⟩

/-- each vertex of the pair is on some cell of `Q` -/
theorem zeroQ (hs : System N1 M1 Y C₁) (q : Part N1 M1 Y (fam C₁) Q) (v : Vtx {w // w ∈ C₁} N1 M1 Y) : ∃ t r, Q t r ∧ Inc N1 M1 Y (fam C₁) t r v := by
  rcases v with i | j | c
  · obtain ⟨r, o, -⟩ := q.colu i 0 0
    exact ⟨i, r, o, .inl rfl⟩
  · obtain ⟨t, o, -⟩ := q.row j 0 0
    exact ⟨t, j, o, .inl rfl⟩
  · obtain ⟨t, r, -, h⟩ := some_zero hs (.inr (.inr c))
    exact ⟨t, r, q.rim_ok c t r h, h⟩

/-- a vertex of the pair is known from its cells in `Q` -/
theorem knownQ (hs : System N1 M1 Y C₁) (q : Part N1 M1 Y (fam C₁) Q) (v v' : Vtx {w // w ∈ C₁} N1 M1 Y) (h : ∀ t r, Q t r → Inc N1 M1 Y (fam C₁) t r v → Inc N1 M1 Y (fam C₁) t r v') : v = v' := by
  have L := PT4.Cls.layout0 (sys0 hs)
  have hg : PT4.Arith.Good N1 Y := hs.hY
  have fv := fun t r o => PT4.Cls.form_val (sys0 hs) (q.sub t r o)
  obtain ⟨t0, r0, o0, i0⟩ := zeroQ hs q v
  -- the vector of `v'` is a multiple of the vector of `v`
  have K : ∃ k : ℝ, vec N1 M1 Y (fam C₁) v' = k • vec N1 M1 Y (fam C₁) v := by
    have z : ∀ t r, Q t r → Inc N1 M1 Y (fam C₁) t r v → TT N1 M1 Y t r (vec N1 M1 Y (fam C₁) v') = 0 := fun t r o i => (fv t r o v').2.2 (h t r o i)
    rcases v with i | j | c
    · exact PT4.Cls.partV L q i _ fun t r o hi => z t r o hi
    · exact PT4.Cls.partU L q j _ fun t r o hi => z t r o hi
    · exact L.ker c _ fun t r hr => z t r (q.rim_ok c t r hr) hr
  obtain ⟨k, hk⟩ := K
  obtain ⟨t1, r1, o1, n1⟩ := outQ q v'
  have k0 : k ≠ 0 := by
    rintro rfl
    refine n1 ((fv t1 r1 o1 v').2.1 ?_)
    rw [hk]; simp [TT, T]
  refine PT4.Cls.known (sys0 hs) v v' fun t r o i => ?_
  have a := PT4.Cls.form_val (sys0 hs) o v'
  have b := (PT4.Cls.form_val (sys0 hs) o v).2.2 i
  refine a.2.1 ?_
  rw [hk]
  have : TT N1 M1 Y t r (k • vec N1 M1 Y (fam C₁) v) = k * TT N1 M1 Y t r (vec N1 M1 Y (fam C₁) v) := by simp only [TT, T, Pi.smul_apply, smul_eq_mul]; ring
  rw [this, b, mul_zero]

/-- a vertex is known from its facets -/
theorem known (hs : System N1 M1 Y C₁) (hm : 0 < m) (q : Part N1 M1 Y (fam C₁) Q) (hW : Adm N1 M1 Y C₁ Q W) (a j : Fs N1 M1 Y C₁ m ⊕ B)
    (h : ∀ t r s, Vd N1 M1 Y C₁ W t r s → Ps N1 Y t r s (XX W a) = 0 → Ps N1 Y t r s (XX W j) = 0) : j = a := by
  rcases a with (a | s0) | b
  · obtain ⟨l, v, rfl⟩ := pr_surj hm a
    -- the cells of the pair l
    have cell : ∀ t c r s, Q t r → Q c r → Inc N1 M1 Y (fam C₁) t r v → Vd N1 M1 Y C₁ W (cx l t c) r s ∧
        Ps N1 Y (cx l t c) r s (XX W j) = 0 ∧ ∀ b, 0 < Ps N1 Y (cx l t c) r s (W b) := by
      intro t c r s o oc i
      obtain ⟨g1, g2⟩ := cell_Q q hW l s o oc
      refine ⟨g1, h _ _ _ g1 ?_, g2⟩
      refine (fix_val' hs g1.1 s l v).2.2 ?_
      simpa [cx] using i
    rcases j with (j | s') | b
    · obtain ⟨l', v', rfl⟩ := pr_surj hm j
      have same : ∀ v'', (pr l' v' : Fx N1 M1 Y C₁ m) = pr l v'' → (Sum.inl (Sum.inl (pr l' v')) : Fs N1 M1 Y C₁ m ⊕ B) = Sum.inl (Sum.inl (pr l v)) := by
        intro v'' e
        rw [e] at cell ⊢
        rw [knownQ hs q v v'' fun t r o i => ?_]
        obtain ⟨g1, g2, -⟩ := cell t t r true o o i
        have := (fix_val' hs g1.1 true l v'').2.1 g2
        simpa [cx] using this
      by_cases hl : l' = l
      · exact same v' (by rw [hl])
      by_cases nr : ∃ q, v' = .inr (.inl q)
      · obtain ⟨p, rfl⟩ := nr
        exact same (.inr (.inl p)) rfl
      push Not at nr
      · exfalso
        obtain ⟨t, r, o, i⟩ := zeroQ hs q v
        obtain ⟨c1, c2, o1, o2, o3, n1, n2⟩ := q.nb r
        have n0 : c1 ≠ c1 + 1 := fun h => nz1 (n := nn N1 Y) (by simp only [nn]; omega) (by linear_combination -h)
        -- the pair l' can have three columns in the row r
        have inc : ∀ d, Q d r → Inc N1 M1 Y (fam C₁) d r v' := by
          intro d od
          obtain ⟨g1, g2, -⟩ := cell t d r true o od i
          have := (fix_val' hs g1.1 true l' v').2.1 g2
          simpa [cx, hl] using this
        have i1 := inc _ o1
        have i2 := inc _ o2
        have i3 := inc _ o3
        rcases v' with p | p | p
        · rcases i1 with a1 | a1 <;> rcases i2 with a2 | a2 <;> rcases i3 with a3 | a3
          · exact n0 (a1.trans a2.symm)
          · exact n0 (a1.trans a2.symm)
          · exact n1 (a3.trans a1.symm)
          · exact n2 (a3.trans a2.symm)
          · exact n2 (a3.trans a2.symm)
          · exact n1 (a3.trans a1.symm)
          · exact n0 (a1.trans a2.symm)
          · exact n0 (a1.trans a2.symm)
        · exact nr p rfl
        · have hg : PT4.Arith.Good N1 Y := hs.hY
          have ne : ∀ a b : ZMod (nn N1 Y), a ≠ b → col N1 Y a.val - col N1 Y b.val ≠ 0 := fun a b hab h0 =>
            hab (ZMod.val_injective _ (col_inj hg (ZMod.val_lt a) (ZMod.val_lt b) (sub_eq_zero.1 h0)))
          have la := (PT4.Cls.cap_pos (sys0 hs) p).1
          simp only [Inc, rim, PT4.Arith.val, PT4.Arith.Ell.F] at i1 i2 i3
          have f1 : (cap N1 M1 Y (fam C₁) p).la * (col N1 Y c1.val + col N1 Y (c1 + 1).val - 2 * (cap N1 M1 Y (fam C₁) p).c) = 0 := mul_left_cancel₀ (ne _ _ n0) (by linear_combination i1 - i2)
          have f2 : (cap N1 M1 Y (fam C₁) p).la * (col N1 Y c1.val + col N1 Y c2.val - 2 * (cap N1 M1 Y (fam C₁) p).c) = 0 := mul_left_cancel₀ (ne _ _ n1.symm) (by linear_combination i1 - i3)
          have f3 := (mul_eq_zero.1 f1).resolve_left la.ne'
          have f4 := (mul_eq_zero.1 f2).resolve_left la.ne'
          exact ne _ _ n2 (by linarith)
    · exfalso
      obtain ⟨t, r, o, i⟩ := zeroQ hs q v
      obtain ⟨-, g2, -⟩ := cell t t r s' o o i
      have g2 : Ps N1 Y (cx l t t) r s' (y0 (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) (.inr s')) = 0 := g2
      rw [Ps_end] at g2; norm_num at g2
    · exfalso
      obtain ⟨t, r, o, i⟩ := zeroQ hs q v
      obtain ⟨-, g2, g3⟩ := cell t t r true o o i
      exact (g3 b).ne' g2
  · -- an end of the segment
    have cell : ∀ l t r, Q t r → Vd N1 M1 Y C₁ W (cx l t t) r (!s0) ∧ Ps N1 Y (cx l t t) r (!s0) (XX W j) = 0 ∧ ∀ b, 0 < Ps N1 Y (cx l t t) r (!s0) (W b) := by
      intro l t r o
      obtain ⟨g1, g2⟩ := cell_Q q hW l (!s0) o o
      refine ⟨g1, h _ _ _ g1 ?_, g2⟩
      show Ps N1 Y _ _ _ (y0 (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) (.inr s0)) = 0
      rw [Ps_end]; cases s0 <;> simp
    obtain ⟨c1, _, o1, _⟩ := q.nb 0
    rcases j with (j | s') | b
    · exfalso
      obtain ⟨l, v, rfl⟩ := pr_surj hm j
      obtain ⟨t, r, o, ni⟩ := outQ q v
      obtain ⟨g1, g2, -⟩ := cell l t r o
      have := (fix_val' hs g1.1 _ l v).2.1 g2
      exact ni (by simpa [cx] using this)
    · obtain ⟨-, g2, -⟩ := cell ⟨0, hm⟩ c1 0 o1
      have g2 : Ps N1 Y (cx ⟨0, hm⟩ c1 c1) 0 (!s0) (y0 (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) (.inr s')) = 0 := g2
      rw [Ps_end] at g2
      cases s0 <;> cases s' <;> first | rfl | (norm_num at g2)
    · exfalso
      obtain ⟨-, g2, g3⟩ := cell ⟨0, hm⟩ c1 0 o1
      exact (g3 b).ne' g2
  · obtain ⟨c, hc⟩ := hW.ker b (XX W j) fun t r s h0 => by
      obtain ⟨o1, -, o3⟩ := hW.box b t r s h0.le
      refine h t r s ⟨o1, fun b' => ?_⟩ h0
      by_cases hb : b' = b
      · subst hb; exact h0.ge
      · exact (o3 b' hb).le
    by_contra ne
    obtain ⟨t, r, s, h1, h2, h3⟩ := some_pos hs hm q hW j
    have cpos : 0 < c := by
      rw [hc, map_smul, smul_eq_mul] at h2
      exact (mul_pos_iff_of_pos_right (h3 b)).1 h2
    obtain ⟨t', r', s', h4⟩ := hW.neg b
    obtain ⟨o1, -, o3⟩ := hW.box b t' r' s' h4.le
    have h5 : 0 ≤ Ps N1 Y t' r' s' (XX W j) := by
      rcases j with (j | s'') | b'
      · obtain ⟨l, v, rfl⟩ := pr_surj hm j
        exact (fix_val' hs o1 s' l v).1
      · show 0 ≤ Ps N1 Y t' r' s' (y0 (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) (.inr s''))
        rw [Ps_end]; split_ifs <;> norm_num
      · exact (o3 b' fun e => ne (by rw [e])).le
    rw [hc, map_smul, smul_eq_mul] at h5
    nlinarith

/-- a form of the space that is zero at the fixed vertices is zero -/
theorem fix_span (hs : System N1 M1 Y C₁) (hm : 0 < m) (φ : Dual ℝ (Sq m)) (h : ∀ a, φ (y0 (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) a) = 0) : φ = 0 := by
  let ψ : Dual ℝ (Sp m) := φ.comp (LinearMap.inl ℝ (Sp m) ℝ)
  have hψ : ∀ y, ψ y = φ (y, 0) := fun y => rfl
  have e := fun t r => form_eq hs hm ψ t r fun l v _ => h (.inl (pr l v))
  have hg : PT4.Arith.Good N1 Y := hs.hY
  have a0 := congrArg (fun χ : Dual ℝ (Sp m) => χ (emb ⟨0, hm⟩ (Pi.single 1 1))) (e (fun _ => 0) 0)
  have a1 := congrArg (fun χ : Dual ℝ (Sp m) => χ (emb ⟨0, hm⟩ (Pi.single 1 1))) (e (fun _ => 1) 0)
  simp only [LinearMap.smul_apply, PhiC_emb, smul_eq_mul, TT, T, pt] at a0 a1
  simp at a0 a1
  have ne : col N1 Y (1 : ZMod (nn N1 Y)).val - col N1 Y (0 : ZMod (nn N1 Y)).val ≠ 0 := fun h0 =>
    nz1 (n := nn N1 Y) (by simp only [nn]; omega) (ZMod.val_injective _ (col_inj hg (ZMod.val_lt _) (ZMod.val_lt _) (sub_eq_zero.1 h0)))
  have p0 : ψ (emb ⟨0, hm⟩ (Pi.single 0 1)) = 0 := by
    have : ψ (emb ⟨0, hm⟩ (Pi.single 0 1)) * (col N1 Y (1 : ZMod (nn N1 Y)).val - col N1 Y (0 : ZMod (nn N1 Y)).val) = 0 := by
      simp only [ZMod.val_zero]
      linear_combination a0 - a1
    exact (mul_eq_zero.1 this).resolve_right ne
  have ψ0 : ψ = 0 := by rw [e (fun _ => 0) 0, p0, zero_smul]
  have s1 : φ (0, 1) = 0 := by
    have := h (.inr true)
    have e2 : (y0 (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) (.inr true) : Sq m) = (one m, 0) + (0, 1) := by simp [y0]
    rw [e2, map_add, ← hψ, ψ0] at this
    simpa using this
  refine LinearMap.ext fun y => ?_
  have : y = (y.1, 0) + y.2 • ((0 : Sp m), (1 : ℝ)) := by ext <;> simp
  rw [this, map_add, map_smul, s1, ← hψ, ψ0]; simp

/-- **The product with the segment and the further caps is a polytope.** -/
theorem hpoly (hs : System N1 M1 Y C₁) (hm : 0 < m) (q : Part N1 M1 Y (fam C₁) Q) (hW : Adm N1 M1 Y C₁ Q W) : PU6.HPoly (XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) W) := by
  classical
  refine ⟨?_, ?_, fun a => ?_⟩
  · by_contra hne
    obtain ⟨φ, φ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    exact φ0 (fix_span hs hm φ fun a => hφ (Submodule.subset_span ⟨.inl a, rfl⟩))
  · refine ⟨∑ t : Fin m → ZMod (nn N1 Y), ∑ r : ZMod (mm M1), ∑ s : Bool, if Vd N1 M1 Y C₁ W t r s then Ps N1 Y t r s else 0, fun a => ?_⟩
    obtain ⟨t, r, s, h1, h2, -⟩ := some_pos hs hm q hW a
    simp only [LinearMap.sum_apply]
    have nn0 : ∀ t r s, 0 ≤ (if Vd N1 M1 Y C₁ W t r s then Ps N1 Y t r s else 0 : Dual ℝ (Sq m)) (XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) W a) := by
      intro t r s; split_ifs with h
      · exact all_nonneg hs hm h a
      · exact le_rfl
    refine Finset.sum_pos' (fun t _ => Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => nn0 t r s)
      ⟨t, Finset.mem_univ _, Finset.sum_pos' (fun r _ => Finset.sum_nonneg fun s _ => nn0 t r s) ⟨r, Finset.mem_univ _, Finset.sum_pos' (fun s _ => nn0 t r s) ⟨s, Finset.mem_univ _, ?_⟩⟩⟩
    rw [ite_eq_left h1]; exact h2
  · refine ⟨∑ t : Fin m → ZMod (nn N1 Y), ∑ r : ZMod (mm M1), ∑ s : Bool, if Vd N1 M1 Y C₁ W t r s ∧ Ps N1 Y t r s (XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) W a) = 0 then Ps N1 Y t r s else 0, ?_, fun j hj => ?_⟩
    · simp only [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
      split_ifs with h
      · exact h.2
      · rfl
    · simp only [LinearMap.sum_apply]
      have nn0 : ∀ t r s, 0 ≤ (if Vd N1 M1 Y C₁ W t r s ∧ Ps N1 Y t r s (XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) W a) = 0 then Ps N1 Y t r s else 0 : Dual ℝ (Sq m)) (XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) W j) := by
        intro t r s; split_ifs with h
        · exact all_nonneg hs hm h.1 j
        · exact le_rfl
      obtain ⟨t, r, s, h1, h2, h3⟩ : ∃ t r s, Vd N1 M1 Y C₁ W t r s ∧ Ps N1 Y t r s (XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) W a) = 0 ∧ Ps N1 Y t r s (XX (N1 := N1) (M1 := M1) (Y := Y) (C₁ := C₁) W j) ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hj (known hs hm q hW a j hc)
      refine Finset.sum_pos' (fun t _ => Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => nn0 t r s)
        ⟨t, Finset.mem_univ _, Finset.sum_pos' (fun r _ => Finset.sum_nonneg fun s _ => nn0 t r s) ⟨r, Finset.mem_univ _, Finset.sum_pos' (fun s _ => nn0 t r s) ⟨s, Finset.mem_univ _, ?_⟩⟩⟩
      rw [ite_eq_left ⟨h1, h2⟩]
      exact lt_of_le_of_ne (all_nonneg hs hm h1 j) h3.symm

end

end UniquePolytopes.Seg

#print axioms UniquePolytopes.Seg.hpoly
