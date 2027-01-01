/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Defs
public import Library.CapsAllDims.Base
public import Library.CapsAllDims.CoreGen

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Definition 3.2 of "Projective uniqueness and the number of convex polytopes": the printed form and the kernel form

=== HAND PROOF
Printed: Definition 3.2. Vectors w_1, ..., w_M with h > 0 are admissible if the following holds. The hole of w_m is the set of the cells s with T_s(w_m) < 0. A cell is valid if it is in no hole of a pair cap or of one of the w_m. (i) The holes of w_1, ..., w_M are not empty, they are contained in Ω, and they are disjoint. (ii) For each m there are d valid cells with independent forms that are 0 at w_m. (iii) If δ = 1, then there are two of these vectors, (y; u; h) and (y'; u'; h'), with u, u' ≠ 0 and with y, y' independent, such that the following holds for each of them and for each sign σ. The forms h - Σ a_(t_l) · y_l on ℝ^(2k+1), for the valid cells (t, σ) whose forms are 0 at the vector, have rank 2k.

The library writes (ii) and the rank in (iii) with kernels: the common kernel of the forms is the line of the vector. The two ways are the same by this fact.
Fact. Let V be a real space of dimension d + 1, w ≠ 0 a vector of V, and S a set of forms on V that are 0 at w. The common kernel of S is the line of w if and only if S contains d independent forms.
Proof. Let W be the span of S. Then dim W + dim ker W = d + 1, where ker W is the common kernel. It contains w. If ker W is the line of w, then dim W = d, and S contains a basis of W. If S contains d independent forms, then their common kernel has dimension 1 and contains w. So it is the line of w, and ker W is this line too.

For (ii) apply the fact to V, the space of the listed vectors, and to w_m. This vector is not 0 because h > 0. For (iii) apply it to ℝ^(2k+1) with d replaced by 2k. By T_(t,σ)(y; u; h) = T_t(y; h - σu), the forms T_t of the cells (t, σ) in question are 0 at the vector (y; h - σu). This vector is not 0 because y ≠ 0.

=== STATEMENTS
* AdmPE, AdmPO : Definition 3.2 as it is printed, for d = 2k and for d = 2k + 1, with k = m + 1. * LkP : the condition on a linking cap in (iii).
* admE_iff, admO_iff : the printed form is equivalent to the kernel form `AdmE`, `AdmO` of the library. The other statements of this paper use the kernel form.
* ker_line, ker_iff : the fact above.
Notes. `Fr t` says that t is in the free region Ω. `Vl w t` and `Vlo w s` say that a cell is valid: it is in no hole of a pair cap, and no form of the cell is negative at one of the w_m. In (iii) "rank 2k" is stated as: 2k of these forms are independent. A larger rank is not possible, because the forms are 0 at a vector that is not 0. For odd d Lean writes a vector (y; u; h) in the coordinates ((y; h - u), 2u). So `(w a).2 ≠ 0` says u ≠ 0, and the height condition is 2h > 0.
-/

open Module

namespace Short.Adm
open PT4.Dim PT4.Cap

/-- independent forms, one less than the dimension: their common kernel is the line of each nonzero vector in it -/
theorem ker_line {V ι : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [Fintype ι] (φ : ι → Dual ℝ V) (hd : finrank ℝ V = Fintype.card ι + 1)
    (li : LinearIndependent ℝ φ) {w : V} (hw : w ≠ 0) (h0 : ∀ i, φ i w = 0) (x : V) (hx : ∀ i, φ i x = 0) : ∃ r : ℝ, x = r • w := by
  let W : Subspace ℝ (Dual ℝ V) := Submodule.span ℝ (Set.range φ)
  have mem : ∀ v : V, (∀ i, φ i v = 0) → v ∈ W.dualCoannihilator := by
    intro v hv
    rw [Submodule.mem_dualCoannihilator]
    intro f hf
    refine Submodule.span_induction (p := fun f _ => f v = 0) ?_ rfl (fun f g _ _ a b => by rw [LinearMap.add_apply, a, b, add_zero]) (fun c f _ a => by rw [LinearMap.smul_apply, a, smul_zero]) hf
    rintro _ ⟨i, rfl⟩; exact hv i
  have h1 : finrank ℝ W = Fintype.card ι := finrank_span_eq_card li
  have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  have h3 : finrank ℝ W.dualCoannihilator = 1 := by omega
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' (⟨w, mem w h0⟩ : W.dualCoannihilator) (fun e => hw (congrArg Subtype.val e))).1 h3 ⟨x, mem x hx⟩
  exact ⟨r, (congrArg Subtype.val hr).symm⟩

/-- in a space of dimension `d + 1`: the forms of a set that are 0 at `w ≠ 0` have the line of `w` as common kernel if and only if `d` of them are independent -/
theorem ker_iff {V σ : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {d : ℕ} (hd : finrank ℝ V = d + 1) (φ : σ → Dual ℝ V) (P : σ → Prop) {w : V} (hw : w ≠ 0)
    (hP : ∀ s, P s → φ s w = 0) :
    (∀ x : V, (∀ s, P s → φ s x = 0) → ∃ r : ℝ, x = r • w) ↔ ∃ s : Fin d → σ, (∀ i, P (s i)) ∧ LinearIndependent ℝ (fun i => φ (s i)) := by
  constructor
  · intro h
    let S : Set (Dual ℝ V) := {f | ∃ s, P s ∧ φ s = f}
    let W : Subspace ℝ (Dual ℝ V) := Submodule.span ℝ S
    have e : W.dualCoannihilator = Submodule.span ℝ {w} := by
      apply le_antisymm
      · intro x hx
        rw [Submodule.mem_dualCoannihilator] at hx
        obtain ⟨r, rfl⟩ := h x fun s hs => hx _ (Submodule.subset_span ⟨s, hs, rfl⟩)
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_dualCoannihilator]
        intro f hf
        refine Submodule.span_induction (p := fun f _ => f w = 0) ?_ rfl (fun f g _ _ a b => by rw [LinearMap.add_apply, a, b, add_zero]) (fun c f _ a => by rw [LinearMap.smul_apply, a, smul_zero]) hf
        rintro _ ⟨s, hs, rfl⟩; exact hP s hs
    have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    rw [e, finrank_span_singleton hw, hd] at h2
    have h3 : finrank ℝ W = d := by omega
    obtain ⟨f, f1, -, f3⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
    choose s hs using f1
    let c : Fin d ≃ Fin (finrank ℝ (Submodule.span ℝ S)) := finCongr h3.symm
    refine ⟨fun i => s (c i), fun i => (hs _).1, ?_⟩
    have : (fun i => φ (s (c i))) = f ∘ c := funext fun i => (hs _).2
    rw [this]
    exact f3.comp _ c.injective
  · rintro ⟨s, hs, li⟩ x hx
    exact ker_line (fun i => φ (s i)) (by rw [Fintype.card_fin, hd]) li hw (fun i => hP _ (hs i)) x fun i => hx _ (hs i)

variable {n m : ℕ} {κ : Type}

/-- **Definition 3.2 as it is printed, even `d = 2k`, `k = m + 1`.** `Vl w t` says that the cell `t` is valid -/
structure AdmPE (n : ℕ) {m : ℕ} {κ : Type} (w : κ → Sp (m + 1)) : Prop where
  height : ∀ a, 0 < (w a).2
  hole_ne : ∀ a, ∃ t : Ce (m + 1) n, TT t (w a) < 0
  hole_free : ∀ a (t : Ce (m + 1) n), TT t (w a) < 0 → Fr t
  hole_disj : ∀ a b (t : Ce (m + 1) n), TT t (w a) < 0 → TT t (w b) < 0 → a = b
  rim : ∀ a, ∃ s : Fin (2 * (m + 1)) → Ce (m + 1) n, (∀ i, Vl w (s i) ∧ TT (s i) (w a) = 0) ∧ LinearIndependent ℝ (fun i => TT (s i))

/-- a linking cap as it is printed: `u ≠ 0`, and for each sign `2k` of the forms of the valid cells with this sign that are 0 at the vector are independent on `ℝ^(2k+1)` -/
def LkP (n : ℕ) {m : ℕ} {κ : Type} (w : κ → Sp (m + 1) × ℝ) (a : κ) : Prop :=
  (w a).2 ≠ 0 ∧ ∀ b : Bool, ∃ s : Fin (2 * (m + 1)) → Ce (m + 1) n, (∀ i, Vlo w (s i, b) ∧ TO (s i, b) (w a) = 0) ∧ LinearIndependent ℝ (fun i => TT (s i))

/-- **Definition 3.2 as it is printed, odd `d = 2k + 1`.** -/
structure AdmPO (n : ℕ) {m : ℕ} {κ : Type} (w : κ → Sp (m + 1) × ℝ) : Prop where
  height : ∀ a, 0 < 2 * (w a).1.2 + (w a).2
  hole_ne : ∀ a, ∃ s : Ce (m + 1) n × Bool, TO s (w a) < 0
  hole_free : ∀ a (s : Ce (m + 1) n × Bool), TO s (w a) < 0 → Fr s.1
  hole_disj : ∀ a b (s : Ce (m + 1) n × Bool), TO s (w a) < 0 → TO s (w b) < 0 → a = b
  rim : ∀ a, ∃ s : Fin (2 * (m + 1) + 1) → Ce (m + 1) n × Bool, (∀ i, Vlo w (s i) ∧ TO (s i) (w a) = 0) ∧ LinearIndependent ℝ (fun i => TO (s i))
  link : ∃ a b : κ, LkP n w a ∧ LkP n w b ∧ LinearIndependent ℝ ![(w a).1.1, (w b).1.1]

/-- the kernel form of Definition 3.2 in the library and the printed form are the same, even `d` -/
theorem admE_iff (w : κ → Sp (m + 1)) : AdmE n w ↔ AdmPE n w := by
  have key : ∀ a, 0 < (w a).2 → ((∀ x : Sp (m + 1), (∀ t : Ce (m + 1) n, Vl w t → TT t (w a) = 0 → TT t x = 0) → ∃ r : ℝ, x = r • w a) ↔
      ∃ s : Fin (2 * (m + 1)) → Ce (m + 1) n, (∀ i, Vl w (s i) ∧ TT (s i) (w a) = 0) ∧ LinearIndependent ℝ (fun i => TT (s i))) := by
    intro a ha
    have := ker_iff (CoreG.finrank_Sp (m + 1)) (fun t : Ce (m + 1) n => TT t) (fun t => Vl w t ∧ TT t (w a) = 0) (w := w a) (fun e => by rw [e] at ha; exact lt_irrefl _ ha) fun t h => h.2
    simpa only [and_imp] using this
  exact ⟨fun h => ⟨h.ht, h.ne, h.fr, h.dj, fun a => (key a (h.ht a)).1 (h.ker a)⟩, fun h => ⟨h.height, h.hole_ne, h.hole_disj, h.hole_free, fun a => (key a (h.height a)).2 (h.rim a)⟩⟩

theorem lk_iff (w : κ → Sp (m + 1) × ℝ) (a : κ) (h0 : (w a).1.1 ≠ 0) : Lk n w a ↔ LkP n w a := by
  have key : ∀ (b : Bool) (v : Sp (m + 1)), v.1 = (w a).1.1 → (∀ t : Ce (m + 1) n, TT t v = TO (t, b) (w a)) →
      ((∀ x : Sp (m + 1), (∀ t : Ce (m + 1) n, Vlo w (t, b) → TO (t, b) (w a) = 0 → TT t x = 0) → ∃ r : ℝ, x = r • v) ↔
        ∃ s : Fin (2 * (m + 1)) → Ce (m + 1) n, (∀ i, Vlo w (s i, b) ∧ TO (s i, b) (w a) = 0) ∧ LinearIndependent ℝ (fun i => TT (s i))) := by
    intro b v hv hT
    have := ker_iff (CoreG.finrank_Sp (m + 1)) (fun t : Ce (m + 1) n => TT t) (fun t => Vlo w (t, b) ∧ TO (t, b) (w a) = 0) (w := v) (fun e => h0 (by rw [← hv, e]; rfl))
      fun t h => by show TT t v = 0; rw [hT]; exact h.2
    simpa only [and_imp] using this
  have k0 := key false (w a).1 rfl fun t => (TO_false t _).symm
  have k1 := key true ((w a).1 + (w a).2 • ctrS (m + 1)) (by simp [ctrS]) fun t => by rw [map_add, map_smul, TT_ctr, TO_true, smul_eq_mul, mul_one]
  constructor
  · rintro ⟨u, h1, h2⟩
    exact ⟨u, fun b => by cases b; exacts [k0.1 h1, k1.1 h2]⟩
  · rintro ⟨u, h⟩
    exact ⟨u, k0.2 (h false), k1.2 (h true)⟩

/-- the kernel form of Definition 3.2 in the library and the printed form are the same, odd `d` -/
theorem admO_iff (w : κ → Sp (m + 1) × ℝ) : AdmO n w ↔ AdmPO n w := by
  have hfr : finrank ℝ (Sp (m + 1) × ℝ) = 2 * (m + 1) + 1 + 1 := by rw [Module.finrank_prod, CoreG.finrank_Sp, Module.finrank_self]
  have key : ∀ a, 0 < 2 * (w a).1.2 + (w a).2 → ((∀ x : Sp (m + 1) × ℝ, (∀ s : Ce (m + 1) n × Bool, Vlo w s → TO s (w a) = 0 → TO s x = 0) → ∃ r : ℝ, x = r • w a) ↔
      ∃ s : Fin (2 * (m + 1) + 1) → Ce (m + 1) n × Bool, (∀ i, Vlo w (s i) ∧ TO (s i) (w a) = 0) ∧ LinearIndependent ℝ (fun i => TO (s i))) := by
    intro a ha
    have := ker_iff hfr (fun s : Ce (m + 1) n × Bool => TO s) (fun s => Vlo w s ∧ TO s (w a) = 0) (w := w a) (fun e => by rw [e] at ha; simp at ha) fun t h => h.2
    simpa only [and_imp] using this
  have ind : ∀ y y' : Fin (m + 1) → Fin 2 → ℝ, (∀ r s : ℝ, r • y = s • y' → r = 0 ∧ s = 0) ↔ LinearIndependent ℝ ![y, y'] := by
    intro y y'
    rw [LinearIndependent.pair_iff]
    constructor
    · intro h r s e
      obtain ⟨h1, h2⟩ := h r (-s) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left e)
      exact ⟨h1, neg_eq_zero.1 h2⟩
    · intro h r s e
      obtain ⟨h1, h2⟩ := h r (-s) (by rw [neg_smul, e, add_neg_cancel])
      exact ⟨h1, neg_eq_zero.1 h2⟩
  have nz : ∀ y y' : Fin (m + 1) → Fin 2 → ℝ, (∀ r s : ℝ, r • y = s • y' → r = 0 ∧ s = 0) → y ≠ 0 ∧ y' ≠ 0 := fun y y' h =>
    ⟨fun e => one_ne_zero (h 1 0 (by rw [e, smul_zero, zero_smul])).1, fun e => one_ne_zero (h 0 1 (by rw [e, smul_zero, zero_smul])).2⟩
  constructor
  · intro h
    obtain ⟨a, b, ha, hb, hab⟩ := h.lk
    obtain ⟨ya, yb⟩ := nz _ _ hab
    exact ⟨h.ht, h.ne, h.fr, h.dj, fun a => (key a (h.ht a)).1 (h.ker a), a, b, (lk_iff w a ya).1 ha, (lk_iff w b yb).1 hb, (ind _ _).1 hab⟩
  · intro h
    obtain ⟨a, b, ha, hb, hab⟩ := h.link
    have hab' := (ind _ _).2 hab
    obtain ⟨ya, yb⟩ := nz _ _ hab'
    exact ⟨h.height, h.hole_ne, h.hole_disj, h.hole_free, fun a => (key a (h.height a)).2 (h.rim a), a, b, (lk_iff w a ya).2 ha, (lk_iff w b yb).2 hb, hab'⟩

end Short.Adm

#print axioms Short.Adm.admE_iff
#print axioms Short.Adm.admO_iff
