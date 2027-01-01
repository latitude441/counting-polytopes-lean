/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.SimplicialPolygons
public import CountingPolytopes.Remarks.ForcedVectors

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

The finite count of simplicial polytopes in both parities

=== HAND PROOF
Apply the abstract count. For d = 2k the fixed vectors are the vertices of k regular n-gons, the forms are those of the cells, and the vectors ζ are the caps of Section 5 in disjoint boxes. For d = 2k + 1 there are two more fixed vectors, the ends of the segment, and the forms are those of the cells with a sign. The forms on the polygons are in SimplicialPolygons; in odd dimension a form that is nonnegative and not 0 is not 0 at both ends of the segment and at the centre. The condition hP, that a fixed vertex stays exposed by a form that is positive at the caps, holds because the polygon vertices, the pair caps and the caps together are the vertices of a polytope (Proposition 3.5); in odd dimension two linking caps are added for this step only.

=== STATEMENTS AND FIDELITY
An auxiliary module: the statements are steps of the proof of Theorem 5.11. They were not read by an independent reader.
* CoreS, core_s : auxiliary. The finite form has k n + a vertices of the free sum and M further vertices.
-/

open Module

namespace CountingPolytopes.Simplicial
open PT4.Cap PT4.Cap.Ker PT4.Dim PT4.Dim.CoreG

/-- the finite form of the count of simplicial polytopes: `k n + a` fixed vertices and `M` other vertices -/
def CoreS (k D a C d : ℕ) : Prop := ∀ {n : ℕ} [Fact n.Prime] (_ : 200 ≤ n) (_ : (D + 1).factorial < n) (q M S K : ℕ) (_ : 1 ≤ q) (_ : 6300 * k ^ 2 * q ≤ n)
    (_ : C * S ≤ (2 * q + 1) ^ (D * k)) (_ : M + 2 ≤ (n / 16 / (300 * k * q)) ^ k) (_ : K * (k * n + a + M) ^ (k * n + a) ≤ S ^ M),
    ∃ v : Fin K → Fin (k * n + a + M) → Fin d → ℝ, (∀ t, PU6.IsPolytope (v t) ∧ IsSimplicial (v t)) ∧ ∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')

/-- the vectors span if the zeros of each form are on a proper cell -/
theorem span_top {E I Cl : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (x0 : I → E) (T : Cl → Dual ℝ E)
    (Tpos : ∀ s, ∃ i, 0 < T s (x0 i)) (Tcov : ∀ H : Dual ℝ E, H ≠ 0 → (∀ i, 0 ≤ H (x0 i)) → ∃ s, ∀ i, H (x0 i) = 0 → T s (x0 i) = 0) :
    Submodule.span ℝ (Set.range x0) = ⊤ := by
  by_contra hne
  obtain ⟨f, f0, f1⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  have h : ∀ i, f (x0 i) = 0 := fun i => LinearMap.mem_ker.1 (f1 (Submodule.subset_span ⟨i, rfl⟩))
  obtain ⟨s, hs⟩ := Tcov f f0 fun i => (h i).ge
  obtain ⟨i, hi⟩ := Tpos s
  exact hi.ne' (hs i (h i))

theorem core_even_s (m : ℕ) (hm : 1 ≤ m) : CoreS (m + 1) (2 * (m + 1)) 0 (Cr 1 (m + 1) (2 * (m + 1))) (2 * (m + 1)) := by
  intro n _ hn hf q M S K hq hqn hS hM hK
  have : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  obtain ⟨c, c1, c2⟩ := packing_dim hn q M hq ((Nat.le_add_right M 2).trans hM)
  choose W hW1 hW2 using fun i => many_even (k := m + 1) (by omega) hf q hq hqn (c i)
  have hcard : ∀ i, S ≤ (W i).card := fun i => Nat.le_of_mul_le_mul_left (hS.trans (hW1 i)) (CoreG.Cr_pos _ _ _)
  choose ζ inj hz using fun i => pick _ (W i) S (hcard i) (hW2 i)
  have h7 : 7 ≤ n := by omega
  let x0 : Fin (m + 1) × ZMod n → Sp (m + 1) := fun r => pv r.1 r.2
  let l0 : Fin (m + 1) := 0
  have Tpos : ∀ s : Ce (m + 1) n, ∃ i, 0 < TT s (x0 i) := fun s => ⟨(l0, s l0 + 1), pv_pos h7 s l0⟩
  have Tcov : ∀ H : Dual ℝ (Sp (m + 1)), H ≠ 0 → (∀ i, 0 ≤ H (x0 i)) → ∃ s : Ce (m + 1) n, ∀ i, H (x0 i) = 0 → TT s (x0 i) = 0 := fun H h0 h1 => by
    obtain ⟨t, ht⟩ := cover (n := n) h7 H h0 fun l j => h1 (l, j)
    exact ⟨t, fun i => ht i.1 i.2⟩
  refine simp_count (CoreG.finrank_Sp (m + 1)) x0 M S K ((m + 1) * n + 0) (by simp [ZMod.card]) (by positivity) (fun t => TT t) (LinearMap.snd ℝ (Fin (m + 1) → Fin 2 → ℝ) ℝ)
    (fun i => cos_half_pos h7) (span_top x0 _ Tpos Tcov) (fun s i => pv_nonneg h7 s _ _) Tpos ?_ (fun s => pv_card h7 s) Tcov
    (fun i t => Bx q (c i) t) c2 ζ c (fun i => bx_self (by omega) hq _) (fun i a => (hz i a).ctr) inj (fun i a => (hz i a).ht) (fun i a s h => (hz i a).box s h)
    (fun i a x h => (hz i a).ker x h) ?_ hK
  · intro s H h
    refine ⟨H (ctrS (m + 1)), LinearMap.ext fun y => ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul]
    exact form_eq h7 s H (fun l => ⟨h (l, s l) (pv_zero h7 s l).1, h (l, s l - 1) (pv_zero h7 s l).2⟩) y
  · intro f i0
    obtain ⟨H, h1, h2⟩ := (even_poly (by omega) (unit3 (by omega)) hm _ (adm_even c c1 c2 (fun i => ζ i (f i)) fun i => hz i (f i))).1.vert (.inl (.inl i0))
    exact ⟨H, h1, fun i hi => h2 (.inl (.inl i)) (by simpa using hi), fun j => h2 (.inr j) (by simp)⟩

theorem core_odd_s (m : ℕ) (hm : 1 ≤ m) : CoreS (m + 1) (2 * (m + 1) + 1) 2 (Cr 2 (m + 1) (2 * (m + 1) + 1)) (2 * (m + 1) + 1) := by
  intro n _ hn hf q M S K hq hqn hS hM hK
  have : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  have hodd : Odd n := (Fact.out : n.Prime).odd_of_ne_two (by omega)
  obtain ⟨c0, d1, d2⟩ := packing_dim hn q (M + 2) hq hM
  obtain ⟨b, hb, hb'⟩ := link_caps (k := m + 1) (n := n) (by omega) (by omega) hodd q hq
  let e : Bool ⊕ Fin M ≃ Fin (M + 2) := Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, add_comm])
  let c : Bool ⊕ Fin M → Ce (m + 1) n := fun i => c0 (e i)
  have c1 : ∀ i t, Bx q (c i) t → Fr t := fun i t h => d1 _ t h
  have c2 : ∀ i j t, Bx q (c i) t → Bx q (c j) t → i = j := fun i j t h h' => e.injective (d2 _ _ t h h')
  choose W hW1 hW2 using fun i : Fin M => many_odd (k := m + 1) (by omega) hf q hq hqn (c (.inr i))
  have hcard : ∀ i, S ≤ (W i).card := fun i => Nat.le_of_mul_le_mul_left (hS.trans (hW1 i)) (CoreG.Cr_pos _ _ _)
  choose ζ inj hz using fun i => pick _ (W i) S (hcard i) (hW2 i)
  have self : ∀ i, Bx q (c i) (c i) := fun i => bx_self (by omega) hq _
  have h7 : 7 ≤ n := by omega
  let w : (Fin M → Fin S) → Bool ⊕ Fin M → Sp (m + 1) × ℝ := fun f => Sum.elim (fun β => b (c (.inl β))) fun i => ζ i (f i)
  have hw : ∀ f i, InBxO q (c i) (w f i) := by
    rintro f (β | i)
    · exact (hb _).1
    · exact hz i (f i)
  have hA : ∀ f, AdmO n (w f) := by
    intro f
    refine adm_odd c c1 c2 (w f) (hw f) (.inl false) (.inl true) ?_ (hb' _ _ ?_)
    · rintro i (rfl | rfl)
      · exact (hb _).2
      · exact (hb _).2
    · intro h
      have := c2 (.inl false) (.inl true) _ (self (.inl false)) (h ▸ self (.inl true))
      cases this
  let x0 : Bool ⊕ (Fin (m + 1) × ZMod n) → Sp (m + 1) × ℝ := Sum.elim (ap (m + 1)) fun r => (pv r.1 r.2, 0)
  have xp : ∀ (s : Ce (m + 1) n × Bool) r, TO s (x0 (.inr r)) = TT s.1 (pv r.1 r.2) := fun s r => End.TO_zero s _
  have split : ∀ (H : Dual ℝ (Sp (m + 1) × ℝ)) y, H y = (H.comp (LinearMap.inl ℝ _ ℝ)) y.1 + y.2 * H (0, 1) := by
    intro H y
    have : y = (y.1, 0) + y.2 • ((0, 1) : Sp (m + 1) × ℝ) := Prod.ext (by simp) (by simp)
    nth_rewrite 1 [this]
    rw [map_add, map_smul, smul_eq_mul]; rfl
  have apt : ∀ H : Dual ℝ (Sp (m + 1) × ℝ), H (x0 (.inl true)) = (H.comp (LinearMap.inl ℝ _ ℝ)) (ctrS (m + 1)) - H (0, 1) := by
    intro H; rw [split]; show (H.comp (LinearMap.inl ℝ _ ℝ)) (ctrS (m + 1)) + (-1) * H (0, 1) = _; ring
  let l0 : Fin (m + 1) := 0
  have Tpos : ∀ s : Ce (m + 1) n × Bool, ∃ i, 0 < TO s (x0 i) := fun s => ⟨.inr (l0, s.1 l0 + 1), by rw [xp]; exact pv_pos h7 s.1 l0⟩
  have Tcov : ∀ H : Dual ℝ (Sp (m + 1) × ℝ), H ≠ 0 → (∀ i, 0 ≤ H (x0 i)) → ∃ s : Ce (m + 1) n × Bool, ∀ i, H (x0 i) = 0 → TO s (x0 i) = 0 := by
    intro H h0 h1
    obtain ⟨G, hG⟩ : ∃ G, G = H.comp (LinearMap.inl ℝ (Sp (m + 1)) ℝ) := ⟨_, rfl⟩
    have a1 : 0 ≤ H (0, 1) := h1 (.inl false)
    have a2 : 0 ≤ G (ctrS (m + 1)) - H (0, 1) := by rw [hG, ← apt]; exact h1 _
    have G1 : ∀ l (j : ZMod n), 0 ≤ G (pv l j) := fun l j => by rw [hG]; exact h1 (.inr (l, j))
    have G0 : G (ctrS (m + 1)) ≠ 0 := by
      intro z
      have z1 : G = 0 := form_zero (n := n) h7 G G1 z
      have z2 : H (0, 1) = 0 := by linarith
      apply h0
      refine LinearMap.ext fun y => ?_
      rw [split, ← hG, z1, z2]; simp
    obtain ⟨t, ht⟩ := cover (n := n) h7 G (fun z => G0 (by rw [z]; rfl)) G1
    by_cases z : H (0, 1) = 0
    · refine ⟨(t, false), ?_⟩
      rintro ((_ | _) | r) h
      · exact (End.TO_ap t).1
      · exfalso; rw [apt, ← hG, z, sub_zero] at h; exact G0 h
      · rw [xp]; exact ht r.1 r.2 (by rw [hG]; exact h)
    · refine ⟨(t, true), ?_⟩
      rintro ((_ | _) | r) h
      · exact absurd h z
      · exact (End.TO_ap t).2.2.2
      · rw [xp]; exact ht r.1 r.2 (by rw [hG]; exact h)
  have hfr : finrank ℝ (Sp (m + 1) × ℝ) = 2 * (m + 1) + 1 + 1 := by rw [Module.finrank_prod, CoreG.finrank_Sp, Module.finrank_self]
  refine simp_count hfr x0 M S K ((m + 1) * n + 2) (by simp [ZMod.card, add_comm]) (by positivity) (fun t => TO t)
    ((2 : ℝ) • (LinearMap.snd ℝ (Fin (m + 1) → Fin 2 → ℝ) ℝ).comp (LinearMap.fst ℝ (Sp (m + 1)) ℝ) + LinearMap.snd ℝ (Sp (m + 1)) ℝ)
    ?_ (span_top x0 _ Tpos Tcov) ?_ Tpos ?_ ?_ Tcov
    (fun i t => Bx q (c (.inr i)) t.1) (fun i j s h h' => Sum.inr.inj (c2 _ _ _ h h')) ζ (fun i => (c (.inr i), false)) (fun i => self _)
    (fun i a => by rw [TO_false]; exact (hz i a).ctr) inj (fun i a => ?_) (fun i a s h => (hz i a).box s h) (fun i a x h => (hz i a).ker x h) ?_ hK
  · rintro ((_ | _) | r)
    · simp [x0, ap]
    · simp [x0, ap, ctrS]
    · have := cos_half_pos h7
      simpa [x0, pv] using this
  · rintro ⟨t, σ⟩ ((_ | _) | r)
    · obtain ⟨a1, a2, a3, a4⟩ := End.TO_ap t
      cases σ
      · exact a1.ge
      · show 0 ≤ TO (t, true) (ap (m + 1) false); rw [a2]; norm_num
    · obtain ⟨a1, a2, a3, a4⟩ := End.TO_ap t
      cases σ
      · show 0 ≤ TO (t, false) (ap (m + 1) true); rw [a3]; norm_num
      · exact a4.ge
    · show 0 ≤ TO (t, σ) (x0 (.inr r)); rw [xp]; exact pv_nonneg h7 _ _ _
  · rintro ⟨t, σ⟩ H h
    obtain ⟨G, hG⟩ : ∃ G, G = H.comp (LinearMap.inl ℝ (Sp (m + 1)) ℝ) := ⟨_, rfl⟩
    have key : ∀ y, G y = G (ctrS (m + 1)) * TT t y := form_eq h7 t G fun l => by
      rw [hG]
      exact ⟨h (.inr (l, t l)) (by show TO (t, σ) (x0 _) = 0; rw [xp]; exact (pv_zero h7 t l).1), h (.inr (l, t l - 1)) (by show TO (t, σ) (x0 _) = 0; rw [xp]; exact (pv_zero h7 t l).2)⟩
    obtain ⟨a1, a2, a3, a4⟩ := End.TO_ap t
    refine ⟨G (ctrS (m + 1)), LinearMap.ext fun y => ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul, split, ← hG, key]
    cases σ
    · have : H (0, 1) = 0 := h (.inl false) a1
      rw [this, TO_false]; ring
    · have : H (x0 (.inl true)) = 0 := h (.inl true) a4
      rw [apt, ← hG] at this
      rw [TO_true]; linear_combination (-y.2) * this
  · intro s
    classical
    have inj' : Function.Injective fun i : {i // TO s (x0 i) = 0} => (show Option {i : Fin (m + 1) × ZMod n // TT s.1 (pv i.1 i.2) = 0} from
        match i with
        | ⟨.inl _, _⟩ => none
        | ⟨.inr r, h⟩ => some ⟨r, by rw [← xp]; exact h⟩) := by
      obtain ⟨t, σ⟩ := s
      obtain ⟨a1, a2, a3, a4⟩ := End.TO_ap t
      rintro ⟨i, hi⟩ ⟨j, hj⟩ h
      rcases i with β | r <;> rcases j with γ | r'
      · have : β = γ := by
          have u1 : TO (t, σ) (ap (m + 1) β) = 0 := hi
          have u2 : TO (t, σ) (ap (m + 1) γ) = 0 := hj
          cases σ <;> cases β <;> cases γ <;> first | rfl | (exfalso; linarith)
        subst this; rfl
      · simp at h
      · simp at h
      · simp only [Option.some.injEq, Subtype.mk.injEq] at h
        subst h; rfl
    refine (Nat.card_le_card_of_injective _ inj').trans ?_
    rw [Finite.card_option]
    exact Nat.succ_le_succ (pv_card h7 s.1)
  · have := (hz i a).ht
    simpa using this
  · intro f i0
    have P := (odd_poly (by omega) (unit3 (by omega)) hm (w f) (hA f)).1.vert
    rcases i0 with β | r0
    · obtain ⟨H, h1, h2⟩ := P (.inl (.inl β))
      refine ⟨H, h1, ?_, fun j => h2 (.inr (.inr j)) (by simp)⟩
      rintro (γ | r) hi
      · exact h2 (.inl (.inl γ)) (by simpa using hi)
      · exact h2 (.inl (.inr (.inl r))) (by simp)
    · obtain ⟨H, h1, h2⟩ := P (.inl (.inr (.inl r0)))
      refine ⟨H, h1, ?_, fun j => h2 (.inr (.inr j)) (by simp)⟩
      rintro (γ | r) hi
      · exact h2 (.inl (.inl γ)) (by simp)
      · exact h2 (.inl (.inr (.inl r))) (by simpa using hi)

/-- the finite form in every dimension `d ≥ 4` -/
theorem core_s (d : ℕ) (hd : 4 ≤ d) : ∃ a C : ℕ, 1 ≤ C ∧ CoreS (d / 2) d a C d := by
  obtain ⟨m, hm⟩ : ∃ m, m = d / 2 - 1 := ⟨_, rfl⟩
  have : d / 2 = m + 1 := by omega
  rw [this]
  rcases (by omega : d = 2 * (m + 1) ∨ d = 2 * (m + 1) + 1) with rfl | rfl
  · exact ⟨_, _, CoreG.Cr_pos _ _ _, core_even_s m (by omega)⟩
  · exact ⟨_, _, CoreG.Cr_pos _ _ _, core_odd_s m (by omega)⟩

end CountingPolytopes.Simplicial

#print axioms CountingPolytopes.Simplicial.core_s
