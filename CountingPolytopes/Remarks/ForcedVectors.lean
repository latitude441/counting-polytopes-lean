/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

The count of Theorem 1.1, with the forced vectors of each polytope

=== HAND PROOF
This is the proof of Theorem 1.1 in the library with one more conclusion: the polytopes of the count contain the forced vectors. In the finite form (`count_core'`) the points of each polytope are the images of the fixed vectors x0 and of one vector for each box under a linear isomorphism, up to positive factors. The fixed vectors include the vertices of the m + 1 regular n-gons and the pair caps. The arithmetic (`params'`, `many_of_core'`) is that of Section 5. It takes a prime n with n > N / P, where P depends only on d and ε.

=== STATEMENTS AND FIDELITY
An auxiliary module: the statements are steps of the proof of Theorems 5.7 and 5.9 and Proposition 5.10. They were not read by an independent reader.
* Has m n v : there is an injective linear map Θ from (ℝ²)^(m+1) × ℝ to ℝ × ℝ^d, and for each forced vector b a point v (y b) and a factor s > 0 with Θ b = s (1, v (y b)). It is a definition. It does not say that the indices y b are different.
* core_dim, count_dim' : auxiliary. count_dim' is Theorem 1.1 with a prime n ≥ 200 with N < P n and with Has (⌊d/2⌋ - 1) n for each polytope.
-/

open Module

namespace PT4.Dim
open PT4.Cap

/-- The configuration `v` has a subfamily that is projectively equivalent to the family of the forced vectors: the vertices of the `m + 1` regular `n`-gons and the pair caps. -/
def Has (m n : ℕ) {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  ∃ (y : Bs m n → ι) (Θ : Sp (m + 1) →ₗ[ℝ] ℝ × (Fin d → ℝ)) (s : Bs m n → ℝ), Function.Injective Θ ∧ ∀ a, 0 < s a ∧ Θ (bs a) = s a • (1, v (y a))

/-- the finite form of the count; each polytope has the forced vectors -/
def CoreQ (m D B a f C d : ℕ) : Prop := ∀ {n : ℕ} [Fact n.Prime] (_ : 200 ≤ n) (_ : (D + 1).factorial < n) (q M S K : ℕ) (_ : 1 ≤ q) (_ : 6300 * (m + 1) ^ 2 * q ≤ n)
    (_ : C * S ≤ (2 * q + 1) ^ (D * (m + 1))) (_ : M + 2 ≤ (n / 16 / (300 * (m + 1) * q)) ^ (m + 1)) (_ : K * (B * n + a + M * S) ^ f ≤ S ^ M),
    ∃ v : Fin K → Fin (B * n + a + M) → Fin d → ℝ, (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧ ∀ t, Has m n (v t)

/-- the count with the exponent `c`: for each `ε > 0` there is a constant `P` so that for all large `N` the polytopes have the forced vectors for one prime `n > N / P` -/
def ManyQ (m : ℕ) (c : ℝ) (d : ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, 0 < P ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (n K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), n.Prime ∧ 200 ≤ n ∧ N < P * n ∧ (N : ℝ) ^ ((c - ε) * N) ≤ K ∧
      (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧ ∀ t, Has m n (v t)

namespace CoreG
/-- one configuration of fixed vectors and one of S vectors for each of M places: many classes -/
theorem count_core' {d : ℕ} {E I Fm : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype I] [Fintype Fm] (hd : finrank ℝ E = d + 1)
    (x0 : I → E) (M S K A : ℕ) (hA : Fintype.card I = A) (hA0 : 0 < A) (ζ : Fin M → Fin S → E) (inj : ∀ i, Function.Injective (ζ i))
    (cen : Fin M → Dual ℝ E) (h1 : ∀ i a, cen i (ζ i a) = -1) (h2 : ∀ i j a, j ≠ i → 0 ≤ cen i (ζ j a)) (h0 : ∀ i j, 0 ≤ cen i (x0 j))
    (hP : ∀ f : Fin M → Fin S, PU6.HPoly (Sum.elim x0 fun i => ζ i (f i)) ∧ PU6.HPU (Sum.elim x0 fun i => ζ i (f i)))
    (fr : Fm → I) (frame : ∀ G1 G2 : E →ₗ[ℝ] E, Function.Injective G2 → ∀ C : Fm → ℝ, (∀ q, 0 < C q) → (∀ q, G1 (x0 (fr q)) = C q • G2 (x0 (fr q))) →
      ∃ r : ℝ, 0 < r ∧ ∀ x, G1 x = r • G2 x)
    (hK : K * (A + M * S) ^ Fintype.card Fm ≤ S ^ M) :
    ∃ v : Fin K → Fin (A + M) → Fin d → ℝ, (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧ ∀ t, ∃ (y : I → Fin (A + M)) (Θ : E →ₗ[ℝ] ℝ × (Fin d → ℝ)) (s : I → ℝ), Function.Injective Θ ∧ ∀ i, 0 < s i ∧ Θ (x0 i) = s i • (1, v t (y i)) := by
  classical
  let X : I ⊕ (Fin M × Fin S) → E := Sum.elim x0 fun p => ζ p.1 p.2
  let x : (Fin M → Fin S) → I ⊕ Fin M → E := fun f => Sum.elim x0 fun i => ζ i (f i)
  let em : (Fin M → Fin S) → I ⊕ Fin M → I ⊕ (Fin M × Fin S) := fun f => Sum.map id fun i => (i, f i)
  have hem : ∀ f r, x f r = X (em f r) := by rintro f (i | i) <;> rfl
  -- a vector that is negative at the centre i is a vector of the place i
  have neg : ∀ (e : I ⊕ (Fin M × Fin S)) i, cen i (X e) < 0 → ∃ a, e = .inr (i, a) := by
    rintro (j | ⟨j, a⟩) i h
    · exact absurd h (not_lt.2 (h0 i j))
    · by_cases hj : j = i
      · subst hj; exact ⟨a, rfl⟩
      · exact absurd h (not_lt.2 (h2 i j a hj))
  have hX : ∀ f0 : Fin M → Fin S, ∀ a b, ∀ s t : ℝ, 0 < s → 0 < t → s • X a = t • X b → a = b := by
    intro f0 a b s t hs ht h
    have half : ∀ (a b : I ⊕ (Fin M × Fin S)) (s t : ℝ), 0 < s → 0 < t → s • X a = t • X b → ∀ i y, a = .inr (i, y) → a = b := by
      rintro a b s t hs ht h i y rfl
      have e1 := congrArg (cen i) h
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, show cen i (X (.inr (i, y))) = -1 from h1 i y] at e1
      have h3 : cen i (X b) < 0 := by
        by_contra h4
        have := mul_nonneg ht.le (not_lt.1 h4)
        linarith
      obtain ⟨z, rfl⟩ := neg b i h3
      rw [show cen i (X (.inr (i, z))) = -1 from h1 i z] at e1
      have e2 : s = t := by linarith
      rw [e2] at h
      rw [inj i (smul_right_injective _ ht.ne' h : ζ i y = ζ i z)]
    rcases a with j | ⟨i, y⟩
    · rcases b with j' | ⟨i, y⟩
      · have := Cnt.nonprop (hP f0).1 (.inl j) (.inl j') s t hs ht h
        rw [Sum.inl.inj this]
      · exact (half _ _ t s ht hs h.symm i y rfl).symm
    · exact half _ _ s t hs ht h i y rfl
  have card1 : Fintype.card (I ⊕ Fin M) = A + M := by rw [Fintype.card_sum, hA, Fintype.card_fin]
  have card2 : Fintype.card (I ⊕ (Fin M × Fin S)) = A + M * S := by rw [Fintype.card_sum, hA, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  let e : Fin (A + M) ≃ I ⊕ Fin M := (finCongr card1.symm).trans (Fintype.equivFin _).symm
  choose v Θ t_ ht hQ hU using fun f => Cnt.affine_of_homog' hd (x f ∘ e) (PU6.HPoly_equiv (x f) e (hP f).1) (PU6.HPU_equiv (x f) e (hP f).2)
  -- the classes
  have cls : ∀ f0, Nat.card {f // PU6.CombEquiv (v f0) (v f)} ≤ (A + M * S) ^ Fintype.card Fm := by
    intro f0
    have tr : ∀ f : {f // PU6.CombEquiv (v f0) (v f)}, ∃ (G : E →ₗ[ℝ] E) (τ : I ⊕ Fin M → I ⊕ (Fin M × Fin S)) (ρ : I ⊕ Fin M → ℝ),
        Function.Injective G ∧ (∀ r, 0 < ρ r ∧ G (x f0 r) = ρ r • X (τ r)) ∧ (∀ i, ∃ r, τ r = em f.1 i) ∧ ∀ r, ∃ i, τ r = em f.1 i := by
      rintro ⟨f, σ, hσ⟩
      obtain ⟨g, kk, hg⟩ := hU f0 _ (v f) (hQ f) σ hσ
      refine ⟨((Θ f0).symm.trans (g.trans (Θ f))).toLinearMap, fun r => em f (e (σ (e.symm r))),
        fun r => t_ f0 (e.symm r) * kk (e.symm r) / t_ f (σ (e.symm r)), LinearEquiv.injective _, ?_, ?_, fun r => ⟨_, rfl⟩⟩
      · intro r
        have a1 := ht f0 (e.symm r)
        have a2 := ht f (σ (e.symm r))
        have a3 := hg (e.symm r)
        refine ⟨div_pos (mul_pos a1.1 a3.1) a2.1, ?_⟩
        have b1 : x f0 r = t_ f0 (e.symm r) • Θ f0 (1, v f0 (e.symm r)) := by rw [← a1.2]; simp
        have b2 : X (em f (e (σ (e.symm r)))) = t_ f (σ (e.symm r)) • Θ f (1, v f (σ (e.symm r))) := by rw [← a2.2, ← hem]; rfl
        rw [b2, b1, map_smul]
        show t_ f0 (e.symm r) • Θ f (g ((Θ f0).symm (Θ f0 (1, v f0 (e.symm r))))) = _
        rw [LinearEquiv.symm_apply_apply, a3.2, map_smul, smul_smul, smul_smul, div_mul_cancel₀ _ a2.1.ne']
      · intro i
        exact ⟨e (σ.symm (e.symm i)), by simp⟩
    choose G τ ρ g1 g2 g3 g4 using tr
    have injJ : Function.Injective (fun f : {f // PU6.CombEquiv (v f0) (v f)} => fun q => τ f (.inl (fr q))) := by
      intro f f' hff
      have hτ : τ f = τ f' := by
        obtain ⟨r, hr, key⟩ := frame (G f) (G f') (g1 f') (fun q => ρ f (.inl (fr q)) / ρ f' (.inl (fr q))) (fun q => div_pos (g2 f _).1 (g2 f' _).1) (fun q => by
          have a1 := (g2 f (.inl (fr q))).2
          have a2 := (g2 f' (.inl (fr q))).2
          have a3 : τ f (.inl (fr q)) = τ f' (.inl (fr q)) := congrFun hff q
          have a4 : x f0 (.inl (fr q)) = x0 (fr q) := rfl
          rw [a4] at a1 a2
          rw [a1, a2, a3, smul_smul, div_mul_cancel₀ _ (g2 f' _).1.ne'])
        funext q
        have a1 := key (x f0 q)
        rw [(g2 f _).2, (g2 f' _).2, smul_smul] at a1
        exact hX f0 _ _ _ _ (g2 f _).1 (mul_pos hr (g2 f' _).1) a1
      apply Subtype.ext
      funext i
      obtain ⟨r, hr⟩ := g3 f (.inr i)
      obtain ⟨i', hi'⟩ := g4 f' r
      rw [← hτ, hr] at hi'
      rcases i' with i' | i'
      · cases hi'
      · have h3 := Sum.inr.inj hi'
        obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
        dsimp only at h4 h5
        subst h4; exact h5
    rw [Nat.card_eq_fintype_card]
    refine (Fintype.card_le_of_injective _ injJ).trans (le_of_eq ?_)
    rw [Fintype.card_fun, card2]
  obtain ⟨φ, hφ⟩ := Cnt.classes (fun f f' => PU6.CombEquiv (v f) (v f')) (fun f => Cnt.ce_refl _) (fun _ _ h => Cnt.ce_symm h)
    (fun _ _ _ h h' => Cnt.ce_trans h h') _ (pow_pos (by omega) _) cls K (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact hK)
  refine ⟨fun t => v (φ t), fun t => ⟨hQ _, hU _⟩, hφ, fun t => ⟨fun i => e.symm (.inl i), (Θ (φ t)).symm.toLinearMap, fun i => t_ (φ t) (e.symm (.inl i)), (Θ (φ t)).symm.injective, fun i => ⟨(ht _ _).1, ?_⟩⟩⟩
  have h := (ht (φ t) (e.symm (.inl i))).2
  have h' : x0 i = t_ (φ t) (e.symm (.inl i)) • Θ (φ t) (1, v (φ t) (e.symm (.inl i))) := by rw [← h]; simp [x]
  show (Θ (φ t)).symm (x0 i) = _
  rw [h', map_smul, LinearEquiv.symm_apply_apply]

end CoreG
open CoreG

/-- `core_even` from the statements of the modules PT4DimEven, PT4DimMany, PT4DimPack -/
theorem core_even_of' (m : ℕ) (hm : 1 ≤ m)
    (H6 : ∀ {n : ℕ} [NeZero n] {κ : Type}, 55 ≤ n → IsUnit (3 : ZMod n) → ∀ w : κ → Sp (m + 1), AdmE n w → PU6.HPoly (gd n w) ∧ PU6.HPU (gd n w))
    (H3 : ∀ {n : ℕ} [Fact n.Prime], (2 * (m + 1) + 1).factorial < n → ∀ q : ℕ, 1 ≤ q → 6300 * (m + 1) ^ 2 * q ≤ n → ∀ c : Ce (m + 1) n,
      ∃ W : Finset (Sp (m + 1)), (2 * q + 1) ^ (2 * (m + 1) * (m + 1)) ≤ Cr 1 (m + 1) (2 * (m + 1)) * W.card ∧ ∀ w ∈ W, InBx q c w)
    (H4 : ∀ {n : ℕ}, 200 ≤ n → ∀ q M : ℕ, 1 ≤ q → M ≤ (n / 16 / (300 * (m + 1) * q)) ^ (m + 1) →
      ∃ c : Fin M → Ce (m + 1) n, (∀ i t, Bx q (c i) t → Fr t) ∧ ∀ i j t, Bx q (c i) t → Bx q (c j) t → i = j) :
    CoreQ m (2 * (m + 1)) (9 * m + 1) 0 (3 * (m + 1)) (Cr 1 (m + 1) (2 * (m + 1))) (2 * (m + 1)) := by
  intro n _ hn hf q M S K hq hqn hS hM hK
  have : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  obtain ⟨c, c1, c2⟩ := H4 hn q M hq (by omega)
  choose W hW1 hW2 using fun i => H3 hf q hq hqn (c i)
  have hcard : ∀ i, S ≤ (W i).card := fun i => Nat.le_of_mul_le_mul_left (hS.trans (hW1 i)) (Cr_pos _ _ _)
  choose ζ inj hz using fun i => pick _ (W i) S (hcard i) (hW2 i)
  have self : ∀ i, Bx q (c i) (c i) := fun i => bx_self (by omega) hq _
  refine count_core' (Fm := Fin (m + 1) × Fin 3) (finrank_Sp (m + 1)) (bs : Bs m n → Sp (m + 1)) M S K ((9 * m + 1) * n + 0) card_Bs (by positivity) ζ inj
    (fun i => TT (c i)) (fun i a => (hz i a).ctr) (fun i j a hj => ?_) (fun i j => bs_nonneg (by omega) hm _ (fr_fvd (c1 i _ (self i))) j)
    (fun f => H6 (by omega) (unit3 (by omega)) _ (adm_even c c1 c2 _ fun i => hz i (f i)))
    (fun q => .inl (q.1, ((q.2 : ℕ) : ZMod n))) (fun G1 G2 hG C hC h => ⟨C (0, 0), hC _, frame_even (n := n) (by omega) hm G1 G2 hG C h⟩) ?_
  · by_contra hneg
    exact hj (c2 i j _ (self i) ((hz j a).box _ (not_le.1 hneg).le)).symm
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm (m + 1) 3]; exact hK

/-- `core_odd` from the statements of the modules PT4DimOdd, PT4DimManyO, PT4DimPack, PT4DimLink -/
theorem core_odd_of' (m : ℕ) (hm : 1 ≤ m)
    (H7 : ∀ {n : ℕ} [NeZero n] {κ : Type}, 55 ≤ n → IsUnit (3 : ZMod n) → ∀ w : κ → Sp (m + 1) × ℝ, AdmO n w → PU6.HPoly (go n w) ∧ PU6.HPU (go n w))
    (H3 : ∀ {n : ℕ} [Fact n.Prime], (2 * (m + 1) + 2).factorial < n → ∀ q : ℕ, 1 ≤ q → 6300 * (m + 1) ^ 2 * q ≤ n → ∀ c : Ce (m + 1) n,
      ∃ W : Finset (Sp (m + 1) × ℝ), (2 * q + 1) ^ ((2 * (m + 1) + 1) * (m + 1)) ≤ Cr 2 (m + 1) (2 * (m + 1) + 1) * W.card ∧ ∀ w ∈ W, InBxO q c w)
    (H4 : ∀ {n : ℕ}, 200 ≤ n → ∀ q M : ℕ, 1 ≤ q → M ≤ (n / 16 / (300 * (m + 1) * q)) ^ (m + 1) →
      ∃ c : Fin M → Ce (m + 1) n, (∀ i t, Bx q (c i) t → Fr t) ∧ ∀ i j t, Bx q (c i) t → Bx q (c j) t → i = j)
    (H5 : ∀ {n : ℕ} [NeZero n], 64 ≤ n → Odd n → ∀ q : ℕ, 1 ≤ q → ∃ b : Ce (m + 1) n → Sp (m + 1) × ℝ, (∀ c, InBxO q c (b c) ∧
      (∀ x : Sp (m + 1), (∀ t : Ce (m + 1) n, TO (t, false) (b c) = 0 → TT t x = 0) → ∃ r : ℝ, x = r • (b c).1) ∧
      ∀ x : Sp (m + 1), (∀ t : Ce (m + 1) n, TO (t, true) (b c) = 0 → TT t x = 0) → ∃ r : ℝ, x = r • ((b c).1 + (b c).2 • ctrS (m + 1))) ∧
      ∀ c c' : Ce (m + 1) n, c ≠ c' → ∀ r s : ℝ, r • (b c).1.1 = s • (b c').1.1 → r = 0 ∧ s = 0) :
    CoreQ m (2 * (m + 1) + 1) (9 * m + 1) 4 (3 * (m + 1) + 2) (Cr 2 (m + 1) (2 * (m + 1) + 1)) (2 * (m + 1) + 1) := by
  intro n _ hn hf q M S K hq hqn hS hM hK
  have : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  have hodd : Odd n := (Fact.out : n.Prime).odd_of_ne_two (by omega)
  obtain ⟨c0, d1, d2⟩ := H4 hn q (M + 2) hq hM
  obtain ⟨b, hb, hb'⟩ := H5 (n := n) (by omega) hodd q hq
  let e : Bool ⊕ Fin M ≃ Fin (M + 2) := Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, add_comm])
  let c : Bool ⊕ Fin M → Ce (m + 1) n := fun i => c0 (e i)
  have c1 : ∀ i t, Bx q (c i) t → Fr t := fun i t h => d1 _ t h
  have c2 : ∀ i j t, Bx q (c i) t → Bx q (c j) t → i = j := fun i j t h h' => e.injective (d2 _ _ t h h')
  choose W hW1 hW2 using fun i : Fin M => H3 hf q hq hqn (c (.inr i))
  have hcard : ∀ i, S ≤ (W i).card := fun i => Nat.le_of_mul_le_mul_left (hS.trans (hW1 i)) (Cr_pos _ _ _)
  choose ζ inj hz using fun i => pick _ (W i) S (hcard i) (hW2 i)
  have self : ∀ i, Bx q (c i) (c i) := fun i => bx_self (by omega) hq _
  have pos : ∀ (i j : Bool ⊕ Fin M) (w : Sp (m + 1) × ℝ), InBxO q (c j) w → j ≠ i → 0 ≤ TO (c i, false) w := by
    intro i j w hw hj
    by_contra hneg
    exact hj (c2 i j _ (self i) (hw.box _ (not_le.1 hneg).le)).symm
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
      have h1 := self (.inl false)
      have := c2 (.inl false) (.inl true) _ h1 (h ▸ self (.inl true))
      cases this
  let x0 : (Bool ⊕ Bs m n) ⊕ Bool → Sp (m + 1) × ℝ := Sum.elim (Sum.elim (ap (m + 1)) fun a => (bs a, 0)) fun β => b (c (.inl β))
  have hx : ∀ f : Fin M → Fin S, (Sum.elim x0 fun i => ζ i (f i)) = go n (w f) ∘ Equiv.sumAssoc (Bool ⊕ Bs m n) Bool (Fin M) := by
    intro f; funext r
    rcases r with (r | β) | i <;> rfl
  have hfr : finrank ℝ (Sp (m + 1) × ℝ) = 2 * (m + 1) + 1 + 1 := by rw [Module.finrank_prod, CoreG.finrank_Sp, Module.finrank_self]
  have wrap : (∃ v : Fin K → Fin ((9 * m + 1) * n + 4 + M) → Fin (2 * (m + 1) + 1) → ℝ, (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧
      ∀ t, ∃ (y : (Bool ⊕ Bs m n) ⊕ Bool → Fin ((9 * m + 1) * n + 4 + M)) (Θ : (Sp (m + 1) × ℝ) →ₗ[ℝ] ℝ × (Fin (2 * (m + 1) + 1) → ℝ)) (s : (Bool ⊕ Bs m n) ⊕ Bool → ℝ), Function.Injective Θ ∧
        ∀ i, 0 < s i ∧ Θ (x0 i) = s i • (1, v t (y i))) →
      ∃ v : Fin K → Fin ((9 * m + 1) * n + 4 + M) → Fin (2 * (m + 1) + 1) → ℝ, (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧ ∀ t, Has m n (v t) := by
    rintro ⟨v, h1, h2, h3⟩
    refine ⟨v, h1, h2, fun t => ?_⟩
    obtain ⟨y, Θ, s, k1, k2⟩ := h3 t
    exact ⟨fun a => y (.inl (.inr a)), Θ.comp (LinearMap.inl ℝ (Sp (m + 1)) ℝ), fun a => s (.inl (.inr a)), k1.comp LinearMap.inl_injective, fun a => k2 (.inl (.inr a))⟩
  refine wrap (count_core' (Fm := (Fin (m + 1) × Fin 3) ⊕ Bool) hfr x0 M S K ((9 * m + 1) * n + 4) ?_ (by positivity) ζ inj
    (fun i => TO (c (.inr i), false)) (fun i a => by rw [TO_false]; exact (hz i a).ctr) (fun i j a hj => pos _ (.inr j) _ (hz j a) fun h => hj (Sum.inr.inj h)) ?_
    (fun f => ?_) (Sum.elim (fun q => .inl (.inr (.inl (q.1, ((q.2 : ℕ) : ZMod n))))) fun β => .inl (.inl β))
    (fun G1 G2 hG C hC h => ⟨C (.inl (0, 0)), hC _, frame_odd (n := n) (by omega) hm G1 G2 hG (fun q => C (.inl q)) (fun β => C (.inr β)) (fun q => h (.inl q)) fun β => h (.inr β)⟩) ?_)
  · rw [Fintype.card_sum, Fintype.card_sum, card_Bs, Fintype.card_bool]; ring
  · rintro i ((β | a) | β)
    · show 0 ≤ TO (c (.inr i), false) (ap (m + 1) β)
      rw [TO_false]
      cases β
      · show 0 ≤ TT (c (.inr i)) 0
        rw [map_zero]
      · show 0 ≤ TT (c (.inr i)) (ctrS (m + 1))
        rw [TT_ctr]; norm_num
    · show 0 ≤ TO (c (.inr i), false) (bs a, 0)
      rw [TO_false]
      exact bs_nonneg (by omega) hm _ (fr_fvd (c1 _ _ (self _))) a
    · exact pos (.inr i) (.inl β) _ (hb _).1 (by simp)
  · rw [hx f]
    have h := H7 (by omega) (unit3 (by omega)) (w f) (hA f)
    exact ⟨PU6.HPoly_equiv _ _ h.1, PU6.HPU_equiv _ _ h.2⟩
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, mul_comm (m + 1) 3]; exact hK

namespace DAr
/-- (2): the numbers n, q, M, S for given A and N -/
theorem params' (k D B a C A N : ℕ) (hk : 2 ≤ k) (hD : 1 ≤ D) (hB : 1 ≤ B) (hC : 1 ≤ C) (hA : 1 ≤ A)
    (hN : 2 * (A + B) * (C * ((9600 * k) ^ k * (2 * (A + B) + 1)) + 200 + (D + 1).factorial + a + 1) ≤ N) :
    ∃ n q M S : ℕ, N < 2 * (A + B) * n ∧ n.Prime ∧ 200 ≤ n ∧ (D + 1).factorial < n ∧ 1 ≤ q ∧ 6300 * k ^ 2 * q ≤ n ∧ C * S ≤ (2 * q + 1) ^ (D * k) ∧ M + 2 ≤ (n / 16 / (300 * k * q)) ^ k ∧
      N = B * n + a + M ∧ A * N ≤ (A + B) * (M + a) ∧ 1 ≤ S ∧
      N ^ (D * (k - 1)) ≤ (2 * (A + B)) ^ (D * (k - 1)) * ((9600 * k) ^ k * (2 * (A + B) + 1)) ^ D * (2 * C) * S := by
  obtain ⟨P, hP⟩ : ∃ P, P = 2 * (A + B) := ⟨_, rfl⟩
  rw [← hP] at hN ⊢
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = (9600 * k) ^ k * (P + 1) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = N / P := ⟨_, rfl⟩
  have hP0 : 0 < P := by omega
  have hm1 : C * ((9600 * k) ^ k * (P + 1)) + 200 + (D + 1).factorial + a + 1 ≤ m := by rw [hm, Nat.le_div_iff_mul_le hP0, Nat.mul_comm]; exact hN
  have hm2 : P * m ≤ N := by rw [hm]; exact Nat.mul_div_le N _
  have hm3 : N < P * (m + 1) := by rw [hm]; exact Nat.lt_mul_div_succ N hP0
  obtain ⟨n, hp, hn1, hn2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hnN : (A + B) * n ≤ N := by
    calc (A + B) * n ≤ (A + B) * (2 * m) := Nat.mul_le_mul_left _ hn2
      _ = P * m := by rw [hP]; ring
      _ ≤ N := hm2
  have hNn : N < P * n := lt_of_lt_of_le hm3 (Nat.mul_le_mul_left _ hn1)
  obtain ⟨q, hq1, hq2, hq3, hq4, hq5⟩ := root k P C n hk (by omega) hC (by omega)
  have ha : B * n + a ≤ N := by
    have h1 : n ≤ A * n := Nat.le_mul_of_pos_left _ hA
    rw [Nat.add_mul] at hnN; omega
  obtain ⟨M, hM⟩ : ∃ M, N = B * n + a + M := ⟨N - (B * n + a), by omega⟩
  have hSk : C ≤ (2 * q + 1) ^ (D * k) := by
    refine hq5.trans (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left _ hD))
  obtain ⟨S, hS⟩ : ∃ S, S = (2 * q + 1) ^ (D * k) / C := ⟨_, rfl⟩
  have hS1 : C * S ≤ (2 * q + 1) ^ (D * k) := by rw [hS]; exact Nat.mul_div_le _ _
  have hS2 : (2 * q + 1) ^ (D * k) < C * (S + 1) := by rw [hS]; exact Nat.lt_mul_div_succ _ hC
  have hS3 : 1 ≤ S := by rw [hS, Nat.le_div_iff_mul_le hC]; omega
  have hS4 : (2 * q + 1) ^ (D * k) ≤ 2 * C * S := by
    calc (2 * q + 1) ^ (D * k) ≤ C * (S + 1) := hS2.le
      _ ≤ C * (2 * S) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * C * S := by ring
  refine ⟨n, q, M, S, hNn, hp, by omega, by omega, hq1, hq2, hS1, by omega, hM, ?_, hS3, ?_⟩
  · have e : (A + B) * N = B * ((A + B) * n) + (A + B) * (M + a) := by rw [hM]; ring
    have e' : (A + B) * N = A * N + B * N := by ring
    have h1 := Nat.mul_le_mul_left B hnN
    omega
  · rw [← hc1] at hq4 ⊢
    calc N ^ (D * (k - 1)) ≤ (P * n) ^ (D * (k - 1)) := Nat.pow_le_pow_left hNn.le _
      _ = P ^ (D * (k - 1)) * (n ^ (k - 1)) ^ D := by rw [mul_pow, ← pow_mul n, Nat.mul_comm (k - 1) D]
      _ ≤ P ^ (D * (k - 1)) * (c1 * (2 * q + 1) ^ k) ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq4 D)
      _ = P ^ (D * (k - 1)) * c1 ^ D * (2 * q + 1) ^ (D * k) := by rw [mul_pow, ← pow_mul (2 * q + 1), Nat.mul_comm k D, Nat.mul_assoc]
      _ ≤ P ^ (D * (k - 1)) * c1 ^ D * (2 * C * S) := Nat.mul_le_mul_left _ hS4
      _ = P ^ (D * (k - 1)) * c1 ^ D * (2 * C) * S := by ring

end DAr
open DAr

/-- (N2) module PT4DimArith. Text, Section 7: from the finite form to the exponent D (k - 1). -/
theorem many_of_core' (m D B a f C d : ℕ) (hk : 2 ≤ m + 1) (hD : 1 ≤ D) (hB : 1 ≤ B) (hC : 1 ≤ C) (h : CoreQ m D B a f C d) : ManyQ m ((D : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) d := by
  obtain ⟨k, hkm⟩ : ∃ k, k = m + 1 := ⟨_, rfl⟩
  rw [← hkm] at hk ⊢
  intro ε hε
  obtain ⟨E, hE⟩ : ∃ E, E = D * (k - 1) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact Nat.succ_le_of_lt (Nat.mul_pos hD (by omega))
  have hEr : (D : ℝ) * ((k : ℝ) - 1) = E := by rw [hE, Nat.cast_mul, Nat.cast_sub (by omega)]; simp
  rw [hEr]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min ε 1 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min hε one_pos
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_right _ _
  have hδε : δ ≤ ε := by rw [hδ]; exact min_le_left _ _
  obtain ⟨A0, hA0⟩ := exists_nat_ge (2 * (B * E : ℝ) / δ)
  obtain ⟨A, hA⟩ : ∃ A, A = A0 + 1 := ⟨_, rfl⟩
  have hAB : 2 * (B * E : ℝ) ≤ δ * (A + B) := by
    rw [div_le_iff₀ hδ0] at hA0
    have h1 : (0 : ℝ) ≤ δ * (1 + B) := by positivity
    rw [hA]; push_cast; linarith
  obtain ⟨De, hDe⟩ : ∃ De, De = (2 * (A + B)) ^ E * ((9600 * k) ^ k * (2 * (A + B) + 1)) ^ D * (2 * C) := ⟨_, rfl⟩
  have hD1 : 1 ≤ De := by
    rw [hDe]
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)))) (by omega))
  obtain ⟨N1, hN1⟩ := exists_nat_ge (4 * (((a : ℝ) + f) * E + f + 1) / δ)
  obtain ⟨N2, hN2⟩ := exists_nat_ge (Real.exp (4 * Real.log De / δ))
  refine ⟨2 * (A + B), by omega, max (2 * (A + B) * (C * ((9600 * k) ^ k * (2 * (A + B) + 1)) + 200 + (D + 1).factorial + a + 1)) (max N1 N2), fun N hN => ?_⟩
  have g0 := le_trans (le_max_left _ _) hN
  have g1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have g2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have r1 : 4 * (((a : ℝ) + f) * E + f + 1) ≤ δ * (N : ℝ) := by
    have h : 4 * (((a : ℝ) + f) * E + f + 1) / δ ≤ (N : ℝ) := le_trans hN1 (by exact_mod_cast g1)
    rw [div_le_iff₀ hδ0] at h; linarith
  have r2 : 4 * Real.log De ≤ δ * Real.log N := by
    have h : Real.exp (4 * Real.log De / δ) ≤ (N : ℝ) := le_trans hN2 (by exact_mod_cast g2)
    have h' := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h)).mpr h
    rw [div_le_iff₀ hδ0] at h'; linarith
  obtain ⟨n, q, M, S, hnP, hp, hn, hfa, hq, hqn, hS, hMp, hNM, hAM, hS1, hS4⟩ := params' k D B a C A N hk hD hB hC (by omega) g0
  rw [← hE, ← hDe] at hS4
  have hBn : 1 ≤ B * n := Nat.succ_le_of_lt (Nat.mul_pos hB (by omega))
  have hN2' : 2 ≤ N := by
    have := Nat.le_mul_of_pos_left n hB
    omega
  obtain ⟨hfM, hb⟩ := big E A B a f N M S De δ hδ0 hδ1 hE1 (by omega) hAB hAM hS4 hS1 hD1 hN2' r1 r2
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hE1r : (1 : ℝ) ≤ E := by exact_mod_cast hE1
  have hx : (1 : ℝ) ≤ (N : ℝ) ^ (((E : ℝ) - δ) * N) := Real.one_le_rpow hN1r (mul_nonneg (by linarith) (by linarith))
  have hKr := quot (B * n + a) M S N f _ hNM (by omega) hN2' hS1 hfM hx hb
  have : Fact n.Prime := ⟨hp⟩
  rw [hkm] at hqn hS hMp
  obtain ⟨v, hv, hv', hv''⟩ := h hn hfa q M S (S ^ M / (B * n + a + M * S) ^ f) hq hqn hS hMp (Nat.div_mul_le_self _ _)
  subst hNM
  refine ⟨n, _, v, hp, hn, hnP, le_trans (Real.rpow_le_rpow_of_exponent_le hN1r ?_) hKr, hv, hv', hv''⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)


theorem core_even' (m : ℕ) (hm : 1 ≤ m) : CoreQ m (2 * (m + 1)) (9 * m + 1) 0 (3 * (m + 1)) (Cr 1 (m + 1) (2 * (m + 1))) (2 * (m + 1)) :=
  core_even_of' m hm (fun hn h3 w hw => even_poly hn h3 hm w hw) (fun hn q hq hqn c => many_even (by omega) hn q hq hqn c) (fun hn q M hq hM => packing_dim hn q M hq hM)

theorem core_odd' (m : ℕ) (hm : 1 ≤ m) : CoreQ m (2 * (m + 1) + 1) (9 * m + 1) 4 (3 * (m + 1) + 2) (Cr 2 (m + 1) (2 * (m + 1) + 1)) (2 * (m + 1) + 1) :=
  core_odd_of' m hm (fun hn h3 w hw => odd_poly hn h3 hm w hw) (fun hn q hq hqn c => many_odd (by omega) hn q hq hqn c) (fun hn q M hq hM => packing_dim hn q M hq hM)
    (fun hn ho q hq => link_caps (by omega) hn ho q hq)

/-- the finite form in every dimension `d ≥ 4` -/
theorem core_dim (d : ℕ) (hd : 4 ≤ d) : ∃ a f C : ℕ, 1 ≤ C ∧ CoreQ (d / 2 - 1) d (9 * (d / 2 - 1) + 1) a f C d := by
  obtain ⟨m, hm⟩ : ∃ m, m = d / 2 - 1 := ⟨_, rfl⟩
  rw [← hm]
  rcases (by omega : d = 2 * (m + 1) ∨ d = 2 * (m + 1) + 1) with rfl | rfl
  · exact ⟨_, _, _, Cr_pos _ _ _, core_even' m (by omega)⟩
  · exact ⟨_, _, _, Cr_pos _ _ _, core_odd' m (by omega)⟩

/-- **The count, with the forced vectors.** -/
theorem count_dim' (d : ℕ) (hd : 4 ≤ d) : ManyQ (d / 2 - 1) ((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1)) d := by
  obtain ⟨a, f, C, hC, h⟩ := core_dim d hd
  have := many_of_core' (d / 2 - 1) d _ a f C d (by omega) (by omega) (by omega) hC h
  rwa [show d / 2 - 1 + 1 = d / 2 by omega] at this

end PT4.Dim

#print axioms PT4.Dim.count_dim'
