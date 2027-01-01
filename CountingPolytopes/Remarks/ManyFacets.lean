/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.ForcedVectors
public import CountingPolytopes.Remarks.SimplicialPolygons

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

The count for polytopes with many facets

=== HAND PROOF
1. The finite form of the count (`count_choice`) keeps the choice: each polytope has, up to a linear isomorphism and positive factors, the forced vectors, the linking caps for odd d, and one cap in each of M disjoint boxes of the free region.
2. Let t be a cell of the free region in no box. Its form is nonnegative at all vertices: at the forced vectors, because t is in no hole of a pair cap; at the caps, because a cap has a value ≤ 0 only in its box. The form is determined up to a factor by its zeros at the polygon vertices (`form_eq`). So its zero set is a face, and the vectors of this face span a hyperplane: it is a facet (`facet_of`). Different cells give different facets (`cell_inj`).
3. The free region has at least n (n - 56)^m cells, with m + 1 = ⌊d/2⌋ (`card_fr`). A box has at most (300(m+1)q)^(m+1) cells (`card_bx`), and M (300(m+1)q)^(m+1) ≤ (n/16)^(m+1). For n ≥ 200 at least (n/2)^(m+1) cells remain (`many_cells`).
4. The arithmetic of Theorem 1.1 gives n > N/P with P that depends only on d and ε. So c = (1/(2P))^⌊d/2⌋.

=== STATEMENTS AND FIDELITY
Reader verdicts:
- `CountingPolytopes.ManyFacets.count_many_facets`: SAME, Proposition 5.10: The same count, each polytope has at least c N^floor(d/2) facets, c chosen before N.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
Printed text (Proposition 5.10): "Let $d\ge4$ and $\varepsilon>0$. There is a number $c>0$ such that for all sufficiently large $N$ there are at least $N^{(d(\lfloor d/2\rfloor-1)-\varepsilon)N}$ projectively unique $d$-polytopes with exactly $N$ vertices and at least $c\,N^{\lfloor d/2\rfloor}$ facets, no two of them combinatorially equivalent."
* facets v : the number of the faces Z of v for which the vectors (1, v i), i in Z, have the rank d. For a d-polytope these are the faces of dimension d - 1.
* count_many_facets : for d ≥ 4 and ε > 0 there are c > 0 and N0 so that for all N ≥ N0 there are K ≥ N^((d(⌊d/2⌋-1)-ε)N) projectively unique d-polytopes with exactly N vertices, pairwise not combinatorially equivalent, each with at least c N^⌊d/2⌋ facets. The constant c depends on d and ε. No hypothesis.
-/

open Module

namespace CountingPolytopes.ManyFacets
open PT4.Cap PT4.Cap.Ker PT4.Dim PT4.Dim.CoreG PT4.Dim.DAr

/-- one more than the dimension of the affine hull of the points of `Z` -/
noncomputable def rk {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) : ℕ := finrank ℝ (Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin d → ℝ))) '' Z))

/-- the number of facets of a `d`-polytope: the faces with an affine hull of dimension `d - 1` -/
noncomputable def facets {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : ℕ := Nat.card {Z : Set ι // PU6.IsFace v Z ∧ rk v Z = d}

/-- at least `(n / 2) ^ (m + 1)` facets -/
def FacN (m n : ℕ) {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop := ((n : ℝ) / 2) ^ (m + 1) ≤ facets v

/-- a form that is determined up to a factor by its zeros gives a facet -/
theorem facet_of {ι E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {d : ℕ} (hd : finrank ℝ E = d + 1) {y : ι → E} {v : ι → Fin d → ℝ} {Θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] E}
    {s : ι → ℝ} (h : ∀ r, 0 < s r ∧ y r = s r • Θ (1, v r)) (H : Dual ℝ E) (h0 : H ≠ 0) (h1 : ∀ r, 0 ≤ H (y r)) (h2 : ∀ G : Dual ℝ E, (∀ r, H (y r) = 0 → G (y r) = 0) → ∃ c : ℝ, G = c • H) :
    PU6.IsFace v {r | H (y r) = 0} ∧ rk v {r | H (y r) = 0} = d := by
  refine ⟨(Simplicial.face_iff h _).2 ⟨H, h1, rfl⟩, ?_⟩
  let W := Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin d → ℝ))) '' {r | H (y r) = 0})
  let H' : Dual ℝ (ℝ × (Fin d → ℝ)) := H.comp Θ.toLinearMap
  have val : ∀ (G : Dual ℝ E) r, G (y r) = s r * G (Θ (1, v r)) := fun G r => by
    nth_rewrite 1 [(h r).2]; rw [map_smul, smul_eq_mul]
  have hm : H' ∈ W.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro z hz
    have : W ≤ LinearMap.ker H' := by
      rw [Submodule.span_le]
      rintro _ ⟨r, hr, rfl⟩
      have := hr
      rw [Set.mem_ofPred_eq, val] at this
      exact LinearMap.mem_ker.2 ((mul_eq_zero.1 this).resolve_left (h r).1.ne')
    exact this hz
  have n0 : H' ≠ 0 := by
    intro e'
    apply h0
    refine LinearMap.ext fun z => ?_
    have := LinearMap.congr_fun e' (Θ.symm z)
    simpa [H'] using this
  have one : finrank ℝ W.dualAnnihilator = 1 := by
    refine le_antisymm (finrank_le_one (⟨H', hm⟩ : W.dualAnnihilator) ?_) (Nat.one_le_iff_ne_zero.2 fun e => n0 (congrArg Subtype.val ((finrank_zero_iff_forall_zero.1 e) ⟨H', hm⟩)))
    rintro ⟨G, hG⟩
    obtain ⟨c, hc⟩ := h2 (G.comp Θ.symm.toLinearMap) fun r hr => by
      rw [val]
      have : G (1, v r) = 0 := (Submodule.mem_dualAnnihilator G).1 hG _ (Submodule.subset_span ⟨r, hr, rfl⟩)
      show s r * G (Θ.symm (Θ (1, v r))) = 0
      rw [LinearEquiv.symm_apply_apply, this, mul_zero]
    refine ⟨c, Subtype.ext (LinearMap.ext fun z => ?_)⟩
    have := LinearMap.congr_fun hc (Θ z)
    simpa [H'] using this.symm
  have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [one, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at h3
  show finrank ℝ W = d
  omega

section cells
variable {m n : ℕ}

/-- the number of the cells of the free region -/
theorem card_fr [NeZero n] (hn : 57 ≤ n) (h3 : IsUnit (3 : ZMod n)) : n * (n - 56) ^ m ≤ Nat.card {t : Ce (m + 1) n // Fr t} := by
  classical
  obtain ⟨u, hu⟩ := h3
  let g : ZMod n × (Fin m → Fin (n - 56)) → {t : Ce (m + 1) n // Fr t} := fun p =>
    ⟨Fin.cons p.1 fun l => (↑u⁻¹ : ZMod n) * (p.1 - ((52 + (p.2 l : ℕ) : ℕ) : ZMod n)), fun l => ⟨52 + (p.2 l : ℕ), by omega, by have := (p.2 l).2; omega, by
      rw [Fin.cons_zero, Fin.cons_succ, ← hu, ← mul_assoc, Units.mul_inv, one_mul, sub_sub_cancel]⟩⟩
  have inj : Function.Injective g := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h1 := congrArg Subtype.val h
    have h2 : a = a' := congrFun h1 0
    subst h2
    refine Prod.ext rfl (funext fun l => Fin.ext ?_)
    have h5 : (↑u⁻¹ : ZMod n) * (a - ((52 + (b l : ℕ) : ℕ) : ZMod n)) = (↑u⁻¹ : ZMod n) * (a - ((52 + (b' l : ℕ) : ℕ) : ZMod n)) := congrFun h1 l.succ
    have h6 := u⁻¹.isUnit.mul_left_cancel h5
    have h7 : ((52 + (b l : ℕ) : ℕ) : ZMod n) = ((52 + (b' l : ℕ) : ℕ) : ZMod n) := sub_right_injective h6
    have h8 := congrArg ZMod.val h7
    rw [ZMod.val_natCast_of_lt (by have := (b l).2; omega), ZMod.val_natCast_of_lt (by have := (b' l).2; omega)] at h8
    show (b l : ℕ) = b' l
    omega
  have := Nat.card_le_card_of_injective g inj
  simpa [Nat.card_eq_fintype_card, ZMod.card] using this

/-- the number of the cells of a box -/
theorem card_bx [NeZero n] (q : ℕ) (c : Ce (m + 1) n) : Nat.card {t : Ce (m + 1) n // Bx q c t} ≤ (300 * (m + 1) * q) ^ (m + 1) := by
  classical
  choose a h1 h2 using fun t : {t : Ce (m + 1) n // Bx q c t} => t.2
  let g : {t : Ce (m + 1) n // Bx q c t} → Fin (m + 1) → Fin (300 * (m + 1) * q) := fun t i => ⟨(a t i + 150 * (m + 1 : ℕ) * q).toNat, by
    have := abs_lt.1 (h1 t i)
    have e : ((300 * (m + 1) * q : ℕ) : ℤ) = 2 * (150 * ((m + 1 : ℕ) : ℤ) * q) := by push_cast; ring
    omega⟩
  have inj : Function.Injective g := by
    intro t t' h
    apply Subtype.ext
    funext i
    have e := congrArg Fin.val (congrFun h i)
    have b1 := abs_lt.1 (h1 t i)
    have b2 := abs_lt.1 (h1 t' i)
    dsimp only [g] at e
    have : a t i = a t' i := by omega
    rw [h2 t i, h2 t' i, this]
  have := Nat.card_le_card_of_injective g inj
  simpa [Nat.card_eq_fintype_card] using this

/-- the number of the free cells outside `M` boxes -/
theorem many_cells [NeZero n] (hn : 200 ≤ n) (h3 : IsUnit (3 : ZMod n)) {q M : ℕ} (hM : M ≤ (n / 16 / (300 * (m + 1) * q)) ^ (m + 1)) (c : Fin M → Ce (m + 1) n) :
    ((n : ℝ) / 2) ^ (m + 1) ≤ Nat.card {t : Ce (m + 1) n // Fr t ∧ ∀ i, ¬ Bx q (c i) t} := by
  classical
  have c1 : Nat.card {t : Ce (m + 1) n // Fr t} ≤ Nat.card {t : Ce (m + 1) n // Fr t ∧ ∀ i, ¬ Bx q (c i) t} + M * (300 * (m + 1) * q) ^ (m + 1) := by
    have e1 : ∀ P : Ce (m + 1) n → Prop, Nat.card {t // P t} = (Finset.univ.filter P).card := fun P => by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [e1, e1]
    have sub : Finset.univ.filter (fun t : Ce (m + 1) n => Fr t) ⊆ Finset.univ.filter (fun t => Fr t ∧ ∀ i, ¬ Bx q (c i) t) ∪ Finset.univ.biUnion fun i => Finset.univ.filter (fun t => Bx q (c i) t) := by
      intro t ht
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at ht ⊢
      by_cases h : ∀ i, ¬ Bx q (c i) t
      · exact .inl ⟨ht, h⟩
      · push Not at h; exact .inr h
    have un : (Finset.univ.biUnion fun i => Finset.univ.filter (fun t => Bx q (c i) t)).card ≤ M * (300 * (m + 1) * q) ^ (m + 1) := by
      refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ ((300 * (m + 1) * q) ^ (m + 1)) fun i _ => ?_).trans (le_of_eq (by simp)))
      rw [← e1]; exact card_bx q (c i)
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (le_of_eq (by congr)) un))
  have c2 : M * (300 * (m + 1) * q) ^ (m + 1) ≤ (n / 16) ^ (m + 1) := by
    refine (Nat.mul_le_mul_right _ hM).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _
  have c3 := (card_fr (m := m) (by omega) h3).trans (c1.trans (Nat.add_le_add_left c2 _))
  have hnr : (200 : ℝ) ≤ n := by exact_mod_cast hn
  have r1 : ((n * (n - 56) ^ m : ℕ) : ℝ) = n * ((n : ℝ) - 56) ^ m := by rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]; norm_num
  have r2 : (((n / 16) ^ (m + 1) : ℕ) : ℝ) ≤ ((n : ℝ) / 2) ^ (m + 1) := by
    rw [Nat.cast_pow]
    refine pow_le_pow_left₀ (by positivity) (Nat.cast_div_le.trans ?_) _
    push_cast
    exact div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)
  have r3 : 2 * ((n : ℝ) / 2) ^ (m + 1) ≤ n * ((n : ℝ) - 56) ^ m := by
    have : ((n : ℝ) / 2) ^ m ≤ ((n : ℝ) - 56) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) _
    rw [pow_succ]; nlinarith
  have r4 : ((n * (n - 56) ^ m : ℕ) : ℝ) ≤ (Nat.card {t : Ce (m + 1) n // Fr t ∧ ∀ i, ¬ Bx q (c i) t} : ℝ) + ((n / 16) ^ (m + 1) : ℕ) := by exact_mod_cast c3
  rw [r1] at r4
  linarith
end cells

/-- different cells have different zeros at the polygon vertices -/
theorem cell_inj {k n : ℕ} [NeZero n] (hn : 7 ≤ n) {t t' : Ce k n} (h : ∀ l (j : ZMod n), TT t (pv l j) = 0 → TT t' (pv l j) = 0) : t = t' := by
  funext l
  have a1 := h l _ (Simplicial.pv_zero hn t l).1
  have a2 := h l _ (Simplicial.pv_zero hn t l).2
  rw [TT_pv] at a1 a2
  rcases (A_sign hn _).2.1 a1 with e | e
  · exact (sub_eq_zero.1 e).symm
  · rcases (A_sign hn _).2.1 a2 with e' | e'
    · exfalso
      have two : ((2 : ℕ) : ZMod n) ≠ 0 := by
        intro z; have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 n).1 z); omega
      apply two; push_cast
      linear_combination e' - e
    · linear_combination -e'

/-- the finite form of the count; each polytope has many facets -/
def CoreF (m D B a f C d : ℕ) : Prop := ∀ {n : ℕ} [Fact n.Prime] (_ : 200 ≤ n) (_ : (D + 1).factorial < n) (q M S K : ℕ) (_ : 1 ≤ q) (_ : 6300 * (m + 1) ^ 2 * q ≤ n)
    (_ : C * S ≤ (2 * q + 1) ^ (D * (m + 1))) (_ : M + 2 ≤ (n / 16 / (300 * (m + 1) * q)) ^ (m + 1)) (_ : K * (B * n + a + M * S) ^ f ≤ S ^ M),
    ∃ v : Fin K → Fin (B * n + a + M) → Fin d → ℝ, (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧ ∀ t, FacN m n (v t)

/-- the count with the exponent `c`: for each `ε > 0` there is a constant `P` so that for all large `N` the polytopes have many facets, for one prime `n > N / P` -/
def ManyF (m : ℕ) (c : ℝ) (d : ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, 0 < P ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (n K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), n.Prime ∧ 200 ≤ n ∧ N < P * n ∧ (N : ℝ) ^ ((c - ε) * N) ≤ K ∧
      (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧ ∀ t, FacN m n (v t)

/-- one configuration of fixed vectors and one of S vectors for each of M places: many classes -/
theorem count_choice {d : ℕ} {E I Fm : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype I] [Fintype Fm] (hd : finrank ℝ E = d + 1)
    (x0 : I → E) (M S K A : ℕ) (hA : Fintype.card I = A) (hA0 : 0 < A) (ζ : Fin M → Fin S → E) (inj : ∀ i, Function.Injective (ζ i))
    (cen : Fin M → Dual ℝ E) (h1 : ∀ i a, cen i (ζ i a) = -1) (h2 : ∀ i j a, j ≠ i → 0 ≤ cen i (ζ j a)) (h0 : ∀ i j, 0 ≤ cen i (x0 j))
    (hP : ∀ f : Fin M → Fin S, PU6.HPoly (Sum.elim x0 fun i => ζ i (f i)) ∧ PU6.HPU (Sum.elim x0 fun i => ζ i (f i)))
    (fr : Fm → I) (frame : ∀ G1 G2 : E →ₗ[ℝ] E, Function.Injective G2 → ∀ C : Fm → ℝ, (∀ q, 0 < C q) → (∀ q, G1 (x0 (fr q)) = C q • G2 (x0 (fr q))) →
      ∃ r : ℝ, 0 < r ∧ ∀ x, G1 x = r • G2 x)
    (hK : K * (A + M * S) ^ Fintype.card Fm ≤ S ^ M) :
    ∃ v : Fin K → Fin (A + M) → Fin d → ℝ, (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧ ∀ t, ∃ (f : Fin M → Fin S) (e : Fin (A + M) ≃ I ⊕ Fin M) (Θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] E) (s : Fin (A + M) → ℝ),
      ∀ r, 0 < s r ∧ Sum.elim x0 (fun i => ζ i (f i)) (e r) = s r • Θ (1, v t r) := by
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
  exact ⟨fun t => v (φ t), fun t => ⟨hQ _, hU _⟩, hφ, fun t => ⟨φ t, e, Θ (φ t), t_ (φ t), ht (φ t)⟩⟩



theorem core_even_f (m : ℕ) (hm : 1 ≤ m) : CoreF m (2 * (m + 1)) (9 * m + 1) 0 (3 * (m + 1)) (Cr 1 (m + 1) (2 * (m + 1))) (2 * (m + 1)) := by
  intro n _ hn hf q M S K hq hqn hS hM hK
  have : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  have hM' := (Nat.le_add_right M 2).trans hM
  have h7 : 7 ≤ n := by omega
  obtain ⟨c, c1, c2⟩ := packing_dim hn q M hq hM'
  choose W hW1 hW2 using fun i => many_even (k := m + 1) (by omega) hf q hq hqn (c i)
  have hcard : ∀ i, S ≤ (W i).card := fun i => Nat.le_of_mul_le_mul_left (hS.trans (hW1 i)) (CoreG.Cr_pos _ _ _)
  choose ζ inj hz using fun i => pick _ (W i) S (hcard i) (hW2 i)
  have self : ∀ i, Bx q (c i) (c i) := fun i => bx_self (by omega) hq _
  have wrap : (∃ v : Fin K → Fin ((9 * m + 1) * n + 0 + M) → Fin (2 * (m + 1)) → ℝ, (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧
      ∀ t, ∃ (f : Fin M → Fin S) (e : Fin ((9 * m + 1) * n + 0 + M) ≃ Bs m n ⊕ Fin M) (Θ : (ℝ × (Fin (2 * (m + 1)) → ℝ)) ≃ₗ[ℝ] Sp (m + 1)) (s : Fin ((9 * m + 1) * n + 0 + M) → ℝ),
        ∀ r, 0 < s r ∧ Sum.elim bs (fun i => ζ i (f i)) (e r) = s r • Θ (1, v t r)) →
      ∃ v : Fin K → Fin ((9 * m + 1) * n + 0 + M) → Fin (2 * (m + 1)) → ℝ, (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧ ∀ t, FacN m n (v t) := by
    rintro ⟨v, h1, h2, h3⟩
    refine ⟨v, h1, h2, fun t => ?_⟩
    obtain ⟨f, e, Θ, s, hs⟩ := h3 t
    refine (many_cells hn (unit3 (by omega)) hM' c).trans (Nat.cast_le.2 ?_)
    have key : ∀ u : {u : Ce (m + 1) n // Fr u ∧ ∀ i, ¬ Bx q (c i) u}, _ := fun u =>
      facet_of (CoreG.finrank_Sp (m + 1)) hs (TT u.1) (fun h => by have := TT_ctr u.1; rw [h] at this; exact zero_ne_one this) (fun r => by
        rcases e r with a | i
        · exact bs_nonneg (by omega) hm _ (fr_fvd u.2.1) a
        · exact (not_le.1 fun h => u.2.2 i ((hz i (f i)).box _ h)).le) fun G hG => by
        have zz : ∀ l j, TT u.1 (pv l j) = 0 → G (pv l j) = 0 := fun l j h => by
          have := hG (e.symm (.inl (.inl (l, j)))) (by rw [Equiv.apply_symm_apply]; exact h)
          rwa [Equiv.apply_symm_apply] at this
        refine ⟨G (ctrS (m + 1)), LinearMap.ext fun y => ?_⟩
        rw [LinearMap.smul_apply, smul_eq_mul]
        exact form_eq h7 u.1 G (fun l => ⟨zz _ _ (Simplicial.pv_zero h7 u.1 l).1, zz _ _ (Simplicial.pv_zero h7 u.1 l).2⟩) y
    refine Nat.card_le_card_of_injective (fun u => (⟨_, key u⟩ : {Z // PU6.IsFace (v t) Z ∧ rk (v t) Z = _})) fun u u' h => Subtype.ext (cell_inj h7 fun l j hl => ?_)
    have := Set.ext_iff.1 (congrArg Subtype.val h) (e.symm (.inl (.inl (l, j))))
    simp only [Set.mem_ofPred_eq, Equiv.apply_symm_apply] at this
    exact this.1 hl
  refine wrap (count_choice (Fm := Fin (m + 1) × Fin 3) (CoreG.finrank_Sp (m + 1)) (bs : Bs m n → Sp (m + 1)) M S K ((9 * m + 1) * n + 0) card_Bs (by positivity) ζ inj
    (fun i => TT (c i)) (fun i a => (hz i a).ctr) (fun i j a hj => ?_) (fun i j => bs_nonneg (by omega) hm _ (fr_fvd (c1 i _ (self i))) j)
    (fun f => even_poly (by omega) (unit3 (by omega)) hm _ (adm_even c c1 c2 _ fun i => hz i (f i)))
    (fun q => .inl (q.1, ((q.2 : ℕ) : ZMod n))) (fun G1 G2 hG C hC h => ⟨C (0, 0), hC _, frame_even (n := n) (by omega) hm G1 G2 hG C h⟩) ?_)
  · by_contra hneg
    exact hj (c2 i j _ (self i) ((hz j a).box _ (not_le.1 hneg).le)).symm
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm (m + 1) 3]; exact hK

theorem core_odd_f (m : ℕ) (hm : 1 ≤ m) : CoreF m (2 * (m + 1) + 1) (9 * m + 1) 4 (3 * (m + 1) + 2) (Cr 2 (m + 1) (2 * (m + 1) + 1)) (2 * (m + 1) + 1) := by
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
      ∀ t, ∃ (f : Fin M → Fin S) (e : Fin ((9 * m + 1) * n + 4 + M) ≃ ((Bool ⊕ Bs m n) ⊕ Bool) ⊕ Fin M) (Θ : (ℝ × (Fin (2 * (m + 1) + 1) → ℝ)) ≃ₗ[ℝ] (Sp (m + 1) × ℝ)) (s : Fin ((9 * m + 1) * n + 4 + M) → ℝ),
        ∀ r, 0 < s r ∧ Sum.elim x0 (fun i => ζ i (f i)) (e r) = s r • Θ (1, v t r)) →
      ∃ v : Fin K → Fin ((9 * m + 1) * n + 4 + M) → Fin (2 * (m + 1) + 1) → ℝ, (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧ ∀ t, FacN m n (v t) := by
    rintro ⟨v, h1, h2, h3⟩
    refine ⟨v, h1, h2, fun t => ?_⟩
    obtain ⟨f, e', Θ, s, hs⟩ := h3 t
    have h7 : 7 ≤ n := by omega
    refine (many_cells hn (unit3 (by omega)) hM c0).trans (Nat.cast_le.2 ?_)
    have out : ∀ (u : {u : Ce (m + 1) n // Fr u ∧ ∀ i, ¬ Bx q (c0 i) u}) i (y : Sp (m + 1) × ℝ), InBxO q (c i) y → 0 ≤ TO (u.1, false) y := fun u i y hy =>
      (not_le.1 fun h => u.2.2 (e i) (hy.box _ h)).le
    have key : ∀ u : {u : Ce (m + 1) n // Fr u ∧ ∀ i, ¬ Bx q (c0 i) u}, _ := fun u =>
      facet_of hfr hs (TO (u.1, false)) (fun h => by have := (End.TO_ap u.1).2.2.1; rw [h] at this; exact zero_ne_one this) (fun r => by
        rcases e' r with ((β | a) | β) | i
        · show 0 ≤ TO (u.1, false) (ap (m + 1) β)
          cases β
          · exact (End.TO_ap u.1).1.ge
          · rw [(End.TO_ap u.1).2.2.1]; norm_num
        · show 0 ≤ TO (u.1, false) (bs a, 0)
          rw [TO_false]; exact bs_nonneg (by omega) hm _ (fr_fvd u.2.1) a
        · exact out u (.inl β) _ (hb _).1
        · exact out u (.inr i) _ (hz i (f i))) fun G hG => by
        have zz : ∀ l j, TT u.1 (pv l j) = 0 → (G.comp (LinearMap.inl ℝ (Sp (m + 1)) ℝ)) (pv l j) = 0 := fun l j h => by
          have := hG (e'.symm (.inl (.inl (.inr (.inl (l, j)))))) (by rw [Equiv.apply_symm_apply]; show TO (u.1, false) (pv l j, 0) = 0; rw [TO_false]; exact h)
          rw [Equiv.apply_symm_apply] at this; exact this
        have z1 : G (0, 1) = 0 := by
          have := hG (e'.symm (.inl (.inl (.inl false)))) (by rw [Equiv.apply_symm_apply]; exact (End.TO_ap u.1).1)
          rw [Equiv.apply_symm_apply] at this; exact this
        refine ⟨(G.comp (LinearMap.inl ℝ (Sp (m + 1)) ℝ)) (ctrS (m + 1)), LinearMap.ext fun y => ?_⟩
        rw [LinearMap.smul_apply, smul_eq_mul, TO_false, ← form_eq h7 u.1 (G.comp (LinearMap.inl ℝ (Sp (m + 1)) ℝ)) (fun l => ⟨zz _ _ (Simplicial.pv_zero h7 u.1 l).1, zz _ _ (Simplicial.pv_zero h7 u.1 l).2⟩) y.1]
        have : y = (y.1, 0) + y.2 • ((0, 1) : Sp (m + 1) × ℝ) := Prod.ext (by simp) (by simp)
        nth_rewrite 1 [this]
        rw [map_add, map_smul, z1, smul_zero, add_zero]; rfl
    refine Nat.card_le_card_of_injective (fun u => (⟨_, key u⟩ : {Z // PU6.IsFace (v t) Z ∧ rk (v t) Z = _})) fun u u' h => Subtype.ext (cell_inj h7 fun l j hl => ?_)
    have := Set.ext_iff.1 (congrArg Subtype.val h) (e'.symm (.inl (.inl (.inr (.inl (l, j))))))
    simp only [Set.mem_ofPred_eq, Equiv.apply_symm_apply] at this
    have g : ∀ w : Ce (m + 1) n, Sum.elim x0 (fun i => ζ i (f i)) (.inl (.inl (.inr (.inl (l, j))))) = (pv l j, (0 : ℝ)) := fun _ => rfl
    rw [g u.1, TO_false, TO_false] at this
    exact this.1 hl
  refine wrap (count_choice (Fm := (Fin (m + 1) × Fin 3) ⊕ Bool) hfr x0 M S K ((9 * m + 1) * n + 4) ?_ (by positivity) ζ inj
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
    have h := odd_poly (by omega) (unit3 (by omega)) hm (w f) (hA f)
    exact ⟨PU6.HPoly_equiv _ _ h.1, PU6.HPU_equiv _ _ h.2⟩
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, mul_comm (m + 1) 3]; exact hK

/-- (N2) module PT4DimArith. Text, Section 7: from the finite form to the exponent D (k - 1). -/
theorem many_of_coreF (m D B a f C d : ℕ) (hk : 2 ≤ m + 1) (hD : 1 ≤ D) (hB : 1 ≤ B) (hC : 1 ≤ C) (h : CoreF m D B a f C d) : ManyF m ((D : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) d := by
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


/-- the finite form in every dimension `d ≥ 4` -/
theorem core_f (d : ℕ) (hd : 4 ≤ d) : ∃ a f C : ℕ, 1 ≤ C ∧ CoreF (d / 2 - 1) d (9 * (d / 2 - 1) + 1) a f C d := by
  obtain ⟨m, hm⟩ : ∃ m, m = d / 2 - 1 := ⟨_, rfl⟩
  rw [← hm]
  rcases (by omega : d = 2 * (m + 1) ∨ d = 2 * (m + 1) + 1) with rfl | rfl
  · exact ⟨_, _, _, CoreG.Cr_pos _ _ _, core_even_f m (by omega)⟩
  · exact ⟨_, _, _, CoreG.Cr_pos _ _ _, core_odd_f m (by omega)⟩

/-- **The count for polytopes with many facets.** For `d ≥ 4` and `ε > 0` there is a constant `c > 0` so that for all large `N` there are at least `N ^ ((d (⌊d/2⌋ - 1) - ε) N)` projectively unique
`d`-polytopes with exactly `N` vertices, each of them with at least `c N ^ ⌊d/2⌋` facets, no two of them combinatorially equivalent. -/
theorem count_many_facets (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ K ∧
      (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ (∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) ∧ ∀ t, c * (N : ℝ) ^ (d / 2) ≤ facets (v t) := by
  obtain ⟨a, f, C, hC, h⟩ := core_f d hd
  have h' := many_of_coreF (d / 2 - 1) d _ a f C d (by omega) (by omega) (by omega) hC h
  rw [show d / 2 - 1 + 1 = d / 2 by omega] at h'
  obtain ⟨P, hP, N0, hN⟩ := h' ε hε
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  refine ⟨(1 / (2 * P)) ^ (d / 2), by positivity, N0, fun N h1 => ?_⟩
  obtain ⟨n, K, v, -, -, g1, g2, g3, g4, g5⟩ := hN N h1
  refine ⟨K, v, g2, g3, g4, fun t => le_trans ?_ (g5 t)⟩
  rw [← mul_pow, show d / 2 - 1 + 1 = d / 2 by omega]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have : (N : ℝ) ≤ P * n := by exact_mod_cast g1.le
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  linarith

end CountingPolytopes.ManyFacets

#print axioms CountingPolytopes.ManyFacets.count_many_facets
