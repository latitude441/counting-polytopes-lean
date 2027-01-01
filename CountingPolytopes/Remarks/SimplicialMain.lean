/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.SimplicialCount

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

The abstract count of simplicial polytopes

=== HAND PROOF
1. Let x0 be the fixed vectors, with one form T_s for each cell s. The T_s are nonnegative on x0, each T_s is determined up to a factor by its zeros on x0, these are at most d, and the zeros on x0 of each form that is nonnegative on x0 are zeros of some T_s. Let M disjoint sets of cells be given, the boxes, and S vectors ζ_{i,a} for each box i, such that a form T_s is ≤ 0 at ζ_{i,a} only for s in the box i.
2. Near each ζ_{i,a} choose a vector w_{i,a} in the open cone of SimplicialBase, step 4, with the vector z of SimplicialCount, step 2, and choose all w_{i,a} generic as in SimplicialBase, step 3. Also T_s(w_{i,a}) ≠ 0 for all s.
3. For a choice f of one index for each box take the fixed vectors and the vectors w_{i,f(i)}. Each vector is exposed: a fixed vector by the hypothesis hP, and w_{i,f(i)} by T_c - t η, where c is the centre of the box i and t < 0. So this is a polytope. A proper face has its fixed vertices on one cell, by the hypothesis on the forms, and these are independent. So the vertices of the face are independent, by the choice of the w. The polytope is simplicial.
4. The fixed vertices of a cell s in the box i are a face exactly if T_s(w_{i,f(i)}) > 0. For s in no box they are always a face. So the faces with fixed vertices only determine the signs of T_s at w_{i,f(i)} for all s in the box i, and by SimplicialCount, step 3, they determine f(i).
5. A combinatorial equivalence between two of these polytopes is determined, as far as it matters, by the images of the A fixed vertices. So each class has at most (A + M)^A members, and there are at least S^M / (A + M)^A classes.

=== STATEMENTS AND FIDELITY
An auxiliary module: the statements are steps of the proof of Theorem 5.11. They were not read by an independent reader.
* simp_count : the statement of steps 1 to 5 with all hypotheses named. It is auxiliary.
-/

open Module

namespace CountingPolytopes.Simplicial
open PU6 (HPoly IsPolytope CombEquiv IsFace IsCombIso)
open PT4.Cap

/-- **The abstract count.** Fixed vectors with forms `T s`, one place for each of `M` disjoint sets of forms, `S` vectors for each place:
many classes of simplicial polytopes. -/
theorem simp_count {d : ℕ} {E I Cl : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I] [Fintype Cl] (hd : finrank ℝ E = d + 1)
    (x0 : I → E) (M S K A : ℕ) (hA : Fintype.card I = A) (hA0 : 0 < A) (T : Cl → Dual ℝ E) (η : Dual ℝ E) (hη : ∀ i, 0 < η (x0 i))
    (hsp : Submodule.span ℝ (Set.range x0) = ⊤) (T0 : ∀ s i, 0 ≤ T s (x0 i)) (Tpos : ∀ s, ∃ i, 0 < T s (x0 i))
    (Tker : ∀ s (H : Dual ℝ E), (∀ i, T s (x0 i) = 0 → H (x0 i) = 0) → ∃ c : ℝ, H = c • T s)
    (Tcard : ∀ s, Nat.card {i // T s (x0 i) = 0} ≤ d)
    (Tcov : ∀ H : Dual ℝ E, H ≠ 0 → (∀ i, 0 ≤ H (x0 i)) → ∃ s, ∀ i, H (x0 i) = 0 → T s (x0 i) = 0)
    (Bo : Fin M → Cl → Prop) (Bd : ∀ i j s, Bo i s → Bo j s → i = j) (ζ : Fin M → Fin S → E) (cen : Fin M → Cl) (cB : ∀ i, Bo i (cen i))
    (c1 : ∀ i a, T (cen i) (ζ i a) = -1) (inj : ∀ i, Function.Injective (ζ i)) (ζη : ∀ i a, 0 < η (ζ i a))
    (ζB : ∀ i a s, T s (ζ i a) ≤ 0 → Bo i s) (ζk : ∀ i a x, (∀ s, T s (ζ i a) = 0 → T s x = 0) → ∃ r : ℝ, x = r • ζ i a)
    (hP : ∀ (f : Fin M → Fin S) (i0 : I), ∃ H : Dual ℝ E, H (x0 i0) = 0 ∧ (∀ i, i ≠ i0 → 0 < H (x0 i)) ∧ ∀ j, 0 < H (ζ j (f j)))
    (hK : K * (A + M) ^ A ≤ S ^ M) :
    ∃ v : Fin K → Fin (A + M) → Fin d → ℝ, (∀ t, IsPolytope (v t) ∧ IsSimplicial (v t)) ∧ ∀ t t', t ≠ t' → ¬ CombEquiv (v t) (v t') := by
  classical
  obtain ⟨φ, hφ⟩ := generic_form T η
  choose Bs a β z hB hsum htop using fun (p : Fin M × Fin S) => direction T η φ hφ (ζ p.1 p.2) (ζη _ _) (ζk p.1 p.2)
  choose H H0 H1 H2 using hP
  -- the conditions on a new point
  let J : Type := (Cl ⊕ Cl) ⊕ (Option ((Fin M → Fin S) × I))
  let L : Fin M × Fin S → J → Dual ℝ E := fun p => Sum.elim
    (Sum.elim (fun s => if s ∈ Bs p then a p s • T s else η) (fun s => if 0 < T s (ζ p.1 p.2) then T s else if T s (ζ p.1 p.2) < 0 then -T s else η))
    (fun o => match o with
      | none => η
      | some q => if q.1 p.1 = p.2 then H q.1 q.2 else η)
  have hL : ∀ p j, 0 < L p j (ζ p.1 p.2) ∨ (L p j (ζ p.1 p.2) = 0 ∧ 0 < L p j (z p)) := by
    rintro p ((s | s) | (_ | q))
    · by_cases h : s ∈ Bs p
      · right
        obtain ⟨h1, h2, h3⟩ := hB p s h
        have e : L p (.inl (.inl s)) = a p s • T s := by simp [L, h]
        rw [e, LinearMap.smul_apply, LinearMap.smul_apply, h1, h3, smul_eq_mul, smul_eq_mul, mul_zero]
        exact ⟨rfl, mul_self_pos.2 h2⟩
      · left; have e : L p (.inl (.inl s)) = η := by simp [L, h]
        rw [e]; exact ζη _ _
    · left
      by_cases h : 0 < T s (ζ p.1 p.2)
      · have e : L p (.inl (.inr s)) = T s := by simp [L, h]
        rw [e]; exact h
      · by_cases h' : T s (ζ p.1 p.2) < 0
        · have e : L p (.inl (.inr s)) = -T s := by simp [L, h, h']
          rw [e, LinearMap.neg_apply]; linarith
        · have e : L p (.inl (.inr s)) = η := by simp [L, h, h']
          rw [e]; exact ζη _ _
    · left; exact ζη _ _
    · left
      by_cases h : q.1 p.1 = p.2
      · have e : L p (.inr (some q)) = H q.1 q.2 := by simp [L, h]
        rw [e, ← h]; exact H2 _ _ _
      · have e : L p (.inr (some q)) = η := by simp [L, h]
        rw [e]; exact ζη _ _
  let U : Fin M × Fin S → Set E := fun p => {x | ∀ j, 0 < L p j x} ∩ ⋂ s, ((LinearMap.ker (T s) : Set E)ᶜ)
  have Uo : ∀ p, IsOpen (U p) := fun p => (near (L p) _ _ (hL p)).1.inter (isOpen_iInter_of_finite fun s => (Submodule.closed_of_finiteDimensional _).isOpen_compl)
  have Une : ∀ p, (U p).Nonempty := by
    intro p
    obtain ⟨y, y1, y2⟩ := avoid _ (near (L p) _ _ (hL p)).1 (near (L p) _ _ (hL p)).2 (fun s => LinearMap.ker (T s)) fun s h => by
      obtain ⟨i, hi⟩ := Tpos s
      have : x0 i ∈ LinearMap.ker (T s) := by rw [h]; trivial
      rw [LinearMap.mem_ker] at this; linarith
    exact ⟨y, y1, Set.mem_iInter.2 fun s => y2 s⟩
  obtain ⟨w, w1, w2⟩ := gen_points x0 U Uo Une
  have wL : ∀ p j, 0 < L p j (w p) := fun p => (w1 p).1
  have w0 : ∀ p s, T s (w p) ≠ 0 := fun p s h => Set.mem_iInter.1 (w1 p).2 s (LinearMap.mem_ker.2 h)
  have wη : ∀ p, 0 < η (w p) := fun p => wL p (.inr none)
  have wB : ∀ p s, s ∈ Bs p → 0 < a p s * T s (w p) := fun p s h => by simpa [L, h] using wL p (.inl (.inl s))
  have wp : ∀ p s, 0 < T s (ζ p.1 p.2) → 0 < T s (w p) := fun p s h => by simpa [L, h] using wL p (.inl (.inr s))
  have wn : ∀ p s, T s (ζ p.1 p.2) < 0 → T s (w p) < 0 := fun p s h => by simpa [L, h, h.le, not_lt.2 h.le] using wL p (.inl (.inr s))
  have wH : ∀ (f : Fin M → Fin S) i0 j, 0 < H f i0 (w (j, f j)) := fun f i0 j => by simpa [L] using wL (j, f j) (.inr (some (f, i0)))
  have wout : ∀ i j b s, Bo i s → j ≠ i → 0 < T s (w (j, b)) := fun i j b s h hj => wp _ _ (not_le.1 fun h' => hj (Bd _ _ s (ζB _ _ _ h') h))
  -- the configurations
  let x : (Fin M → Fin S) → I ⊕ Fin M → E := fun f => Sum.elim x0 fun i => w (i, f i)
  have xP : ∀ f, HPoly (x f) := by
    intro f
    refine ⟨?_, ⟨η, ?_⟩, ?_⟩
    · rw [eq_top_iff, ← hsp]
      refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩
    · rintro (i | i)
      · exact hη i
      · exact wη _
    · rintro (i | i)
      · refine ⟨H f i, H0 f i, ?_⟩
        rintro (j | j) hj
        · exact H1 f i j fun h => hj (by rw [h])
        · exact wH f i j
      · have n : T (cen i) (w (i, f i)) < 0 := wn _ _ (by rw [c1]; norm_num)
        have e : ∀ y, (T (cen i) - (T (cen i) (w (i, f i)) / η (w (i, f i))) • η) y = T (cen i) y - T (cen i) (w (i, f i)) / η (w (i, f i)) * η y := fun y => by simp
        have q : T (cen i) (w (i, f i)) / η (w (i, f i)) < 0 := div_neg_of_neg_of_pos n (wη _)
        refine ⟨T (cen i) - (T (cen i) (w (i, f i)) / η (w (i, f i))) • η, ?_, ?_⟩
        · show (T (cen i) - _ • η) (w (i, f i)) = 0
          rw [e, div_mul_cancel₀ _ (wη _).ne', sub_self]
        · rintro (j | j) hj
          · show 0 < (T (cen i) - _ • η) (x0 j)
            rw [e]; nlinarith [T0 (cen i) j, mul_neg_of_neg_of_pos q (hη j)]
          · show 0 < (T (cen i) - _ • η) (w (j, f j))
            rw [e]; nlinarith [wout i j (f j) _ (cB i) fun h => hj (by rw [h]), mul_neg_of_neg_of_pos q (wη (j, f j))]
  -- independent zero sets
  have cellI : ∀ s, LinearIndependent ℝ fun i : {i // T s (x0 i) = 0} => x0 i := by
    intro s
    rw [linearIndependent_iff_card_le_finrank_span, ← Nat.card_eq_fintype_card]
    refine (Tcard s).trans ?_
    let W := Submodule.span ℝ (Set.range fun i : {i // T s (x0 i) = 0} => x0 i)
    have h1 : finrank ℝ W.dualAnnihilator ≤ 1 := by
      refine finrank_le_one ⟨T s, ?_⟩ ?_
      · rw [Submodule.mem_dualAnnihilator]
        intro y hy
        have : W ≤ LinearMap.ker (T s) := by rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact i.2
        exact this hy
      · rintro ⟨G, hG⟩
        obtain ⟨c, hc⟩ := Tker s G fun i hi => (Submodule.mem_dualAnnihilator G).1 hG _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
        exact ⟨c, Subtype.ext hc.symm⟩
    have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    rw [hd] at h2
    show d ≤ finrank ℝ W
    omega
  have xI : ∀ f (G : Dual ℝ E), G ≠ 0 → (∀ r, 0 ≤ G (x f r)) → LinearIndependent ℝ fun r : {r | G (x f r) = 0} => x f r := by
    intro f G hG h
    let em : I ⊕ Fin M → I ⊕ (Fin M × Fin S) := Sum.map id fun i => (i, f i)
    have ie : Function.Injective em := Function.Injective.sumMap Function.injective_id fun i j h => (Prod.ext_iff.1 h).1
    have ex : ∀ r, Sum.elim x0 w (em r) = x f r := by rintro (i | i) <;> rfl
    obtain ⟨s, hs⟩ := Tcov G hG fun i => h (.inl i)
    have key := w2 (em '' {r | G (x f r) = 0}) ?_ ?_
    · have k2 := LinearIndependent.comp key (fun r : {r | G (x f r) = 0} => ⟨em r, Set.mem_image_of_mem _ r.2⟩) fun r r' e => Subtype.ext (ie (congrArg Subtype.val e))
      convert k2 using 1
      funext r; exact (ex r).symm
    · refine LinearIndependent.comp (cellI s) (fun i : (Sum.inl ⁻¹' (em '' {r | G (x f r) = 0}) : Set I) => ⟨i, hs i ?_⟩) fun i j e => Subtype.ext (show (i : I) = j from congrArg (fun q : {i // T s (x0 i) = 0} => (q : I)) e)
      obtain ⟨r, hr, e⟩ := i.2
      rcases r with j | j
      · have : j = i := Sum.inl.inj e
        rw [← this]; exact hr
      · cases e
    · intro htop'
      apply hG
      have : Submodule.span ℝ (Sum.elim x0 w '' (em '' {r | G (x f r) = 0})) ≤ LinearMap.ker G := by
        rw [Submodule.span_le]
        rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
        rw [ex]; exact hr
      rw [htop', top_le_iff] at this
      exact LinearMap.ker_eq_top.1 this
  -- a cell is a face exactly if its form is positive at the new points
  have cface : ∀ f s, (∀ m, 0 < T s (w (m, f m))) ↔ ∃ G : Dual ℝ E, (∀ r, 0 ≤ G (x f r)) ∧ (Sum.inl '' {i | T s (x0 i) = 0} : Set (I ⊕ Fin M)) = {r | G (x f r) = 0} := by
    intro f s
    constructor
    · intro h
      refine ⟨T s, ?_, ?_⟩
      · rintro (i | i)
        · exact T0 s i
        · exact (h i).le
      · ext (i | i)
        · simp [x]
        · simpa [x] using (h i).ne'
    · rintro ⟨G, h1, h2⟩ m
      obtain ⟨c, hc⟩ := Tker s G fun i hi => by
        have : (Sum.inl i : I ⊕ Fin M) ∈ {r | G (x f r) = 0} := by rw [← h2]; exact ⟨i, hi, rfl⟩
        exact this
      have hm : 0 < G (w (m, f m)) := by
        refine lt_of_le_of_ne (h1 (.inr m)) fun e => ?_
        have : (Sum.inr m : I ⊕ Fin M) ∈ (Sum.inl '' {i | T s (x0 i) = 0} : Set (I ⊕ Fin M)) := by rw [h2]; exact e.symm
        simp at this
      obtain ⟨i, hi⟩ := Tpos s
      have hi' : 0 ≤ G (x0 i) := h1 (.inl i)
      rw [hc, LinearMap.smul_apply, smul_eq_mul] at hm hi'
      have c0 : 0 < c := by
        rcases lt_trichotomy c 0 with h | h | h
        · nlinarith
        · rw [h, zero_mul] at hm; exact absurd hm (lt_irrefl _)
        · exact h
      exact (pos_iff_pos_of_mul_pos hm).1 c0
  -- the choice is determined by the faces with fixed vertices
  have recov : ∀ f f' : Fin M → Fin S, (∀ s, (∀ m, 0 < T s (w (m, f m))) ↔ ∀ m, 0 < T s (w (m, f' m))) → f = f' := by
    intro f f' h
    funext i
    have sgn : ∀ s, Bo i s → (0 < T s (w (i, f i)) ↔ 0 < T s (w (i, f' i))) := by
      intro s hs
      have one : ∀ g : Fin M → Fin S, (∀ m, 0 < T s (w (m, g m))) ↔ 0 < T s (w (i, g i)) := fun g =>
        ⟨fun h => h i, fun h m => by
          by_cases e : m = i
          · subst e; exact h
          · exact wout i m _ s hs e⟩
      rw [← one f, ← one f']; exact h s
    have sgn' : ∀ s, Bo i s → ∀ b : ℝ, 0 < b * T s (w (i, f i)) ↔ 0 < b * T s (w (i, f' i)) := by
      intro s hs b
      have g := sgn s hs
      have n1 := w0 (i, f i) s
      have n2 := w0 (i, f' i) s
      rcases lt_or_gt_of_ne n1 with h1 | h1 <;> rcases lt_or_gt_of_ne n2 with h2 | h2
      · exact ⟨fun h' => mul_pos_of_neg_of_neg (neg_of_mul_pos_left h' h1.le) h2, fun h' => mul_pos_of_neg_of_neg (neg_of_mul_pos_left h' h2.le) h1⟩
      · exact absurd (g.2 h2) (not_lt.2 h1.le)
      · exact absurd (g.1 h1) (not_lt.2 h2.le)
      · rw [mul_pos_iff_of_pos_right h1, mul_pos_iff_of_pos_right h2]
    have inB : ∀ b s, s ∈ Bs (i, b) → Bo i s := fun b s hs => ζB i b s (hB (i, b) s hs).1.le
    obtain ⟨c, _, hc⟩ := same_ray T η φ (ζ i (f i)) (ζ i (f' i)) (w (i, f i)) (w (i, f' i)) (ζη _ _) (ζη _ _) (Bs (i, f i)) (Bs (i, f' i)) (a (i, f i)) (a (i, f' i)) (β (i, f i)) (β (i, f' i))
      (fun s hs => (hB _ s hs).1) (fun s hs => (hB _ s hs).1) (hsum _) (hsum _) (htop _) (fun s hs => (hB _ s hs).2.1)
      (fun s hs => (sgn' s (inB _ s hs) _).1 (wB _ s hs)) (fun s hs => (sgn' s (inB _ s hs) _).2 (wB _ s hs)) (wp (i, f i)) (wn (i, f i)) (wp (i, f' i)) (wn (i, f' i))
    have h1 := congrArg (T (cen i)) hc
    rw [map_smul, c1, c1, smul_eq_mul] at h1
    have : c = 1 := by linarith
    rw [this, one_smul] at hc
    exact (inj i hc).symm
  -- points
  have card1 : Fintype.card (I ⊕ Fin M) = A + M := by rw [Fintype.card_sum, hA, Fintype.card_fin]
  let e : Fin (A + M) ≃ I ⊕ Fin M := (finCongr card1.symm).trans (Fintype.equivFin _).symm
  choose v Θ t_ ht hQ using fun f => affine_of hd (x f ∘ e) (PU6.HPoly_equiv (x f) e (xP f))
  have hS : ∀ f, IsSimplicial (v f) := by
    intro f Z hZ hne
    obtain ⟨G, G1, rfl⟩ := (face_iff (ht f) Z).1 hZ
    refine affine_indep (ht f) _ ?_
    have hG : G ≠ 0 := by rintro rfl; apply hne; ext; simp
    have := xI f G hG fun r => by simpa using G1 (e.symm r)
    exact LinearIndependent.comp this (fun r : {i | G ((x f ∘ e) i) = 0} => ⟨e r, r.2⟩) fun r r' h => Subtype.ext (e.injective (congrArg Subtype.val h))
  have vface : ∀ f s, (∀ m, 0 < T s (w (m, f m))) ↔ IsFace (v f) (e.symm '' (Sum.inl '' {i | T s (x0 i) = 0})) := by
    intro f s
    rw [cface, face_iff (ht f)]
    constructor
    · rintro ⟨G, h1, h2⟩
      refine ⟨G, fun r => h1 _, ?_⟩
      rw [h2]; ext r
      simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
      constructor
      · rintro ⟨q, hq, rfl⟩; simpa using hq
      · intro h; exact ⟨e r, h, by simp⟩
    · rintro ⟨G, h1, h2⟩
      refine ⟨G, fun r => by simpa using h1 (e.symm r), ?_⟩
      ext q
      have := Set.ext_iff.1 h2 (e.symm q)
      simpa using this
  -- the classes
  have cls : ∀ f0, Nat.card {f // CombEquiv (v f0) (v f)} ≤ (A + M) ^ A := by
    intro f0
    choose σ hσ using fun f : {f // CombEquiv (v f0) (v f)} => f.2
    have injJ : Function.Injective fun (f : {f // CombEquiv (v f0) (v f)}) (i : I) => (σ f).symm (e.symm (.inl i)) := by
      intro f f' hff
      apply Subtype.ext
      refine recov _ _ fun s => ?_
      have pre : ∀ g : {f // CombEquiv (v f0) (v f)}, (∀ m, 0 < T s (w (m, g.1 m))) ↔ IsFace (v f0) ((fun i => (σ g).symm (e.symm (.inl i))) '' {i | T s (x0 i) = 0}) := by
        intro g
        rw [vface, hσ g]
        have : σ g '' ((fun i => (σ g).symm (e.symm (.inl i))) '' {i | T s (x0 i) = 0}) = e.symm '' (Sum.inl '' {i | T s (x0 i) = 0}) := by
          rw [Set.image_image, Set.image_image]; simp
        rw [this]
      rw [pre f, pre f']
      have : (fun i => (σ f).symm (e.symm (.inl i))) = fun i => (σ f').symm (e.symm (.inl i)) := hff
      rw [this]
    rw [Nat.card_eq_fintype_card]
    refine (Fintype.card_le_of_injective _ injJ).trans (le_of_eq ?_)
    rw [Fintype.card_fun, hA, Fintype.card_fin]
  obtain ⟨ψ, hψ⟩ := Cnt.classes (fun f f' => CombEquiv (v f) (v f')) (fun f => Cnt.ce_refl _) (fun _ _ h => Cnt.ce_symm h)
    (fun _ _ _ h h' => Cnt.ce_trans h h') _ (pow_pos (by omega) _) cls K (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact hK)
  exact ⟨fun t => v (ψ t), fun t => ⟨hQ _, hS _⟩, hψ⟩

end CountingPolytopes.Simplicial

#print axioms CountingPolytopes.Simplicial.simp_count
