/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CountingPolytopes.AllVertexNumbers

/-!
# Hand proof and fidelity statement

Every number of vertices in dimension at least eight

=== HAND PROOF
1. The polytopes. Let a, c ≥ 0 and b, e ≥ 1. The vertices are the pairs (i, y) with 0 ≤ i ≤ a and 1 ≤ y ≤ b, the pairs (k, z) with 0 ≤ k ≤ c and 1 ≤ z ≤ e, and the pairs (i, k). Their vectors are (e_i, e_y, 0, 0, 0), (0, 0, e_k, e_z, 0) and (e_i, 0, e_k, 0, 1) in ℝ^a × ℝ^b × ℝ^c × ℝ^e × ℝ, with e_0 = 0 in the first and the third factor. The facet forms are the coordinates, and the two forms (sum of y) + h - (sum of x) and (sum of z) + h - (sum of k). Each form has only the values 0 and 1 at the vertices (`val_vec`).
2. The forms separate the vertices, so the family is a homogeneous polytope of dimension a + b + c + e (`hpoly`), with (a+1) b + (c+1) e + (a+1)(c+1) = (a+b+c+e) + 1 + (ab + ac + ce) vertices.
3. Rigidity (`hpu`). The facets are X_0, ..., X_a, Y_1, ..., Y_b, K_0, ..., K_c, Z_1, ..., Z_e and T, that is, D + 3 facets for the dimension D = a + b + c + e. The vertex (i, y) is off X_i and Y_y only, the vertex (k, z) is off K_k and Z_z only, and the vertex (i, k) is off X_i, K_k and T only. Let a second family in a space of dimension D + 1 have the same faces, and let F be its facet forms. The D + 3 forms have a relation Σ c_f F_f = 0 that is not trivial and has the coefficient 0 at K_0. At the vertices (0, z), (k, z) all coefficients of the Z_z and the K_k are 0. At the vertices (i, 0) and (i, y) the coefficients of T and Y_y have one sign, and those of the X_i have the other sign, and none is 0. So with positive factors ΣX_i = ΣY_y + T. In the same way ΣK_k = ΣZ_z + T, and T has the coefficient 1 in both after a rescaling. These are the relations of the first family. So the forms give a linear map that carries each vertex vector of the second family to a positive multiple of the vector of the first one: at each vertex the relations give the same value to all forms that are not 0 there.
4. Pyramids add one to the dimension and one to the number of vertices, and they keep projective uniqueness. So each dimension d ≥ a + b + c + e has a projectively unique polytope with d + 1 + ab + ac + ce vertices (`four_numbers`).
5. Let d ≥ 8 and e = N - d - 1. For e ≥ 16 use Theorem 1.2. For e < d use direct sums of simplices and pyramids (`few_vertices` in AllVertexNumbers). In the other cases 8 ≤ e ≤ 15, and (a, b, c, e) = (2,1,2,1), (1,1,4,1), (2,1,2,2), (2,1,3,1), (2,2,2,2), (2,2,3,1), (2,1,4,1), (3,1,3,1) has a + b + c + e ≤ 8 and ab + ac + ce = 8, 9, 10, 11, 12, 13, 14, 15.

=== STATEMENTS AND FIDELITY
Reader verdicts:
- `CountingPolytopes.FromEight.all_from_eight`: SAME, Proposition 7.3: d >= 8, every N >= d+1, a projectively unique d-polytope with exactly N vertices.
- `CountingPolytopes.FromEight.four_numbers`: SAME, Proposition 7.3, the first claim of the proof: a,c >= 0, b,e >= 1, d >= a+b+c+e, excess ab+ac+ce, so N = d+1+ab+ac+ce.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
Printed text (Proposition 7.3): "Let $d\ge8$. For each $N\ge d+1$ there is a projectively unique $d$-polytope with exactly $N$ vertices."
Differences from the text: (1) The number `e` of this file is the number `f` of the paper, and the paper writes `e` for the excess. (2) For some of the excesses 0 to 15 the Lean proof uses other numbers than Table 7.1 of the paper. The list of the 29 open pairs in the dimensions 4 to 7 is not a part of the statement.
* four_numbers : for natural numbers a, c ≥ 0, b, e ≥ 1 and d ≥ a + b + c + e there is a projectively unique d-polytope with exactly d + 1 + (ab + ac + ce) vertices.
* all_from_eight : for each d ≥ 8 and each N ≥ d + 1 there is a projectively unique d-polytope with exactly N vertices. No hypothesis.
`PU6.IsPolytope v`: the points v i span ℝ^d affinely and are in convex position, so they are the vertices of a d-polytope. `Fin N` has N elements, and the points are different.
-/

open Module

namespace CountingPolytopes.FromEight

section
variable (α β γ δ : Type) [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- the space of the facet product, with one coordinate for each facet but two -/
abbrev Sp4 : Type := (α → ℝ) × (β → ℝ) × (γ → ℝ) × (δ → ℝ) × ℝ

/-- the vertices: `a + 1` times `b` on the first facet, `c + 1` times `d` on the second one, and `(a + 1) (c + 1)` off both -/
abbrev Ix : Type := (Option α × β) ⊕ ((Option γ × δ) ⊕ (Option α × Option γ))

/-- the facets -/
abbrev Fc : Type := (Option α ⊕ β) ⊕ ((Option γ ⊕ δ) ⊕ Unit)

variable {α β γ δ}

/-- the vertex vectors -/
def vec : Ix α β γ δ → Sp4 α β γ δ
  | .inl (i, b) => (fun a => if i = some a then 1 else 0, fun b' => if b = b' then 1 else 0, 0, 0, 0)
  | .inr (.inl (k, d)) => (0, 0, fun c => if k = some c then 1 else 0, fun d' => if d = d' then 1 else 0, 0)
  | .inr (.inr (i, k)) => (fun a => if i = some a then 1 else 0, 0, fun c => if k = some c then 1 else 0, 0, 1)

/-- the values of the facet forms -/
def val (z : Sp4 α β γ δ) : Fc α β γ δ → ℝ
  | .inl (.inl (some a)) => z.1 a
  | .inl (.inl none) => (∑ b, z.2.1 b) + z.2.2.2.2 - ∑ a, z.1 a
  | .inl (.inr b) => z.2.1 b
  | .inr (.inl (.inl (some c))) => z.2.2.1 c
  | .inr (.inl (.inl none)) => (∑ d, z.2.2.2.1 d) + z.2.2.2.2 - ∑ c, z.2.2.1 c
  | .inr (.inl (.inr d)) => z.2.2.2.1 d
  | .inr (.inr _) => z.2.2.2.2

/-- the facet forms -/
def form (f : Fc α β γ δ) : Dual ℝ (Sp4 α β γ δ) where
  toFun z := val z f
  map_add' y z := by rcases f with ((_ | a) | b) | ((_ | c) | d) | u <;> simp [val, Finset.sum_add_distrib] <;> ring
  map_smul' r z := by rcases f with ((_ | a) | b) | ((_ | c) | d) | u <;> simp [val, ← Finset.mul_sum] <;> ring

theorem form_apply (f : Fc α β γ δ) (z : Sp4 α β γ δ) : form f z = val z f := rfl

/-- the vertex is off the facet -/
def Off : Ix α β γ δ → Fc α β γ δ → Prop
  | .inl (i, b), f => f = .inl (.inl i) ∨ f = .inl (.inr b)
  | .inr (.inl (k, d)), f => f = .inr (.inl (.inl k)) ∨ f = .inr (.inl (.inr d))
  | .inr (.inr (i, k)), f => f = .inl (.inl i) ∨ f = .inr (.inl (.inl k)) ∨ f = .inr (.inr ())

theorem val_vec (v : Ix α β γ δ) (f : Fc α β γ δ) : (Off v f → val (vec v) f = 1) ∧ (¬ Off v f → val (vec v) f = 0) := by
  rcases v with ⟨i, b⟩ | ⟨k, d⟩ | ⟨i, k⟩ <;> rcases f with ((_ | a') | b') | ((_ | c') | d') | u <;> (try rcases i with _ | i) <;> (try rcases k with _ | k) <;>
    simp [val, vec, Off] <;> tauto

theorem form_pos (v : Ix α β γ δ) (f : Fc α β γ δ) : 0 ≤ form f (vec v) ∧ (form f (vec v) = 0 ↔ ¬ Off v f) := by
  obtain ⟨h1, h2⟩ := val_vec v f
  rw [form_apply]
  by_cases h : Off v f
  · rw [h1 h]; exact ⟨zero_le_one, by simp [h]⟩
  · rw [h2 h]; exact ⟨le_rfl, by simp [h]⟩

theorem vec_span [Nonempty β] [Nonempty δ] : Submodule.span ℝ (Set.range (vec : Ix α β γ δ → _)) = ⊤ := by
  rw [eq_top_iff]
  have m : ∀ v : Ix α β γ δ, vec v ∈ Submodule.span ℝ (Set.range (vec : Ix α β γ δ → _)) := fun v => Submodule.subset_span ⟨v, rfl⟩
  have hb : ∀ b, ((0, Pi.single b 1, 0, 0, 0) : Sp4 α β γ δ) ∈ Submodule.span ℝ (Set.range (vec : Ix α β γ δ → _)) := fun b => by
    convert m (.inl (none, b)) using 1
    simp only [vec, Prod.mk.injEq, true_and, and_true]
    exact ⟨by funext a; simp, by funext b'; simp [Pi.single_apply, eq_comm]⟩
  have hd : ∀ d, ((0, 0, 0, Pi.single d 1, 0) : Sp4 α β γ δ) ∈ Submodule.span ℝ (Set.range (vec : Ix α β γ δ → _)) := fun d => by
    convert m (.inr (.inl (none, d))) using 1
    simp only [vec, Prod.mk.injEq, true_and, and_true]
    exact ⟨by funext a; simp, by funext b'; simp [Pi.single_apply, eq_comm]⟩
  have ha : ∀ a, ((Pi.single a 1, 0, 0, 0, 0) : Sp4 α β γ δ) ∈ Submodule.span ℝ (Set.range (vec : Ix α β γ δ → _)) := fun a => by
    obtain ⟨b⟩ := ‹Nonempty β›
    convert Submodule.sub_mem _ (m (.inl (some a, b))) (hb b) using 1
    simp only [vec, Prod.mk_sub_mk, Prod.mk.injEq, sub_zero, and_true]
    exact ⟨by funext a'; simp [Pi.single_apply, eq_comm], by funext b'; simp [Pi.single_apply, eq_comm]⟩
  have hc : ∀ c, ((0, 0, Pi.single c 1, 0, 0) : Sp4 α β γ δ) ∈ Submodule.span ℝ (Set.range (vec : Ix α β γ δ → _)) := fun c => by
    obtain ⟨d⟩ := ‹Nonempty δ›
    convert Submodule.sub_mem _ (m (.inr (.inl (some c, d)))) (hd d) using 1
    simp only [vec, Prod.mk_sub_mk, Prod.mk.injEq, sub_zero, and_true, true_and]
    exact ⟨by funext a'; simp [Pi.single_apply, eq_comm], by funext b'; simp [Pi.single_apply, eq_comm]⟩
  have ht : ((0, 0, 0, 0, 1) : Sp4 α β γ δ) ∈ Submodule.span ℝ (Set.range (vec : Ix α β γ δ → _)) := by
    convert m (.inr (.inr (none, none))) using 1
    simp only [vec, Prod.mk.injEq, true_and, and_true]
    exact ⟨by funext a; simp, by funext c; simp⟩
  rintro ⟨p, q, r, s, t⟩ -
  have e : ((p, q, r, s, t) : Sp4 α β γ δ) = ∑ a, p a • ((Pi.single a 1, 0, 0, 0, 0) : Sp4 α β γ δ) + ∑ b, q b • ((0, Pi.single b 1, 0, 0, 0) : Sp4 α β γ δ)
      + ∑ c, r c • ((0, 0, Pi.single c 1, 0, 0) : Sp4 α β γ δ) + ∑ d, s d • ((0, 0, 0, Pi.single d 1, 0) : Sp4 α β γ δ) + t • (0, 0, 0, 0, 1) := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try funext j) <;>
      simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [e]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) (Submodule.smul_mem _ _ ht)
  exacts [Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ha i), Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb i),
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hc i), Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hd i)]

/-- a vertex is on the facets that another vertex is on only if the two are equal -/
theorem off_inj {v w : Ix α β γ δ} (h : ∀ f, Off w f → Off v f) : w = v := by
  rcases v with ⟨i, b⟩ | ⟨k, d⟩ | ⟨i, k⟩ <;> rcases w with ⟨i', b'⟩ | ⟨k', d'⟩ | ⟨i', k'⟩ <;> simp [Off] at h ⊢ <;> tauto

theorem hpoly [Nonempty β] [Nonempty δ] : PU6.HPoly (vec : Ix α β γ δ → _) := by
  classical
  refine ⟨vec_span, ⟨∑ f, form f, fun v => ?_⟩, fun v => ⟨∑ f, if Off v f then 0 else form f, ?_, fun w hw => ?_⟩⟩
  · rw [LinearMap.sum_apply]
    obtain ⟨f, hf⟩ : ∃ f, Off v f := by rcases v with ⟨i, b⟩ | ⟨k, d⟩ | ⟨i, k⟩ <;> exact ⟨_, .inl rfl⟩
    exact Finset.sum_pos' (fun f _ => (form_pos v f).1) ⟨f, Finset.mem_univ _, lt_of_le_of_ne (form_pos v f).1 fun h => (form_pos v f).2.1 h.symm hf⟩
  · rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun f _ => ?_
    split_ifs with h
    · rfl
    · exact (form_pos v f).2.2 h
  · rw [LinearMap.sum_apply]
    obtain ⟨f, h1, h2⟩ : ∃ f, Off w f ∧ ¬ Off v f := by
      by_contra h
      push Not at h
      exact hw (off_inj h)
    refine Finset.sum_pos' (fun f _ => ?_) ⟨f, Finset.mem_univ _, ?_⟩
    · split_ifs
      · exact le_rfl
      · exact (form_pos w f).1
    · rw [ite_eq_right h2]
      exact lt_of_le_of_ne (form_pos w f).1 fun h => (form_pos w f).2.1 h.symm h1

theorem finrank_Sp4 : finrank ℝ (Sp4 α β γ δ) = Fintype.card α + Fintype.card β + Fintype.card γ + Fintype.card δ + 1 := by
  simp [Module.finrank_prod]; ring

/-- the facet product is projectively unique -/
theorem hpu [Nonempty β] [Nonempty δ] : PU6.HPU (vec : Ix α β γ δ → _) := by
  classical
  intro E' _ _ _ hE x' hF
  have hsp := (hpoly : PU6.HPoly (vec : Ix α β γ δ → _)).span
  choose F hF' using fun f : Fc α β γ δ => hF (form f) (fun v => (form_pos v f).1)
  have F0 : ∀ v f, ¬ Off v f → F f (x' v) = 0 := fun v f h => (hF' f v).2.2 ((form_pos v f).2.2 h)
  have F1 : ∀ v f, Off v f → 0 < F f (x' v) := fun v f h => lt_of_le_of_ne (hF' f v).1 fun e => (form_pos v f).2.1 ((hF' f v).2.1 e.symm) h
  rw [finrank_Sp4] at hE
  have P1 : ∀ i b, 0 < F (.inl (.inl i)) (x' (.inl (i, b))) := fun i b => F1 (.inl (i, b)) _ (Or.inl rfl)
  have P2 : ∀ i b, 0 < F (.inl (.inr b)) (x' (.inl (i, b))) := fun i b => F1 (.inl (i, b)) _ (Or.inr rfl)
  have P3 : ∀ k d, 0 < F (.inr (.inl (.inl k))) (x' (.inr (.inl (k, d)))) := fun k d => F1 (.inr (.inl (k, d))) _ (Or.inl rfl)
  have P4 : ∀ k d, 0 < F (.inr (.inl (.inr d))) (x' (.inr (.inl (k, d)))) := fun k d => F1 (.inr (.inl (k, d))) _ (Or.inr rfl)
  have P5 : ∀ i k, 0 < F (.inl (.inl i)) (x' (.inr (.inr (i, k)))) := fun i k => F1 (.inr (.inr (i, k))) _ (Or.inl rfl)
  have P6 : ∀ i k, 0 < F (.inr (.inl (.inl k))) (x' (.inr (.inr (i, k)))) := fun i k => F1 (.inr (.inr (i, k))) _ (Or.inr (Or.inl rfl))
  have P7 : ∀ i k, 0 < F (.inr (.inr ())) (x' (.inr (.inr (i, k)))) := fun i k => F1 (.inr (.inr (i, k))) _ (Or.inr (Or.inr rfl))
  -- a relation with one prescribed coefficient 0
  have rel : ∀ f0 : Fc α β γ δ, ∃ c : Fc α β γ δ → ℝ, c ≠ 0 ∧ c f0 = 0 ∧ ∀ z, ∑ f, c f * F f z = 0 := by
    intro f0
    let Λ : (Fc α β γ δ → ℝ) →ₗ[ℝ] Dual ℝ E' × ℝ := (Fintype.linearCombination ℝ F).prod (LinearMap.proj f0)
    have hk : LinearMap.ker Λ ≠ ⊥ := by
      refine LinearMap.ker_ne_bot_of_finrank_lt ?_
      rw [Module.finrank_prod, Subspace.dual_finrank_eq, hE, Module.finrank_self, Module.finrank_fintype_fun_eq_card]
      simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_unit]
      omega
    obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hk
    have hc' := LinearMap.mem_ker.1 hc
    refine ⟨c, hc0, congrArg Prod.snd hc', fun z => ?_⟩
    have := congrArg (fun p : Dual ℝ E' × ℝ => p.1 z) hc'
    simpa [Λ, Fintype.linearCombination_apply, LinearMap.sum_apply] using this
  -- the relation at a vertex
  have s1 : ∀ (c : Fc α β γ δ → ℝ), (∀ z, ∑ f, c f * F f z = 0) → ∀ i b, c (.inl (.inl i)) * F (.inl (.inl i)) (x' (.inl (i, b))) + c (.inl (.inr b)) * F (.inl (.inr b)) (x' (.inl (i, b))) = 0 := by
    intro c hc i b
    rw [← hc (x' (.inl (i, b)))]
    symm
    refine Finset.sum_eq_add (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr b)) (by simp) (fun f _ hf => ?_) (by simp) (by simp)
    rw [F0 _ f (by simp only [Off]; tauto), mul_zero]
  have s2 : ∀ (c : Fc α β γ δ → ℝ), (∀ z, ∑ f, c f * F f z = 0) → ∀ k d, c (.inr (.inl (.inl k))) * F (.inr (.inl (.inl k))) (x' (.inr (.inl (k, d)))) +
      c (.inr (.inl (.inr d))) * F (.inr (.inl (.inr d))) (x' (.inr (.inl (k, d)))) = 0 := by
    intro c hc k d
    rw [← hc (x' (.inr (.inl (k, d))))]
    symm
    refine Finset.sum_eq_add (Sum.inr (Sum.inl (Sum.inl k))) (Sum.inr (Sum.inl (Sum.inr d))) (by simp) (fun f _ hf => ?_) (by simp) (by simp)
    rw [F0 _ f (by simp only [Off]; tauto), mul_zero]
  have s3 : ∀ (c : Fc α β γ δ → ℝ), (∀ z, ∑ f, c f * F f z = 0) → ∀ i k, c (.inl (.inl i)) * F (.inl (.inl i)) (x' (.inr (.inr (i, k)))) +
      c (.inr (.inl (.inl k))) * F (.inr (.inl (.inl k))) (x' (.inr (.inr (i, k)))) + c (.inr (.inr ())) * F (.inr (.inr ())) (x' (.inr (.inr (i, k)))) = 0 := by
    intro c hc i k
    rw [← hc (x' (.inr (.inr (i, k))))]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ {Sum.inl (Sum.inl i), Sum.inr (Sum.inl (Sum.inl k)), Sum.inr (Sum.inr ())}) (fun f _ hf => by
      rw [F0 _ f (by simp only [Off]; simpa using hf), mul_zero])]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton, add_assoc]
  -- signs: from a P + b Q = 0 with P, Q > 0
  have sg : ∀ {a b P Q : ℝ}, 0 < P → 0 < Q → a * P + b * Q = 0 → (a = 0 ↔ b = 0) ∧ (0 < a ↔ b < 0) := by
    intro a b P Q hP hQ h
    refine ⟨⟨fun e => ?_, fun e => ?_⟩, ⟨fun e => ?_, fun e => ?_⟩⟩
    · rw [e, zero_mul, zero_add] at h; exact (mul_eq_zero.1 h).resolve_right hQ.ne'
    · rw [e, zero_mul, add_zero] at h; exact (mul_eq_zero.1 h).resolve_right hP.ne'
    · by_contra hb; have := mul_pos e hP; have := mul_nonneg (not_lt.1 hb) hQ.le; linarith
    · by_contra ha; have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 ha) hP.le; have := mul_neg_of_neg_of_pos e hQ; linarith
  obtain ⟨b0⟩ := ‹Nonempty β›
  obtain ⟨d0⟩ := ‹Nonempty δ›
  -- first relation, with T of coefficient -1
  have r1 : ∃ (p : Option α → ℝ) (q : β → ℝ), (∀ i, 0 < p i) ∧ (∀ b, 0 < q b) ∧
      ∀ z, ∑ i, p i * F (.inl (.inl i)) z = ∑ b, q b * F (.inl (.inr b)) z + F (.inr (.inr ())) z := by
    obtain ⟨c, c0, c1, hc⟩ := rel (.inr (.inl (.inl none)))
    have hS : ∀ d, c (.inr (.inl (.inr d))) = 0 := fun d => ((sg (P3 none d) (P4 none d) (s2 c hc none d)).1).1 c1
    have hR : ∀ k, c (.inr (.inl (.inl k))) = 0 := fun k => ((sg (P3 k d0) (P4 k d0) (s2 c hc k d0)).1).2 (hS d0)
    have h3 : ∀ i, (c (.inl (.inl i)) = 0 ↔ c (.inr (.inr ())) = 0) ∧ (0 < c (.inl (.inl i)) ↔ c (.inr (.inr ())) < 0) := fun i => by
      have := s3 c hc i none
      rw [hR none, zero_mul, add_zero] at this
      exact sg (P5 i none) (P7 i none) this
    have h1 := fun i b => sg (P1 i b) (P2 i b) (s1 c hc i b)
    have ht : c (.inr (.inr ())) ≠ 0 := by
      intro ht
      refine c0 (funext fun f => ?_)
      rcases f with (i | b) | (k | d) | u
      · exact (h3 i).1.2 ht
      · exact ((h1 none b).1).1 ((h3 none).1.2 ht)
      · exact hR k
      · exact hS d
      · exact ht
    refine ⟨fun i => - c (.inl (.inl i)) / c (.inr (.inr ())), fun b => c (.inl (.inr b)) / c (.inr (.inr ())), fun i => ?_, fun b => ?_, fun z => ?_⟩
    · rcases lt_or_gt_of_ne ht with h | h
      · exact div_pos_of_neg_of_neg (neg_neg_of_pos ((h3 i).2.2 h)) h
      · refine div_pos (neg_pos.2 (lt_of_le_of_ne (not_lt.1 fun h' => ?_) fun e => ht ((h3 i).1.1 e))) h
        exact absurd ((h3 i).2.1 h') (not_lt.2 h.le)
    · rcases lt_or_gt_of_ne ht with h | h
      · exact div_pos_of_neg_of_neg ((h1 none b).2.1 ((h3 none).2.2 h)) h
      · refine div_pos (lt_of_le_of_ne (not_lt.1 fun h' => ?_) fun e => ht ((h3 none).1.1 ((h1 none b).1.2 e.symm))) h
        exact absurd ((h3 none).2.1 ((h1 none b).2.2 h')) (not_lt.2 h.le)
    · have := hc z
      simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, hR, hS, zero_mul, Finset.sum_const_zero, zero_add, PUnit.default_eq_unit] at this
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, neg_mul, Finset.sum_neg_distrib]
      field_simp
      linarith
  have r2 : ∃ (p : Option γ → ℝ) (q : δ → ℝ), (∀ i, 0 < p i) ∧ (∀ b, 0 < q b) ∧
      ∀ z, ∑ i, p i * F (.inr (.inl (.inl i))) z = ∑ b, q b * F (.inr (.inl (.inr b))) z + F (.inr (.inr ())) z := by
    obtain ⟨c, c0, c1, hc⟩ := rel (.inl (.inl none))
    have hS : ∀ d, c (.inl (.inr d)) = 0 := fun d => ((sg (P1 none d) (P2 none d) (s1 c hc none d)).1).1 c1
    have hR : ∀ k, c (.inl (.inl k)) = 0 := fun k => ((sg (P1 k b0) (P2 k b0) (s1 c hc k b0)).1).2 (hS b0)
    have h3 : ∀ i, (c (.inr (.inl (.inl i))) = 0 ↔ c (.inr (.inr ())) = 0) ∧ (0 < c (.inr (.inl (.inl i))) ↔ c (.inr (.inr ())) < 0) := fun i => by
      have := s3 c hc none i
      rw [hR none, zero_mul, zero_add] at this
      exact sg (P6 none i) (P7 none i) this
    have h1 := fun i b => sg (P3 i b) (P4 i b) (s2 c hc i b)
    have ht : c (.inr (.inr ())) ≠ 0 := by
      intro ht
      refine c0 (funext fun f => ?_)
      rcases f with (i | b) | (k | d) | u
      · exact hR i
      · exact hS b
      · exact (h3 k).1.2 ht
      · exact ((h1 none d).1).1 ((h3 none).1.2 ht)
      · exact ht
    refine ⟨fun i => - c (.inr (.inl (.inl i))) / c (.inr (.inr ())), fun b => c (.inr (.inl (.inr b))) / c (.inr (.inr ())), fun i => ?_, fun b => ?_, fun z => ?_⟩
    · rcases lt_or_gt_of_ne ht with h | h
      · exact div_pos_of_neg_of_neg (neg_neg_of_pos ((h3 i).2.2 h)) h
      · refine div_pos (neg_pos.2 (lt_of_le_of_ne (not_lt.1 fun h' => ?_) fun e => ht ((h3 i).1.1 e))) h
        exact absurd ((h3 i).2.1 h') (not_lt.2 h.le)
    · rcases lt_or_gt_of_ne ht with h | h
      · exact div_pos_of_neg_of_neg ((h1 none b).2.1 ((h3 none).2.2 h)) h
      · refine div_pos (lt_of_le_of_ne (not_lt.1 fun h' => ?_) fun e => ht ((h3 none).1.1 ((h1 none b).1.2 e.symm))) h
        exact absurd ((h3 none).2.1 ((h1 none b).2.2 h')) (not_lt.2 h.le)
    · have := hc z
      simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, hR, hS, zero_mul, Finset.sum_const_zero, zero_add, PUnit.default_eq_unit] at this
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, neg_mul, Finset.sum_neg_distrib]
      field_simp
      linarith
  obtain ⟨p, q, hp, hq, e1⟩ := r1
  obtain ⟨r, s, hr, hs, e2⟩ := r2
  -- the linear map to the coordinates
  let L : E' →ₗ[ℝ] Sp4 α β γ δ := (LinearMap.pi fun a => p (some a) • F (.inl (.inl (some a)))).prod ((LinearMap.pi fun b => q b • F (.inl (.inr b))).prod
    ((LinearMap.pi fun c => r (some c) • F (.inr (.inl (.inl (some c))))).prod ((LinearMap.pi fun d => s d • F (.inr (.inl (.inr d)))).prod (F (.inr (.inr ()))))))
  let m : Fc α β γ δ → ℝ := fun f => match f with
    | .inl (.inl i) => p i
    | .inl (.inr b) => q b
    | .inr (.inl (.inl k)) => r k
    | .inr (.inl (.inr d)) => s d
    | .inr (.inr _) => 1
  have hm : ∀ f, 0 < m f := by rintro ((i | b) | (k | d) | u); exacts [hp i, hq b, hr k, hs d, one_pos]
  have hL : ∀ z f, form f (L z) = m f * F f z := by
    intro z f
    rcases f with ((_ | a) | b) | ((_ | c) | d) | u
    · have := e1 z
      rw [Fintype.sum_option] at this
      show (∑ b, q b * F (.inl (.inr b)) z) + F (.inr (.inr ())) z - ∑ a, p (some a) * F (.inl (.inl (some a))) z = p none * F (.inl (.inl none)) z
      linarith
    · rfl
    · rfl
    · have := e2 z
      rw [Fintype.sum_option] at this
      show (∑ b, s b * F (.inr (.inl (.inr b))) z) + F (.inr (.inr ())) z - ∑ a, r (some a) * F (.inr (.inl (.inl (some a)))) z = r none * F (.inr (.inl (.inl none))) z
      linarith
    · rfl
    · rfl
    · show F (.inr (.inr ())) z = 1 * F (.inr (.inr ())) z
      rw [one_mul]
  -- forms separate the vectors
  have sep : ∀ y z : Sp4 α β γ δ, (∀ f, form f y = form f z) → y = z := by
    rintro ⟨y1, y2, y3, y4, y5⟩ ⟨z1, z2, z3, z4, z5⟩ h
    refine Prod.ext (funext fun a => h (.inl (.inl (some a)))) (Prod.ext (funext fun b => h (.inl (.inr b))) (Prod.ext (funext fun c => h (.inr (.inl (.inl (some c)))))
      (Prod.ext (funext fun d => h (.inr (.inl (.inr d)))) (h (.inr (.inr ()))))))
  have key : ∀ v, ∃ t : ℝ, 0 < t ∧ L (x' v) = t • vec v := by
    intro v
    have fin : ∀ t : ℝ, 0 < t → (∀ f, Off v f → m f * F f (x' v) = t) → ∃ t : ℝ, 0 < t ∧ L (x' v) = t • vec v := fun t ht h => ⟨t, ht, sep _ _ fun f => by
      rw [hL, map_smul, smul_eq_mul, form_apply]
      by_cases hf : Off v f
      · rw [h f hf, (val_vec v f).1 hf, mul_one]
      · rw [F0 v f hf, (val_vec v f).2 hf, mul_zero, mul_zero]⟩
    -- the two relations at the vertex
    have g1 := e1 (x' v)
    have g2 := e2 (x' v)
    rcases v with ⟨i, b⟩ | ⟨k, d⟩ | ⟨i, k⟩
    · refine fin (p i * F (.inl (.inl i)) (x' (.inl (i, b)))) (mul_pos (hp i) (P1 i b)) ?_
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [F0 _ _ (by simp [Off, hj]), mul_zero]) (by simp), Finset.sum_eq_single b (fun j _ hj => by rw [F0 _ _ (by simp [Off, hj]), mul_zero]) (by simp),
        F0 _ (.inr (.inr ())) (by simp [Off]), add_zero] at g1
      rintro f (rfl | rfl)
      · rfl
      · exact g1.symm
    · refine fin (r k * F (.inr (.inl (.inl k))) (x' (.inr (.inl (k, d))))) (mul_pos (hr k) (P3 k d)) ?_
      rw [Finset.sum_eq_single k (fun j _ hj => by rw [F0 _ _ (by simp [Off, hj]), mul_zero]) (by simp), Finset.sum_eq_single d (fun j _ hj => by rw [F0 _ _ (by simp [Off, hj]), mul_zero]) (by simp),
        F0 _ (.inr (.inr ())) (by simp [Off]), add_zero] at g2
      rintro f (rfl | rfl)
      · rfl
      · exact g2.symm
    · refine fin (F (.inr (.inr ())) (x' (.inr (.inr (i, k))))) (P7 i k) ?_
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [F0 _ _ (by simp [Off, hj]), mul_zero]) (by simp), Finset.sum_eq_zero (fun j _ => by rw [F0 _ _ (by simp [Off]), mul_zero]), zero_add] at g1
      rw [Finset.sum_eq_single k (fun j _ hj => by rw [F0 _ _ (by simp [Off, hj]), mul_zero]) (by simp), Finset.sum_eq_zero (fun j _ => by rw [F0 _ _ (by simp [Off]), mul_zero]), zero_add] at g2
      rintro f (rfl | rfl | rfl)
      · exact g1
      · exact g2
      · exact one_mul _
  choose t ht hLt using key
  have surj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hsp, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    exact ⟨(t v)⁻¹ • x' v, by rw [map_smul, hLt, smul_smul, inv_mul_cancel₀ (ht v).ne', one_smul]⟩
  let g : E' ≃ₗ[ℝ] Sp4 α β γ δ := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hE, finrank_Sp4])).2 surj, surj⟩
  refine ⟨g.symm, t, fun v => ⟨ht v, ?_⟩⟩
  rw [← map_smul, LinearEquiv.eq_symm_apply]
  exact hLt v

end

/-- iterated pyramids -/
theorem pyramids {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (x : ι → E) (h1 : PU6.HPoly x) (h2 : PU6.HPU x) (r : ℕ) :
    ∃ (ι' E' : Type) (_ : Fintype ι') (_ : AddCommGroup E') (_ : Module ℝ E') (_ : FiniteDimensional ℝ E')
    (x' : ι' → E'), Fintype.card ι' = Fintype.card ι + r ∧ finrank ℝ E' = finrank ℝ E + r ∧ PU6.HPoly x' ∧ PU6.HPU x' := by
  induction r with
  | zero => exact ⟨ι, E, inferInstance, inferInstance, inferInstance, inferInstance, x, rfl, rfl, h1, h2⟩
  | succ r ih =>
    obtain ⟨ι, E, i1, i2, i3, i4, x, k1, k2, k3, k4⟩ := ih
    refine ⟨Option ι, E × ℝ, inferInstance, inferInstance, inferInstance, inferInstance, PU6.pyr x, ?_, ?_, PU6.HPoly_pyr x k3, PU6.HPU_pyr x k4⟩
    · rw [Fintype.card_option, k1]; ring
    · rw [Module.finrank_prod, Module.finrank_self, k2]; ring

/-- **Facet products of two products of simplices.** For `a, c ≥ 0` and `b, e ≥ 1` with `a + b + c + e ≤ d` there is a projectively unique `d`-polytope with `d + 1 + (a b + a c + c e)` vertices. -/
theorem four_numbers (a b c e d : ℕ) (hb : 1 ≤ b) (he : 1 ≤ e) (hd : a + b + c + e ≤ d) :
    ∃ v : Fin (d + 1 + (a * b + a * c + c * e)) → Fin d → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v := by
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have : Nonempty (Fin e) := ⟨⟨0, he⟩⟩
  obtain ⟨ι, E, i1, i2, i3, i4, x, k1, k2, k3, k4⟩ := pyramids (vec : Ix (Fin a) (Fin b) (Fin c) (Fin e) → _) hpoly hpu (d - (a + b + c + e))
  rw [finrank_Sp4] at k2
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin] at k1 k2
  let s : Fin (d + 1 + (a * b + a * c + c * e)) ≃ ι := (finCongr (by
    rw [k1]
    obtain ⟨r, hr⟩ : ∃ r, d = a + b + c + e + r := ⟨_, (Nat.add_sub_of_le hd).symm⟩
    rw [show d - (a + b + c + e) = r by omega, hr]; ring)).trans (Fintype.equivFin ι).symm
  exact PU6.affine_of_homog (by rw [k2]; omega) (x ∘ s) (PU6.HPoly_equiv x s k3) (PU6.HPU_equiv x s k4)

/-- **Every vertex number from dimension eight on.** For `d ≥ 8` and each `N ≥ d + 1` there is a projectively unique `d`-polytope with exactly `N` vertices. -/
theorem all_from_eight (d : ℕ) (hd : 8 ≤ d) (N : ℕ) (hN : d + 1 ≤ N) : ∃ v : Fin N → Fin d → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v := by
  rcases Nat.lt_or_ge N (d + 17) with h | h
  swap
  · exact CountingPolytopes.thm_every d (by omega) N h
  rcases Nat.lt_or_ge (2 * d) N with h' | h'
  swap
  · exact AllVertexNumbers.few_vertices d N hN h'
  have h9 : ∃ a b c e : ℕ, 1 ≤ b ∧ 1 ≤ e ∧ a + b + c + e ≤ 8 ∧ N = d + 1 + (a * b + a * c + c * e) := by
    have : N = d + 9 ∨ N = d + 10 ∨ N = d + 11 ∨ N = d + 12 ∨ N = d + 13 ∨ N = d + 14 ∨ N = d + 15 ∨ N = d + 16 := by omega
    rcases this with r | r | r | r | r | r | r | r
    exacts [⟨2, 1, 2, 1, by omega⟩, ⟨1, 1, 4, 1, by omega⟩, ⟨2, 1, 2, 2, by omega⟩, ⟨2, 1, 3, 1, by omega⟩, ⟨2, 2, 2, 2, by omega⟩, ⟨2, 2, 3, 1, by omega⟩,
      ⟨2, 1, 4, 1, by omega⟩, ⟨3, 1, 3, 1, by omega⟩]
  obtain ⟨a, b, c, e, hb, he, hs, rfl⟩ := h9
  exact four_numbers a b c e d hb he (by omega)

end CountingPolytopes.FromEight

#print axioms CountingPolytopes.FromEight.all_from_eight
#print axioms CountingPolytopes.FromEight.four_numbers
