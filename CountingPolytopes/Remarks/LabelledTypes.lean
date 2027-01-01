/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.ShortProofs.TableCriterion
public import Library.CapsAllDims.Main
public import Library.PaperForms.ProjectiveImages
public import Library.SignPatterns.AlonBound

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Labelled types and types of `d`-polytopes: the exponents of Proposition 5.6 and display (1.2) of "Projective uniqueness and the number of convex polytopes"

=== HAND PROOF
1. Families. Let x_i (i in a finite set I) be vectors of a real space E of finite dimension, and let a linear form l be positive at each x_i that is not 0. A face is the set of the zeros of a linear form that is ≥ 0 on the family. A ray is the set of all i with x_i in ℝ x_w, for some x_w ≠ 0, if this set is a face. In the quotient of E by ℝ x_w for a ray of x_w, the faces of the images of the x_i are exactly the faces of the family that contain w (`fc_qt`), and some form is again positive at the images that are not 0 (`ptd_qt`).
2. If a form K is negative at a member of a face Z, then it is negative at some x_w with w in Z whose ray is a face (`exists_ray`). Take the part of Z where K/l is minimal; it is a face, and K is negative on it. In a smallest face that is contained in this part and has a member that is not 0, all members are multiples of one vector: if not, a form M is not a multiple of l on it, and the part where M/l is minimal is a smaller face.
3. Let σ be a permutation of I that takes faces to faces in both directions, and let σ keep each face that contains one ray v. Then σ keeps all faces (`fix_all`). Induction on dim E. Call a ray w good if σ keeps each face that contains w. Let u be a ray that is not good, let H ≥ 0 be a form with the zero set u, and let w be a good ray with the least value t of H/l. If t = 0, then w = u. If t > 0, put K = H - t l. Then K is 0 at w and negative at u. By step 2 in the quotient by w there is a two-dimensional face e with w and a member at which K is negative; by step 2 in e there is a ray z in e with K < 0. So H/l is less than t at z. The permutation σ keeps e and w, so it keeps z, because z is the only other ray of e. In the quotient by z, σ keeps each face that contains the ray of w. By induction it keeps all faces that contain z. So z is good, and this contradicts the choice of w. So all rays are good. Each face with a member that is not 0 contains a ray, and the set of the zero vectors is then kept also.
4. In a family in dimension at most n + 1 there are n members b_1, ..., b_n such that a permutation as in step 3 that fixes them keeps all faces (`base`): take a ray v, and use induction in the quotient by v; then use step 3.
5. For a d-polytope with N vertices v_i take the vectors (1, v_i) in dimension d + 1. Each vertex is a face. So an automorphism that fixes the d vertices of step 4 is the identity (`polytope_base`), and there are at most N^d automorphisms (`card_aut_le`).
6. Let polytopes v_1, ..., v_K of different types be given. The map (t, π) ↦ (faces of v_t ∘ π) to the labelled types takes a value at most N^d times: t is determined by the type, and two permutations with the same value differ by an automorphism of v_t. So K N! ≤ N^d · (number of the labelled types) (`count`). For K = 1 this is the first claim. For all types it is `types_mul_factorial`.
7. We have N! ≥ (N/e)^N ≥ N^((1-ε)N) N^d for all large N (`factorial_big`). With Theorem 1.1 this gives the lower bound.
8. For large N there are at most N^((d²+ε)N) labelled types; this is the theorem of Alon, and `Library/SignPatterns/AlonBound.lean` has a formal proof (`alon_bound`). With steps 6 and 7 it gives the upper bounds.

=== STATEMENTS AND FIDELITY
Reader verdicts:
- `CountingPolytopes.Labelled.labelled_of_type`: SAME, Proposition 5.6 (a): Every d-polytope with N vertices, no hypothesis; at least N!/N^d labelled face systems are realized by polytopes of its type.
- `CountingPolytopes.Labelled.card_aut_le`: SAME, the step |Aut| <= N^d in the proof of Proposition 5.6 (a): For all N and d, at most N^d permutations of the labels keep the faces.
- `CountingPolytopes.Labelled.labelled_lower`: SAME, Proposition 5.6 (b): The same exponent, labelled projectively unique types, the bound on N after epsilon; d >= 4 is the printed range.
- `CountingPolytopes.Labelled.types_upper`: SAME, Proposition 5.6 (c): The same exponent, all unlabelled types. When this verdict was given, the bound of Alon was a named hypothesis; it is now proved (`SignPatterns.labelled_upper`), and the condition `1 ≤ d` of the print stands in its place; nothing else in the statement changed.
- `CountingPolytopes.Labelled.unique_types_upper`: SAME, Section 1, display (1.2), upper half: The printed constant d^2-1 for u(d,N); `TypeBounds.lower` is the lower half. When this verdict was given, the bound of Alon was a named hypothesis; it is now proved (`SignPatterns.labelled_upper`), and the condition `1 ≤ d` of the print stands in its place; nothing else in the statement changed.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
Printed text (Proposition 5.6): "(a) Each combinatorial type of $d$-polytopes with $N$ vertices has at least $N!/N^d$ labelled types. (b) Let $d\ge4$ and $\varepsilon>0$. For all sufficiently large $N$ there are at least \[ N^{(d(\lfloor d/2\rfloor-1)+1-\varepsilon)N} \] labelled types of projectively unique $d$-polytopes with $N$ vertices. (c) Let $d\ge1$ and $\varepsilon>0$. For all sufficiently large $N$ there are at most $N^{(d^2-1+\varepsilon)N}$ combinatorial types of $d$-polytopes with $N$ vertices."
Printed display (1.2): "For each $d\ge4$, each $\varepsilon>0$ and all large $N$ we have $N^{(d(\lfloor d/2\rfloor-1)-\varepsilon)N} \le u(d,N) \le N^{(d^2-1+\varepsilon)N}$." Here $u(d,N)$ is the number of types of projectively unique $d$-polytopes with $N$ vertices. An earlier text had $d^2$ in the place of $d^2-1$.
* LabelledTypes d N P : the sets of the vertex sets of the faces of the d-polytopes with the vertices v 0, ..., v (N-1) and the property P. So two polytopes have the same labelled type exactly if the identity of the labels is an isomorphism of the face lattices. Types d N P : the classes of these polytopes up to combinatorial equivalence. Both are finite, so `Nat.card` is the true number.
* card_aut_le : a d-polytope with N vertices has at most N^d combinatorial automorphisms.
* labelled_of_type : part (a). The labelled types of the type of v are those of the polytopes that are combinatorially equivalent to v.
* labelled_lower : part (b), with no hypothesis.
* alon_bound : N. Alon, The number of polytopes, configurations and real matroids (1986), Theorem 5.1, as the paper cites it: "the number of labelled types is at most $N^{(d^2+\varepsilon)N}$ for each $\varepsilon>0$ and all large $N$". Here for each d ≥ 1, with no hypothesis.
* types_upper : part (c), with no hypothesis.
* unique_types_upper : the same bound for u(d, N), for each d ≥ 1. It is the right half of display (1.2), with the printed constant d² - 1. The left half is `TypeBounds.lower`, which is Theorem 1.1. The theorem `TypeBounds.display_1_2` has both halves with the older constant d².
Differences from the text: (1) The library counts a labelled type by its set of faces. (2) In the proof the d vertices come from successive quotients by rays, not from a complete flag that is chosen first.
-/

open Module

namespace CountingPolytopes.Labelled

/-! ## 1. Finite families of vectors in a pointed cone, and their faces -/

section cone
variable {I : Type} [Finite I]
variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- `Z` is a face of the family `x`: the set of the zeros of a linear form that is `≥ 0` on the family -/
def Fc (x : I → E) (Z : Set I) : Prop := ∃ H : Dual ℝ E, (∀ i, 0 ≤ H (x i)) ∧ Z = {i | H (x i) = 0}

/-- some linear form is positive at all vectors of the family that are not 0 -/
def Ptd (x : I → E) : Prop := ∃ l : Dual ℝ E, ∀ i, x i ≠ 0 → 0 < l (x i)

/-- the ray of `x w` is a face -/
def Ray (x : I → E) (w : I) : Prop := x w ≠ 0 ∧ Fc x {i | x i ∈ Submodule.span ℝ {x w}}

/-- the family in the quotient by the line of `x w` -/
def qt (x : I → E) (w : I) : I → E ⧸ Submodule.span ℝ {x w} := fun i => (Submodule.span ℝ {x w}).mkQ (x i)

/-- a form that is 0 at `x w`, as a form on the quotient -/
def dn (x : I → E) (w : I) (H : Dual ℝ E) (h : H (x w) = 0) : Dual ℝ (E ⧸ Submodule.span ℝ {x w}) :=
  (Submodule.span ℝ {x w}).liftQ H (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact h)

omit [Finite I] in
theorem dn_qt (x : I → E) (w : I) (H : Dual ℝ E) (h : H (x w) = 0) (i : I) : dn x w H h (qt x w i) = H (x i) := by
  simp [dn, qt]

omit [Finite I] in
theorem fc_qt {x : I → E} {w : I} {Z : Set I} : Fc (qt x w) Z ↔ Fc x Z ∧ w ∈ Z := by
  constructor
  · rintro ⟨H, h1, rfl⟩
    refine ⟨⟨H.comp (Submodule.span ℝ {x w}).mkQ, h1, rfl⟩, ?_⟩
    have : qt x w w = 0 := (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _)
    show H (qt x w w) = 0
    rw [this, map_zero]
  · rintro ⟨⟨H, h1, rfl⟩, hw⟩
    exact ⟨dn x w H hw, fun i => by rw [dn_qt]; exact h1 i, by ext i; show H (x i) = 0 ↔ dn x w H hw (qt x w i) = 0; rw [dn_qt]⟩

omit [Finite I] in
theorem qt_zero {x : I → E} {w i : I} : qt x w i = 0 ↔ x i ∈ Submodule.span ℝ {x w} := Submodule.Quotient.mk_eq_zero _

omit [Finite I] in
theorem ray_self {x : I → E} {w : I} : w ∈ {i | x i ∈ Submodule.span ℝ {x w}} := Submodule.mem_span_singleton_self _

omit [Finite I] in
theorem ptd_qt {x : I → E} {w : I} (h : Ray x w) : Ptd (qt x w) := by
  obtain ⟨-, H, h1, h2⟩ := h
  have hw : H (x w) = 0 := by
    have : w ∈ {i | H (x i) = 0} := h2 ▸ ray_self
    exact this
  refine ⟨dn x w H hw, fun i hi => ?_⟩
  rw [dn_qt]
  refine lt_of_le_of_ne (h1 i) fun h => hi (qt_zero.2 ?_)
  have : i ∈ {i | x i ∈ Submodule.span ℝ {x w}} := by rw [h2]; exact h.symm
  exact this

/-- the part of a face on which `M / l` is minimal is a face -/
theorem refine {x : I → E} {l : Dual ℝ E} (hl : ∀ i, x i ≠ 0 → 0 < l (x i)) {Z : Set I} (hZ : Fc x Z) (M : Dual ℝ E) (hn : ∃ i ∈ Z, x i ≠ 0) :
    ∃ (s : ℝ) (j : I), j ∈ Z ∧ x j ≠ 0 ∧ M (x j) = s * l (x j) ∧ (∀ i ∈ Z, s * l (x i) ≤ M (x i)) ∧ Fc x {i | i ∈ Z ∧ M (x i) = s * l (x i)} := by
  obtain ⟨i0, h0, h0'⟩ := hn
  obtain ⟨j, ⟨h1, h2⟩, h3⟩ := Set.exists_min_image {i | i ∈ Z ∧ x i ≠ 0} (fun i => M (x i) / l (x i)) (Set.toFinite _) ⟨i0, h0, h0'⟩
  have lj := hl j h2
  have key : ∀ i ∈ Z, M (x j) / l (x j) * l (x i) ≤ M (x i) := by
    intro i hi
    by_cases h : x i = 0
    · rw [h]; simp
    · have := h3 i ⟨hi, h⟩
      rwa [le_div_iff₀ (hl i h)] at this
  refine ⟨M (x j) / l (x j), j, h1, h2, (div_mul_cancel₀ _ lj.ne').symm, key, ?_⟩
  obtain ⟨H, a1, rfl⟩ := hZ
  set s := M (x j) / l (x j)
  obtain ⟨b, hb⟩ := (Set.finite_range fun i => (s * l (x i) - M (x i)) / H (x i)).bddAbove
  have big : ∀ i, H (x i) ≠ 0 → 0 < (b + 1) * H (x i) + (M (x i) - s * l (x i)) := by
    intro i hi
    have p : 0 < H (x i) := lt_of_le_of_ne (a1 i) (Ne.symm hi)
    have := hb ⟨i, rfl⟩
    simp only [div_le_iff₀ p] at this
    nlinarith
  have val : ∀ i, ((b + 1) • H + (M - s • l)) (x i) = (b + 1) * H (x i) + (M (x i) - s * l (x i)) := fun i => by simp
  refine ⟨(b + 1) • H + (M - s • l), fun i => ?_, ?_⟩
  · rw [val]
    by_cases hi : H (x i) = 0
    · rw [hi]; have := key i hi; linarith
    · exact (big i hi).le
  · ext i
    simp only [Set.mem_ofPred_eq]
    rw [val]
    constructor
    · rintro ⟨e1, e2⟩; rw [e1, e2]; ring
    · intro e
      by_cases hi : H (x i) = 0
      · rw [hi] at e; exact ⟨hi, by linarith⟩
      · exact absurd e (big i hi).ne'

/-- a form that is negative somewhere on a face is negative at a ray of the face -/
theorem exists_ray {x : I → E} (hp : Ptd x) {Z0 : Set I} (h0 : Fc x Z0) (K : Dual ℝ E) {u : I} (hu : u ∈ Z0) (hK : K (x u) < 0) :
    ∃ w ∈ Z0, Ray x w ∧ K (x w) < 0 := by
  obtain ⟨l, hl⟩ := hp
  have u0 : x u ≠ 0 := fun h => by rw [h, map_zero] at hK; exact lt_irrefl _ hK
  obtain ⟨s, j, j1, j2, j3, j4, j5⟩ := refine hl h0 K ⟨u, hu, u0⟩
  have hs : s < 0 := by
    have := j4 u hu
    have := hl u u0
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hn this.le]
  obtain ⟨Z, ⟨hZ, hZ1, a, ha, ha0⟩, hmin⟩ := (Set.toFinite {Z | Fc x Z ∧ Z ⊆ {i | i ∈ Z0 ∧ K (x i) = s * l (x i)} ∧ ∃ i ∈ Z, x i ≠ 0}).exists_minimal
    ⟨_, j5, subset_rfl, j, ⟨j1, j3⟩, j2⟩
  have hR : Z = {i | x i ∈ Submodule.span ℝ {x a}} := by
    refine Set.Subset.antisymm (fun i hi => ?_) fun i hi => ?_
    · by_contra hn
      have hn : qt x a i ≠ 0 := fun h => hn (qt_zero.1 h)
      obtain ⟨φ, hφ⟩ : ∃ φ : Dual ℝ (E ⧸ Submodule.span ℝ {x a}), φ (qt x a i) ≠ 0 := by
        by_contra h
        push Not at h
        exact hn ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 h)
      obtain ⟨r, k, k1, k2, k3, k4, k5⟩ := refine hl hZ (φ.comp (Submodule.span ℝ {x a}).mkQ) ⟨a, ha, ha0⟩
      have sub := hmin ⟨k5, fun i hi => hZ1 hi.1, k, ⟨k1, k3⟩, k2⟩ fun i hi => hi.1
      have ea : φ (qt x a a) = r * l (x a) := (sub ha).2
      have ei : φ (qt x a i) = r * l (x i) := (sub hi).2
      rw [qt_zero.2 (Submodule.mem_span_singleton_self _), map_zero] at ea
      have : r = 0 := (mul_eq_zero.1 ea.symm).resolve_right (hl a ha0).ne'
      rw [this, zero_mul] at ei
      exact hφ ei
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hi
      obtain ⟨H, h1, rfl⟩ := hZ
      show H (x i) = 0
      rw [← hc, map_smul, show H (x a) = 0 from ha, smul_zero]
  refine ⟨a, (hZ1 ha).1, ⟨ha0, hR ▸ hZ⟩, ?_⟩
  rw [(hZ1 ha).2]
  exact mul_neg_of_neg_of_pos hs (hl a ha0)

omit [Finite I] in
theorem fc_univ (x : I → E) : Fc x Set.univ := ⟨0, fun _ => le_rfl, by simp⟩

omit [Finite I] in
/-- a face with `w` contains the ray of `x w` -/
theorem ray_sub {x : I → E} {w : I} {Z : Set I} (hZ : Fc x Z) (hw : w ∈ Z) : {i | x i ∈ Submodule.span ℝ {x w}} ⊆ Z := by
  obtain ⟨H, h1, rfl⟩ := hZ
  intro i hi
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hi
  show H (x i) = 0
  rw [← hc, map_smul, show H (x w) = 0 from hw, smul_zero]

omit [Finite I] in
theorem mem_qt {x : I → E} {a b i : I} : qt x a i ∈ Submodule.span ℝ {qt x a b} ↔ ∃ α β : ℝ, x i = α • x a + β • x b := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have : (Submodule.span ℝ {x a}).mkQ (x i - c • x b) = 0 := by rw [map_sub, map_smul]; exact sub_eq_zero.2 hc.symm
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 this)
    exact ⟨t, c, by rw [ht]; abel⟩
  · rintro ⟨α, β, h⟩
    refine ⟨β, ?_⟩
    show β • (Submodule.span ℝ {x a}).mkQ (x b) = (Submodule.span ℝ {x a}).mkQ (x i)
    rw [h, map_add, map_smul, map_smul, (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _) |> fun h => (show (Submodule.span ℝ {x a}).mkQ (x a) = 0 from h),
      smul_zero, zero_add]

theorem eq_of_image_sub {σ : I ≃ I} {R : Set I} (h : σ '' R ⊆ R) : σ '' R = R :=
  Set.eq_of_subset_of_ncard_le h (by rw [Set.ncard_image_of_injective _ σ.injective]) (Set.toFinite _)

/-- **A face automorphism that keeps each face containing one ray keeps all faces.** -/
theorem fix_all : ∀ (n : ℕ) (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (x : I → E), finrank ℝ E ≤ n → Ptd x →
    ∀ σ : I ≃ I, (∀ Z, Fc x Z ↔ Fc x (σ '' Z)) → ∀ v, Ray x v → (∀ Z, Fc x Z → v ∈ Z → σ '' Z = Z) → ∀ Z, Fc x Z → σ '' Z = Z := by
  intro n
  induction n with
  | zero =>
    intro E _ _ _ x hn _ σ _ v hv
    have : Subsingleton E := finrank_zero_iff.1 (Nat.le_zero.1 hn)
    exact absurd (Subsingleton.elim _ _) hv.1
  | succ n ih =>
    intro E _ _ _ x hn hp σ hσ v hv hfix
    obtain ⟨l, hl⟩ := id hp
    have good : ∀ u, Ray x u → ∀ Z, Fc x Z → u ∈ Z → σ '' Z = Z := by
      intro u hu
      obtain ⟨-, H, H1, H2⟩ := id hu
      obtain ⟨w, ⟨w1, w2⟩, w3⟩ := Set.exists_min_image {w | Ray x w ∧ ∀ Z, Fc x Z → w ∈ Z → σ '' Z = Z} (fun i => H (x i) / l (x i)) (Set.toFinite _) ⟨v, hv, hfix⟩
      by_cases h0 : H (x w) = 0
      · intro Z hZ huZ
        have : w ∈ {i | x i ∈ Submodule.span ℝ {x u}} := by rw [H2]; exact h0
        exact w2 Z hZ (ray_sub hZ huZ this)
      · exfalso
        have lw := hl w w1.1
        have lu := hl u hu.1
        have Hw : 0 < H (x w) := lt_of_le_of_ne (H1 w) (Ne.symm h0)
        set t := H (x w) / l (x w) with ht
        have tpos : 0 < t := div_pos Hw lw
        let K : Dual ℝ E := H - t • l
        have Kv : ∀ i, K (x i) = H (x i) - t * l (x i) := fun i => by simp [K]
        have Kw : K (x w) = 0 := by rw [Kv, ht, div_mul_cancel₀ _ lw.ne', sub_self]
        have Ku : K (x u) < 0 := by
          have : u ∈ {i | H (x i) = 0} := H2 ▸ ray_self
          rw [Kv, show H (x u) = 0 from this]
          nlinarith [mul_pos tpos lu]
        obtain ⟨w', -, r', k'⟩ := exists_ray (ptd_qt w1) (fc_univ _) (dn x w K Kw) (Set.mem_univ u) (by rw [dn_qt]; exact Ku)
        rw [dn_qt] at k'
        obtain ⟨e1, e2⟩ := fc_qt.1 r'.2
        obtain ⟨z, z1, z2, z3⟩ := exists_ray hp e1 K (u := w') ray_self k'
        -- the ratio is smaller at `z`
        have hz : ¬ ∀ Z, Fc x Z → z ∈ Z → σ '' Z = Z := by
          intro h
          have : H (x w) / l (x w) ≤ H (x z) / l (x z) := w3 z ⟨z2, h⟩
          rw [← ht, le_div_iff₀ (hl z z2.1)] at this
          rw [Kv] at z3
          linarith
        refine hz ?_
        set e : Set I := {i | qt x w i ∈ Submodule.span ℝ {qt x w w'}} with he
        have se : σ '' e = e := w2 e e1 e2
        -- `z` spans `e` together with `w`
        have hsp : ∀ i, i ∈ e ↔ ∃ α β : ℝ, x i = α • x w + β • x z := by
          obtain ⟨α, β, hab⟩ := mem_qt.1 z1
          have hb : β ≠ 0 := by
            rintro rfl
            rw [hab] at z3; simp [Kw] at z3
          intro i
          rw [he, Set.mem_ofPred_eq, mem_qt]
          constructor
          · rintro ⟨γ, δ, h⟩
            refine ⟨γ - δ / β * α, δ / β, ?_⟩
            rw [h, hab, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hb, sub_smul]; abel
          · rintro ⟨γ, δ, h⟩
            exact ⟨γ + δ * α, δ * β, by rw [h, hab, smul_add, smul_smul, smul_smul, add_smul]; abel⟩
        set R : Set I := {i | x i ∈ Submodule.span ℝ {x z}} with hR
        have Rf : Fc x R := z2.2
        have wR : w ∉ R := by
          intro h
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
          rw [← hc, map_smul, smul_eq_mul, mul_eq_zero] at Kw
          rcases Kw with h | h
          · rw [h, zero_smul] at hc; exact w1.1 hc.symm
          · exact z3.ne h
        have Re : R ⊆ e := ray_sub e1 z1
        have Yf : Fc x (σ '' R) := (hσ R).1 Rf
        have wY : w ∉ σ '' R := by
          intro h
          have := σ.injective.image_injective (w2 _ Yf h)
          rw [this] at h
          exact wR h
        have sR : σ '' R = R := by
          refine eq_of_image_sub fun j hj => ?_
          have je : j ∈ e := se ▸ Set.image_mono Re hj
          obtain ⟨α, β, h⟩ := (hsp j).1 je
          obtain ⟨HY, y1, y2⟩ := Yf
          obtain ⟨HR, r1, r2⟩ := Rf
          obtain ⟨-, HW, s1, s2⟩ := id w1
          have a1 : HR (x z) = 0 := by have : z ∈ R := ray_self
                                       rw [r2] at this; exact this
          have a2 : 0 < HR (x w) := lt_of_le_of_ne (r1 w) fun h => wR (by rw [r2]; exact h.symm)
          have a3 : HY (x j) = 0 := by rw [y2] at hj; exact hj
          have a4 : 0 < HY (x w) := lt_of_le_of_ne (y1 w) fun h => wY (by rw [y2]; exact h.symm)
          have a5 : HW (x w) = 0 := by have : w ∈ {i | x i ∈ Submodule.span ℝ {x w}} := ray_self
                                       rw [s2] at this; exact this
          have a6 : 0 < HW (x z) := by
            refine lt_of_le_of_ne (s1 z) fun h => ?_
            have : z ∈ {i | x i ∈ Submodule.span ℝ {x w}} := by rw [s2]; exact h.symm
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
            rw [← hc, map_smul, Kw, smul_zero] at z3
            exact lt_irrefl _ z3
          have b1 := r1 j
          have b2 := s1 j
          rw [h, map_add, map_smul, map_smul, a1, smul_zero, add_zero, smul_eq_mul] at b1
          rw [h, map_add, map_smul, map_smul, a5, smul_zero, zero_add, smul_eq_mul] at b2
          rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at a3
          have c1 : 0 ≤ α := nonneg_of_mul_nonneg_left b1 a2
          have c2 : 0 ≤ β := nonneg_of_mul_nonneg_left b2 a6
          have c3 : α * HY (x w) = 0 := by nlinarith [mul_nonneg c1 a4.le, mul_nonneg c2 (y1 z)]
          have c4 : α = 0 := (mul_eq_zero.1 c3).resolve_right a4.ne'
          rw [c4, zero_smul, zero_add] at h
          exact Submodule.mem_span_singleton.2 ⟨β, h.symm⟩
        have fd : finrank ℝ (E ⧸ Submodule.span ℝ {x z}) ≤ n := by
          have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span ℝ {x z})
          rw [finrank_span_singleton z2.1] at h1
          omega
        have aut : ∀ Z, Fc (qt x z) Z ↔ Fc (qt x z) (σ '' Z) := by
          intro Z
          rw [fc_qt, fc_qt, ← hσ Z]
          refine and_congr_right fun hZ => ⟨fun h => ?_, fun h => ?_⟩
          · have : σ '' R ⊆ σ '' Z := Set.image_mono (ray_sub hZ h)
            rw [sR] at this; exact this ray_self
          · have : R ⊆ σ '' Z := ray_sub ((hσ Z).1 hZ) h
            rw [← sR] at this
            exact (Set.image_subset_image_iff σ.injective).1 this ray_self
        have rw' : Ray (qt x z) w := by
          refine ⟨fun h => wR (qt_zero.1 h), fc_qt.2 ⟨?_, ?_⟩⟩
          · convert e1 using 1
            ext i
            rw [Set.mem_ofPred_eq, mem_qt, hsp]
            constructor
            · rintro ⟨α, β, h⟩; exact ⟨β, α, by rw [h, add_comm]⟩
            · rintro ⟨α, β, h⟩; exact ⟨β, α, by rw [h, add_comm]⟩
          · rw [Set.mem_ofPred_eq, qt_zero.2 (Submodule.mem_span_singleton_self _)]; exact zero_mem _
        have := ih _ (qt x z) fd (ptd_qt z2) σ aut w rw' fun Z hZ hwZ => w2 Z (fc_qt.1 hZ).1 hwZ
        exact fun Z hZ hzZ => this Z (fc_qt.2 ⟨hZ, hzZ⟩)
    have first : ∀ Z, Fc x Z → (∃ i ∈ Z, x i ≠ 0) → σ '' Z = Z := by
      rintro Z hZ ⟨i, hi, h0⟩
      obtain ⟨w, w1, w2, -⟩ := exists_ray hp hZ (-l) hi (by simpa using hl i h0)
      exact good w w2 Z hZ w1
    intro Z hZ
    by_cases h : ∃ i ∈ Z, x i ≠ 0
    · exact first Z hZ h
    push Not at h
    by_cases h' : ∃ i ∈ σ '' Z, x i ≠ 0
    · exact σ.injective.image_injective (first _ ((hσ Z).1 hZ) h')
    push Not at h'
    refine eq_of_image_sub fun i hi => ?_
    obtain ⟨H, h1, rfl⟩ := hZ
    show H (x i) = 0
    rw [h' i hi, map_zero]

/-- **A base.** In a family that spans at most `n + 1` dimensions there are `n` members such that each face automorphism that fixes them keeps all faces. -/
theorem base [Nonempty I] : ∀ (n : ℕ) (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (x : I → E), finrank ℝ E ≤ n + 1 → Ptd x →
    ∃ b : Fin n → I, ∀ σ : I ≃ I, (∀ Z, Fc x Z ↔ Fc x (σ '' Z)) → (∀ i, σ (b i) = b i) → ∀ Z, Fc x Z → σ '' Z = Z := by
  intro n
  induction n with
  | zero =>
    intro E _ _ _ x hn hp
    refine ⟨Fin.elim0, fun σ hσ _ => ?_⟩
    by_cases h : ∀ i, x i = 0
    · rintro Z ⟨H, h1, rfl⟩
      simp [h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨l, hl⟩ := id hp
    obtain ⟨v, -, hv, -⟩ := exists_ray hp (fc_univ x) (-l) (Set.mem_univ i) (by simpa using hl i hi)
    refine fix_all _ E x hn hp σ hσ v hv fun Z hZ hvZ => ?_
    have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span ℝ {x v})
    rw [finrank_span_singleton hv.1] at h1
    have : Subsingleton (E ⧸ Submodule.span ℝ {x v}) := (finrank_zero_iff (R := ℝ)).1 (by omega)
    have : Z = Set.univ := Set.eq_univ_of_forall fun i => ray_sub hZ hvZ (qt_zero.1 (Subsingleton.elim _ _))
    rw [this, Set.image_univ, σ.surjective.range_eq]
  | succ n ih =>
    intro E _ _ _ x hn hp
    by_cases h : ∀ i, x i = 0
    · refine ⟨fun _ => Classical.arbitrary I, fun σ _ _ => ?_⟩
      rintro Z ⟨H, h1, rfl⟩
      simp [h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨l, hl⟩ := id hp
    obtain ⟨v, -, hv, -⟩ := exists_ray hp (fc_univ x) (-l) (Set.mem_univ i) (by simpa using hl i hi)
    have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span ℝ {x v})
    rw [finrank_span_singleton hv.1] at h1
    obtain ⟨b, hb⟩ := ih _ (qt x v) (by omega) (ptd_qt hv)
    refine ⟨Fin.cons v b, fun σ hσ hf => fix_all _ E x le_rfl hp σ hσ v hv fun Z hZ hvZ => ?_⟩
    have hv' : σ v = v := hf 0
    refine hb σ (fun Z => ?_) (fun i => hf i.succ) Z (fc_qt.2 ⟨hZ, hvZ⟩)
    rw [fc_qt, fc_qt, ← hσ Z]
    refine and_congr_right fun _ => ⟨fun h => ⟨v, h, hv'⟩, ?_⟩
    rintro ⟨j, hj, e⟩
    rwa [σ.injective (e.trans hv'.symm)] at hj

end cone

/-! ## 2. The automorphisms of a polytope -/

variable {N d : ℕ}

/-- the vertex vectors of a polytope in `ℝ × ℝ^d` -/
def hm (v : Fin N → Fin d → ℝ) (i : Fin N) : ℝ × (Fin d → ℝ) := (1, v i)

theorem fc_hm (v : Fin N → Fin d → ℝ) (Z : Set (Fin N)) : Fc (hm v) Z ↔ PU6.IsFace v Z := by
  constructor
  · rintro ⟨H, h1, h2⟩
    have e : ∀ i, H (hm v i) = H (1, 0) + ∑ k, H (0, Pi.single k 1) * v i k := fun i => by rw [hm, PU6.dual_coord, one_mul]
    exact ⟨H (1, 0), fun k => H (0, Pi.single k 1), fun i => by rw [← e]; exact h1 i, by rw [h2]; ext i; simp only [Set.mem_ofPred_eq, e]⟩
  · rintro ⟨b, a, h1, h2⟩
    exact ⟨Short.Table.form b a, fun i => by rw [hm, Short.Table.form_apply]; exact h1 i, by rw [h2]; ext i; simp only [Set.mem_ofPred_eq, hm, Short.Table.form_apply]⟩

theorem nonempty_of_polytope {v : Fin N → Fin d → ℝ} (hv : PU6.IsPolytope v) : Nonempty (Fin N) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := hv.1
  rw [Set.range_eq_empty, AffineSubspace.span_empty] at this
  exact bot_ne_top this

/-- **A polytope of dimension `d` has `d` vertices such that only the identity among its automorphisms fixes them.** -/
theorem polytope_base {v : Fin N → Fin d → ℝ} (hv : PU6.IsPolytope v) :
    ∃ b : Fin d → Fin N, ∀ σ : Equiv.Perm (Fin N), PU6.IsCombIso v v σ → (∀ i, σ (b i) = b i) → σ = 1 := by
  have := nonempty_of_polytope hv
  obtain ⟨b, hb⟩ := base d (ℝ × (Fin d → ℝ)) (hm v) (by rw [finrank_prod, finrank_self, finrank_fin_fun]; omega) ⟨LinearMap.fst ℝ ℝ _, fun i _ => one_pos⟩
  refine ⟨b, fun σ hσ hf => Equiv.ext fun i => ?_⟩
  have := hb σ (fun Z => by rw [fc_hm, fc_hm]; exact hσ Z) hf {i} ((fc_hm v _).2 (PT4.Face.point_face hv.2 i))
  rw [Set.image_singleton, Set.singleton_eq_singleton_iff] at this
  exact this

theorem comb_mul {v : Fin N → Fin d → ℝ} {σ τ : Equiv.Perm (Fin N)} (h1 : PU6.IsCombIso v v σ) (h2 : PU6.IsCombIso v v τ) : PU6.IsCombIso v v (τ⁻¹ * σ) := fun Z => by
  rw [h1 Z, h2 ((τ⁻¹ * σ : Equiv.Perm (Fin N)) '' Z), ← Set.image_comp, ← Equiv.Perm.coe_mul, mul_inv_cancel_left]

/-- **A `d`-polytope with `N` vertices has at most `N ^ d` automorphisms.** -/
theorem card_aut_le {v : Fin N → Fin d → ℝ} (hv : PU6.IsPolytope v) : Nat.card {σ : Equiv.Perm (Fin N) // PU6.IsCombIso v v σ} ≤ N ^ d := by
  obtain ⟨b, hb⟩ := polytope_base hv
  have := Nat.card_le_card_of_injective (fun (σ : {σ : Equiv.Perm (Fin N) // PU6.IsCombIso v v σ}) (i : Fin d) => σ.1 (b i)) fun σ τ h => Subtype.ext ?_
  · simpa using this
  · have := hb _ (comb_mul σ.2 τ.2) fun i => by
      rw [Equiv.Perm.mul_apply, show σ.1 (b i) = τ.1 (b i) from congrFun h i, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    exact (inv_mul_eq_one.1 this).symm

/-! ## 3. Labelled types and types -/

/-- the labelled type of a polytope with the vertices `v 0, …, v (N-1)`: the set of the vertex sets of its faces -/
def faces (v : Fin N → Fin d → ℝ) : Set (Set (Fin N)) := {Z | PU6.IsFace v Z}

/-- the labelled types of the `d`-polytopes with the vertex labels `0, …, N-1` and the property `P` -/
def LabelledTypes (d N : ℕ) (P : (Fin N → Fin d → ℝ) → Prop) : Type := {S : Set (Set (Fin N)) // ∃ v : Fin N → Fin d → ℝ, PU6.IsPolytope v ∧ P v ∧ faces v = S}

/-- combinatorial equivalence of `d`-polytopes with `N` vertices and the property `P` -/
def typeSetoid (d N : ℕ) (P : (Fin N → Fin d → ℝ) → Prop) : Setoid {v : Fin N → Fin d → ℝ // PU6.IsPolytope v ∧ P v} where
  r v w := PU6.CombEquiv v.1 w.1
  iseqv := ⟨fun v => PT4.Cap.Cnt.ce_refl v.1, PT4.Cap.Cnt.ce_symm, PT4.Cap.Cnt.ce_trans⟩

/-- the combinatorial types of the `d`-polytopes with `N` vertices and the property `P` -/
def Types (d N : ℕ) (P : (Fin N → Fin d → ℝ) → Prop) : Type := Quotient (typeSetoid d N P)

variable {P : (Fin N → Fin d → ℝ) → Prop}

instance : Finite (LabelledTypes d N P) := by unfold LabelledTypes; infer_instance

theorem combEquiv_of_faces {v w : Fin N → Fin d → ℝ} (h : faces v = faces w) : PU6.CombEquiv v w :=
  ⟨Equiv.refl _, fun Z => by rw [Equiv.coe_refl, Set.image_id]; exact Set.ext_iff.1 h Z⟩

/-- there are finitely many types -/
instance finite_types : Finite (Types d N P) := by
  refine Finite.of_surjective (α := LabelledTypes d N P) (fun S => Quotient.mk (typeSetoid d N P) ⟨S.2.choose, S.2.choose_spec.1, S.2.choose_spec.2.1⟩) fun q => ?_
  induction q using Quotient.inductionOn with
  | h v =>
    let S : LabelledTypes d N P := ⟨faces v.1, v.1, v.2.1, v.2.2, rfl⟩
    exact ⟨S, Quotient.sound (combEquiv_of_faces S.2.choose_spec.2.2)⟩

theorem face_comp (v : Fin N → Fin d → ℝ) (π : Equiv.Perm (Fin N)) (Z : Set (Fin N)) : PU6.IsFace (v ∘ π) Z ↔ PU6.IsFace v (π '' Z) := by
  constructor
  · rintro ⟨b, a, h1, rfl⟩
    refine ⟨b, a, fun i => by simpa using h1 (π.symm i), ?_⟩
    ext i
    rw [Equiv.image_eq_preimage_symm]
    simp
  · rintro ⟨b, a, h1, h2⟩
    refine ⟨b, a, fun i => h1 (π i), ?_⟩
    have := congrArg (π ⁻¹' ·) h2
    simp only [Set.preimage_image_eq _ π.injective] at this
    rw [this]; rfl

theorem comp_iso (v : Fin N → Fin d → ℝ) (π : Equiv.Perm (Fin N)) : PU6.IsCombIso (v ∘ π) v π := face_comp v π

theorem comp_proj (v : Fin N → Fin d → ℝ) (π : Equiv.Perm (Fin N)) : PU6.IsProjIso v (v ∘ π) π.symm :=
  ⟨LinearEquiv.refl ℝ _, fun _ => 1, fun i => ⟨one_pos, by simp⟩⟩

theorem comp_polytope {v : Fin N → Fin d → ℝ} (hv : PU6.IsPolytope v) (π : Equiv.Perm (Fin N)) : PU6.IsPolytope (v ∘ π) :=
  ⟨by rw [π.surjective.range_comp]; exact hv.1, hv.2.comp_embedding π.toEmbedding⟩

/-- the main count: polytopes of `K` different types have at least `K N! / N^d` labelled types -/
theorem count {K : ℕ} (hP : ∀ v (π : Equiv.Perm (Fin N)), P v → P (v ∘ π)) (v : Fin K → Fin N → Fin d → ℝ) (hv : ∀ t, PU6.IsPolytope (v t) ∧ P (v t))
    (hne : ∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')) : K * N.factorial ≤ N ^ d * Nat.card (LabelledTypes d N P) := by
  classical
  have := Fintype.ofFinite (LabelledTypes d N P)
  let f : Fin K × Equiv.Perm (Fin N) → LabelledTypes d N P := fun p => ⟨faces (v p.1 ∘ p.2), v p.1 ∘ p.2, comp_polytope (hv p.1).1 p.2, hP _ _ (hv p.1).2, rfl⟩
  have key : ∀ S ∈ Finset.univ.image f, (Finset.univ.filter fun p => f p = S).card ≤ N ^ d := by
    intro S hS
    obtain ⟨⟨t0, π0⟩, -, h0⟩ := Finset.mem_image.1 hS
    have same : ∀ p, f p = S → p.1 = t0 ∧ PU6.IsCombIso (v t0) (v t0) (π0 * p.2⁻¹) := by
      rintro ⟨t, π⟩ h
      have e : faces (v t ∘ π) = faces (v t0 ∘ π0) := congrArg Subtype.val (h.trans h0.symm)
      have ht : t = t0 := by
        by_contra hn
        refine hne t t0 hn ?_
        exact PT4.Cap.Cnt.ce_trans (PT4.Cap.Cnt.ce_symm ⟨π, comp_iso (v t) π⟩) (PT4.Cap.Cnt.ce_trans (combEquiv_of_faces e) ⟨π0, comp_iso (v t0) π0⟩)
      subst ht
      refine ⟨rfl, fun Z => ?_⟩
      have h1 := Set.ext_iff.1 e (π.symm '' Z)
      change PU6.IsFace _ _ ↔ PU6.IsFace _ _ at h1
      rw [face_comp, face_comp, ← Set.image_comp, ← Set.image_comp, Equiv.self_comp_symm, Set.image_id] at h1
      exact h1
    refine le_trans ?_ (card_aut_le (hv t0).1)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun p => if h : PU6.IsCombIso (v t0) (v t0) (π0 * p.2⁻¹) then ⟨π0 * p.2⁻¹, h⟩ else ⟨1, fun Z => by simp⟩) (fun _ _ => Finset.mem_univ _) ?_
    intro p hp q hq h
    obtain ⟨p1, p2⟩ := same p (by simpa using hp)
    obtain ⟨q1, q2⟩ := same q (by simpa using hq)
    simp only [p2, q2, dite_true, Subtype.mk.injEq, mul_right_inj, inv_inj] at h
    exact Prod.ext (p1.trans q1.symm) h
  have := Finset.card_le_mul_card_image Finset.univ (N ^ d) key
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin] at this
  refine this.trans (Nat.mul_le_mul_left _ ?_)
  rw [Nat.card_eq_fintype_card]
  exact Finset.card_le_univ _

/-- **Each combinatorial type of `d`-polytopes with `N` vertices has at least `N! / N^d` labelled types.** -/
theorem labelled_of_type {v : Fin N → Fin d → ℝ} (hv : PU6.IsPolytope v) : (N.factorial : ℝ) / (N : ℝ) ^ d ≤ Nat.card (LabelledTypes d N fun w => PU6.CombEquiv v w) := by
  have h := count (K := 1) (P := fun w => PU6.CombEquiv v w) (fun w π h => PT4.Cap.Cnt.ce_trans h (PT4.Cap.Cnt.ce_symm ⟨π, comp_iso w π⟩)) (fun _ => v)
    (fun _ => ⟨hv, PT4.Cap.Cnt.ce_refl v⟩) fun t t' h => absurd (Subsingleton.elim t t') h
  have hN : 0 < N := Fin.pos_iff_nonempty.2 (nonempty_of_polytope hv)
  rw [div_le_iff₀ (by positivity), mul_comm]
  rw [one_mul] at h
  exact_mod_cast h

/-- the number of the types, times `N!`, is at most `N^d` times the number of the labelled types -/
theorem types_mul_factorial (hP : ∀ v (π : Equiv.Perm (Fin N)), P v → P (v ∘ π)) : Nat.card (Types d N P) * N.factorial ≤ N ^ d * Nat.card (LabelledTypes d N P) := by
  let e := Finite.equivFin (Types d N P)
  refine count hP (fun t => (Quotient.out (e.symm t)).1) (fun t => (Quotient.out (e.symm t)).2) fun t t' hn h => hn ?_
  have : e.symm t = e.symm t' := by rw [← Quotient.out_eq (e.symm t), ← Quotient.out_eq (e.symm t')]; exact Quotient.sound h
  exact e.symm.injective this

/-! ## 4. The exponents -/

theorem factorial_big (d : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → 1 ≤ N ∧ (N : ℝ) ^ ((1 - ε) * N) * (N : ℝ) ^ d ≤ N.factorial := by
  obtain ⟨N0, h0⟩ := exists_nat_ge (max (Real.exp (2 / ε)) (2 * d / ε))
  refine ⟨max N0 1, fun N hN => ?_⟩
  have n1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  refine ⟨n1, ?_⟩
  have p : (0 : ℝ) < N := by exact_mod_cast n1
  have hN' : max (Real.exp (2 / ε)) (2 * d / ε) ≤ N := h0.trans (by exact_mod_cast le_trans (le_max_left _ _) hN)
  have l1 : 2 / ε ≤ Real.log N := (Real.le_log_iff_exp_le p).2 ((le_max_left _ _).trans hN')
  have l2 : 2 * d / ε ≤ N := (le_max_right _ _).trans hN'
  rw [div_le_iff₀ hε] at l1 l2
  have l0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast n1)
  have st : (N : ℝ) ^ N / Real.exp N ≤ N.factorial := by
    rw [div_le_iff₀ (Real.exp_pos _), ← div_le_iff₀' (by positivity)]
    exact Real.pow_div_factorial_le_exp _ p.le N
  refine le_trans ?_ st
  rw [Real.rpow_def_of_pos p, ← Real.rpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos p, Real.rpow_def_of_pos p, ← Real.exp_add, ← Real.exp_sub, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left l1 p.le, mul_le_mul_of_nonneg_left l2 l0]

/-- **The lower bound for labelled types.** For each `d ≥ 4` and `ε > 0` there are, for all large `N`, at least `N ^ ((d (⌊d/2⌋ - 1) + 1 - ε) N)` labelled types of projectively unique
`d`-polytopes with `N` vertices. -/
theorem labelled_lower (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) + 1 - ε) * N) ≤ Nat.card (LabelledTypes d N PU6.ProjectivelyUnique) := by
  obtain ⟨N1, h1⟩ := PT4.Dim.count_dim d hd (ε / 2) (by linarith)
  obtain ⟨N2, h2⟩ := factorial_big d (half_pos hε)
  refine ⟨max N1 N2, fun N hN => ?_⟩
  obtain ⟨K, v, a1, a2, a3⟩ := h1 N ((le_max_left _ _).trans hN)
  obtain ⟨n1, b1⟩ := h2 N ((le_max_right _ _).trans hN)
  have p : (0 : ℝ) < N := by exact_mod_cast n1
  have c := count (P := PU6.ProjectivelyUnique) (fun w π h => PL.U3.proj_unique (comp_proj w π) h) v a2 a3
  have c' : (K : ℝ) * N.factorial ≤ (N : ℝ) ^ d * Nat.card (LabelledTypes d N PU6.ProjectivelyUnique) := by exact_mod_cast c
  have q : (0 : ℝ) < (N : ℝ) ^ d := by positivity
  refine le_of_mul_le_mul_left (le_trans ?_ c') q
  calc (N : ℝ) ^ d * (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) + 1 - ε) * N)
      = (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε / 2) * N) * ((N : ℝ) ^ ((1 - ε / 2) * N) * (N : ℝ) ^ d) := by
        rw [← mul_assoc, ← Real.rpow_add p, mul_comm]; congr 2; ring
    _ ≤ _ := mul_le_mul a1 b1 (by positivity) (by positivity)

/-- the two counts of labelled types are equal: this one, and the one of the library file on the numbers of types -/
theorem labelled_card (d N : ℕ) : Nat.card (LabelledTypes d N fun _ => True) = UniquePolytopes.Remark13.labelledNumber N d := by
  rw [UniquePolytopes.Remark13.labelledNumber, ← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun S => ?_)
  constructor
  · rintro ⟨v, h1, -, rfl⟩; exact ⟨⟨v, h1⟩, rfl⟩
  · rintro ⟨p, rfl⟩; exact ⟨p.1, p.2, trivial, rfl⟩

/-- **The theorem of Alon.** For each `d ≥ 1`, each `ε > 0` and all large `N` there are at most `N ^ ((d² + ε) N)` labelled types of `d`-polytopes with `N` vertices. -/
theorem alon_bound (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    (Nat.card (LabelledTypes d N fun _ => True) : ℝ) ≤ (N : ℝ) ^ (((d : ℝ) ^ 2 + ε) * N) := by
  obtain ⟨N0, h⟩ := SignPatterns.labelled_upper d hd ε hε
  exact ⟨N0, fun N hN => by rw [labelled_card]; exact h N hN⟩

/-- **The upper bound for types.** For each `d ≥ 1`, each `ε > 0` and all large `N` there are at most `N ^ ((d² - 1 + ε) N)` types of `d`-polytopes with `N` vertices. -/
theorem types_upper (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (Nat.card (Types d N fun _ => True) : ℝ) ≤ (N : ℝ) ^ (((d : ℝ) ^ 2 - 1 + ε) * N) := by
  obtain ⟨N1, h1⟩ := alon_bound d hd (ε / 2) (by linarith)
  obtain ⟨N2, h2⟩ := factorial_big d (half_pos hε)
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have a1 := h1 N ((le_max_left _ _).trans hN)
  obtain ⟨n1, b1⟩ := h2 N ((le_max_right _ _).trans hN)
  have p : (0 : ℝ) < N := by exact_mod_cast n1
  have c := types_mul_factorial (d := d) (N := N) (P := fun _ => True) fun _ _ h => h
  have c' : (Nat.card (Types d N fun _ => True) : ℝ) * N.factorial ≤ (N : ℝ) ^ d * Nat.card (LabelledTypes d N fun _ => True) := by exact_mod_cast c
  have q : (0 : ℝ) < (N : ℝ) ^ ((1 - ε / 2) * N) * (N : ℝ) ^ d := by positivity
  refine le_of_mul_le_mul_right ?_ q
  calc (Nat.card (Types d N fun _ => True) : ℝ) * ((N : ℝ) ^ ((1 - ε / 2) * N) * (N : ℝ) ^ d) ≤ Nat.card (Types d N fun _ => True) * N.factorial :=
        mul_le_mul_of_nonneg_left b1 (by positivity)
    _ ≤ _ := c'
    _ ≤ (N : ℝ) ^ d * (N : ℝ) ^ (((d : ℝ) ^ 2 + ε / 2) * N) := mul_le_mul_of_nonneg_left a1 (by positivity)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add p, mul_comm]; congr 2; ring

/-- **The upper bound for `u(d, N)`**, the number of the types of projectively unique `d`-polytopes with `N` vertices, with the constant `d² - 1`: the right half of display (1.2). -/
theorem unique_types_upper (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (Nat.card (Types d N PU6.ProjectivelyUnique) : ℝ) ≤ (N : ℝ) ^ (((d : ℝ) ^ 2 - 1 + ε) * N) := by
  obtain ⟨N0, h⟩ := types_upper d hd ε hε
  refine ⟨N0, fun N hN => le_trans ?_ (h N hN)⟩
  have : Nat.card (Types d N PU6.ProjectivelyUnique) ≤ Nat.card (Types d N fun _ => True) := by
    refine Nat.card_le_card_of_injective (Quotient.map (sa := typeSetoid d N PU6.ProjectivelyUnique) (sb := typeSetoid d N fun _ => True) (fun v => ⟨v.1, v.2.1, trivial⟩) fun _ _ h => h) ?_
    intro p q
    induction p using Quotient.inductionOn with
    | h v => induction q using Quotient.inductionOn with
      | h w => exact fun h => Quotient.sound (s := typeSetoid d N PU6.ProjectivelyUnique) (Quotient.exact (s := typeSetoid d N fun _ => True) (a := ⟨v.1, v.2.1, trivial⟩) (b := ⟨w.1, w.2.1, trivial⟩) h)
  exact_mod_cast this

end CountingPolytopes.Labelled
