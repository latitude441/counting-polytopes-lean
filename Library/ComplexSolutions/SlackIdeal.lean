/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ComplexSolutions.NearPoint
public import Library.PaperForms.ProjectiveImages

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Definitions for the statements on slack ideals in the paper (Section 9 and Section 5.7), and two lemmas on them.

Objects. Let v be a family of points of R^d with labels i. A facet F is a face whose vectors (1, v_i), i in F, span a space of dimension d. For each pair (F, i) with i not in F there is a variable x_(F,i). The symbolic slack matrix has the rows F, the columns i, the entry x_(F,i) if i is not in F and 0 if i is in F. The slack ideal consists of the complex polynomials f such that p^k f is in the ideal of the (d+2)-minors for some k, where p is the product of all variables. The graph ideal T is the kernel of the map x_(F,i) -> c_i r_F into the polynomial ring in the variables c_i, r_F.

eval_slackIdeal. Let x'_i be complex vectors and a'_F complex forms of length d + 1 with a'_F . x'_i = 0 exactly if i is in F. Let z be the point with the coordinates z_(F,i) = a'_F . x'_i. A (d+2)-minor of the slack matrix, evaluated at z, is the determinant of a product of a (d+2) x (d+1) matrix and a (d+1) x (d+2) matrix. This product has rank at most d + 1, so the determinant is 0. So all elements of the ideal of the minors are 0 at z. If p^k f is in this ideal, then p(z)^k f(z) = 0, and p(z) is not 0, because z has no zero coordinate. So f(z) = 0.

cx_separate. The facet forms of a polytope have only the common zero 0 over R (forms_separate). Applied to the real part and to the imaginary part of a complex vector this holds over C.

=== STATEMENTS
* eval_slackIdeal : Let v be a finite family of points of R^d with labels i (no polytope hypothesis), and let the facets F of v be the faces for which the vectors (1, v_i), i in F, span a space of dimension d. Let x'_i in C^(d+1) for each label and a'_F in C^(d+1) for each facet, with a'_F . x'_i = 0 if and only if i is in F, for all F and i. Then for every polynomial f in the slack ideal of v (over C, in the variables x_(F,i) for the pairs with i not in F; the saturation of the ideal of the (d+2)-minors of the symbolic slack matrix by the product of all variables) the value of f at x_(F,i) = a'_F . x'_i is 0. The pairing is the bilinear one, without complex conjugation.
  Reader verdict: FAITHFUL
-/

/-! # Slack ideals

SOURCE. Definitions: J. Gouveia, A. Macchia, R. R. Thomas, A. Wiebe, Projectively unique polytopes and toric slack ideals
(arXiv 1808.01692v2; J. Pure Appl. Algebra 2020): slack ideal, section 2 (2); toric ideal, section 3; T_P, Definition 3.2; graphic, Definition 4.3.

HAND PROOF. (1) `eval_slackIdeal`: if complex vectors x'_i and forms a'_F in dimension d+1 have a'_F(x'_i) = 0 exactly on the incident pairs, the matrix of the other values is a zero of the slack ideal: it is a product through dimension d+1, so its
(d+2)-minors are 0, and no variable is 0 there. (2) `cx_separate`: the forms of the facets separate the real vectors, so they separate the real parts and the imaginary parts of complex vectors.
FIDELITY. `slackIdeal`: the saturation of the ideal of the (d+2)-minors of the symbolic slack matrix (rows are facets here, vertices in the source; the minors are the same) by the product of all variables, over C. `graphIdeal`: the kernel of
x_(F,i) -> c_i r_F, into the polynomial ring, which lies in the Laurent ring of the source, so the kernel is the same. `IsToric`: the kernel of a map x_j -> t^(A_j) into a Laurent polynomial ring. No cited hypothesis.
-/

open MvPolynomial Module PL.U3

open PT4Fin PT4FlagP

open PU6 (IsPolytope ProjectivelyUnique)

namespace PL.F2

section slack

variable {ι : Type} {d : ℕ}

/-- the non-incident pairs (facet, vertex): the variables of the slack ideal -/
abbrev NI (v : ι → Fin d → ℝ) : Type := {p : Fct v × ι // p.2 ∉ p.1.1}

open Classical in
/-- the symbolic slack matrix -/
noncomputable def symSlack (v : ι → Fin d → ℝ) : Matrix (Fct v) ι (MvPolynomial (NI v) ℂ) := fun F i => if h : i ∉ F.1 then X ⟨(F, i), h⟩ else 0

/-- the ideal of the (d+2)-minors of the symbolic slack matrix -/
noncomputable def minorIdeal (v : ι → Fin d → ℝ) : Ideal (MvPolynomial (NI v) ℂ) :=
  Ideal.span {f | ∃ (r : Fin (d + 2) → Fct v) (c : Fin (d + 2) → ι), f = ((symSlack v).submatrix r c).det}

/-- **the slack ideal**: the saturation by the product of all variables -/
noncomputable def slackIdeal (v : ι → Fin d → ℝ) : Ideal (MvPolynomial (NI v) ℂ) where
  carrier := {f | ∃ k : ℕ, (∏ᶠ p : NI v, (X p : MvPolynomial (NI v) ℂ)) ^ k * f ∈ minorIdeal v}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    have h1 := (minorIdeal v).mul_mem_left ((∏ᶠ p : NI v, (X p : MvPolynomial (NI v) ℂ)) ^ l) hk
    have h2 := (minorIdeal v).mul_mem_left ((∏ᶠ p : NI v, (X p : MvPolynomial (NI v) ℂ)) ^ k) hl
    convert (minorIdeal v).add_mem h1 h2 using 1
    ring
  smul_mem' := by
    rintro c f ⟨k, hk⟩
    refine ⟨k, ?_⟩
    convert (minorIdeal v).mul_mem_left c hk using 1
    rw [smul_eq_mul]; ring

/-- the parametrization x_(F,i) -> c_i r_F -/
noncomputable def graphMap (v : ι → Fin d → ℝ) : MvPolynomial (NI v) ℂ →ₐ[ℂ] MvPolynomial (ι ⊕ Fct v) ℂ :=
  aeval fun p => X (.inl p.1.2) * X (.inr p.1.1)

/-- **the toric ideal T_P of the non-incidence graph** -/
noncomputable def graphIdeal (v : ι → Fin d → ℝ) : Ideal (MvPolynomial (NI v) ℂ) := RingHom.ker (graphMap v)

/-- a toric ideal: the kernel of a map x_j -> t^(A_j) into a Laurent polynomial ring -/
def IsToric {σ : Type} (I : Ideal (MvPolynomial σ ℂ)) : Prop :=
  ∃ (n : ℕ) (A : σ → Fin n → ℤ), I = RingHom.ker (aeval fun j => (AddMonoidAlgebra.single (A j) 1 : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    MvPolynomial σ ℂ →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ))

variable {v : ι → Fin d → ℝ}

theorem eval_slackIdeal [Finite ι] (x' : ι → Fin (d + 1) → ℂ) (a' : Fct v → Fin (d + 1) → ℂ) (h : ∀ F i, a' F ⬝ᵥ x' i = 0 ↔ i ∈ F.1)
    (f : MvPolynomial (NI v) ℂ) (hf : f ∈ slackIdeal v) : eval (fun p : NI v => a' p.1.1 ⬝ᵥ x' p.1.2) f = 0 := by
  classical
  have := Fintype.ofFinite (NI v)
  set z : NI v → ℂ := fun p => a' p.1.1 ⬝ᵥ x' p.1.2 with hz
  obtain ⟨k, hk⟩ := hf
  have h1 : minorIdeal v ≤ RingHom.ker (eval z) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨r, c, rfl⟩
    show eval z _ = 0
    rw [RingHom.map_det]
    have e : (eval z).mapMatrix ((symSlack v).submatrix r c) = (Matrix.of fun j => a' (r j)) * (Matrix.of fun j => x' (c j)).transpose := by
      ext j l
      rw [Matrix.mul_apply]
      show eval z (symSlack v (r j) (c l)) = a' (r j) ⬝ᵥ x' (c l)
      unfold symSlack
      split_ifs with h2
      · rw [map_zero, (h _ _).2 h2]
      · rw [eval_X]
    rw [e]
    by_contra hd
    have h3 := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))
    have h4 := (Matrix.rank_mul_le_left (Matrix.of fun j => a' (r j)) (Matrix.of fun j => x' (c j)).transpose).trans (Matrix.rank_le_width _)
    rw [h3, Fintype.card_fin] at h4
    omega
  have h2 : eval z _ = 0 := h1 hk
  rw [map_mul, map_pow, finprod_eq_prod_of_fintype, map_prod] at h2
  refine (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun p _ => ?_))
  rw [eval_X]
  exact fun h0 => p.2 ((h _ _).1 h0)

/-- the complex facet forms separate the complex vectors -/
theorem cx_separate [Fintype ι] (hv : IsPolytope v) {b : Fct v → ℝ} {a : Fct v → Fin d → ℝ} (hf : FacetForms v b a) (y : Fin (d + 1) → ℂ)
    (hy : ∀ F, cf (b F) (a F) ⬝ᵥ y = 0) : y = 0 := by
  have hs := span_of_affine v hv.1
  have h2 : ∀ F : Fct v, F.1 = {i | lin (b F, a F) (1, v i) = 0} := fun F => by
    ext i
    rw [← (hf F i).2]
    simp [lin_apply]
  have e : ∀ F, b F * (y 0) + ∑ k, a F k * y k.succ = 0 := fun F => by
    have := hy F
    simpa [cf, dotProduct, Fin.sum_univ_succ] using this
  have r1 := forms_separate v hs _ h2 ((y 0).re, fun k => (y k.succ).re) fun F => by
    have := congrArg Complex.re (e F)
    simpa [lin_apply] using this
  have r2 := forms_separate v hs _ h2 ((y 0).im, fun k => (y k.succ).im) fun F => by
    have := congrArg Complex.im (e F)
    simpa [lin_apply] using this
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · exact Complex.ext (congrArg Prod.fst r1) (congrArg Prod.fst r2)
  · exact Complex.ext (congrFun (congrArg Prod.snd r1) k) (congrFun (congrArg Prod.snd r2) k)

end slack

end PL.F2
