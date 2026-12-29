# Specification audit: the definitions

This file compares each definition of `Challenge.lean` with the definition in the literature. It is a reading of definitions. It does not check proofs; Lean does that. The test
examples are stated here and are not run in Lean. `CORRESPONDENCE.md` compares the theorems with the printed text. The definitions are the same as in the
Lean proofs of the companion paper *Projectively unique polytopes in every dimension at least four: their number and their fields of realization*, and Sections 3 to 5 are the text of the audit there.

## 1. Result

| No. | Definition | Lean name | Compared with | Mark |
|---|---|---|---|---|
| 1 | polytope | `IsPolytope` | textbook | SAME WITH A CONVENTION (list of vertices; the definition allows an infinite list, and no theorem uses one) |
| 2 | face | `IsFace` | textbook | SAME (the empty face and the whole polytope are faces) |
| 3 | isomorphism of face lattices, combinatorial type | `IsCombIso`, `CombEquiv` | textbook | SAME |
| 4 | projective equivalence | `IsProjIso` | Richter-Gebert, Definition 2.3.3 | SAME (reflections are allowed) |
| 5a | projectively unique, with labels | `ProjectivelyUnique` | Adiprasito and Ziegler, Definition 2.0.1 and Section 5.1; Section 2 of the paper | SAME WITH A CONVENTION (labels) |
| 5b | the same Lean definition | `ProjectivelyUnique` | the form without labels, for example Gouveia, Macchia, Thomas and Wiebe, Section 4 | DIFFERS: the Lean form is stronger |

The earlier reading found no hidden hypothesis weakening Theorem 1.1. The definitions above are unchanged. Theorem 1.2 with `N ≥ d + 15` was read again on 29 December 2026 (SAME). Section 5 explains the convention about labels.

## 2. How to read the Lean text

- `v : ι → Fin d → ℝ` is a list of points of `ℝ^d`. The set `ι` holds the labels, and `v i k` is coordinate `k` of point `i`.
- `σ : ι ≃ κ` is a bijection between two sets of labels. `Fintype` says that a set is finite. `Prop` means "a statement".
- In Theorem 1.1 the exponent `d (⌊d/2⌋ - 1) - ε` is a real number, and `d / 2` with `ℕ` is the division without remainder. The power is the real power.

The definitions are quoted from `Challenge.lean`, which imports Mathlib only. `Library/` has its own copies, and `Solution.lean` proves the theorems for the definitions of
`Challenge.lean`.

## 3. Polytope, face, combinatorial type (definitions 1, 2, 3)

### 3.1 Polytope

```lean
def IsPolytope {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v
```

**In words.** The points of the list span `ℝ^d` as an affine space, and no point is in the convex hull of the others. So the list is exactly the list of the
vertices of a `d`-dimensional polytope in `ℝ^d`, and each vertex is listed once.

**Textbook.** A `d`-polytope is the convex hull of finitely many points, of dimension `d`. It is given by its vertices. The two notions agree for finite lists.

**Conventions.**
- The polytope is a list, not a set. Two lists with a different order are two objects.
- The polytope has full dimension in its space. A square in `ℝ^3` is not a 3-polytope and must be given in `ℝ^2`.
- For `d = 0` the only polytope is one point. The empty list is not a polytope.
- **Finiteness is not in the definition.** All points `(t, t^2)` with `t = 0, 1, 2, ...` satisfy it, but they are not the vertices of a polytope. Each theorem of
  `Challenge.lean` adds finiteness: the labels are `Fin N`, or the statement contains `Fintype`.

**Mark: SAME WITH A CONVENTION.**

**Test.** True for the four corners of a square in `ℝ^2`. False if the centre of the square is added. False for the four corners of a square that lies in a plane
of `ℝ^3`.

### 3.2 Face

```lean
def IsFace {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) : Prop :=
  ∃ (b : ℝ) (a : Fin d → ℝ), (∀ i, 0 ≤ b + ∑ k, a k * v i k) ∧ Z = {i | b + ∑ k, a k * v i k = 0}
```

**In words.** A set `Z` of labels is a face if some affine function is `≥ 0` at all vertices and is `0` exactly at the vertices in `Z`.

**Textbook.** A face is the set where a valid linear inequality is an equality. This is the same definition, written with the vertices of the face. The function `0`
gives the whole polytope, and the function `1` gives the empty face. Both are faces in the usual face lattice.

**Mark: SAME.**

**Test.** For a square with the corners 1, 2, 3, 4 in cyclic order the faces are the empty set, the four corners, the four sides {1,2}, {2,3}, {3,4}, {4,1}, and
{1,2,3,4}. The diagonal {1,3} is not a face.

### 3.3 Combinatorial type

```lean
def IsCombIso {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) : Prop :=
  ∀ Z : Set ι, IsFace v Z ↔ IsFace w (σ '' Z)

def CombEquiv {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) : Prop :=
  ∃ σ : ι ≃ κ, IsCombIso v w σ
```

**In words.** A bijection of the vertices is an isomorphism if it takes faces to faces and non-faces to non-faces. Two polytopes have the same type if there is such a
bijection.

**Textbook.** Two polytopes have the same combinatorial type if their face lattices are isomorphic. Each face is determined by its vertices, and an isomorphism of the
lattices takes vertices to vertices. So it is the same as a bijection of the vertices of this kind.

**Convention.** Both polytopes have the same dimension `d`. Nothing is lost, because polytopes with isomorphic face lattices have equal dimension.

**Mark: SAME.**

**Test.** True for a square and any convex quadrilateral, with the corners matched in cyclic order. False for the bijection that keeps 1 and 2 and exchanges 3 and 4:
the side {2,3} goes to the diagonal {2,4}. There is no such bijection between a square and a pentagon.

## 4. Projective equivalence (definition 4)

```lean
def IsProjIso {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) : Prop :=
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : ι → ℝ),
    ∀ i, 0 < k i ∧ g (1, v i) = k i • ((1, w (σ i)) : ℝ × (Fin d → ℝ))
```

**In words.** Write the point `x` of `ℝ^d` as the vector `(1, x)` of `ℝ^(d+1)`. An invertible linear map `g` takes the vector of each vertex `v i` to a **positive** multiple
of the vector of the vertex `w (σ i)`.

**Textbook.** Richter-Gebert, Definition 2.3.3: two polytopes are projectively equivalent if the cones over them are linearly equivalent. This is the same. A
projective map `x ↦ (Ax + b)/(c·x + e)` that is defined on the whole polytope has a denominator without a zero there. So the denominator has one sign on the polytope, and
after a change of the sign of the matrix it is positive.

**Conventions.** Reflections are allowed. The condition "positive" is necessary. It says that the hyperplane that goes to infinity does not meet the polytope.

**Mark: SAME.**

**Test.** True for the square (0,0), (1,0), (1,1), (0,1) and the points (0,0), (1,0), (1/2,1/2), (0,1/2) in this order: use `x ↦ x/(1+x_2)`; the positive factors are
1, 1, 2, 2. The map `x ↦ x/(1-2x_2)` takes the same square to (0,0), (1,0), (-1,-1), (0,-1), with the factors 1, 1, -1, -1. This matching is false in the Lean sense, and it
does not keep the sides.

## 5. Projectively unique (definition 5): the point that needs care

```lean
def ProjectivelyUnique {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ), IsPolytope w → ∀ σ : ι ≃ κ, IsCombIso v w σ → IsProjIso v w σ
```

**In words.** Take any polytope `w` and **any** isomorphism `σ` from the face lattice of `v` to that of `w`. Then a projective map takes each vertex `v i` to the vertex
`w (σ i)`. So each isomorphism comes from a projective map.

**Two forms in the literature.**
- *With labels.* Adiprasito and Ziegler, Section 5.1: the projective transformations act transitively on the realization space, and its points are polytopes with labelled
  vertices (Definition 2.0.1). They work on the sphere. This is the Lean form.
- *Without labels.* Gouveia, Macchia, Thomas and Wiebe, Section 4: each polytope that is combinatorially equivalent to `P` is projectively equivalent to `P`. Here **some**
  projective map is enough, and it can match the vertices in another way.

**The Lean form implies the form without labels**: apply it to one isomorphism of the face lattices; the map that it gives is a projective map of the two polytopes. No theorem here
states this or the converse, and nothing here uses them.

**Effect on the paper.**
- Theorem 1.2 uses the stronger form, so its conclusion also gives existence in the form without labels.
- The number of types in Theorem 1.1 is a lower bound. So it also holds in both forms.
- Lemma 2.1 has "projectively unique" as a hypothesis. There the Lean form covers the definition with labels only, and this is the definition of the paper.

**Special values.**
- `v` itself is not asked to be a polytope. Each theorem says `IsPolytope v ∧ ProjectivelyUnique v`, or it has both as hypotheses.
- If the list `v` is infinite, the statement is true for no reason: no finite set `κ` has a bijection with `ι`. In all theorems the list is finite.
- `w` lies in the same `ℝ^d`. Nothing is lost, see 3.3.

**Marks: SAME WITH A CONVENTION** against Adiprasito and Ziegler and against the paper. **DIFFERS** (stronger) against the form without labels.

**Test.** True for a triangle and for a square. False for a regular pentagon: its cross ratios can change. For a square each of the 8 symmetries of the face lattice must
come from a projective map, and it does.

## 6. Sources and limits

**Published definitions.** J. Richter-Gebert, *Realization Spaces of Polytopes*, Lecture Notes in Mathematics 1643, 1996: Definitions 2.3.1 and 2.3.3. K. A. Adiprasito and
G. M. Ziegler, *Many projectively unique polytopes*, arXiv 1212.5812: Definition 2.0.1 and Section 5.1. J. Gouveia, A. Macchia, R. R. Thomas and A. Wiebe, *Projectively unique polytopes
and toric slack ideals*, arXiv 1808.01692: Section 4. "Textbook" means the standard definition from general knowledge.

**Not covered.** The definitions of the tables, cells, caps and boxes of Sections 3 to 5 and 7 to 9 of the paper. They are in `Library/`, `ShortProofs/`, `PrintedTables.lean` and
`AdmissibleCaps.lean`, and `CORRESPONDENCE.md` describes them.
