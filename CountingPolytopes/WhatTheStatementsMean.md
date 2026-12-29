# What the formal statements mean

This page is for a reader who does not read Lean. It says in words what each main formal statement claims, what its words mean, and what it does not claim.
The numbers are those of *Projective uniqueness and the number of convex polytopes* (December 2026). See [`VERIFY.md`](../VERIFY.md) for the main formal statements and [`VERIFY-OTHER.md`](../VERIFY-OTHER.md) for the other results, including the facet version and the list in dimensions four through seven.
[`CORRESPONDENCE.md`](CORRESPONDENCE.md) has the printed text beside the Lean text, with every difference that we found.

**Who compared the statements.** AI systems wrote the formal statements, and separate AI systems compared the earlier statements with the printed text. The revised vertex and facet bounds, display (7.2) and the statements of `VertexNumbers.lean` were read again on 29 December 2026; `CORRESPONDENCE.md` records the verdicts. No human auditor has compared them. Lean checks the proofs. It cannot check that a statement says what the paper says.

## 1. The words

**Polytope.** A `d`-polytope with exactly `N` vertices is a list of `N` points of `ℝ^d`. The points span `ℝ^d`, and none of them is in the convex hull of the others (`IsPolytope`). So the list is the list of the vertices, and each vertex is there once. The places in the list are the names of the vertices.

**Face lattice.** A set of vertices is a face if some affine function is 0 on it and positive at all other vertices (`IsFace`). The empty set and the whole polytope are faces. Two polytopes are *combinatorially equivalent* if a bijection of their vertices takes faces to faces in both directions (`CombEquiv`). This is an isomorphism of the face lattices.

**Type.** A type is a class of polytopes under isomorphism of the face lattices. The names of the vertices are not counted: two lists with the same face lattice up to a renaming have the same type. In Lean this is `Types d N P`, the set of the classes of the `d`-polytopes with exactly `N` vertices and the property `P`.
A *labelled type* keeps the names (`LabelledTypes d N P`). The paper uses labelled types only in Proposition 5.6 and in the comparison with published bounds.

**The number u(d,N).** It counts the isomorphism classes of face lattices of the projectively unique `d`-polytopes with exactly `N` vertices (`uniqueNumber N d`, where `N` stands first). It does not count polytopes, and it does not count labelled types. The number of the types of all `d`-polytopes with `N` vertices is `typeNumber N d`. These two numbers use a second definition with the same meaning, `UniquePolytopes.Remark13.Types N d`, which has no property `P`.

**Projectively unique.** For each polytope `w` in `ℝ^d` and each isomorphism from the face lattice of `v` to that of `w`, a projective map induces this isomorphism (`ProjectivelyUnique`). The projective map must take each vertex of `v` to the vertex of `w` that the isomorphism names, and it must be defined on the whole polytope. Reflections are allowed.
This is the form with labels, and it is the definition of the paper. It is stronger than the form without labels, which asks only for some projective map from `v` to `w`. So each polytope that a theorem here calls projectively unique is projectively unique in both forms.

**Least field.** A field `K` of real numbers is the least field of a type if, for each field `L` of real numbers, the type has a realization with all vertex coordinates in `L` exactly when `L` contains `K`. This does not say that the coordinates of a given polytope are in `K`. For `K = ℚ` it says that the type has a realization with rational coordinates.

**"At least M types".** Except in display (1.2) and Proposition 5.6, the Lean theorem gives a list of `K` polytopes. `K` is at least the printed number, each polytope of the list has the printed properties, and no two of them are combinatorially equivalent. So the list has `K` different types. In display (1.2) and Proposition 5.6 Lean compares the number of the types, or of the labelled types, itself with the bound.

**"For all sufficiently large N".** Lean writes: there is a number `N₀` such that the statement is true for each `N ≥ N₀`. The theorems say only that `N₀` exists; they do not give its value. The table says on what it depends.

| Statement | `N₀` depends on | The constant `c` depends on |
|---|---|---|
| Theorem 1.1, Propositions 5.6 (b), 5.6 (c) and 5.8, the second bound of Theorem 5.11, display (1.2) | `d` and `ε` | no constant |
| Theorem 5.7, Proposition 5.10 | `d` and `ε` | `d` and `ε` |
| Theorem 5.9, the first bound of Theorem 5.11, display (1.1) | `d` | `d` only |
| Proposition 6.1, Theorem 6.2 | `d`, `ε` and the field `F` | no constant |

Theorem 1.2, Remark 1.3 and Propositions 7.3, 9.10 and 9.11 are for each `N` from a printed number on. They have no `N₀`.

## 2. The main statements

`⌊d/2⌋` is the integer part of `d/2`, `k = ⌊d/2⌋`, and `log` is the natural logarithm. "None" in the last column means that the Lean theorem has no published result as a hypothesis.

If a row does not say otherwise, `d ≥ 4` and `ε > 0` are fixed, a bound with `N` in it holds for all sufficiently large `N` (Section 1), and `c` is a constant that the theorem says exists. Proposition 5.6 (a) is for each `d` and `N`, and Proposition 5.6 (c) is for each `d` for which the bound of Alon is assumed.

| In the paper | Lean name | What it says | Assumption |
|---|---|---|---|
| Theorem 1.1 | `CountingPolytopes.Solution.theorem_1_1` | Let `d ≥ 4` and `ε > 0`. For all large `N` there are at least `N^((d(⌊d/2⌋-1)-ε)N)` types of projectively unique `d`-polytopes with exactly `N` vertices. | none |
| Theorem 1.2 | `CountingPolytopes.Solution.theorem_1_2`, `CountingPolytopes.VertexNumbers.every_number` | For each `d ≥ 4` and `N ≥ d + 15` there is a projectively unique `d`-polytope with exactly `N` vertices. In dimension four this covers every `N ≥ 19`. | none |
| Remark 1.3 | `CountingPolytopes.AllVertexNumbers.remark_1_3` | For `d ≥ 76` this is true for each `N ≥ d + 1`. | none |
| Display (1.1) | the theorems for Theorems 5.9 and 5.11, and `CountingPolytopes.MovingVertices.not_unique` | The two bounds with a second term, for the projectively unique types and for the simplicial types. For `N > d + 2` no simplicial polytope is projectively unique. | none |
| Display (1.2) | `CountingPolytopes.TypeBounds.display_1_2_printed`, `CountingPolytopes.TypeBounds.lower` | For large `N` the number `u(d,N)` is between `N^((d(⌊d/2⌋-1)-ε)N)` and `N^((d²-1+ε)N)`. | Alon. In `display_1_2_printed` this assumption stands before both bounds, but only the upper one needs it; `lower` is the lower bound with no assumption. |
| Theorem 4.1 | `CountingPolytopes.thm_rigid_even`, `CountingPolytopes.thm_rigid_odd` | Let `d ≥ 4`, and let `n ≥ 55` be the number of vertices of each polygon in the construction, with `n` not divisible by 3. The points that the construction makes from admissible vectors (Definition 3.2) are the vertices of a polytope, and it is projectively unique. The first theorem is for even `d`, the second one for odd `d`. | none |
| Proposition 5.6 | `CountingPolytopes.Labelled.labelled_of_type`, `labelled_lower`, `types_upper` | (a) A type with `N` vertices has at least `N!/N^d` labelled types. (b) There are at least `N^((d(⌊d/2⌋-1)+1-ε)N)` labelled types of projectively unique polytopes. (c) There are at most `N^((d²-1+ε)N)` types of `d`-polytopes. | Alon, for (c) only |
| Theorem 5.7 | `CountingPolytopes.OneLeast.count_one_field` | There is a number `c > 0` such that for each large `N` the bound of Theorem 1.1 holds for types that all have the least field `ℚ(cos(2π/n))`, with one prime number `n ≥ cN` for this `N`, and no realization of these types has all vertices on a sphere. | none |
| Proposition 5.8 | `CountingPolytopes.CountLaws.count_same_flags` | The bound of Theorem 1.1 holds for types that all have the same flag vector. | none |
| Theorem 5.9 | `CountingPolytopes.SecondOrder.count_second_order` | There are at least `exp(d(k-1) N log N - dk N log log N - cN)` projectively unique types. | none |
| Proposition 5.10 | `CountingPolytopes.ManyFacets.count_many_facets` | There is a number `c > 0` such that the bound of Theorem 1.1 holds for types with at least `c N^⌊d/2⌋` facets. | none |
| Section 5.10 | `CountingPolytopes.Duals.theorem_1_2_facets` | For each `d ≥ 4` and `N ≥ d + 15` there is a projectively unique `d`-polytope with exactly `N` facets. The statement leaves the number of vertices unspecified. | none |
| Theorem 5.11 | `CountingPolytopes.Simplicial.count_simplicial`, `count_simplicial_eps` | The bounds of Theorems 5.9 and 1.1 hold for simplicial polytopes. | none |
| Proposition 6.1 | `CountingPolytopes.FieldTypes.types_with_field`, `rational_types` | For each number field `F ⊂ ℝ` there are at least `N^((4-ε)N)` projectively unique types with the least field `F`. | none |
| Theorem 6.2 | `UniquePolytopes.Seg.every_dimension` | The same with the larger bound of Theorem 1.1. | none |
| Proposition 7.3 | `CountingPolytopes.FromEight.all_from_eight` | For `d ≥ 8` and each `N ≥ d + 1` there is a projectively unique `d`-polytope with exactly `N` vertices. | none |
| Display (7.2) | `CountingPolytopes.DimsFourToSeven.four_to_seven`, `mem_openPairs`, `card_openPairs` | For `4 ≤ d ≤ 7` and `N ≥ d + 1`, existence with exactly `N` vertices holds outside 21 pairs. The excluded values of `N` are 10–18 for dimension 4, 13–19 for 5, 17–20 for 6 and 21 for 7. | none |
| Section 9 | `CountingPolytopes.VertexNumbers.nineteen`, `nineteen_facets`, `twenty` | There are projectively unique 4-polytopes with 19 and 20 vertices. One with 19 vertices has precisely the 26 facets in the printed table. | none |
| Proposition 9.9 | `CountingPolytopes.LeastField.least_field_21`, `least_field_22`, `degree` | Let `u` be the zero in the interval `(1, 5/4)` of the polynomial of degree 10 in display (9.5) of the paper. The 4-polytopes that realize the incidence tables `T_21` and `T_22` of the paper (with 21 and 22 vertices) have the least field `ℚ(u)`, and this field has degree 10 over `ℚ`. | none |
| Proposition 9.10 | `CountingPolytopes.OneField.one_field` | One number field contains the coordinates of a projectively unique `d`-polytope with `N` vertices for all pairs with `d ≥ 4` and `N ≥ d + 17`. | none |
| Proposition 9.11 | `CountingPolytopes.HubField.hub_field`, `least_field_hub`, `least_fields` | Let `ω = H - 1`, where `(H, D, s)` is the triple of Lemma 8.4. (a) The field `ℚ(ω)` has degree 55 over `ℚ` and contains `D` and `s`. (b) For `n ≥ 6` it is the least field of the 4-polytopes that realize the incidence table `H_n` of the paper. (c) For all `d ≥ 4` and `N ≥ d + 19` there is a projectively unique `d`-polytope with exactly `N` vertices and the least field `ℚ(ω)`. | none |

The file `Challenge.lean` states Theorems 1.1 and 1.2 from the definitions of Mathlib only. A reader who wants to check these two statements needs that one file.

## 3. Where results of other authors enter

Two published theorems are not proved here. Each of them is a named hypothesis: the Lean theorem says "if this published bound is true, then ...". They are never axioms. They serve for an upper bound or for a comparison; no new lower bound of the paper needs them.

- **Alon (1986), Theorem 5.1**, in the form that the paper cites: for fixed `d` and `ε > 0` there are at most `N^((d²+ε)N)` labelled types of `d`-polytopes with `N` vertices, for all large `N`. It is a hypothesis (`Alon_Theorem_5_1`) of the upper bound in display (1.2), of the last row of Table 1.1, of Proposition 5.6 (c), of the upper bound in the display on `α_d` and `β_d` in Section 10, and of the statement that `log u(d,N)` has the order `N log N`. In Proposition 5.6 (c) the bound is written out in the theorem as the argument `alon`, for one dimension `d`. For `α_d` and `β_d` the definition is `CountingPolytopes.Limits.Alon_Theorem_5_1 d`, also for one dimension `d`. The others use `UniquePolytopes.Remark13.Alon_Theorem_5_1`, for all `d ≥ 4` together.
- **Padrol, Philippe and Santos (2024), Theorem 1.1**: for fixed `d > 3` there are at least `(N!)^(d-2-o(1))` labelled types of `d`-polytopes with `N` vertices. It is a hypothesis (`PadrolPhilippeSantos_Theorem_1_1`) of the first row of Table 1.1 and of the comparison with the published lower bound in Section 1.

Theorems 1.1, 1.2, 4.1, 5.7, 5.9, 5.11 and 6.2 have no such hypothesis. Proposition 6.1 and Theorem 6.2 use a proposition of the companion paper; this repository contains its Lean proof, so it is not a hypothesis.

If one of the two published theorems were false, the statements that assume it would say nothing. The others would not change.

## 4. What the statements do not say

- They do not say that the constant `d(⌊d/2⌋-1)` is the best possible, and they do not say that `log u(d,N)/(N log N)` has a limit.
- They do not say what part of all types is projectively unique.
- The constructions leave existence undecided for the 21 pairs in display (7.2). For example, in dimension four the list runs from 10 through 18, and the new examples cover 19 and 20.
- They do not say that no `d`-polytope with fewer vertices than in Theorem 1.2 is projectively unique.
- Words such as "the best such bound by other authors that we know" are statements about the literature. Lean does not state them.
