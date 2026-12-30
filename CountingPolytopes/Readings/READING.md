# Blind statement reading, 28 December 2026

**Note of 29 December 2026.** This report is on the statements of `counting-polytopes-v1.1`. Since `counting-polytopes-v1.3` the theorems of Alon and of Padrol, Philippe and Santos are no hypotheses any more, because Lean proves both bounds. So the limits "without the theorem of Alon" and "without the cited theorems" below do not hold for the present statements. [`ChangedStatements/READING.md`](ChangedStatements/READING.md) has the reading of the present statements.

**Who read, and what.** An AI system read `CLAIM.md` and `STATEMENTS.lean.txt` of this folder, and no proof. It did not write the statements or the proofs. This is not a check by a person. It used the standard meanings of the Mathlib words `ConvexIndependent`, `Set.ncard`, `Nat.card`, `Quot` and `IsTheta` and did not look them up in the source of Mathlib.

**The words.** FAITHFUL: the Lean theorem says what the label selects from the printed text. FAITHFUL-ON-SCOPE: it says a part of it, or it says it under a cited theorem as a hypothesis; the line "Scope" says which part. UNFAITHFUL: it says something else.

**Result.** 12 items on this paper: FAITHFUL 5, FAITHFUL-ON-SCOPE 7, UNFAITHFUL 0.

**Where the verdict is on a smaller scope, and where the missing part is.**

| Item | Not covered by the theorem | Where it is |
|---|---|---|
| 6 `display_1_2_printed` | the first inequality without the theorem of Alon | item 7, `CountingPolytopes.TypeBounds.lower` |
| 8, 9 `unique_types_upper`, `log_order` | the statements without the theorem of Alon | nowhere: the paper cites the theorem too |
| 11 `larger_bound` | "Theorem 1.1 is also a lower bound for the number of all types"; `N!` labellings for each single type (Lean has the total) | the first one follows at once from Theorem 1.1; no theorem of its own. "The best bound that we know" is a remark on the literature |
| 12 `larger_number` | the constant `d(⌊d/2⌋-1)` itself; that all types are at least as many as the projectively unique ones | `lower` has the constant; the second one is evident and has no theorem of its own |
| 15, 16 `table_1_1_bounds`, `bounds` | the second row for the simplicial types; the first and the last row without the cited theorems | the simplicial types: Theorem 5.11, `CountingPolytopes.Simplicial.count_simplicial_eps`, with the same constant. The first and the last row: nowhere, the paper cites the theorems too |

The rest of this file is the text of the reader. The part on another paper of the author is left out, and so is a remark on the reader's own folder.

## The text of the reader

Rule of reading: where the quoted text has more than one assertion, the label selects the part. A part inside the label that Lean does not state, or a cited theorem that Lean takes as a hypothesis, gives FAITHFUL-ON-SCOPE.

Definitions, tested for emptiness and for a changed meaning: no fault found.
- Polytope, face, isomorphism, projective equivalence, projectively unique: they agree with the printed text. A combinatorial isomorphism is a bijection of the vertices that keeps the face sets. The vector (1,p) in place of (p,1) changes nothing.
- Labelled types are sets of face sets on `Fin N`. Types are classes under combinatorial isomorphism. Both are finite, so `ncard` and `Nat.card` do not fall back to 0.
- The two hypotheses `Alon_Theorem_5_1` and `PadrolPhilippeSantos_Theorem_1_1` say what the paper cites. The first is assumed only for d >= 4, which is a weaker assumption.

Verdict Item 5 (constants): FAITHFUL
Subtraction and division are in the real numbers. The values for d = 4 to 13 are extra.

Verdict Item 6 (display_1_2_printed): FAITHFUL-ON-SCOPE
Scope: conditional on Alon's Theorem 5.1, which the print cites for the second inequality. Lean has the hypothesis over both inequalities; Item 7 gives the first without it.

Verdict Item 7 (lower): FAITHFUL
The first inequality, with no cited hypothesis.

Verdict Item 8 (unique_types_upper): FAITHFUL-ON-SCOPE
Scope: conditional on Alon's bound for the same d, as the print cites. No restriction d >= 4: more general.

Verdict Item 9 (log_order): FAITHFUL-ON-SCOPE
Scope: conditional on Alon's Theorem 5.1. The print has "Therefore" after the display that uses it. The order is two-sided (Theta). The same order for all types is extra.

Verdict Item 10 (constants_quadratic): FAITHFUL
Two-sided quadratic bounds for each d >= 4. "Larger than d-3" is not written, but it follows at once, because d^2/8 > d-3 for all d. The growth of d^2-1 is not written; it is evident.

Verdict Item 11 (larger_bound): FAITHFUL-ON-SCOPE
Scope: conditional on the theorem of Padrol, Philippe and Santos; the bound with d-3 for all types, and d-3 < d(floor(d/2)-1) for d >= 4. NOT stated: the first sentence (Theorem 1.1 also bounds the number of all d-polytopes from below). "At most N! labellings" is stated as a total (labelled types <= N! times types), not for each type. "Best that we know" is a remark on the literature.

Verdict Item 12 (larger_number): FAITHFUL-ON-SCOPE
Scope: the projectively unique types alone exceed N^((d-3+eps)N) for 0 < eps < 3/2 and large N. NOT stated: the constant d(floor(d/2)-1) itself, and that the number of all types is at least the number of the unique ones. "Best that we found in print" is a remark on the literature.

Verdict Item 13 (about_one_half): FAITHFUL
The remark on the order of the limits is a comment; the constants do not contain N.

Verdict Item 14 (table_1_1): FAITHFUL
All 24 numbers agree with the printed table and with the formulas.

Verdict Item 15 (table_1_1_bounds): FAITHFUL-ON-SCOPE
Scope: all 24 entries as bounds, row 1 conditional on Padrol, Philippe and Santos, row 3 conditional on Alon, row 2 for the projectively unique types with no hypothesis. NOT stated: the caption's claim that row 2 also holds for the simplicial types.

Verdict Item 16 (bounds): FAITHFUL-ON-SCOPE
Scope: the three bounds for each d >= 4, with the same two conditions as Item 15. NOT stated: row 2 for the simplicial types.
