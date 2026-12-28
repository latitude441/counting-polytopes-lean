/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CountingPolytopes.Challenge
import CountingPolytopes.Statements

/-!
# Proofs of the theorems of `Challenge.lean`

Each theorem has as its type the statement of `Challenge.lean`. The definitions there and those of `Library/` unfold to the same terms, so the theorems of `Statements.lean` have
these types too.

In words. Theorem 1.1: there are projectively unique 4-polytopes with 21 and with 22 vertices (two finite incidence tables) and with `n + 17` vertices for each `n ≥ 6` (the tables
`ℋ_n`), and pyramids give all higher dimensions. Theorem 1.2: a direct sum of `⌊d/2⌋` polygons, for odd `d` with a segment, gets a fixed set of pair caps, which makes each
realization regular, and further caps in disjoint boxes. Each cap can be chosen in many ways, and only few choices give the same type.
-/

namespace CountingPolytopes.Solution

open CountingPolytopes.Challenge

/-- **Theorem 1.1**, in the words of `Challenge.lean`.

HAND PROOF. Each definition of `Challenge.lean` unfolds to the definition of the library with the same name, so this is `thm_every` in `Statements.lean`. Its comment has the
proof: 4-polytopes with 21, 22 and n + 17 vertices (n ≥ 6) from three rigid incidence tables, and then d - 4 pyramids.

STATEMENT. The printed theorem: for d ≥ 4 and N ≥ d + 17 there is a list of exactly N points that are the vertices of a projectively unique d-polytope. The printed sentence on
d = 4 is the case N ≥ 21. There is no difference in content. -/
theorem theorem_1_1 : Theorem_1_1 := fun d hd N hN => thm_every d hd N hN

/-- **Theorem 1.2**, in the words of `Challenge.lean`.

HAND PROOF. As for Theorem 1.1, this is `thm_count` in `Statements.lean`, and its comment has the proof: M disjoint boxes with about n^(d(⌊d/2⌋-1)) different caps in each of them,
polytopes that are all projectively unique by Theorem 6.1, and at most a fixed power of n choices in one combinatorial type.

STATEMENT. The printed theorem: for d ≥ 4, ε > 0 and all large N there is a list of K projectively unique d-polytopes with exactly N vertices, no two of them combinatorially
equivalent, where K is at least the printed number. Types are counted without labels, as in the paper. -/
theorem theorem_1_2 : Theorem_1_2 := fun d hd ε hε => thm_count d hd ε hε

end CountingPolytopes.Solution
