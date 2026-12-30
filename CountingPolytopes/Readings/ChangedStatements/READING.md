# Blind reading of the thirteen changed statements, 29 December 2026

**Which statements.** In `counting-polytopes-v1.3` eleven theorems lost a published theorem as a hypothesis, and two theorems are new: `CountingPolytopes.TypeBounds.published_lower` and `CountingPolytopes.Labelled.alon_bound`. The earlier readings are older than this change. This reading has the thirteen statements as they are in the release.

**Who read, and what.** One AI system, a Claude model (Anthropic), read the items of `ITEMS.txt`. The items contain no proof, no comment and no name of a definition of this repository. The reader did not write the statements, the proofs or the items. Models of the same maker wrote formal statements and proofs of this repository, and another run of a Claude model made the items. This is one reader, and it is not a check by a person.

**The order of the work.** The reader first wrote in its own words what each formal statement says (`OWN-WORDS.tsv`). Only then did it open the printed texts (`PRINTED.txt`) and compare (`VERDICTS.tsv`, with the reason for each verdict). MATCH: the formal statement says each clause that `PRINTED.txt` names under COMPARE, about the same objects. A wider range of the dimension and an additional conclusion are not a mismatch; the last column of `VERDICTS.tsv` names them.

**The test of the reader.** Of the 38 items, 13 have the formal statement of the repository, 11 have it in other words, and 14 were altered on purpose, so that they do not say what is printed. The reader knew that some were altered, but not which ones or how many. The rule was fixed before the reading: it counts only if the reader rejects at least 90 % of the altered items and accepts at least 90 % of the rewritten ones. The reader rejected 14 of the 14 altered items, named the altered clause or definition each time, and accepted 11 of the 11 rewritten ones. So the reading counts.

**Result.** The reader found that each of the 13 formal statements says what `PRINTED.txt` asks for (13 of 13 MATCH). It found no difference beyond the limits below.

**How the items agree with the repository.** The definitions are written out again under the names D1, D2, .... Lean accepts the theorem of this repository as a proof of each of the 13 unchanged items, and refuses it for each of the 14 altered ones. Lean also has a proof that each of the 11 rewritten items is equivalent to the unchanged one.

| Item | Printed text | Formal statement | State of the item | Verdict |
|---|---|---|---|---|
| S01 | P05 | `CountingPolytopes.Labelled.alon_bound` | unchanged | MATCH |
| S02 | P10 | `CountingPolytopes.TypeBounds.comparison` | altered: the bound with d(⌊d/2⌋-1) is for all types, not for the projectively unique ones | MISMATCH |
| S03 | P01 | `CountingPolytopes.Limits.beta_upper` | unchanged | MATCH |
| S04 | P12 | `CountingPolytopes.TableBounds.table_1_1_bounds` | rewritten, same meaning: the four entries named, one threshold, order of the parts | MATCH |
| S05 | P05 | `CountingPolytopes.Labelled.alon_bound` | altered: the hypothesis 0 < ε dropped | MISMATCH |
| S06 | P07 | `CountingPolytopes.Labelled.unique_types_upper` | altered: "for all large N" made "for infinitely many N" | MISMATCH |
| S07 | P03 | `CountingPolytopes.TypeBounds.published_lower` | unchanged | MATCH |
| S08 | P12 | `CountingPolytopes.TableBounds.table_1_1_bounds` | unchanged | MATCH |
| S09 | P10 | `CountingPolytopes.TypeBounds.comparison` | rewritten, same meaning: order of the parts, "eventually" | MATCH |
| S10 | P11 | `CountingPolytopes.TypeBounds.larger_bound` | rewritten, same meaning: order of the parts, "eventually", d < c + 3 for d - 3 < c | MATCH |
| S11 | P08 | `CountingPolytopes.Labelled.types_upper` | rewritten, same meaning: "eventually" for the threshold, d² - 1 as a product | MATCH |
| S12 | P08 | `CountingPolytopes.Labelled.types_upper` | unchanged | MATCH |
| S13 | P04 | `CountingPolytopes.TableBounds.bounds` | rewritten, same meaning: one threshold for the three bounds, order of the parts | MATCH |
| S14 | P13 | `CountingPolytopes.TypeBounds.display_1_2` | altered: the threshold stands before ε, so it does not depend on ε | MISMATCH |
| S15 | P06 | `CountingPolytopes.TypeBounds.log_order` | rewritten, same meaning: the order written out with two constants | MATCH |
| S16 | P02 | `CountingPolytopes.Limits.limits` | altered: the first number is defined with the upper limit in place of the lower limit | MISMATCH |
| S17 | P10 | `CountingPolytopes.TypeBounds.comparison` | unchanged | MATCH |
| S18 | P07 | `CountingPolytopes.Labelled.unique_types_upper` | unchanged | MATCH |
| S19 | P09 | `CountingPolytopes.TypeBounds.display_1_2_printed` | unchanged | MATCH |
| S20 | P02 | `CountingPolytopes.Limits.limits` | unchanged | MATCH |
| S21 | P12 | `CountingPolytopes.TableBounds.table_1_1_bounds` | altered: one number of the table changed: d = 9, second row, 28 for 27 | MISMATCH |
| S22 | P01 | `CountingPolytopes.Limits.beta_upper` | altered: the quotient has the denominator N in place of N log N | MISMATCH |
| S23 | P02 | `CountingPolytopes.Limits.limits` | rewritten, same meaning: membership in an interval, order of the parts | MATCH |
| S24 | P06 | `CountingPolytopes.TypeBounds.log_order` | altered: for the projectively unique types only the upper half of the order is left | MISMATCH |
| S25 | P03 | `CountingPolytopes.TypeBounds.published_lower` | rewritten, same meaning: order of the quantifiers, 4 ≤ d for 3 < d, "eventually" for the threshold | MATCH |
| S26 | P11 | `CountingPolytopes.TypeBounds.larger_bound` | unchanged | MATCH |
| S27 | P04 | `CountingPolytopes.TableBounds.bounds` | altered: the floor of d/2 is dropped: real division | MISMATCH |
| S28 | P06 | `CountingPolytopes.TypeBounds.log_order` | unchanged | MATCH |
| S29 | P05 | `CountingPolytopes.Labelled.alon_bound` | rewritten, same meaning: negated strict inequality, exponent written in another order, N0 < N | MATCH |
| S30 | P09 | `CountingPolytopes.TypeBounds.display_1_2_printed` | rewritten, same meaning: one threshold for each inequality, order of the two parts | MATCH |
| S31 | P13 | `CountingPolytopes.TypeBounds.display_1_2` | unchanged | MATCH |
| S32 | P03 | `CountingPolytopes.TypeBounds.published_lower` | altered: labelled types replaced by types without labels | MISMATCH |
| S33 | P08 | `CountingPolytopes.Labelled.types_upper` | altered: in the definition of a d-polytope the condition that the points span the space is dropped | MISMATCH |
| S34 | P07 | `CountingPolytopes.Labelled.unique_types_upper` | rewritten, same meaning: implication written as a disjunction, order of the quantifiers | MATCH |
| S35 | P04 | `CountingPolytopes.TableBounds.bounds` | unchanged | MATCH |
| S36 | P07 | `CountingPolytopes.Labelled.unique_types_upper` | altered: in the definition of a face the inequality is dropped, so each hyperplane section counts | MISMATCH |
| S37 | P11 | `CountingPolytopes.TypeBounds.larger_bound` | altered: the two numbers in the N! inequality exchanged | MISMATCH |
| S38 | P09 | `CountingPolytopes.TypeBounds.display_1_2_printed` | altered: the sign of ε in the lower bound changed | MISMATCH |

**What a MATCH does not say here.**

- `TypeBounds.display_1_2` and `TypeBounds.comparison` have the constant `d²` in the upper bound, where display (1.2) has `d² - 1`. The reader was told to compare with this weaker form. Against the print they stay WEAKER; `TypeBounds.display_1_2_printed` has the printed constant.
- In `TypeBounds.comparison` the upper bound is for the number of all types, with the clause that `u(d,N)` is at most this number.
- `TableBounds.table_1_1_bounds` and `TableBounds.bounds`: the words of the caption on the simplicial types were not compared. `CountingPolytopes.Simplicial.count_simplicial_eps` (Theorem 5.11) states that part.
- `TypeBounds.larger_bound`: "each type has at most `N!` labellings" was compared in the form for the totals.
- `Labelled.alon_bound` and `TypeBounds.published_lower` were compared with the sentences of this paper that cite the two bounds, not with the articles of Alon and of Padrol, Philippe and Santos.
- Five theorems say more than the compared text. `alon_bound`, `unique_types_upper` and `Limits.beta_upper` hold for each `d ≥ 1`. `TypeBounds.log_order` has the same order also for the number of all types. The part of `larger_bound` on the labellings is for all `d` and `N`.
