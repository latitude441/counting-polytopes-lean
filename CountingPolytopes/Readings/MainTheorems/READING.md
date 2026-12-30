# Blind reading of Theorems 1.1 and 1.2, 29 December 2026

**Who read, and what.** Two AI systems of different makers read the items of `ITEMS.txt`, each alone: a Claude model (Anthropic) and a GPT model used through Codex (OpenAI). The items
contain no proof, no comment and no name of a definition. The two readings were separate runs. Models of the same two makers wrote the formal statements and the proofs. This is not a check by a person.

**The test of the readers.** Of the 11 items, 3 have the formal statement of the repository, 3 have it in other words, and 5 were altered on purpose, so that they do not say what is
printed. The readers knew that some were altered, but not which ones. Both rejected 5 of the 5 altered items, named the altered clause, and accepted the other 6.

**Result.** Both readers found that the formal statements of Theorems 1.1 and 1.2 say what is printed. A difference was not found.

| Item | Formal statement | State of the item | Claude | Codex |
|---|---|---|---|---|
| I001 | `CountingPolytopes.VertexNumbers.every_number` (Theorem 1.2) | rewritten, same meaning | MATCH | MATCH |
| I002 | `CountingPolytopes.thm_every` (Theorem 1.2) | altered: one clause of the conclusion left out | MISMATCH | MISMATCH |
| I003 | `CountingPolytopes.thm_every` (Theorem 1.2) | unchanged | MATCH | MATCH |
| I004 | `CountingPolytopes.thm_count` (Theorem 1.1) | rewritten, same meaning | MATCH | MATCH |
| I005 | `CountingPolytopes.thm_every` (Theorem 1.2) | rewritten, same meaning | MATCH | MATCH |
| I006 | `CountingPolytopes.thm_count` (Theorem 1.1) | unchanged | MATCH | MATCH |
| I007 | `CountingPolytopes.thm_count` (Theorem 1.1) | altered: `0 < ε` made `0 ≤ ε` | MISMATCH | MISMATCH |
| I008 | `CountingPolytopes.thm_every` (Theorem 1.2) | altered: "there is" made "for all" | MISMATCH | MISMATCH |
| I009 | `CountingPolytopes.VertexNumbers.every_number` (Theorem 1.2) | altered: "there is" made "for all" | MISMATCH | MISMATCH |
| I010 | `CountingPolytopes.VertexNumbers.every_number` (Theorem 1.2) | altered: "and" made "or" | MISMATCH | MISMATCH |
| I011 | `CountingPolytopes.VertexNumbers.every_number` (Theorem 1.2) | unchanged | MATCH | MATCH |

`CLAUSES.md` has the tables of the first reader, clause by clause. `CountingPolytopes.Solution.theorem_1_1` and `theorem_1_2` were not in the items. They have the same content in the definitions of
`Challenge.lean`, which are those of the library word for word; `AuditExtra/Sanity.lean` proves by `rfl` that the definitions are equal.

**What the readers could not judge.** The printed text of the items does not contain the paper's definition of "projectively unique". `../../SpecificationAudit.md` compares the definitions with the literature.

An earlier reading by Claude gave the same 11 verdicts. It does not count, because that reader had seen a list of file names, some of which described altered statements.
