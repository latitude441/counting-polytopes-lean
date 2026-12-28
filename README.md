# Lean proofs for "Projective uniqueness and the number of convex polytopes"

Lean 4 proofs of the results of the paper *Projective uniqueness and the number of convex polytopes* by W. J. Cahill. The statements are in `CountingPolytopes/`. The proofs use `Library/`, which holds only the 165 files that this paper needs.

**To judge the claims, read one file first:** `CountingPolytopes/Challenge.lean` (69 lines). It states Theorems 1.1 and 1.2 from Mathlib definitions only. `VERIFY.md` prints the statements of the other main results.

**Paper.** W. J. Cahill, *Projective uniqueness and the number of convex polytopes*, December 2026, DOI [10.5281/zenodo.25704680](https://doi.org/10.5281/zenodo.25704680). **Release:** `counting-polytopes-v1`. **Toolchain:** `leanprover/lean4:v4.36.0-rc1`, with Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

## What is proved, and what is not

Each theorem, proposition and lemma of the paper and Remark 1.3 has a Lean theorem, and each of the two numbered definitions has a Lean definition. `CLAIMS.tsv` has 50 rows for them, and 28 rows for claims of the text without a number.

- **Theorem 1.1.** For each `d ≥ 4` and each `N ≥ d + 17` there is a projectively unique `d`-polytope with exactly `N` vertices.
- **Theorem 1.2.** For `d ≥ 4`, `ε > 0` and all large `N` there are at least `N^((d(⌊d/2⌋ - 1) - ε)N)` types of projectively unique `d`-polytopes with exactly `N` vertices.
- **Theorem 8.4.** The bound of Theorem 1.2 also holds for the types with a given least field `F`, for each number field `F ⊂ ℝ`; for `F = ℚ` each of these types has a realization with rational coordinates.
- **The other main results** (Table 1.2 of the paper): Propositions 2.4, 4.9, 4.10 and 4.11, Theorems 6.1 and 7.7, Propositions 7.6, 7.8 and 7.10, Theorems 7.9 and 7.11, and Proposition 8.3.

**Published results that are assumed.** Two published theorems are named hypotheses of four entries, with the status "proved relative to a cited hypothesis". No other statement uses them.

- N. Alon (1986), Theorem 5.1: in the upper bounds of display (1.1), of Table 1.1, of Proposition 7.6 (c) and of the display in Section 9, and in the statement on the order `N log N`.
- A. Padrol, E. Philippe and F. Santos (2024), Theorem 1.1: in the first row of Table 1.1 and in the comparison with the published lower bound.

**What has no Lean statement.** The sentences on published results and on the history, and the open questions of Section 9.

AI systems wrote the Lean statements, the Lean proofs and the proofs in words, under the direction of the author. Other AI systems compared the statements with the printed text; `CORRESPONDENCE.md` gives the results.

## Verification guide

`VERIFY.md` has, for each main theorem: the statement in words, the Lean name, the exact Lean statement, the definitions, the axioms, the hypotheses, the versions, and the commands to repeat the check. Start there. `VERIFY-OTHER.md` has the other statements of the paper.

## Check

You need Linux or macOS, `git`, `curl`, `bash` and [elan](https://github.com/leanprover/elan). elan installs the Lean version that `lean-toolchain` names.

```bash
git clone https://github.com/latitude441/counting-polytopes-lean
cd counting-polytopes-lean
git checkout counting-polytopes-v1
lake exe cache get    # compiled Mathlib, for the commit in lake-manifest.json
bash check.sh CountingPolytopes
```

`check.sh` stops at the first failure and ends with the line `CHECK PASS: CountingPolytopes`. It does three things:

1. It builds `CountingPolytopes/` and the files of `Library/` that it imports.
2. It asks Lean for the axioms of each theorem in `CLAIMS.tsv` and `Solution.lean`. Only the three standard axioms `propext`, `Classical.choice` and `Quot.sound` are allowed. A `sorry` or any other axiom is a failure.
3. It compares the result with the committed file `AXIOMS.txt`.

`check.sh` does not compare the statements with the paper or with `VERIFY.md`. For that, use the hashes in Section 4 of `VERIFY.md`, and read the statements.

**What it costs.** We ran `check.sh` on the files of this release, on a busy shared Linux machine with 16 processors (8 threads for Lean), from an empty build folder, with the compiled Mathlib in place. It took 13 minutes and 50 seconds of wall time and 90 minutes of processor time, for 302 Lean files. An earlier run on the same machine, before the last small changes, took 28 minutes and 49 seconds, so the time depends much on the other work of the machine. The build folder has 2.8 GB. On top of this: 7.3 GB for the compiled Mathlib and its packages, and 3.1 GB for the Lean toolchain.

**Memory and threads.** We saw up to 8.6 GB of memory for one Lean process, and about 36 GB for 7 processes at one time. The optional run of `leanchecker` (`VERIFY.md`, Section 5) takes 14 GB for one of its modules. A machine with 16 GB can fail. To set the number of threads, put it before the command: `LEAN_NUM_THREADS=8 bash check.sh CountingPolytopes` is the command of our run. A smaller number, for example `LEAN_NUM_THREADS=2`, runs fewer Lean processes at one time and needs less memory and more time.

## Files

In `CountingPolytopes/`:

| File | Content |
|---|---|
| `CLAIMS.tsv` | the numbered statements of the paper, and claims in the text without a number: printed number, label, Lean name, status, assumptions, and the second Lean proof, if there is one in `ShortProofs/` |
| `CORRESPONDENCE.md` | for each statement: the printed text, the Lean statement, and the differences |
| `SpecificationAudit.md` | for each definition of `Challenge.lean`: the comparison with the definition in the literature, and test examples |
| `Challenge.lean` | Theorems 1.1 and 1.2 as propositions; the file imports Mathlib only and writes out every other definition |
| `Solution.lean` | a proof of each proposition of `Challenge.lean` |
| `Statements.lean` | the numbered statements that belong to the proofs of Theorems 1.1, 1.2 and 6.1 |
| `AllVertexNumbers.lean`, `AdmissibleCaps.lean`, `PrintedTables.lean` | Remark 1.3, the printed form of Definition 5.2, and the three incidence tables |
| `Remarks/` | the other results: Propositions 2.4, 4.9 to 4.11, 7.6, 7.8, 7.10, 8.2 and 8.3, Lemma 8.1, Theorems 7.7, 7.9, 7.11 and 8.4 (in `Remarks/GivenField/`), and claims of the text |
| `ShortProofs/` | proofs that follow the printed ones; for some lemmas they are the only proof here |
| `AXIOMS.txt` | the axioms of each theorem, written by `check.sh` |

`Library/CompanionPaper/` has 11 files from the Lean proofs of the companion paper, W. J. Cahill, *Projectively unique polytopes in every dimension at least four: their number and their fields of realization* (DOI [10.5281/zenodo.25703394](https://doi.org/10.5281/zenodo.25703394), <https://github.com/latitude441/unique-polytopes-lean>). They have the definitions and the auxiliary results that the proofs here use, among them Proposition 11.6 of that paper for Proposition 8.3 and Theorem 8.4. Lean proves them here again; nothing is taken from that repository as given.

The first comment of most Lean files has the proof in words and a statement of each theorem in words ("Hand proof" and "Fidelity"). Some of these comments quote sentences of the paper in the words of an earlier version; `CORRESPONDENCE.md` has the present text.

Status words in `CLAIMS.tsv`: `proved` (a Lean theorem without `sorry`), `proved relative to a cited hypothesis` (a Lean theorem of the entry has a published theorem as a named hypothesis; the column `assumptions` says which one), `definition` (a definition of the paper and its Lean form).

## Versions

- Lean: `lean-toolchain`
- Mathlib and its dependencies: `lake-manifest.json` (exact commits)
- This repository: the tag `counting-polytopes-v1`. `git rev-parse 'counting-polytopes-v1^{commit}'` prints its commit.

## Citation

W. J. Cahill, *Projective uniqueness and the number of convex polytopes*, 2026, https://doi.org/10.5281/zenodo.25704680. `CITATION.cff` has the data for a citation of the paper and of this release.

## Licence

The Lean code and the scripts have the Apache License 2.0 (`LICENSE`). The text has the Creative Commons Attribution 4.0 International licence (`LICENSE-TEXT.md`).
