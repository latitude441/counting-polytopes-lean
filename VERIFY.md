# How to check this release

Lean proofs for the paper *Lower bounds for the numbers of simplicial and of projectively unique polytopes* by W. J. Cahill (January 2027). Release `counting-polytopes-v1.8`.

## 1. What is proved, and what is compared

Let `d ≥ 4` be fixed and `k = ⌊d/2⌋`. The compared theorems are:

- `PolytopeCounts.theorem_1_1` (Theorem 1.1, first bound): for each `ε > 0` and all large `N` there are at least `N^((d(k-1) - ε)N)` types of simplicial `d`-polytopes with exactly `N` vertices.
- `PolytopeCounts.theorem_1_1_precise` (Theorem 1.1, second bound): there is a constant `c`, which depends only on `d`, such that for all large `N` there are at least `exp(d(k-1) N log N - dk N log log N - cN)` of them.
- `PolytopeCounts.theorem_1_2` (Theorem 1.2): the first bound holds for projectively unique `d`-polytopes, no two of them combinatorially equivalent.
- `PolytopeCounts.theorem_7_3` (Theorem 7.3): the second bound holds for projectively unique `d`-polytopes.

`Challenge.lean` states these results from Mathlib definitions only, and each proof there is `sorry`. `Solution.lean` has the same 4 theorems with proofs. The program `lake comparator` checks that the statements agree, that the proofs use only the permitted axioms, and that the Lean kernel accepts them.

The other statements in the table of `README.md` have Lean proofs too, but `Challenge.lean` does not state them, and the comparison does not cover them. One of them, the count in Section 8 (`open_count`), has the bound for the number of facets as a hypothesis.

Lean cannot tell you whether a statement says what the paper says. For that, read `Challenge.lean`.

**Axioms.** The proofs use only the three standard axioms of Lean and Mathlib: `propext`, `Classical.choice` and `Quot.sound`. `sorryAx`, the sign of a missing proof, is not among them.

## 2. Commands

You need Linux, `git`, `bash` and [elan](https://github.com/leanprover/elan); the last step also needs `bwrap` (package `bubblewrap`). The versions of Lean and Mathlib are in `lean-toolchain` and `lake-manifest.json`. `LEAN_NUM_THREADS=4` in front of a command limits the number of threads and so the memory.

```bash
bash check.sh files      # hashes and form of the files; needs no Lean
lake exe cache get       # compiled Mathlib
bash check.sh build      # lake build, then lake build Challenge Solution
bash check.sh axioms     # the axioms of 95 names, among them all Lean names in the table of README.md
bash check.sh compare    # lake comparator --config comparator.json
```

`bash check.sh` alone does the four steps in this order.

## 3. Expected output

```text
step files: hashes of VERIFY.md, form of the files
  16 hashes agree
  383 Lean files: each is a module of at most 10000 lines, and sorry is only in Challenge.lean
  comparator.json: 4 theorems, three permitted axioms
step build: lake build (from an empty build folder this can take an hour; log: .lake/check-build.log)
  Build completed successfully (18929 jobs).
  Build completed successfully (18269 jobs).
step axioms
  95 names, only the axioms propext, Classical.choice, Quot.sound
step compare: lake comparator --config comparator.json (log: .lake/check-compare.log)
  Lean default kernel accepts the solution
  Your solution is okay!
CHECK PASS: all
```

If a step fails, the script prints a line that starts with `FAIL:` and stops with an exit code that is not 0. The numbers of jobs can differ a little from one run to the next. The build log has a warning for each `sorry` in `Challenge.lean`; this is correct.

## 4. What was run

All runs are of 1 January 2027, on the Lean files, the settings and the `check.sh` that section 5 lists. After them only texts changed: this page, `README.md`, `CITATION.cff`, `formalization.yaml`, `CountingPolytopes/WhatTheStatementsMean.md` and `CountingPolytopes/ShortPaper/CORRESPONDENCE.md` (the date of the paper, and the texts that are named below). Then `bash check.sh files` was run again.

| Command | Result |
|---|---|
| `lake build` from an empty build folder | exit code 0, 18929 jobs, 383 of 383 Lean files compiled, 2294 seconds with 10 threads, beside other builds |
| `bash check.sh`, on the same files and with the compiled files of that build | `CHECK PASS: all`, with the output of section 3 |
| `lake comparator` with the kernels con-ron and NanoDa (both of this Lean version) added to a copy of `comparator.json` | both accept (con-ron counts 51122 declarations), and the Lean kernel accepts |
| `lake comparator --config comparator.json` with a changed `Challenge.lean` (`N₀ < N` in place of `N₀ ≤ N` in Theorem 1.1) | refused, as it must be |

The build covers the libraries `Library`, `CountingPolytopes`, `AuditExtra`, `Challenge` and `Solution`. This release differs from `counting-polytopes-v1.7` only in texts: the release name in `README.md` and `CITATION.cff`, the sentences on who compared the formal statements with the printed text (the author compared those of the main theorems) in `README.md`, `formalization.yaml`, `CountingPolytopes/WhatTheStatementsMean.md` and `CountingPolytopes/ShortPaper/CORRESPONDENCE.md`, and this page. Its Lean files, settings and `check.sh` are those of `counting-polytopes-v1.7`, byte for byte.

`counting-polytopes-v1.7` differs from `counting-polytopes-v1.6` only in `README.md` and `CITATION.cff` (the release name), `formalization.yaml` (the words on projectively unique polytopes, and the relationship of one source) and this page. Its Lean files, settings and `check.sh` are those of `counting-polytopes-v1.6`, byte for byte. Those of `counting-polytopes-v1.6` are those of `counting-polytopes-v1.5`, byte for byte; only texts changed there: this page, `README.md`, `STATEMENT-MAP.tsv`, `CITATION.cff`, `formalization.yaml`, and in `CountingPolytopes/` the licence of the text and the two pages `CORRESPONDENCE.md`. Since the release `counting-polytopes-v1.4` no statement, definition or proof has changed: the Lean files differ in comments, in option lines that were deleted, and in `#print axioms` lines that were deleted.

The machine was a rented Linux server. AI agents started the commands and wrote this page. `lake comparator` ran there through a small wrapper that changes some options of the sandbox program `bwrap`, because the server was itself a container. The build used the compiled Mathlib that `lake exe cache get` gives.

## 5. File hashes

These are SHA-256 values. The value of a folder is the SHA-256 of the list that `sha256sum` prints for its files, sorted by name, without `*.olean` and `*.ilean`. For example, for `Library/`:

```bash
find Library -type f ! -name '*.olean' ! -name '*.ilean' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

The list has every file and folder of the release except this page.

```text
e057ff56bb7e4cb54ccb234ff1c3da9827f8e5f826a8007aaa101c6353fc3fd0  .gitignore
a95642f8d10c9ff7e13d1f315c5b880615adad2cd43cf96f843616c6d1197c2d  AuditExtra/
12301dab48dacc80b34dc62a013149049463576233b8c295c081885b4f0c7724  CITATION.cff
e597bc4fa483b837c8e2b100e2cc5bb2c6758d908cd98f5836f863522ed456a0  Challenge.lean
98462d593ef2b558b508bc7add01adfebd3097448cee20f1246338df43c1e2b0  CountingPolytopes/
dc149098545d3c9aa61ff6662ea27f39f9d66f7dfc7f14ddf04a61829db38c00  LICENSE
87f0b6a06996bf59c27b68203158882dcfc6ca8475cfeeb0fa78299de117de5d  Library/
0ec484dda6c062c430d8413cfb2607ed98d3649622edd8c46ff3266404203cf8  README.md
c0c01fba07b1c2a1829db5d06ea9a8a2084462fd88f1ebf9df1060dd8c982a65  STATEMENT-MAP.tsv
ec563e84b01cfe94560f4c8381094398250efdbb9dfc74889cc2fa006a5975ee  Solution.lean
7f6746727879a5d904b37f7016ab34670a0cfff432a63dc3759a1ff36558d981  check.sh
41a102b78d1a83d8117d75e204337b11c9fffe0aa919d6698999ae28161c4a94  comparator.json
2d0bdce7570a6e769b6af1dc41bcc292293e5c7b9bb1e7a4575485ec3d948ade  formalization.yaml
48d8f5fba882ea3137f18529b1f23ce9f13b5fcbbd89440893d62bf378001efb  lake-manifest.json
a7a758f80fcfbb6d8178b115eb0f402c5fe735e5a2808bf38544ac244b05f5c7  lakefile.toml
d581a24b57a4ae9e0b2132ca8ac7cc3ac336a9fc2751fe6b29414e2d434d54c4  lean-toolchain
```
