# How to check this release

Lean proofs for the paper *Lower bounds for the numbers of simplicial and of projectively unique polytopes* by W. J. Cahill (December 2026). Release `counting-polytopes-v1.4`.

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
  Build completed successfully (18920 jobs).
  Build completed successfully (18269 jobs).
step axioms
  95 names, only the axioms propext, Classical.choice, Quot.sound
step compare: lake comparator --config comparator.json (log: .lake/check-compare.log)
  Lean default kernel accepts the solution
  Your solution is okay!
CHECK PASS: all
```

If a step fails, the script prints a line that starts with `FAIL:` and stops with an exit code that is not 0. The numbers of jobs can differ a little from one run to the next. The build log has a warning for each `sorry` in `Challenge.lean`; this is correct.

## 4. What was run on these files

| Command | Run on these files | Result |
|---|---|---|
| `lake build` of all five libraries from an empty build folder | yes, 31 December 2026, before the last changes of the documents; the Lean files are the same | exit code 0, 18930 jobs, 383 of 383 Lean files compiled, 1575 seconds with 12 threads |
| `bash check.sh` directly after that build | yes, 31 December 2026, before the last changes of the documents | `CHECK PASS: all`, 198 seconds |
| `bash check.sh files` | yes, 31 December 2026 | pass |
| `bash check.sh build` | yes, 31 December 2026 | pass, 18920 and 18269 jobs |
| `bash check.sh axioms` | yes, 31 December 2026 | pass, 95 names |
| `bash check.sh compare` | yes, 31 December 2026 | pass, the Lean kernel accepts |
| `lake build` | yes, 31 December 2026 | exit code 0, 18920 jobs |
| `#print axioms` for the 95 names | yes, 31 December 2026 | only the three axioms; a theorem with a planted `sorry` showed `sorryAx` |
| `lake comparator --config comparator.json` | yes, 31 December 2026 | exit code 0, the Lean kernel accepts |
| the same with the kernels con-ron and NanoDa added | yes, 31 December 2026, before the last changes of the documents | both accept, and the Lean kernel accepts |
| the comparison with a changed `Challenge.lean`, two changes | yes, 31 December 2026 | both refused, as they must be; an unchanged copy passed |

The machine was a rented Linux server. AI agents started the commands and wrote this page. `lake comparator` ran there through a small wrapper that changes some options of the sandbox program `bwrap`, because the server was itself a container. The build from an empty build folder used the compiled Mathlib that `lake exe cache get` gives; its five libraries are `Library`, `CountingPolytopes`, `AuditExtra`, `Challenge` and `Solution`. The four steps of `check.sh` were run again on the final files, and this run started from the files that the build had compiled.

## 5. File hashes

These are SHA-256 values. The value of a folder is the SHA-256 of the list that `sha256sum` prints for its files, sorted by name, without `*.olean` and `*.ilean`. For example, for `Library/`:

```bash
find Library -type f ! -name '*.olean' ! -name '*.ilean' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

The list has every file and folder of the release except this page.

```text
9ca1079da1eb805f0cdf26d0de3f2320e28e2d1cb2dfaf3afad0178aafbabc7b  .gitignore
b3752782ddab6c345abf92f279fdc961369520129942147033767d5729fb7b99  AuditExtra/
d1b630597b3bda7d463519caad2ec4ee476ec70129f84b8070aca12726eadf68  CITATION.cff
a3cfd555049eae65c07e03610bd031af107f517a96d52a4e86b5a02901618f1f  Challenge.lean
42ab1b970774e84c6fa852b04ed66abf59c537a4840dc66c33ee64619911ed2a  CountingPolytopes/
dc149098545d3c9aa61ff6662ea27f39f9d66f7dfc7f14ddf04a61829db38c00  LICENSE
ea00137eb291994afe8b1f4f23d0356a9f5361f82290704ebfb45863f8fbc661  Library/
74ff3c55596bf733a7ae523e5fb80eefbfabdfc0b44cd31acda8ac2aecc163b6  README.md
49a15daa6df64a85d3aedaa28f101397c639c8822173568bbf4399c1efd6f7b7  STATEMENT-MAP.tsv
266ebfa2a5bb9c2f6ad221c38241ca021623f84b12a5051e42b2ea58f149f7b4  Solution.lean
7f6746727879a5d904b37f7016ab34670a0cfff432a63dc3759a1ff36558d981  check.sh
41a102b78d1a83d8117d75e204337b11c9fffe0aa919d6698999ae28161c4a94  comparator.json
3a6d3e422f0e204967a4a81712c3b78477ca0c1c821ca75cf94467b00fe7017b  formalization.yaml
48d8f5fba882ea3137f18529b1f23ce9f13b5fcbbd89440893d62bf378001efb  lake-manifest.json
6ef4b43ae96e5a143ed5d90ebaf142e953b790b2f5b0df8d5a56e2b1e886909c  lakefile.toml
d581a24b57a4ae9e0b2132ca8ac7cc3ac336a9fc2751fe6b29414e2d434d54c4  lean-toolchain
```
