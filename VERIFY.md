# Verification guide: *Projective uniqueness and the number of convex polytopes*

This guide describes the release `counting-polytopes-v1.3` of 29 December 2026. Sections 4 and 5 have its fingerprints and the results of the checks. The table of measured memory and times in Section 5 is of the earlier release `counting-polytopes-v1.1`.

See [`CORRESPONDENCE.md`](CountingPolytopes/CORRESPONDENCE.md) for the comparison with the printed text.

What you must trust, and what you need not:

- **Read these.** The statement of a theorem and the definitions that it uses. Lean cannot tell you if they say what the paper says. For the main theorems all of this
  is in one file, `CountingPolytopes/Challenge.lean`, which imports Mathlib only. That file has Theorems 1.1 and 1.2. `AuditExtra/Challenge.lean` states the same two theorems a second time, with other definitions, and `AuditExtra/Solution.lean` proves them; you can read the form that you like better. The other entries of Section 1 use the same definitions under the names of `Library/`, and further definitions; Section 3 prints them.
- **You need not read the proofs.** Lean checks them. Section 5 has the commands, and an independent comparison of `Challenge.lean` with `Solution.lean`.

| Section | Content |
|---|---|
| 1 | The main theorems, Remark 1.3, display (1.2) and the results in Table 1.2 of the paper |
| 2 | The other statements of the paper: in the file [`VERIFY-OTHER.md`](VERIFY-OTHER.md) |
| 3 | The definitions used here, with further definitions in `VERIFY-OTHER.md` |
| 4 | Commit, toolchain and versions |
| 5 | How to repeat the check |
| 6 | What this does not show |

## 1. The main theorems

Each entry has the same eight parts: the informal statement, the Lean name, the exact Lean statement, the principal definitions in words, the axiom check, the hypotheses, the commit and the toolchain, and the commands. It also names the file with the hand proof.

### 1.1 Theorem 1.1

**1. Informal statement** (the printed text).

> Let $d\ge4$ and $\varepsilon>0$. For all sufficiently large $N$ there are at least
> \[
> N^{\,(d(\lfloor d/2\rfloor-1)-\varepsilon)\,N}
> \]
> projectively unique $d$-polytopes with exactly $N$ vertices, no two of them combinatorially equivalent.

**2. Lean theorem.** `CountingPolytopes.Solution.theorem_1_1`, in the file `CountingPolytopes/Solution.lean`. The same content with the definitions of `Library/`: `CountingPolytopes.thm_count` (`VERIFY-OTHER.md` uses these definitions).

**3. Exact Lean statement**, printed by Lean (with the option `pp.funBinderTypes`, which shows the types of bound variables, and for the longer names without the prefix of an open namespace; the commands of part 8 use the standard options, so they print the same statement in another layout):

```lean
theorem CountingPolytopes.Solution.theorem_1_1 : CountingPolytopes.Challenge.Theorem_1_1

def CountingPolytopes.Challenge.Theorem_1_1 : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    ∀ (ε : ℝ),
      0 < ε →
        ∃ (N₀ : ℕ),
          ∀ (N : ℕ),
            N₀ ≤ N →
              ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
                ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑K ∧
                  (∀ (t : Fin K), IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧
                    ∀ (s t : Fin K), s ≠ t → ¬CombEquiv (v s) (v t)
```

**4. The principal definitions, in words.** A polytope is given by the list of its vertices. `v : Fin N → Fin d → ℝ` is a list of `N` points of `ℝ^d`; `Fin N` holds the names `0, …, N - 1`, and `v i k` is the coordinate `k` of the point `i`.

- *Polytope* (`IsPolytope v`): the points span `ℝ^d` as an affine space, and no point is in the convex hull of the others. So the list is the list of the vertices of a `d`-dimensional polytope, each vertex once, and the polytope has exactly `N` vertices.
- *Face* (`IsFace v Z`): a set `Z` of names is a face if some affine function is `≥ 0` at all vertices and is `0` exactly at the vertices in `Z`. The empty set and the whole polytope are faces.
- *Isomorphism of the face lattices* (`IsCombIso v w σ`): the bijection `σ` of the vertices carries faces to faces, in both directions.
- *Projective map along `σ`* (`IsProjIso v w σ`): write the point `x` as the vector `(1, x)` of `ℝ × ℝ^d`. A linear bijection of this space carries `(1, v i)` to a positive multiple of `(1, w (σ i))`, for each `i`. The positive factors say that the projective map is defined on the whole polytope. Reflections are allowed.
- *Projectively unique* (`ProjectivelyUnique v`): for each polytope `w` in `ℝ^d` and each isomorphism `σ` of the face lattices from `v` to `w`, a projective map along `σ` exists. This is the definition of the paper: the projective map respects the names of the vertices.
- *Combinatorially equivalent* (`CombEquiv v w`): some bijection of the vertices is an isomorphism of the face lattices. The names of the vertices do not matter, so the theorem counts types without labels.
- `v : Fin K → Fin N → Fin d → ℝ` is a list of `K` polytopes with `N` vertices each. The statement says that `K` is at least the printed number, that each `v t` is a projectively unique polytope, and that `v s` and `v t` are not combinatorially equivalent for `s ≠ t`.
- `d / 2` between natural numbers is the quotient without remainder, `⌊d/2⌋`. The power is the power of real numbers.


The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`CountingPolytopes.Challenge.CombEquiv`](#def-countingpolytopes-challenge-combequiv): Combinatorial equivalence: the face lattices are isomorphic.
- [`CountingPolytopes.Challenge.ProjectivelyUnique`](#def-countingpolytopes-challenge-projectivelyunique): `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a polytope is induced by a projective map.
- [`CountingPolytopes.Challenge.IsPolytope`](#def-countingpolytopes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`CountingPolytopes.Challenge.IsCombIso`](#def-countingpolytopes-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`CountingPolytopes.Challenge.IsFace`](#def-countingpolytopes-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`CountingPolytopes.Challenge.IsProjIso`](#def-countingpolytopes-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.Solution.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d`
  - `0 < ε`

So the theorem assumes no published result. The conditions above are those of the printed statement.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Solution
#check @CountingPolytopes.Solution.theorem_1_1
#print CountingPolytopes.Challenge.Theorem_1_1
#print axioms CountingPolytopes.Solution.theorem_1_1
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the first comment of `Library/CapsAllDims/Main.lean` (theorem `PT4.Dim.count_dim`). `Solution.lean` applies the theorem of `Statements.lean`. The comments of the other files of `Library/CapsAllDims/` have the proofs of the steps.

### 1.2 Theorem 1.2

**1. Informal statement** (the printed text).

> Let $d\ge4$. For each $N\ge d+15$ there is a projectively unique $d$-polytope with exactly $N$ vertices. For $d=4$ this is each $N\ge19$.

**2. Lean theorem.** `CountingPolytopes.Solution.theorem_1_2` in `CountingPolytopes/Solution.lean` uses `CountingPolytopes.thm_every` in `Statements.lean`, which applies `CountingPolytopes.VertexNumbers.every_number` in `VertexNumbers.lean`.

**3. Lean statements.** They were read again on 29 December 2026; `CountingPolytopes/CORRESPONDENCE.md` records the verdicts.

```lean
theorem CountingPolytopes.Solution.theorem_1_2 : CountingPolytopes.Challenge.Theorem_1_2

def CountingPolytopes.Challenge.Theorem_1_2 : Prop :=
∀ (d : ℕ), 4 ≤ d → ∀ (N : ℕ), d + 15 ≤ N → ∃ (v : Fin N → Fin d → ℝ), IsPolytope v ∧ ProjectivelyUnique v

theorem CountingPolytopes.VertexNumbers.every_number (d : ℕ) (hd : 4 ≤ d) (N : ℕ) (hN : d + 15 ≤ N) :
    ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v
```

**4. The principal definitions, in words.** The words *polytope*, *face*, *isomorphism of the face lattices* and *projectively unique* are explained in Section 1.1. `v : Fin N → Fin d → ℝ` is a list of exactly `N` points.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`CountingPolytopes.Challenge.ProjectivelyUnique`](#def-countingpolytopes-challenge-projectivelyunique): `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a polytope is induced by a projective map.
- [`CountingPolytopes.Challenge.IsPolytope`](#def-countingpolytopes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`CountingPolytopes.Challenge.IsCombIso`](#def-countingpolytopes-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`CountingPolytopes.Challenge.IsProjIso`](#def-countingpolytopes-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`CountingPolytopes.Challenge.IsFace`](#def-countingpolytopes-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.

**5. Axioms.** `CountingPolytopes.VertexNumbers.every_number`, `CountingPolytopes.thm_every` and `CountingPolytopes.Solution.theorem_1_2` use only `propext`, `Classical.choice` and `Quot.sound` (`CountingPolytopes/AXIOMS.txt`, 29 December 2026).

**6. Hypotheses.**

- No cited theorem is assumed.
- Conditions of the statement itself:
  - `4 ≤ d`
  - `d + 15 ≤ N`

So the theorem assumes no published result. The conditions above are those of the printed statement.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3`. See Section 4 for the toolchain and the fingerprints.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Solution
#check @CountingPolytopes.VertexNumbers.every_number
#print axioms CountingPolytopes.VertexNumbers.every_number
#check @CountingPolytopes.thm_every
#print axioms CountingPolytopes.thm_every
#check @CountingPolytopes.Solution.theorem_1_2
#print CountingPolytopes.Challenge.Theorem_1_2
#print axioms CountingPolytopes.Solution.theorem_1_2
EOF
lake env lean .lake/look.lean
```

**Hand proof.** `Library/Nineteen/Main.lean` supplies the 19-vertex example and its pyramids. `Library/Twenty/EveryNumber.lean` combines the 20-vertex example with the 21- and 22-vertex tables and the hub family for every larger count. Each of the `d - 4` pyramids increases the dimension and the vertex count by one. See [the statements for 19 and 20 vertices](VERIFY-OTHER.md#vertex-numbers).

**Agreement with the print.** In dimension four, `4 + 15 = 19`. The same bound on `N` gives existence with exactly `N` facets by duality. For `4 ≤ d ≤ 7`, display (7.2) leaves 21 pairs undecided. See [the facet version](VERIFY-OTHER.md#facet-version) and [the full list](VERIFY-OTHER.md#open-pairs).

### 1.3 Remark 1.3

**1. Informal statement** (our words). Let `d ≥ 76`. Then for each `N ≥ d + 1` there is a projectively unique `d`-polytope with exactly `N` vertices.

**2. Lean theorem.** `CountingPolytopes.AllVertexNumbers.remark_1_3`, in the file `CountingPolytopes/AllVertexNumbers.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.AllVertexNumbers.remark_1_3 (d : ℕ) (hd : 76 ≤ d) (N : ℕ) (hN : d + 1 ≤ N) :
  ∃ (v : Fin N → Fin d → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

**4. The principal definitions, in words.** The words *polytope*, *face* and *projectively unique* are explained in Section 1.1. The names here are those of `Library/` (`PU6.IsPolytope` and so on); their text is the text in `Challenge.lean`, word for word up to the names.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique): A polytope is projectively unique when the projective transformations act transitively on its realizations with labelled vertices: for each polytope `w` and each isomorphism `σ` of the face lattices, a projective transformation carries `v i` to `w (σ i)` for all `i`.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`PU6.IsCombIso`](#def-pu6-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.
- [`PU6.IsProjIso`](#def-pu6-isprojiso): A projective transformation carries each vertex `v i` to the vertex `w (σ i)`: an invertible linear map of `ℝ × ℝ^d` carries the homogenized vertex `(1, v i)` to a positive multiple of the homogenized vertex `(1, w (σ i))`, for each `i`.
- [`PU6.IsFace`](#def-pu6-isface): `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.AllVertexNumbers.remark_1_3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `76 ≤ d` (named `hd`)
  - `d + 1 ≤ N` (named `hN`)

So the theorem assumes no published result. The conditions above are those of the printed statement.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.AllVertexNumbers
#check @CountingPolytopes.AllVertexNumbers.remark_1_3
#print axioms CountingPolytopes.AllVertexNumbers.remark_1_3
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/AllVertexNumbers.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** The Lean proof is not the printed one. The paper derives the remark from published constructions; the Lean proof uses Theorem 1.2 and pyramids over prisms over simplices, and no published theorem. `CountingPolytopes.AllVertexNumbers.all_vertex_numbers` (`VERIFY-OTHER.md`) is the same statement for each `d ≥ 16`. This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.4 Display (1.2)

**1. Informal statement** (our words). Let `u(d, N)` be the number of types of projectively unique `d`-polytopes with `N` vertices. For each `d ≥ 4`, each `ε > 0` and all large `N` we have `N^((d(⌊d/2⌋ - 1) - ε)N) ≤ u(d, N) ≤ N^((d² - 1 + ε)N)`.

**2. Lean theorem.** `CountingPolytopes.TypeBounds.display_1_2_printed`, in the file `CountingPolytopes/Remarks/Display12.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.TypeBounds.display_1_2_printed (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑(UniquePolytopes.Remark13.uniqueNumber N d) ∧
          ↑(UniquePolytopes.Remark13.uniqueNumber N d) ≤ ↑N ^ ((↑d ^ 2 - 1 + ε) * ↑N)
```

**4. The principal definitions, in words.** The words *polytope*, *face*, *combinatorially equivalent* and *projectively unique* are explained in Section 1.1. The names here are those of `Library/` (`PU6.IsPolytope` and so on); their text is the text in `Challenge.lean`, word for word up to the names. `uniqueNumber N d` is `u(d, N)`: take all lists of `N` points of `ℝ^d` that are the vertices of a polytope, put combinatorially equivalent ones in one class, and count the classes that have a projectively unique member. `labelledNumber N d` is the number of the labelled types, that is, of the different systems of faces.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`UniquePolytopes.Remark13.uniqueNumber`](#def-uniquepolytopes-remark13-uniquenumber): The number of the types without labels of the projectively unique polytopes.
- [`UniquePolytopes.Remark13.Types`](#def-uniquepolytopes-remark13-types): The types without labels of the `d`-polytopes with `N` vertices.
- [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique): A polytope is projectively unique when the projective transformations act transitively on its realizations with labelled vertices: for each polytope `w` and each isomorphism `σ` of the face lattices, a projective transformation carries `v i` to `w (σ i)` for all `i`.
- [`UniquePolytopes.Remark13.Pol`](#def-uniquepolytopes-remark13-pol): The labelled `d`-polytopes with `N` vertices: the vertices are named by `0, .., N - 1`.
- [`UniquePolytopes.Remark13.typeSetoid`](#def-uniquepolytopes-remark13-typesetoid): Two polytopes have the same type if their face lattices are isomorphic.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`PU6.IsCombIso`](#def-pu6-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.
- [`PU6.IsProjIso`](#def-pu6-isprojiso): A projective transformation carries each vertex `v i` to the vertex `w (σ i)`: an invertible linear map of `ℝ × ℝ^d` carries the homogenized vertex `(1, v i)` to a positive multiple of the homogenized vertex `(1, w (σ i))`, for each `i`.
- [`PU6.IsFace`](#def-pu6-isface): `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.
- [`PU6.CombEquiv`](#def-pu6-combequiv): Combinatorial equivalence.
- [`UniquePolytopes.Remark13.labelledNumber`](#def-uniquepolytopes-remark13-labellednumber): The number of the labelled types.
- [`UniquePolytopes.Remark13.Labelled`](#def-uniquepolytopes-remark13-labelled): The labelled types: a labelled type is the family of the vertex sets of the faces.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.TypeBounds.display_1_2_printed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)

The paper cites a theorem of Alon for the right inequality: N. Alon, The number of polytopes, configurations and real matroids, Mathematika 33 (1986), Theorem 5.1. Lean does not assume it: `SignPatterns.alon` (`Library/SignPatterns/AlonBound.lean`) proves it in the form of the citation.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Remarks.Display12
#check @CountingPolytopes.TypeBounds.display_1_2_printed
#print axioms CountingPolytopes.TypeBounds.display_1_2_printed
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/Remarks/Display12.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.5 Theorem 4.1, even d

**1. Informal statement** (the printed text). This Lean theorem is the case of even `d`.

> Let $w_1,\dots,w_M$ be admissible vectors. Then $\mathcal P(w_1,\dots,w_M)$ is projectively unique.

**2. Lean theorem.** `CountingPolytopes.thm_rigid_even`, in the file `CountingPolytopes/Statements.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.thm_rigid_even {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit 3) (hm : 1 ≤ m)
  (w : κ → PT4.Dim.Sp (m + 1)) (hw : PT4.Dim.AdmE n w) : PU6.HPoly (PT4.Dim.gd n w) ∧ PU6.HPU (PT4.Dim.gd n w)
```

**4. The principal definitions, in words.** `k` is `m + 1`, and `Sp k` is the space `(ℝ²)^k × ℝ` of the paper for `d = 2k`; for `d = 2k + 1` the space is `Sp k × ℝ`. `gd n w` (even `d`) and `go n w` (odd `d`) are the listed vectors: the vertices of the polygons, for odd `d` the two apexes, the pair caps, and the vectors `w`. `AdmE n w` and `AdmO n w` are the conditions of Definition 3.2 (admissible vectors) in these coordinates. `HPoly x`: the vectors `x i` span the space, one linear form is positive at all of them, and each of them is on an exposed ray of its own, so they are the vertices of a polytope in vector form. `HPU x`: projective uniqueness in vector form; each other family with the same faces comes from `x` by a linear bijection and positive factors.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`PT4.Dim.AdmE`](#def-pt4-dim-adme): The conditions of Definition 3.2 on the general caps `w` for even `d`, that is, (i) and (ii), in the form that the proofs use; `CountingPolytopes/AdmissibleCaps.lean` joins it to the printed form.
- [`PT4.Dim.Sp`](#def-pt4-dim-sp): Homogeneous coordinates of R^(2k): k planes and the height.
- [`PT4.Dim.gd`](#def-pt4-dim-gd): The vectors with the labels `Vd`: the forced vectors and the general caps `w`.
- [`PT4.Dim.Vd`](#def-pt4-dim-vd): The labels of all vertices in an even dimension: the forced vectors and the general caps.
- [`PU6.HPU`](#def-pu6-hpu): Homogeneous projective uniqueness (strong form: only one direction of the face correspondence is used).
- [`PU6.HPoly`](#def-pu6-hpoly): Homogeneous polytopes: the vectors span, lie in an open half-space, and each of them is an exposed ray.
- [`PT4.Dim.Vl`](#def-pt4-dim-vl): The cell `t` is valid in an even dimension: it is in no hole of a pair cap, and its form is `≥ 0` at each general cap.
- [`PT4.Dim.Ce`](#def-pt4-dim-ce): Cells of the free sum of k regular n-gons.
- [`PT4.Dim.Fr`](#def-pt4-dim-fr): The free region: all classes t_0 - 3 t_l are in 52, .., n - 5.
- [`PT4.Dim.TT`](#def-pt4-dim-tt): The form of a cell: h - sum of d(t_l th) . y_l.
- [`PT4.Dim.FVd`](#def-pt4-dim-fvd): The cell is in no hole of a pair cap.
- [`PT4.Cap.FV`](#def-pt4-cap-fv): The cell is in no hole of a forced cap.
- [`PT4.Cap.fce`](#def-pt4-cap-fce): The centre of a forced cap (family, row).
- [`PT4.Cap.InHole`](#def-pt4-cap-inhole): The cell s is in the hole of the cap of kind k with centre c.
- [`PT4.Cap.Cl`](#def-pt4-cap-cl): The cells: pairs of residues modulo `n`.
- [`PT4.Cap.fam`](#def-pt4-cap-fam): The eight forced families: kind and class.
- [`PT4.Cap.Kind`](#def-pt4-cap-kind): The kinds of caps in the coordinates of one pair of polygons: `D`, `D'`, `X`, `X'`, and `O`, whose hole is one cell.
- [`PT4.Cap.shift`](#def-pt4-cap-shift): The cell `c`, moved by a pair of integers.
- [`PT4.Cap.Kind.hole`](#def-pt4-cap-kind-hole): The hole of a cap of each kind: the cells whose form is negative at the cap, as differences to its centre.
- [`PT4.Dim.dt`](#def-pt4-dim-dt): The linear form d(t th) . y of one plane.
- [`PT4.Cap.ang`](#def-pt4-cap-ang): The angle of a residue.
- [`PT4.Cap.th`](#def-pt4-cap-th): The angle `θ = 2π/n`.
- [`PT4.Dim.bs`](#def-pt4-dim-bs): The forced vectors.
- [`PT4.Dim.Bs`](#def-pt4-dim-bs-2): Labels of the forced vectors: polygon vertices (l, j) and pair caps (l, (family, row)).
- [`PT4.Dim.pv`](#def-pt4-dim-pv): The vertex j of the polygon l.
- [`PT4.Cap.cap`](#def-pt4-cap-cap): The vertex of a cap.
- [`PT4.Dim.emb`](#def-pt4-dim-emb): The 4-space of the pair (0, l.succ).
- [`PT4.Cap.E5`](#def-pt4-cap-e5): The space `ℝ^5`, as the functions on five indices.
- [`PT4.Cap.VC`](#def-pt4-cap-vc): The vector of the first polygon plane with the direction `ang i` and the last coordinate `cos θ`.
- [`PT4.Cap.VE`](#def-pt4-cap-ve): The vertex `i` of the first regular `n`-gon, as a vector of `ℝ^5`.
- [`PT4.Cap.UC`](#def-pt4-cap-uc): The vector of the second polygon plane with the direction `ang j` and the last coordinate `cos θ`.
- [`PT4.Cap.UE`](#def-pt4-cap-ue): The vertex `j` of the second regular `n`-gon, as a vector of `ℝ^5`.
- [`PT4.Cap.q`](#def-pt4-cap-q): The number `cos θ - cos 2θ`, a coefficient of the caps.
- [`PT4.Cap.ctr`](#def-pt4-cap-ctr): The common centre.
- [`PT4.Cap.p`](#def-pt4-cap-p): The number `1 - cos θ`, a coefficient of the caps.
- [`PT4.Cap.Q`](#def-pt4-cap-q-2): The number `cos(θ/2) - cos(3θ/2)`, a coefficient of the caps.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.thm_rigid_even' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `55 ≤ n` (named `hn`)
  - `IsUnit 3` (named `h3`). Here `3` is an element of `ZMod n`, so the condition says that 3 does not divide `n`. Lean prints it without its type.
  - `1 ≤ m` (named `hm`)
  - `PT4.Dim.AdmE n w` (named `hw`)

So the theorem assumes no published result. The conditions above are those of the printed statement.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Statements
#check @CountingPolytopes.thm_rigid_even
#print axioms CountingPolytopes.thm_rigid_even
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/ShortProofs/Rigidity.lean`. This is the second proof (`Short.Cap.rigid_even_short`), along the printed one. The first proof is in `Library/CapsAllDims/Even.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** The statement also contains Proposition 3.5 for even `d`: the listed vectors are the vertices of a polytope. The assumption that 3 does not divide `n` is written as: `3` is a unit modulo `n`. This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.6 Theorem 4.1, odd d

**1. Informal statement** (the printed text). This Lean theorem is the case of odd `d`.

> Let $w_1,\dots,w_M$ be admissible vectors. Then $\mathcal P(w_1,\dots,w_M)$ is projectively unique.

**2. Lean theorem.** `CountingPolytopes.thm_rigid_odd`, in the file `CountingPolytopes/Statements.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.thm_rigid_odd {n m : ℕ} [NeZero n] {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit 3) (hm : 1 ≤ m)
  (w : κ → PT4.Dim.Sp (m + 1) × ℝ) (hw : PT4.Dim.AdmO n w) : PU6.HPoly (PT4.Dim.go n w) ∧ PU6.HPU (PT4.Dim.go n w)
```

**4. The principal definitions, in words.** `k` is `m + 1`, and `Sp k` is the space `(ℝ²)^k × ℝ` of the paper for `d = 2k`; for `d = 2k + 1` the space is `Sp k × ℝ`. `gd n w` (even `d`) and `go n w` (odd `d`) are the listed vectors: the vertices of the polygons, for odd `d` the two apexes, the pair caps, and the vectors `w`. `AdmE n w` and `AdmO n w` are the conditions of Definition 3.2 (admissible vectors) in these coordinates. `HPoly x`: the vectors `x i` span the space, one linear form is positive at all of them, and each of them is on an exposed ray of its own, so they are the vertices of a polytope in vector form. `HPU x`: projective uniqueness in vector form; each other family with the same faces comes from `x` by a linear bijection and positive factors.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`PT4.Dim.Sp`](#def-pt4-dim-sp): Homogeneous coordinates of R^(2k): k planes and the height.
- [`PT4.Dim.Vo`](#def-pt4-dim-vo): The labels of all vertices in an odd dimension: the two apexes, the forced vectors and the general caps.
- [`PT4.Dim.go`](#def-pt4-dim-go): The vectors with the labels `Vo`: the two apexes, the forced vectors with 0 in the added coordinate, and the general caps `w`.
- [`PU6.HPU`](#def-pu6-hpu): Homogeneous projective uniqueness (strong form: only one direction of the face correspondence is used).
- [`PT4.Dim.AdmO`](#def-pt4-dim-admo): The conditions of Definition 3.2 on the general caps `w` for odd `d`, that is, (i) to (iii), in the form that the proofs use; `CountingPolytopes/AdmissibleCaps.lean` joins it to the printed form.
- [`PU6.HPoly`](#def-pu6-hpoly): Homogeneous polytopes: the vectors span, lie in an open half-space, and each of them is an exposed ray.
- [`PT4.Dim.Bs`](#def-pt4-dim-bs-2): Labels of the forced vectors: polygon vertices (l, j) and pair caps (l, (family, row)).
- [`PT4.Dim.ap`](#def-pt4-dim-ap): The two apexes.
- [`PT4.Dim.bs`](#def-pt4-dim-bs): The forced vectors.
- [`PT4.Dim.ctrS`](#def-pt4-dim-ctrs): The common centre.
- [`PT4.Cap.fce`](#def-pt4-cap-fce): The centre of a forced cap (family, row).
- [`PT4.Dim.pv`](#def-pt4-dim-pv): The vertex j of the polygon l.
- [`PT4.Cap.fam`](#def-pt4-cap-fam): The eight forced families: kind and class.
- [`PT4.Cap.cap`](#def-pt4-cap-cap): The vertex of a cap.
- [`PT4.Cap.Kind`](#def-pt4-cap-kind): The kinds of caps in the coordinates of one pair of polygons: `D`, `D'`, `X`, `X'`, and `O`, whose hole is one cell.
- [`PT4.Dim.emb`](#def-pt4-dim-emb): The 4-space of the pair (0, l.succ).
- [`PT4.Cap.E5`](#def-pt4-cap-e5): The space `ℝ^5`, as the functions on five indices.
- [`PT4.Cap.Cl`](#def-pt4-cap-cl): The cells: pairs of residues modulo `n`.
- [`PT4.Cap.th`](#def-pt4-cap-th): The angle `θ = 2π/n`.
- [`PT4.Cap.ang`](#def-pt4-cap-ang): The angle of a residue.
- [`PT4.Cap.VC`](#def-pt4-cap-vc): The vector of the first polygon plane with the direction `ang i` and the last coordinate `cos θ`.
- [`PT4.Cap.VE`](#def-pt4-cap-ve): The vertex `i` of the first regular `n`-gon, as a vector of `ℝ^5`.
- [`PT4.Cap.UC`](#def-pt4-cap-uc): The vector of the second polygon plane with the direction `ang j` and the last coordinate `cos θ`.
- [`PT4.Cap.UE`](#def-pt4-cap-ue): The vertex `j` of the second regular `n`-gon, as a vector of `ℝ^5`.
- [`PT4.Cap.q`](#def-pt4-cap-q): The number `cos θ - cos 2θ`, a coefficient of the caps.
- [`PT4.Cap.ctr`](#def-pt4-cap-ctr): The common centre.
- [`PT4.Cap.p`](#def-pt4-cap-p): The number `1 - cos θ`, a coefficient of the caps.
- [`PT4.Cap.Q`](#def-pt4-cap-q-2): The number `cos(θ/2) - cos(3θ/2)`, a coefficient of the caps.
- [`PT4.Dim.Lk`](#def-pt4-dim-lk): A linking cap: on the valid cells of each sign it is determined by its level set.
- [`PT4.Dim.Vlo`](#def-pt4-dim-vlo): The cell with a sign is valid in an odd dimension: the cell is in no hole of a pair cap, and its form is `≥ 0` at each general cap.
- [`PT4.Dim.TO`](#def-pt4-dim-to): The form of a cell with a sign: `false` is +, `true` is -.
- [`PT4.Dim.Ce`](#def-pt4-dim-ce): Cells of the free sum of k regular n-gons.
- [`PT4.Dim.Fr`](#def-pt4-dim-fr): The free region: all classes t_0 - 3 t_l are in 52, .., n - 5.
- [`PT4.Dim.TT`](#def-pt4-dim-tt): The form of a cell: h - sum of d(t_l th) . y_l.
- [`PT4.Dim.dt`](#def-pt4-dim-dt): The linear form d(t th) . y of one plane.
- [`PT4.Dim.FVd`](#def-pt4-dim-fvd): The cell is in no hole of a pair cap.
- [`PT4.Cap.FV`](#def-pt4-cap-fv): The cell is in no hole of a forced cap.
- [`PT4.Cap.InHole`](#def-pt4-cap-inhole): The cell s is in the hole of the cap of kind k with centre c.
- [`PT4.Cap.shift`](#def-pt4-cap-shift): The cell `c`, moved by a pair of integers.
- [`PT4.Cap.Kind.hole`](#def-pt4-cap-kind-hole): The hole of a cap of each kind: the cells whose form is negative at the cap, as differences to its centre.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.thm_rigid_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)
  - `55 ≤ n` (named `hn`)
  - `IsUnit 3` (named `h3`). Here `3` is an element of `ZMod n`, so the condition says that 3 does not divide `n`. Lean prints it without its type.
  - `1 ≤ m` (named `hm`)
  - `PT4.Dim.AdmO n w` (named `hw`)

So the theorem assumes no published result. The conditions above are those of the printed statement.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Statements
#check @CountingPolytopes.thm_rigid_odd
#print axioms CountingPolytopes.thm_rigid_odd
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/ShortProofs/Rigidity.lean`. This is the second proof (`Short.Cap.rigid_odd_short`), along the printed one. The first proof is in `Library/CapsAllDims/Odd.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** The statement also contains Proposition 3.5 for odd `d`. This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.7 Proposition 5.6 (a)

**1. Informal statement** (the printed text). This Lean theorem is part (a).

> (a) Each combinatorial type of $d$-polytopes with $N$ vertices has at least $N!/N^d$ labelled types.
>
> (b) Let $d\ge4$ and $\varepsilon>0$. For all sufficiently large $N$ there are at least
> \[
> N^{(d(\lfloor d/2\rfloor-1)+1-\varepsilon)N}
> \]
> labelled types of projectively unique $d$-polytopes with $N$ vertices.
>
> (c) Let $d\ge1$ and $\varepsilon>0$. For all sufficiently large $N$ there are at most $N^{(d^2-1+\varepsilon)N}$ combinatorial types of $d$-polytopes with $N$ vertices.

**2. Lean theorem.** `CountingPolytopes.Labelled.labelled_of_type`, in the file `CountingPolytopes/Remarks/LabelledTypes.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.Labelled.labelled_of_type {N d : ℕ} {v : Fin N → Fin d → ℝ} (hv : PU6.IsPolytope v) :
  ↑N.factorial / ↑N ^ d ≤
    ↑(Nat.card (CountingPolytopes.Labelled.LabelledTypes d N fun (w : Fin N → Fin d → ℝ) ↦ PU6.CombEquiv v w))
```

**4. The principal definitions, in words.** The words *polytope*, *face*, *combinatorially equivalent* and *projectively unique* are explained in Section 1.1. The names here are those of `Library/` (`PU6.IsPolytope` and so on); their text is the text in `Challenge.lean`, word for word up to the names. `LabelledTypes d N P` is the set of the labelled types of the `d`-polytopes with `N` vertices and the property `P`: two polytopes have the same labelled type if the same sets of names are faces. `Types d N P` is the set of the classes for combinatorial equivalence. Both sets are finite, and Lean proves this; `Nat.card` is the number of the elements.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`PU6.CombEquiv`](#def-pu6-combequiv): Combinatorial equivalence.
- [`CountingPolytopes.Labelled.LabelledTypes`](#def-countingpolytopes-labelled-labelledtypes): The labelled types of the `d`-polytopes with the vertex labels `0, …, N-1` and the property `P`.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`PU6.IsCombIso`](#def-pu6-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.
- [`PU6.IsFace`](#def-pu6-isface): `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.
- [`CountingPolytopes.Labelled.faces`](#def-countingpolytopes-labelled-faces): The labelled type of a polytope with the vertices `v 0, …, v (N-1)`: the set of the vertex sets of its faces.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.Labelled.labelled_of_type' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope v` (named `hv`)

So the theorem assumes no published result. The conditions above are those of the printed statement.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Remarks.LabelledTypes
#check @CountingPolytopes.Labelled.labelled_of_type
#print axioms CountingPolytopes.Labelled.labelled_of_type
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/Remarks/LabelledTypes.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** A type is given by one of its polytopes `v`, and its labelled types are those of the polytopes that are combinatorially equivalent to `v`. This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.8 Proposition 5.6 (b)

**1. Informal statement** (the printed text). This Lean theorem is part (b).

> (a) Each combinatorial type of $d$-polytopes with $N$ vertices has at least $N!/N^d$ labelled types.
>
> (b) Let $d\ge4$ and $\varepsilon>0$. For all sufficiently large $N$ there are at least
> \[
> N^{(d(\lfloor d/2\rfloor-1)+1-\varepsilon)N}
> \]
> labelled types of projectively unique $d$-polytopes with $N$ vertices.
>
> (c) Let $d\ge1$ and $\varepsilon>0$. For all sufficiently large $N$ there are at most $N^{(d^2-1+\varepsilon)N}$ combinatorial types of $d$-polytopes with $N$ vertices.

**2. Lean theorem.** `CountingPolytopes.Labelled.labelled_lower`, in the file `CountingPolytopes/Remarks/LabelledTypes.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.Labelled.labelled_lower (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ↑N ^ ((↑d * (↑(d / 2) - 1) + 1 - ε) * ↑N) ≤
          ↑(Nat.card (CountingPolytopes.Labelled.LabelledTypes d N PU6.ProjectivelyUnique))
```

**4. The principal definitions, in words.** The words *polytope*, *face*, *combinatorially equivalent* and *projectively unique* are explained in Section 1.1. The names here are those of `Library/` (`PU6.IsPolytope` and so on); their text is the text in `Challenge.lean`, word for word up to the names. `LabelledTypes d N P` is the set of the labelled types of the `d`-polytopes with `N` vertices and the property `P`: two polytopes have the same labelled type if the same sets of names are faces. `Types d N P` is the set of the classes for combinatorial equivalence. Both sets are finite, and Lean proves this; `Nat.card` is the number of the elements.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique): A polytope is projectively unique when the projective transformations act transitively on its realizations with labelled vertices: for each polytope `w` and each isomorphism `σ` of the face lattices, a projective transformation carries `v i` to `w (σ i)` for all `i`.
- [`CountingPolytopes.Labelled.LabelledTypes`](#def-countingpolytopes-labelled-labelledtypes): The labelled types of the `d`-polytopes with the vertex labels `0, …, N-1` and the property `P`.
- [`PU6.IsCombIso`](#def-pu6-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.
- [`PU6.IsProjIso`](#def-pu6-isprojiso): A projective transformation carries each vertex `v i` to the vertex `w (σ i)`: an invertible linear map of `ℝ × ℝ^d` carries the homogenized vertex `(1, v i)` to a positive multiple of the homogenized vertex `(1, w (σ i))`, for each `i`.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`PU6.IsFace`](#def-pu6-isface): `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.
- [`CountingPolytopes.Labelled.faces`](#def-countingpolytopes-labelled-faces): The labelled type of a polytope with the vertices `v 0, …, v (N-1)`: the set of the vertex sets of its faces.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.Labelled.labelled_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)

So the theorem assumes no published result. The conditions above are those of the printed statement.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Remarks.LabelledTypes
#check @CountingPolytopes.Labelled.labelled_lower
#print axioms CountingPolytopes.Labelled.labelled_lower
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/Remarks/LabelledTypes.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.9 Proposition 5.6 (c)

**1. Informal statement** (the printed text). This Lean theorem is part (c).

> (a) Each combinatorial type of $d$-polytopes with $N$ vertices has at least $N!/N^d$ labelled types.
>
> (b) Let $d\ge4$ and $\varepsilon>0$. For all sufficiently large $N$ there are at least
> \[
> N^{(d(\lfloor d/2\rfloor-1)+1-\varepsilon)N}
> \]
> labelled types of projectively unique $d$-polytopes with $N$ vertices.
>
> (c) Let $d\ge1$ and $\varepsilon>0$. For all sufficiently large $N$ there are at most $N^{(d^2-1+\varepsilon)N}$ combinatorial types of $d$-polytopes with $N$ vertices.

**2. Lean theorem.** `CountingPolytopes.Labelled.types_upper`, in the file `CountingPolytopes/Remarks/LabelledTypes.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.Labelled.types_upper (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ↑(Nat.card (CountingPolytopes.Labelled.Types d N fun (x : Fin N → Fin d → ℝ) ↦ True)) ≤
          ↑N ^ ((↑d ^ 2 - 1 + ε) * ↑N)
```

**4. The principal definitions, in words.** The words *polytope*, *face*, *combinatorially equivalent* and *projectively unique* are explained in Section 1.1. The names here are those of `Library/` (`PU6.IsPolytope` and so on); their text is the text in `Challenge.lean`, word for word up to the names. `LabelledTypes d N P` is the set of the labelled types of the `d`-polytopes with `N` vertices and the property `P`: two polytopes have the same labelled type if the same sets of names are faces. `Types d N P` is the set of the classes for combinatorial equivalence. Both sets are finite, and Lean proves this; `Nat.card` is the number of the elements.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`CountingPolytopes.Labelled.LabelledTypes`](#def-countingpolytopes-labelled-labelledtypes): The labelled types of the `d`-polytopes with the vertex labels `0, …, N-1` and the property `P`.
- [`CountingPolytopes.Labelled.Types`](#def-countingpolytopes-labelled-types): The combinatorial types of the `d`-polytopes with `N` vertices and the property `P`.
- [`CountingPolytopes.Labelled.faces`](#def-countingpolytopes-labelled-faces): The labelled type of a polytope with the vertices `v 0, …, v (N-1)`: the set of the vertex sets of its faces.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`PU6.IsFace`](#def-pu6-isface): `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.
- [`CountingPolytopes.Labelled.typeSetoid`](#def-countingpolytopes-labelled-typesetoid): Combinatorial equivalence of `d`-polytopes with `N` vertices and the property `P`.
- [`PU6.CombEquiv`](#def-pu6-combequiv): Combinatorial equivalence.
- [`PU6.IsCombIso`](#def-pu6-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.Labelled.types_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)

The printed proof uses the theorem of Alon (Mathematika 33 (1986), Theorem 5.1). Lean does not assume it: `CountingPolytopes.Labelled.alon_bound` is this bound for each `d ≥ 1`, with a proof in `Library/SignPatterns/`.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Remarks.LabelledTypes
#check @CountingPolytopes.Labelled.types_upper
#print axioms CountingPolytopes.Labelled.types_upper
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/Remarks/LabelledTypes.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.10 Theorem 5.7

**1. Informal statement** (the printed text).

> Let $d\ge4$ and $\varepsilon>0$. There is a number $c>0$ with the following property. For all sufficiently large $N$ there is a prime number $n\ge cN$ such that at least $N^{(d(\lfloor d/2\rfloor-1)-\varepsilon)N}$ combinatorial types of projectively unique $d$-polytopes with exactly $N$ vertices satisfy:
>
> (a) the least field of the type is $\mathbb Q\bigl(\cos\frac{2\pi}n\bigr)$, and this field has degree $\frac{n-1}2$ over $\mathbb Q$;
>
> (b) no polytope of the type has all its vertices on a sphere.

**2. Lean theorem.** `CountingPolytopes.OneLeast.count_one_field`, in the file `CountingPolytopes/Remarks/OneLeastField.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.OneLeast.count_one_field (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (c : ℝ),
    0 < c ∧
      ∃ (N0 : ℕ),
        ∀ (N : ℕ),
          N0 ≤ N →
            ∃ (n : ℕ),
              Nat.Prime n ∧
                c * ↑N ≤ ↑n ∧
                  2 * Module.finrank ℚ ↥ℚ⟮Real.cos (2 * Real.pi / ↑n)⟯ + 1 = n ∧
                    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
                      ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑K ∧
                        (∀ (t : Fin K), PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧
                          (∀ (t t' : Fin K), t ≠ t' → ¬PU6.CombEquiv (v t) (v t')) ∧
                            ∀ (t : Fin K),
                              CountingPolytopes.HubField.IsLeastField (v t) ℚ⟮Real.cos (2 * Real.pi / ↑n)⟯ ∧
                                ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ),
                                  PU6.IsPolytope w →
                                    PU6.CombEquiv (v t) w →
                                      ∀ (z : Fin d → ℝ) (R : ℝ), ¬∀ (i : κ), ∑ j : Fin d, (w i j - z j) ^ 2 = R
```

**4. The principal definitions, in words.** The words *polytope*, *face*, *combinatorially equivalent* and *projectively unique* are explained in Section 1.1. The names here are those of `Library/` (`PU6.IsPolytope` and so on); their text is the text in `Challenge.lean`, word for word up to the names. `v : Fin K → Fin N → Fin d → ℝ` is a list of `K` polytopes with `N` vertices each, no two of them combinatorially equivalent, and `K` is at least the printed number. `d / 2` between natural numbers is `⌊d/2⌋`. `IsLeastField v K`: `K` is the least field of `v`. The least field is written out as in Section 2 of the paper: for each subfield `L` of `ℝ`, some polytope of the same combinatorial type has all vertex coordinates in `L` if and only if `L` contains the field. The degree `f` of the field is stated as `2 f + 1 = n`. The last clause is (b): no polytope of the type has all its vertices on a sphere with some centre `z`; `R` is the square of the radius.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`PU6.CombEquiv`](#def-pu6-combequiv): Combinatorial equivalence.
- [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique): A polytope is projectively unique when the projective transformations act transitively on its realizations with labelled vertices: for each polytope `w` and each isomorphism `σ` of the face lattices, a projective transformation carries `v i` to `w (σ i)` for all `i`.
- [`CountingPolytopes.HubField.IsLeastField`](#def-countingpolytopes-hubfield-isleastfield): `K` is the least field of the type of `v`: for each subfield `L` of `ℝ`, some polytope that is combinatorially equivalent to `v` has all vertex coordinates in `L` if and only if `K ⊆ L`.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`PU6.IsCombIso`](#def-pu6-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.
- [`PU6.IsFace`](#def-pu6-isface): `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.
- [`PU6.IsProjIso`](#def-pu6-isprojiso): A projective transformation carries each vertex `v i` to the vertex `w (σ i)`: an invertible linear map of `ℝ × ℝ^d` carries the homogenized vertex `(1, v i)` to a positive multiple of the homogenized vertex `(1, w (σ i))`, for each `i`.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.OneLeast.count_one_field' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)

So the theorem assumes no published result. The conditions above are those of the printed statement.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Remarks.OneLeastField
#check @CountingPolytopes.OneLeast.count_one_field
#print axioms CountingPolytopes.OneLeast.count_one_field
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/Remarks/OneLeastField.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.11 Proposition 5.8

**1. Informal statement** (the printed text).

> Let $d\ge4$ and $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(d(\lfloor d/2\rfloor-1)-\varepsilon)N}$ projectively unique $d$-polytopes with exactly $N$ vertices and with one and the same flag vector, no two of them combinatorially equivalent.

**2. Lean theorem.** `CountingPolytopes.CountLaws.count_same_flags`, in the file `CountingPolytopes/Remarks/CountLaws.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.CountLaws.count_same_flags (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
          ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑K ∧
            (∀ (t : Fin K), PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧
              (∀ (t t' : Fin K), t ≠ t' → ¬PU6.CombEquiv (v t) (v t')) ∧
                ∀ (t t' : Fin K),
                  CountingPolytopes.SameFlags.flagVector (v t) = CountingPolytopes.SameFlags.flagVector (v t')
```

**4. The principal definitions, in words.** The words *polytope*, *face*, *combinatorially equivalent* and *projectively unique* are explained in Section 1.1. The names here are those of `Library/` (`PU6.IsPolytope` and so on); their text is the text in `Challenge.lean`, word for word up to the names. `v : Fin K → Fin N → Fin d → ℝ` is a list of `K` polytopes with `N` vertices each, no two of them combinatorially equivalent, and `K` is at least the printed number. `d / 2` between natural numbers is `⌊d/2⌋`. `flagVector v S`: the number of the chains of faces of `v` whose dimensions are exactly the elements of `S`, for each set `S` of dimensions from `0` to `d - 1`.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`PU6.CombEquiv`](#def-pu6-combequiv): Combinatorial equivalence.
- [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique): A polytope is projectively unique when the projective transformations act transitively on its realizations with labelled vertices: for each polytope `w` and each isomorphism `σ` of the face lattices, a projective transformation carries `v i` to `w (σ i)` for all `i`.
- [`CountingPolytopes.SameFlags.flagVector`](#def-countingpolytopes-sameflags-flagvector): The flag vector: the number of chains of faces for each set of dimensions.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`PU6.IsCombIso`](#def-pu6-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.
- [`PU6.IsFace`](#def-pu6-isface): `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.
- [`PU6.IsProjIso`](#def-pu6-isprojiso): A projective transformation carries each vertex `v i` to the vertex `w (σ i)`: an invertible linear map of `ℝ × ℝ^d` carries the homogenized vertex `(1, v i)` to a positive multiple of the homogenized vertex `(1, w (σ i))`, for each `i`.
- [`CountingPolytopes.SameFlags.Flags`](#def-countingpolytopes-sameflags-flags): The chains of faces with the set `S` of dimensions; the entry is empty for a dimension that is not in `S`.
- [`CountingPolytopes.SameFlags.rk`](#def-countingpolytopes-sameflags-rk): One more than the dimension of the affine hull of the points of `Z`.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.CountLaws.count_same_flags' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)

So the theorem assumes no published result. The conditions above are those of the printed statement.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Remarks.CountLaws
#check @CountingPolytopes.CountLaws.count_same_flags
#print axioms CountingPolytopes.CountLaws.count_same_flags
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/Remarks/CountLaws.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.12 Theorem 5.9

**1. Informal statement** (the printed text).

> Let $d\ge4$ and $k=\lfloor d/2\rfloor$. There is a constant $c$ that depends only on $d$ such that for all sufficiently large $N$
> \[
> \log u(d,N)\ \ge\ d(k-1)\,N\log N\;-\;dk\,N\log\log N\;-\;c\,N .
> \]

**2. Lean theorem.** `CountingPolytopes.SecondOrder.count_second_order`, in the file `CountingPolytopes/Remarks/SecondOrder.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.SecondOrder.count_second_order (d : ℕ) (hd : 4 ≤ d) :
  ∃ (c : ℝ) (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
          Real.exp (↑d * (↑(d / 2) - 1) * ↑N * Real.log ↑N - ↑d * ↑(d / 2) * ↑N * Real.log (Real.log ↑N) - c * ↑N) ≤
              ↑K ∧
            (∀ (t : Fin K), PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧
              ∀ (t t' : Fin K), t ≠ t' → ¬PU6.CombEquiv (v t) (v t')
```

**4. The principal definitions, in words.** The words *polytope*, *face*, *combinatorially equivalent* and *projectively unique* are explained in Section 1.1. The names here are those of `Library/` (`PU6.IsPolytope` and so on); their text is the text in `Challenge.lean`, word for word up to the names. `v : Fin K → Fin N → Fin d → ℝ` is a list of `K` polytopes with `N` vertices each, no two of them combinatorially equivalent, and `K` is at least the printed number. `d / 2` between natural numbers is `⌊d/2⌋`. `Real.log` is the natural logarithm. The bound for `log u(d, N)` is written as `K ≥ exp(…)`.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`PU6.CombEquiv`](#def-pu6-combequiv): Combinatorial equivalence.
- [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique): A polytope is projectively unique when the projective transformations act transitively on its realizations with labelled vertices: for each polytope `w` and each isomorphism `σ` of the face lattices, a projective transformation carries `v i` to `w (σ i)` for all `i`.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`PU6.IsCombIso`](#def-pu6-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.
- [`PU6.IsFace`](#def-pu6-isface): `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.
- [`PU6.IsProjIso`](#def-pu6-isprojiso): A projective transformation carries each vertex `v i` to the vertex `w (σ i)`: an invertible linear map of `ℝ × ℝ^d` carries the homogenized vertex `(1, v i)` to a positive multiple of the homogenized vertex `(1, w (σ i))`, for each `i`.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.SecondOrder.count_second_order' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)

So the theorem assumes no published result. The conditions above are those of the printed statement.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Remarks.SecondOrder
#check @CountingPolytopes.SecondOrder.count_second_order
#print axioms CountingPolytopes.SecondOrder.count_second_order
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/Remarks/SecondOrder.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** The paper has the number `u(d, N)` of the types; Lean gives a list of `K` types, with `K` at least the bound. This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.13 Proposition 5.10

**1. Informal statement** (the printed text).

> Let $d\ge4$ and $\varepsilon>0$. There is a number $c>0$ such that for all sufficiently large $N$ there are at least $N^{(d(\lfloor d/2\rfloor-1)-\varepsilon)N}$ projectively unique $d$-polytopes with exactly $N$ vertices and at least $c\,N^{\lfloor d/2\rfloor}$ facets, no two of them combinatorially equivalent.

**2. Lean theorem.** `CountingPolytopes.ManyFacets.count_many_facets`, in the file `CountingPolytopes/Remarks/ManyFacets.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.ManyFacets.count_many_facets (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (c : ℝ),
    0 < c ∧
      ∃ (N0 : ℕ),
        ∀ (N : ℕ),
          N0 ≤ N →
            ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
              ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑K ∧
                (∀ (t : Fin K), PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧
                  (∀ (t t' : Fin K), t ≠ t' → ¬PU6.CombEquiv (v t) (v t')) ∧
                    ∀ (t : Fin K), c * ↑N ^ (d / 2) ≤ ↑(CountingPolytopes.ManyFacets.facets (v t))
```

**4. The principal definitions, in words.** The words *polytope*, *face*, *combinatorially equivalent* and *projectively unique* are explained in Section 1.1. The names here are those of `Library/` (`PU6.IsPolytope` and so on); their text is the text in `Challenge.lean`, word for word up to the names. `v : Fin K → Fin N → Fin d → ℝ` is a list of `K` polytopes with `N` vertices each, no two of them combinatorially equivalent, and `K` is at least the printed number. `d / 2` between natural numbers is `⌊d/2⌋`. `facets v`: the number of the faces of `v` of dimension `d - 1`.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`PU6.CombEquiv`](#def-pu6-combequiv): Combinatorial equivalence.
- [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique): A polytope is projectively unique when the projective transformations act transitively on its realizations with labelled vertices: for each polytope `w` and each isomorphism `σ` of the face lattices, a projective transformation carries `v i` to `w (σ i)` for all `i`.
- [`CountingPolytopes.ManyFacets.facets`](#def-countingpolytopes-manyfacets-facets): The number of facets of a `d`-polytope: the faces with an affine hull of dimension `d - 1`.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`PU6.IsCombIso`](#def-pu6-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.
- [`PU6.IsFace`](#def-pu6-isface): `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.
- [`PU6.IsProjIso`](#def-pu6-isprojiso): A projective transformation carries each vertex `v i` to the vertex `w (σ i)`: an invertible linear map of `ℝ × ℝ^d` carries the homogenized vertex `(1, v i)` to a positive multiple of the homogenized vertex `(1, w (σ i))`, for each `i`.
- [`CountingPolytopes.ManyFacets.rk`](#def-countingpolytopes-manyfacets-rk): One more than the dimension of the affine hull of the points of `Z`.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.ManyFacets.count_many_facets' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)

So the theorem assumes no published result. The conditions above are those of the printed statement.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Remarks.ManyFacets
#check @CountingPolytopes.ManyFacets.count_many_facets
#print axioms CountingPolytopes.ManyFacets.count_many_facets
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/Remarks/ManyFacets.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.14 Theorem 5.11, the first bound

**1. Informal statement** (the printed text). This Lean theorem is the first bound.

> Let $d\ge4$ and $k=\lfloor d/2\rfloor$. There is a constant $c$ that depends only on $d$ such that for all sufficiently large $N$ there are at least
> \[
> \exp\bigl(d(k-1)\,N\log N-dk\,N\log\log N-c\,N\bigr)
> \]
> combinatorial types of simplicial $d$-polytopes with exactly $N$ vertices. In particular, for each $\varepsilon>0$ there are at least $N^{(d(k-1)-\varepsilon)N}$ types for all large $N$.

**2. Lean theorem.** `CountingPolytopes.Simplicial.count_simplicial`, in the file `CountingPolytopes/Remarks/SimplicialTypes.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.Simplicial.count_simplicial (d : ℕ) (hd : 4 ≤ d) :
  ∃ (c : ℝ) (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
          Real.exp (↑d * (↑(d / 2) - 1) * ↑N * Real.log ↑N - ↑d * ↑(d / 2) * ↑N * Real.log (Real.log ↑N) - c * ↑N) ≤
              ↑K ∧
            (∀ (t : Fin K), PU6.IsPolytope (v t) ∧ CountingPolytopes.Simplicial.IsSimplicial (v t)) ∧
              ∀ (t t' : Fin K), t ≠ t' → ¬PU6.CombEquiv (v t) (v t')
```

**4. The principal definitions, in words.** The words *polytope*, *face*, *combinatorially equivalent* and *projectively unique* are explained in Section 1.1. The names here are those of `Library/` (`PU6.IsPolytope` and so on); their text is the text in `Challenge.lean`, word for word up to the names. `v : Fin K → Fin N → Fin d → ℝ` is a list of `K` polytopes with `N` vertices each, no two of them combinatorially equivalent, and `K` is at least the printed number. `d / 2` between natural numbers is `⌊d/2⌋`. `IsSimplicial v`: the vertices of each face, except the whole polytope, are affinely independent.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`PU6.CombEquiv`](#def-pu6-combequiv): Combinatorial equivalence.
- [`CountingPolytopes.Simplicial.IsSimplicial`](#def-countingpolytopes-simplicial-issimplicial): A polytope with the vertices `v i` is simplicial: the vertices of each proper face are affinely independent.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`PU6.IsCombIso`](#def-pu6-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.
- [`PU6.IsFace`](#def-pu6-isface): `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.Simplicial.count_simplicial' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)

So the theorem assumes no published result. The conditions above are those of the printed statement.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Remarks.SimplicialTypes
#check @CountingPolytopes.Simplicial.count_simplicial
#print axioms CountingPolytopes.Simplicial.count_simplicial
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/Remarks/SimplicialTypes.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.15 Theorem 5.11, the last sentence

**1. Informal statement** (the printed text). This Lean theorem is the last sentence.

> Let $d\ge4$ and $k=\lfloor d/2\rfloor$. There is a constant $c$ that depends only on $d$ such that for all sufficiently large $N$ there are at least
> \[
> \exp\bigl(d(k-1)\,N\log N-dk\,N\log\log N-c\,N\bigr)
> \]
> combinatorial types of simplicial $d$-polytopes with exactly $N$ vertices. In particular, for each $\varepsilon>0$ there are at least $N^{(d(k-1)-\varepsilon)N}$ types for all large $N$.

**2. Lean theorem.** `CountingPolytopes.Simplicial.count_simplicial_eps`, in the file `CountingPolytopes/Remarks/SimplicialTypes.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.Simplicial.count_simplicial_eps (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ),
          ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑K ∧
            (∀ (t : Fin K), PU6.IsPolytope (v t) ∧ CountingPolytopes.Simplicial.IsSimplicial (v t)) ∧
              ∀ (t t' : Fin K), t ≠ t' → ¬PU6.CombEquiv (v t) (v t')
```

**4. The principal definitions, in words.** The words *polytope*, *face*, *combinatorially equivalent* and *projectively unique* are explained in Section 1.1. The names here are those of `Library/` (`PU6.IsPolytope` and so on); their text is the text in `Challenge.lean`, word for word up to the names. `v : Fin K → Fin N → Fin d → ℝ` is a list of `K` polytopes with `N` vertices each, no two of them combinatorially equivalent, and `K` is at least the printed number. `d / 2` between natural numbers is `⌊d/2⌋`. `IsSimplicial v`: the vertices of each face, except the whole polytope, are affinely independent.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`PU6.CombEquiv`](#def-pu6-combequiv): Combinatorial equivalence.
- [`CountingPolytopes.Simplicial.IsSimplicial`](#def-countingpolytopes-simplicial-issimplicial): A polytope with the vertices `v i` is simplicial: the vertices of each proper face are affinely independent.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`PU6.IsCombIso`](#def-pu6-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.
- [`PU6.IsFace`](#def-pu6-isface): `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.Simplicial.count_simplicial_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)

So the theorem assumes no published result. The conditions above are those of the printed statement.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Remarks.SimplicialTypes
#check @CountingPolytopes.Simplicial.count_simplicial_eps
#print axioms CountingPolytopes.Simplicial.count_simplicial_eps
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/Remarks/SimplicialTypes.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.16 Proposition 6.1, the first bound

**1. Informal statement** (the printed text). This Lean theorem is the count of the types with the least field `F`.

> Let $d\ge4$, let $F\subset\mathbb R$ be a number field, and let $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(4-\varepsilon)N}$ combinatorial types of projectively unique $d$-polytopes with exactly $N$ vertices and with the least field $F$. For $F=\mathbb Q$ each of these types has a realization with rational coordinates.

**2. Lean theorem.** `CountingPolytopes.FieldTypes.types_with_field`, in the file `CountingPolytopes/Remarks/GivenLeastField.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.FieldTypes.types_with_field (d : ℕ) (hd : 4 ≤ d) (F : Subfield ℝ) (hF : FiniteDimensional ℚ ↥F)
  (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ∃ (k : ℕ) (v : Fin k → Fin N → Fin d → ℝ),
          ↑N ^ ((4 - ε) * ↑N) ≤ ↑k ∧
            (∀ (t : Fin k),
                PU6.IsPolytope (v t) ∧
                  PU6.ProjectivelyUnique (v t) ∧
                    ∀ (L : Subfield ℝ),
                      (∃ (κ : Type) (x : Fintype κ) (y : κ → Fin d → ℝ),
                          PU6.IsPolytope y ∧ PU6.CombEquiv (v t) y ∧ ∀ (i : κ) (j : Fin d), y i j ∈ L) ↔
                        F ≤ L) ∧
              ∀ (t t' : Fin k), t ≠ t' → ¬PU6.CombEquiv (v t) (v t')
```

**4. The principal definitions, in words.** The words *polytope*, *face*, *combinatorially equivalent* and *projectively unique* are explained in Section 1.1. The names here are those of `Library/` (`PU6.IsPolytope` and so on); their text is the text in `Challenge.lean`, word for word up to the names. `v : Fin K → Fin N → Fin d → ℝ` is a list of `K` polytopes with `N` vertices each, no two of them combinatorially equivalent, and `K` is at least the printed number. `d / 2` between natural numbers is `⌊d/2⌋`. The least field is written out as in Section 2 of the paper: for each subfield `L` of `ℝ`, some polytope of the same combinatorial type has all vertex coordinates in `L` if and only if `L` contains the field.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`PU6.CombEquiv`](#def-pu6-combequiv): Combinatorial equivalence.
- [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique): A polytope is projectively unique when the projective transformations act transitively on its realizations with labelled vertices: for each polytope `w` and each isomorphism `σ` of the face lattices, a projective transformation carries `v i` to `w (σ i)` for all `i`.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`PU6.IsCombIso`](#def-pu6-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.
- [`PU6.IsFace`](#def-pu6-isface): `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.
- [`PU6.IsProjIso`](#def-pu6-isprojiso): A projective transformation carries each vertex `v i` to the vertex `w (σ i)`: an invertible linear map of `ℝ × ℝ^d` carries the homogenized vertex `(1, v i)` to a positive multiple of the homogenized vertex `(1, w (σ i))`, for each `i`.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.FieldTypes.types_with_field' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `FiniteDimensional ℚ ↥F` (named `hF`)
  - `0 < ε` (named `hε`)

So the theorem assumes no published result. The conditions above are those of the printed statement.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Remarks.GivenLeastField
#check @CountingPolytopes.FieldTypes.types_with_field
#print axioms CountingPolytopes.FieldTypes.types_with_field
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/Remarks/GivenLeastField.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** A theorem of the companion paper (Proposition 11.6 there) is used; it is proved in this repository (`UniquePolytopes.Strength.field_count_four`), so it is not a hypothesis. This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.17 Proposition 6.1, rational coordinates

**1. Informal statement** (the printed text). This Lean theorem is the case `F = ℚ`, with the last sentence.

> Let $d\ge4$, let $F\subset\mathbb R$ be a number field, and let $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(4-\varepsilon)N}$ combinatorial types of projectively unique $d$-polytopes with exactly $N$ vertices and with the least field $F$. For $F=\mathbb Q$ each of these types has a realization with rational coordinates.

**2. Lean theorem.** `CountingPolytopes.FieldTypes.rational_types`, in the file `CountingPolytopes/Remarks/GivenLeastField.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.FieldTypes.rational_types (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ∃ (k : ℕ) (v : Fin k → Fin N → Fin d → ℝ),
          ↑N ^ ((4 - ε) * ↑N) ≤ ↑k ∧
            (∀ (t : Fin k),
                PU6.IsPolytope (v t) ∧
                  PU6.ProjectivelyUnique (v t) ∧
                    ∃ (κ : Type) (x : Fintype κ) (q : κ → Fin d → ℚ),
                      (PU6.IsPolytope fun (i : κ) (j : Fin d) ↦ ↑(q i j)) ∧
                        PU6.CombEquiv (v t) fun (i : κ) (j : Fin d) ↦ ↑(q i j)) ∧
              ∀ (t t' : Fin k), t ≠ t' → ¬PU6.CombEquiv (v t) (v t')
```

**4. The principal definitions, in words.** The words *polytope*, *face*, *combinatorially equivalent* and *projectively unique* are explained in Section 1.1. The names here are those of `Library/` (`PU6.IsPolytope` and so on); their text is the text in `Challenge.lean`, word for word up to the names. `v : Fin K → Fin N → Fin d → ℝ` is a list of `K` polytopes with `N` vertices each, no two of them combinatorially equivalent, and `K` is at least the printed number. `d / 2` between natural numbers is `⌊d/2⌋`. The list `q` has rational coordinates, and the same points in `ℝ^d` are a polytope of the type.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`PU6.CombEquiv`](#def-pu6-combequiv): Combinatorial equivalence.
- [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique): A polytope is projectively unique when the projective transformations act transitively on its realizations with labelled vertices: for each polytope `w` and each isomorphism `σ` of the face lattices, a projective transformation carries `v i` to `w (σ i)` for all `i`.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`PU6.IsCombIso`](#def-pu6-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.
- [`PU6.IsFace`](#def-pu6-isface): `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.
- [`PU6.IsProjIso`](#def-pu6-isprojiso): A projective transformation carries each vertex `v i` to the vertex `w (σ i)`: an invertible linear map of `ℝ × ℝ^d` carries the homogenized vertex `(1, v i)` to a positive multiple of the homogenized vertex `(1, w (σ i))`, for each `i`.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.FieldTypes.rational_types' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `0 < ε` (named `hε`)

So the theorem assumes no published result. The conditions above are those of the printed statement.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Remarks.GivenLeastField
#check @CountingPolytopes.FieldTypes.rational_types
#print axioms CountingPolytopes.FieldTypes.rational_types
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/Remarks/GivenLeastField.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.18 Theorem 6.2

**1. Informal statement** (the printed text).

> Let $d\ge4$, and let
> \[
> e=d(\lfloor d/2\rfloor-1).
> \]
> Let $F\subset\mathbb R$ be a number field, and let $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(e-\varepsilon)N}$ combinatorial types of projectively unique $d$-polytopes with exactly $N$ vertices and with the least field $F$. For $F=\mathbb Q$ each of these types has a realization with rational coordinates.

**2. Lean theorem.** `UniquePolytopes.Seg.every_dimension`, in the file `CountingPolytopes/Remarks/GivenField/OddFieldCount.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem UniquePolytopes.Seg.every_dimension (d : ℕ) (hd : 4 ≤ d) (F : Subfield ℝ) (hF : FiniteDimensional ℚ ↥F) (ε : ℝ)
  (hε : 0 < ε) :
  ∃ (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ∃ (k : ℕ) (v : Fin k → Fin N → Fin d → ℝ),
          ↑N ^ ((↑d * (↑(d / 2) - 1) - ε) * ↑N) ≤ ↑k ∧
            (∀ (t : Fin k),
                UniquePolytopes.Challenge.IsPolytope (v t) ∧
                  UniquePolytopes.Challenge.ProjectivelyUnique (v t) ∧
                    ∀ (L : Subfield ℝ), UniquePolytopes.Challenge.HasRealizationOver (v t) L ↔ F ≤ L) ∧
              ∀ (t t' : Fin k), t ≠ t' → ¬UniquePolytopes.Challenge.CombEquiv (v t) (v t')
```

**4. The principal definitions, in words.** The words *polytope*, *face*, *combinatorially equivalent* and *projectively unique* are explained in Section 1.1. The names here are those of `Library/` (`UniquePolytopes.Challenge.IsPolytope` and so on); their text is the text in `Challenge.lean`, word for word up to the names. `v : Fin K → Fin N → Fin d → ℝ` is a list of `K` polytopes with `N` vertices each, no two of them combinatorially equivalent, and `K` is at least the printed number. `d / 2` between natural numbers is `⌊d/2⌋`. `HasRealizationOver v L`: some polytope of the type of `v` has all vertex coordinates in the subfield `L` of `ℝ`. So the last property says that `F` is the least field.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`UniquePolytopes.Challenge.IsPolytope`](#def-uniquepolytopes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`UniquePolytopes.Challenge.CombEquiv`](#def-uniquepolytopes-challenge-combequiv): Combinatorial equivalence: the face lattices are isomorphic.
- [`UniquePolytopes.Challenge.HasRealizationOver`](#def-uniquepolytopes-challenge-hasrealizationover): `v` has a realization over the subfield `L` of `ℝ`: a polytope with the same face lattice whose vertices have all coordinates in `L`.
- [`UniquePolytopes.Challenge.ProjectivelyUnique`](#def-uniquepolytopes-challenge-projectivelyunique): `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a polytope is induced by a projective map.
- [`UniquePolytopes.Challenge.IsCombIso`](#def-uniquepolytopes-challenge-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices.
- [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface): `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`UniquePolytopes.Challenge.IsProjIso`](#def-uniquepolytopes-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.

**5. Output of `#print axioms`:**

```text
'UniquePolytopes.Seg.every_dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `FiniteDimensional ℚ ↥F` (named `hF`)
  - `0 < ε` (named `hε`)

So the theorem assumes no published result. The conditions above are those of the printed statement.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Remarks.GivenField.OddFieldCount
#check @UniquePolytopes.Seg.every_dimension
#print axioms UniquePolytopes.Seg.every_dimension
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/Remarks/GivenField/OddFieldCount.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** The proof has two cases, which are theorems of their own (`VERIFY-OTHER.md`): `UniquePolytopes.Product.even_dimensions` and `UniquePolytopes.Seg.odd_dimensions`. The sentence on `F = ℚ` is the case `F = L = ℚ` of the last property. This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.19 Proposition 7.3

**1. Informal statement** (the printed text).

> Let $d\ge8$. For each $N\ge d+1$ there is a projectively unique $d$-polytope with exactly $N$ vertices.

**2. Lean theorem.** `CountingPolytopes.FromEight.all_from_eight`, in the file `CountingPolytopes/Remarks/FromEight.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.FromEight.all_from_eight (d : ℕ) (hd : 8 ≤ d) (N : ℕ) (hN : d + 1 ≤ N) :
  ∃ (v : Fin N → Fin d → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

**4. The principal definitions, in words.** The words *polytope*, *face* and *projectively unique* are explained in Section 1.1. The names here are those of `Library/` (`PU6.IsPolytope` and so on); their text is the text in `Challenge.lean`, word for word up to the names.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique): A polytope is projectively unique when the projective transformations act transitively on its realizations with labelled vertices: for each polytope `w` and each isomorphism `σ` of the face lattices, a projective transformation carries `v i` to `w (σ i)` for all `i`.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`PU6.IsCombIso`](#def-pu6-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.
- [`PU6.IsProjIso`](#def-pu6-isprojiso): A projective transformation carries each vertex `v i` to the vertex `w (σ i)`: an invertible linear map of `ℝ × ℝ^d` carries the homogenized vertex `(1, v i)` to a positive multiple of the homogenized vertex `(1, w (σ i))`, for each `i`.
- [`PU6.IsFace`](#def-pu6-isface): `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.FromEight.all_from_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `8 ≤ d` (named `hd`)
  - `d + 1 ≤ N` (named `hN`)

So the theorem assumes no published result. The conditions above are those of the printed statement.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Remarks.FromEight
#check @CountingPolytopes.FromEight.all_from_eight
#print axioms CountingPolytopes.FromEight.all_from_eight
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/Remarks/FromEight.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** Below the bound of Theorem 1.2, Lean uses prisms and pyramids for `N ≤ 2d` and Table 7.1 for the remaining excesses 8 through 13. This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.20 Proposition 9.9, the degree

**1. Informal statement** (the printed text). This Lean theorem is the second sentence. `CountingPolytopes.LeastField.existsUnique_u` (`VERIFY-OTHER.md`) says that there is exactly one such `u`.

> Let $u$ be the zero of the polynomial in (9.5) in the interval $(1,\frac54)$. The field $\mathbb{Q}(u)$ has degree ten over $\mathbb{Q}$. Let $P$ be a $4$-polytope that Lemma 7.2 gives for a realization of $\mathcal T_{21}$ or of $\mathcal T_{22}$. Then $\mathbb{Q}(u)$ is the least field of $P$.

**2. Lean theorem.** `CountingPolytopes.LeastField.degree`, in the file `CountingPolytopes/Remarks/LeastField.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.LeastField.degree {u : ℝ} (h : CountingPolytopes.LeastField.IsU u) : Module.finrank ℚ ↥ℚ⟮u⟯ = 10
```

**4. The principal definitions, in words.** `IsU u`: `u` is the zero of the polynomial in (9.5) in the interval `(1, 5/4)`. `IsPolytopeOf T v`: `v` is a 4-polytope that Lemma 7.2 gives for a realization of the incidence table `T`. `table21` and `table22` are the tables of Section 9. `ℚ⟮u⟯` is the field `ℚ(u)`.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`CountingPolytopes.LeastField.IsU`](#def-countingpolytopes-leastfield-isu): `u` is a zero of the polynomial (9.5) in the interval `(1, 5/4)`.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.LeastField.degree' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CountingPolytopes.LeastField.IsU u` (named `h`)

So the theorem assumes no published result. The conditions above are those of the printed statement.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Remarks.LeastField
#check @CountingPolytopes.LeastField.degree
#print axioms CountingPolytopes.LeastField.degree
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/Remarks/LeastField.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.21 Proposition 9.9, 21 vertices

**1. Informal statement** (the printed text). This Lean theorem is the last sentence for `𝒯₂₁`.

> Let $u$ be the zero of the polynomial in (9.5) in the interval $(1,\frac54)$. The field $\mathbb{Q}(u)$ has degree ten over $\mathbb{Q}$. Let $P$ be a $4$-polytope that Lemma 7.2 gives for a realization of $\mathcal T_{21}$ or of $\mathcal T_{22}$. Then $\mathbb{Q}(u)$ is the least field of $P$.

**2. Lean theorem.** `CountingPolytopes.LeastField.least_field_21`, in the file `CountingPolytopes/Remarks/LeastField.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.LeastField.least_field_21 {u : ℝ} (hu : CountingPolytopes.LeastField.IsU u) :
  (∃ (v : { v : ℕ // v < 21 } → Fin 4 → ℝ),
      CountingPolytopes.LeastField.IsPolytopeOf CountingPolytopes.PrintedTables.table21 v) ∧
    ∀ (v : { v : ℕ // v < 21 } → Fin 4 → ℝ),
      CountingPolytopes.LeastField.IsPolytopeOf CountingPolytopes.PrintedTables.table21 v →
        PU6.ProjectivelyUnique v ∧
          ∀ (L : Subfield ℝ),
            (∃ (κ : Type) (x : Fintype κ) (w : κ → Fin 4 → ℝ),
                PU6.IsPolytope w ∧ PU6.CombEquiv v w ∧ ∀ (i : κ) (j : Fin 4), w i j ∈ L) ↔
              ℚ⟮u⟯.toSubfield ≤ L
```

**4. The principal definitions, in words.** The words *polytope*, *face* and *projectively unique* are explained in Section 1.1. The names here are those of `Library/` (`PU6.IsPolytope` and so on); their text is the text in `Challenge.lean`, word for word up to the names. `IsU u`: `u` is the zero of the polynomial in (9.5) in the interval `(1, 5/4)`. `IsPolytopeOf T v`: `v` is a 4-polytope that Lemma 7.2 gives for a realization of the incidence table `T`. `table21` and `table22` are the tables of Section 9. `ℚ⟮u⟯` is the field `ℚ(u)`. The least field is written out as in Section 2 of the paper: for each subfield `L` of `ℝ`, some polytope of the same combinatorial type has all vertex coordinates in `L` if and only if `L` contains the field.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`CountingPolytopes.PrintedTables.table21`](#def-countingpolytopes-printedtables-table21): The table `𝒯₂₁`: 21 vertices and 25 rows.
- [`CountingPolytopes.LeastField.IsPolytopeOf`](#def-countingpolytopes-leastfield-ispolytopeof): `v` is a polytope of the table `T`: its vertices are the points of a realization of `T` in an affine chart.
- [`PU6.CombEquiv`](#def-pu6-combequiv): Combinatorial equivalence.
- [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique): A polytope is projectively unique when the projective transformations act transitively on its realizations with labelled vertices: for each polytope `w` and each isomorphism `σ` of the face lattices, a projective transformation carries `v i` to `w (σ i)` for all `i`.
- [`CountingPolytopes.LeastField.IsU`](#def-countingpolytopes-leastfield-isu): `u` is a zero of the polynomial (9.5) in the interval `(1, 5/4)`.
- [`PT4.T21.F21`](#def-pt4-t21-f21): The numbers of the 25 rows of the table `𝒯₂₁`: all numbers from 0 to 24.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`PT4.T21.Tab`](#def-pt4-t21-tab): The rows of the table `𝒯₂₁`.
- [`CountingPolytopes.PrintedTables.listTable`](#def-countingpolytopes-printedtables-listtable): The table with the vertices `0, …, nv - 1`, the rows `f` in the list `fs`, and `v` on `f` if `v` is in the list number `f` of `T`.
- [`Short.Table.IncidenceTable`](#def-short-table-incidencetable): An incidence table: `V` is the set of the vertices, `F` is the index set of the rows, and `T f` is the set of the vertices on the row `f`.
- [`CountingPolytopes.PrintedTables.tableOf`](#def-countingpolytopes-printedtables-tableof): The incidence table with the vertices `a` with `okA a`, the rows `b` with `okB b`, and `a` on `b` if `I b a`.
- [`Short.Table.Realization`](#def-short-table-realization): A realization of the table `T` in `ℝ^(d+1)`: a vector `x v` for each vertex and a linear form `h f` for each row.
- [`PU6.IsCombIso`](#def-pu6-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.
- [`PU6.IsFace`](#def-pu6-isface): `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.
- [`PU6.IsProjIso`](#def-pu6-isprojiso): A projective transformation carries each vertex `v i` to the vertex `w (σ i)`: an invertible linear map of `ℝ × ℝ^d` carries the homogenized vertex `(1, v i)` to a positive multiple of the homogenized vertex `(1, w (σ i))`, for each `i`.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.LeastField.least_field_21' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CountingPolytopes.LeastField.IsU u` (named `hu`)

So the theorem assumes no published result. The conditions above are those of the printed statement.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Remarks.LeastField
#check @CountingPolytopes.LeastField.least_field_21
#print axioms CountingPolytopes.LeastField.least_field_21
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/Remarks/LeastField.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** Lean says more: such a polytope exists, and each of them is projectively unique. This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.22 Proposition 9.9, 22 vertices

**1. Informal statement** (the printed text). This Lean theorem is the last sentence for `𝒯₂₂`.

> Let $u$ be the zero of the polynomial in (9.5) in the interval $(1,\frac54)$. The field $\mathbb{Q}(u)$ has degree ten over $\mathbb{Q}$. Let $P$ be a $4$-polytope that Lemma 7.2 gives for a realization of $\mathcal T_{21}$ or of $\mathcal T_{22}$. Then $\mathbb{Q}(u)$ is the least field of $P$.

**2. Lean theorem.** `CountingPolytopes.LeastField.least_field_22`, in the file `CountingPolytopes/Remarks/LeastField.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.LeastField.least_field_22 {u : ℝ} (hu : CountingPolytopes.LeastField.IsU u) :
  (∃ (v : { v : ℕ // v < 22 } → Fin 4 → ℝ),
      CountingPolytopes.LeastField.IsPolytopeOf CountingPolytopes.PrintedTables.table22 v) ∧
    ∀ (v : { v : ℕ // v < 22 } → Fin 4 → ℝ),
      CountingPolytopes.LeastField.IsPolytopeOf CountingPolytopes.PrintedTables.table22 v →
        PU6.ProjectivelyUnique v ∧
          ∀ (L : Subfield ℝ),
            (∃ (κ : Type) (x : Fintype κ) (w : κ → Fin 4 → ℝ),
                PU6.IsPolytope w ∧ PU6.CombEquiv v w ∧ ∀ (i : κ) (j : Fin 4), w i j ∈ L) ↔
              ℚ⟮u⟯.toSubfield ≤ L
```

**4. The principal definitions, in words.** The words *polytope*, *face* and *projectively unique* are explained in Section 1.1. The names here are those of `Library/` (`PU6.IsPolytope` and so on); their text is the text in `Challenge.lean`, word for word up to the names. `IsU u`: `u` is the zero of the polynomial in (9.5) in the interval `(1, 5/4)`. `IsPolytopeOf T v`: `v` is a 4-polytope that Lemma 7.2 gives for a realization of the incidence table `T`. `table21` and `table22` are the tables of Section 9. `ℚ⟮u⟯` is the field `ℚ(u)`. The least field is written out as in Section 2 of the paper: for each subfield `L` of `ℝ`, some polytope of the same combinatorial type has all vertex coordinates in `L` if and only if `L` contains the field.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`CountingPolytopes.LeastField.IsPolytopeOf`](#def-countingpolytopes-leastfield-ispolytopeof): `v` is a polytope of the table `T`: its vertices are the points of a realization of `T` in an affine chart.
- [`PU6.CombEquiv`](#def-pu6-combequiv): Combinatorial equivalence.
- [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique): A polytope is projectively unique when the projective transformations act transitively on its realizations with labelled vertices: for each polytope `w` and each isomorphism `σ` of the face lattices, a projective transformation carries `v i` to `w (σ i)` for all `i`.
- [`CountingPolytopes.LeastField.IsU`](#def-countingpolytopes-leastfield-isu): `u` is a zero of the polynomial (9.5) in the interval `(1, 5/4)`.
- [`PT4.T21.F22`](#def-pt4-t21-f22): The numbers of the 24 rows of the table `𝒯₂₂`: all numbers from 0 to 24 except 21.
- [`CountingPolytopes.PrintedTables.table22`](#def-countingpolytopes-printedtables-table22): The table `𝒯₂₂`: 22 vertices and 24 rows.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`Short.Table.Realization`](#def-short-table-realization): A realization of the table `T` in `ℝ^(d+1)`: a vector `x v` for each vertex and a linear form `h f` for each row.
- [`Short.Table.IncidenceTable`](#def-short-table-incidencetable): An incidence table: `V` is the set of the vertices, `F` is the index set of the rows, and `T f` is the set of the vertices on the row `f`.
- [`PU6.IsCombIso`](#def-pu6-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.
- [`PU6.IsFace`](#def-pu6-isface): `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.
- [`PU6.IsProjIso`](#def-pu6-isprojiso): A projective transformation carries each vertex `v i` to the vertex `w (σ i)`: an invertible linear map of `ℝ × ℝ^d` carries the homogenized vertex `(1, v i)` to a positive multiple of the homogenized vertex `(1, w (σ i))`, for each `i`.
- [`CountingPolytopes.PrintedTables.listTable`](#def-countingpolytopes-printedtables-listtable): The table with the vertices `0, …, nv - 1`, the rows `f` in the list `fs`, and `v` on `f` if `v` is in the list number `f` of `T`.
- [`PT4.T21.Tab22`](#def-pt4-t21-tab22): The rows of the table `𝒯₂₂`: the table `𝒯₂₁` with the vertex 21 on the rows 14, 18, 22, 24; the row 21 is not used.
- [`CountingPolytopes.PrintedTables.tableOf`](#def-countingpolytopes-printedtables-tableof): The incidence table with the vertices `a` with `okA a`, the rows `b` with `okB b`, and `a` on `b` if `I b a`.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.LeastField.least_field_22' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CountingPolytopes.LeastField.IsU u` (named `hu`)

So the theorem assumes no published result. The conditions above are those of the printed statement.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Remarks.LeastField
#check @CountingPolytopes.LeastField.least_field_22
#print axioms CountingPolytopes.LeastField.least_field_22
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/Remarks/LeastField.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** Lean says more: such a polytope exists, and each of them is projectively unique. This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.23 Proposition 9.10

**1. Informal statement** (the printed text).

> There is a number field $L\subset\mathbb R$ such that for each $d\ge4$ and each $N\ge d+17$ there is a projectively unique $d$-polytope with exactly $N$ vertices and with all vertex coordinates in $L$.

**2. Lean theorem.** `CountingPolytopes.OneField.one_field`, in the file `CountingPolytopes/Remarks/OneField.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.OneField.one_field :
  ∃ (K : Subfield ℝ),
    FiniteDimensional ℚ ↥K ∧
      ∀ (d : ℕ),
        4 ≤ d →
          ∀ (N : ℕ),
            d + 17 ≤ N →
              ∃ (v : Fin N → Fin d → ℝ),
                PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ ∀ (i : Fin N) (j : Fin d), v i j ∈ K
```

**4. The principal definitions, in words.** The words *polytope*, *face* and *projectively unique* are explained in Section 1.1. The names here are those of `Library/` (`PU6.IsPolytope` and so on); their text is the text in `Challenge.lean`, word for word up to the names. `FiniteDimensional ℚ K` (Mathlib): the subfield `K` of `ℝ` has finite degree over `ℚ`, so it is a number field.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique): A polytope is projectively unique when the projective transformations act transitively on its realizations with labelled vertices: for each polytope `w` and each isomorphism `σ` of the face lattices, a projective transformation carries `v i` to `w (σ i)` for all `i`.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`PU6.IsCombIso`](#def-pu6-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.
- [`PU6.IsProjIso`](#def-pu6-isprojiso): A projective transformation carries each vertex `v i` to the vertex `w (σ i)`: an invertible linear map of `ℝ × ℝ^d` carries the homogenized vertex `(1, v i)` to a positive multiple of the homogenized vertex `(1, w (σ i))`, for each `i`.
- [`PU6.IsFace`](#def-pu6-isface): `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.OneField.one_field' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

So the theorem assumes no published result. The conditions above are those of the printed statement.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Remarks.OneField
#check @CountingPolytopes.OneField.one_field
#print axioms CountingPolytopes.OneField.one_field
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/Remarks/OneField.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** The paper takes the field of Proposition 9.9 for 21 and 22 vertices; the Lean proof takes algebraic coordinates from a general theorem on polynomial systems. This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.24 Proposition 9.11 (a)

**1. Informal statement** (the printed text). This Lean theorem is part (a).

> Let $(H,D,s)$ be the triple in Lemma 8.4, and let $\omega=H-1$.
>
> (a) The field $\mathbb Q(\omega)$ has degree $55$ over $\mathbb Q$, and it contains $D$ and $s$.
>
> (b) Let $n\ge6$, and let $P$ be a $4$-polytope that Lemma 7.2 gives for a realization of $\mathcal H_n$. Then $\mathbb Q(\omega)$ is the least field of $P$.
>
> (c) For each $d\ge4$ and each $N\ge d+19$ there is a projectively unique $d$-polytope with exactly $N$ vertices whose least field is $\mathbb Q(\omega)$.

**2. Lean theorem.** `CountingPolytopes.HubField.hub_field`, in the file `CountingPolytopes/Remarks/HubLeastField.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.HubField.hub_field {H D s : ℝ} (h1 : 1 < H) (h2 : 0 < D)
  (h3 : 0 < H * (H + D) ^ 2 - 2 * H * D - D ^ 2) (e1 : PT4.HubN.E1 H D s = 0) (e2 : PT4.HubN.E2 H D s = 0)
  (e3 : PT4.HubN.E3 H D s = 0) :
  CountingPolytopes.HubField.IsOmega (H - 1) ∧ Module.finrank ℚ ↥ℚ⟮H - 1⟯ = 55 ∧ D ∈ ℚ⟮H - 1⟯ ∧ s ∈ ℚ⟮H - 1⟯
```

**4. The principal definitions, in words.** `IsOmega w`: `w > 0` is a zero of the polynomial of degree 55 with the coefficients of list (A5) (`R55`). `E1`, `E2`, `E3` are the polynomials `e₁`, `e₂`, `e₃` of Section 8. `hubTable n` is the incidence table `ℋ_n`. `ℚ⟮w⟯` is the field `ℚ(w)`, and `finrank ℚ` is the degree over `ℚ`.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`PT4.HubN.E1`](#def-pt4-hubn-e1): First equation (y9 on the form of A0, A1, y7, y8).
- [`PT4.HubN.E3`](#def-pt4-hubn-e3): Third equation (y12 on G1).
- [`PT4.HubN.E2`](#def-pt4-hubn-e2): Second equation (y9 on G1 - G1(A0) alpha).
- [`CountingPolytopes.HubField.IsOmega`](#def-countingpolytopes-hubfield-isomega): `ω` is a positive zero of the polynomial `R55` of degree 55.
- [`PT4.HubN.c1`](#def-pt4-hubn-c1): The coefficient `c_1` in the parameters `H` and `D`, a polynomial.
- [`PT4.HubN.c0`](#def-pt4-hubn-c0): The coefficient `c_0` in the parameters `H` and `D`, a polynomial written as a product.
- [`PT4.HubN.c2`](#def-pt4-hubn-c2): The coefficients of the third equation (y12 on G1): E3 = c2 s^2 - c1 s - c0.
- [`CountingPolytopes.HubField.R55`](#def-countingpolytopes-hubfield-r55): The polynomial `R` of degree 55 for the number `ω`; the entry number `i` is the coefficient of `X ^ i`.
- [`PT4.HubN.evZ`](#def-pt4-hubn-evz): The value at a real number of the polynomial with the given list of integer coefficients; the constant term is first.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.HubField.hub_field' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 < H` (named `h1`)
  - `0 < D` (named `h2`)
  - `0 < H * (H + D) ^ 2 - 2 * H * D - D ^ 2` (named `h3`)
  - `PT4.HubN.E1 H D s = 0` (named `e1`)
  - `PT4.HubN.E2 H D s = 0` (named `e2`)
  - `PT4.HubN.E3 H D s = 0` (named `e3`)

So the theorem assumes no published result. Some of the conditions above are additions of the Lean form; "Differences from the print" names them.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Remarks.HubLeastField
#check @CountingPolytopes.HubField.hub_field
#print axioms CountingPolytopes.HubField.hub_field
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/Remarks/HubLeastField.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** Lean has the statement for each triple with `H > 1`, `D > 0`, `Θ > 0` and `e₁ = e₂ = e₃ = 0`; the triple of Lemma 8.4 is one (`CountingPolytopes.lem_box`). This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.25 Proposition 9.11 (b)

**1. Informal statement** (the printed text). This Lean theorem is part (b).

> Let $(H,D,s)$ be the triple in Lemma 8.4, and let $\omega=H-1$.
>
> (a) The field $\mathbb Q(\omega)$ has degree $55$ over $\mathbb Q$, and it contains $D$ and $s$.
>
> (b) Let $n\ge6$, and let $P$ be a $4$-polytope that Lemma 7.2 gives for a realization of $\mathcal H_n$. Then $\mathbb Q(\omega)$ is the least field of $P$.
>
> (c) For each $d\ge4$ and each $N\ge d+19$ there is a projectively unique $d$-polytope with exactly $N$ vertices whose least field is $\mathbb Q(\omega)$.

**2. Lean theorem.** `CountingPolytopes.HubField.least_field_hub`, in the file `CountingPolytopes/Remarks/HubLeastField.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.HubField.least_field_hub {w : ℝ} (hw : CountingPolytopes.HubField.IsOmega w) {n : ℕ} (hn : 6 ≤ n) :
  (∃ (v : { v : PT4.HubN.V // PT4.HubN.Ok n v } → Fin 4 → ℝ),
      CountingPolytopes.LeastField.IsPolytopeOf (CountingPolytopes.PrintedTables.hubTable n) v) ∧
    ∀ (v : { v : PT4.HubN.V // PT4.HubN.Ok n v } → Fin 4 → ℝ),
      CountingPolytopes.LeastField.IsPolytopeOf (CountingPolytopes.PrintedTables.hubTable n) v →
        PU6.ProjectivelyUnique v ∧
          ∀ (L : Subfield ℝ),
            (∃ (κ : Type) (x : Fintype κ) (y : κ → Fin 4 → ℝ),
                PU6.IsPolytope y ∧ PU6.CombEquiv v y ∧ ∀ (i : κ) (j : Fin 4), y i j ∈ L) ↔
              ℚ⟮w⟯.toSubfield ≤ L
```

**4. The principal definitions, in words.** The words *polytope*, *face* and *projectively unique* are explained in Section 1.1. The names here are those of `Library/` (`PU6.IsPolytope` and so on); their text is the text in `Challenge.lean`, word for word up to the names. `IsOmega w`: `w > 0` is a zero of the polynomial of degree 55 with the coefficients of list (A5) (`R55`). `E1`, `E2`, `E3` are the polynomials `e₁`, `e₂`, `e₃` of Section 8. `hubTable n` is the incidence table `ℋ_n`. `ℚ⟮w⟯` is the field `ℚ(w)`, and `finrank ℚ` is the degree over `ℚ`. `IsPolytopeOf T v`: `v` is a 4-polytope that Lemma 7.2 gives for a realization of the table `T`. The least field is written out as in Section 2 of the paper: for each subfield `L` of `ℝ`, some polytope of the same combinatorial type has all vertex coordinates in `L` if and only if `L` contains the field.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`PT4.HubN.OkF`](#def-pt4-hubn-okf): The form with this name is present at the length `n`: `f i` for `i < 21`, `L k` for `1 ≤ k` and `2k + 2 ≤ n`, `M k` for `3 ≤ k` and `2k + 1 ≤ n`, `Om` always, `W` for even `n`, `U` for odd `n`.
- [`PT4.HubN.V`](#def-pt4-hubn-v): The names of the vertices of the table `H_n` of Section 8.1 of the paper: `s i` for the fixed vertices, `A k` and `Z k` for the vertices of the two chains.
- [`CountingPolytopes.LeastField.IsPolytopeOf`](#def-countingpolytopes-leastfield-ispolytopeof): `v` is a polytope of the table `T`: its vertices are the points of a realization of `T` in an affine chart.
- [`PT4.HubN.Ok`](#def-pt4-hubn-ok): The vertices and forms that are present at length n.
- [`PU6.CombEquiv`](#def-pu6-combequiv): Combinatorial equivalence.
- [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique): A polytope is projectively unique when the projective transformations act transitively on its realizations with labelled vertices: for each polytope `w` and each isomorphism `σ` of the face lattices, a projective transformation carries `v i` to `w (σ i)` for all `i`.
- [`PT4.HubN.F`](#def-pt4-hubn-f): The names of the rows of the table `H_n` of Section 8.1 of the paper: `f i` for the fixed rows, `L k` and `M k` for the two chains of rows, and the closing rows `Om` (`J` in the paper), `W` and `U`.
- [`CountingPolytopes.HubField.IsOmega`](#def-countingpolytopes-hubfield-isomega): `ω` is a positive zero of the polynomial `R55` of degree 55.
- [`CountingPolytopes.PrintedTables.hubTable`](#def-countingpolytopes-printedtables-hubtable): The table `ℋ_n`.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`Short.Table.Realization`](#def-short-table-realization): A realization of the table `T` in `ℝ^(d+1)`: a vector `x v` for each vertex and a linear form `h f` for each row.
- [`Short.Table.IncidenceTable`](#def-short-table-incidencetable): An incidence table: `V` is the set of the vertices, `F` is the index set of the rows, and `T f` is the set of the vertices on the row `f`.
- [`PU6.IsCombIso`](#def-pu6-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.
- [`PU6.IsFace`](#def-pu6-isface): `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.
- [`PU6.IsProjIso`](#def-pu6-isprojiso): A projective transformation carries each vertex `v i` to the vertex `w (σ i)`: an invertible linear map of `ℝ × ℝ^d` carries the homogenized vertex `(1, v i)` to a positive multiple of the homogenized vertex `(1, w (σ i))`, for each `i`.
- [`CountingPolytopes.HubField.R55`](#def-countingpolytopes-hubfield-r55): The polynomial `R` of degree 55 for the number `ω`; the entry number `i` is the coefficient of `X ^ i`.
- [`PT4.HubN.evZ`](#def-pt4-hubn-evz): The value at a real number of the polynomial with the given list of integer coefficients; the constant term is first.
- [`CountingPolytopes.PrintedTables.tableOf`](#def-countingpolytopes-printedtables-tableof): The incidence table with the vertices `a` with `okA a`, the rows `b` with `okB b`, and `a` on `b` if `I b a`.
- [`PT4.HubS.Inc`](#def-pt4-hubs-inc): The table; the one difference to `HubN.Inc` is the point s 8 = y6 on Om for n < 8.
- [`PT4.HubN.tS`](#def-pt4-hubn-ts): Fixed points on the fixed forms.
- [`PT4.HubN.tZ`](#def-pt4-hubn-tz): Points Z_k on the fixed forms other than 2 and 3 (which hold all of them).
- [`PT4.HubN.tA`](#def-pt4-hubn-ta): Points A_k on the fixed forms 2, 3, ...

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.HubField.least_field_hub' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CountingPolytopes.HubField.IsOmega w` (named `hw`)
  - `6 ≤ n` (named `hn`)

So the theorem assumes no published result. Some of the conditions above are additions of the Lean form; "Differences from the print" names them.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Remarks.HubLeastField
#check @CountingPolytopes.HubField.least_field_hub
#print axioms CountingPolytopes.HubField.least_field_hub
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/Remarks/HubLeastField.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** `ω` is given as the positive zero of the polynomial, and part (a) joins it to `H - 1`. Lean says more: such a polytope exists, and each of them is projectively unique. This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

### 1.26 Proposition 9.11 (c)

**1. Informal statement** (the printed text). This Lean theorem has part (c).

> Let $(H,D,s)$ be the triple in Lemma 8.4, and let $\omega=H-1$.
>
> (a) The field $\mathbb Q(\omega)$ has degree $55$ over $\mathbb Q$, and it contains $D$ and $s$.
>
> (b) Let $n\ge6$, and let $P$ be a $4$-polytope that Lemma 7.2 gives for a realization of $\mathcal H_n$. Then $\mathbb Q(\omega)$ is the least field of $P$.
>
> (c) For each $d\ge4$ and each $N\ge d+19$ there is a projectively unique $d$-polytope with exactly $N$ vertices whose least field is $\mathbb Q(\omega)$.

**2. Lean theorem.** `CountingPolytopes.HubField.least_fields`, in the file `CountingPolytopes/Remarks/HubFieldAllDimensions.lean`.

**3. Exact Lean statement**, printed by Lean:

```lean
theorem CountingPolytopes.HubField.least_fields {u w : ℝ} (hu : CountingPolytopes.LeastField.IsU u)
  (hw : CountingPolytopes.HubField.IsOmega w) :
  Module.finrank ℚ ↥ℚ⟮u⟯ = 10 ∧
    Module.finrank ℚ ↥ℚ⟮w⟯ = 55 ∧
      ∀ (d : ℕ),
        4 ≤ d →
          (∀ (N : ℕ),
              N = d + 17 ∨ N = d + 18 →
                ∃ (v : Fin N → Fin d → ℝ),
                  PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ CountingPolytopes.HubField.IsLeastField v ℚ⟮u⟯) ∧
            ∀ (N : ℕ),
              d + 19 ≤ N →
                ∃ (v : Fin N → Fin d → ℝ),
                  PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ CountingPolytopes.HubField.IsLeastField v ℚ⟮w⟯
```

**4. The principal definitions, in words.** The words *polytope*, *face* and *projectively unique* are explained in Section 1.1. The names here are those of `Library/` (`PU6.IsPolytope` and so on); their text is the text in `Challenge.lean`, word for word up to the names. `IsOmega w`: `w > 0` is a zero of the polynomial of degree 55 with the coefficients of list (A5) (`R55`). `E1`, `E2`, `E3` are the polynomials `e₁`, `e₂`, `e₃` of Section 8. `hubTable n` is the incidence table `ℋ_n`. `ℚ⟮w⟯` is the field `ℚ(w)`, and `finrank ℚ` is the degree over `ℚ`. `IsU u`: `u` is the number of Proposition 9.9. `IsLeastField v K`: `K` is the least field of `v`. The least field is written out as in Section 2 of the paper: for each subfield `L` of `ℝ`, some polytope of the same combinatorial type has all vertex coordinates in `L` if and only if `L` contains the field.

The project definitions that the statement uses, with links to their Lean text in Section 3 (everything else is from Mathlib):

- [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique): A polytope is projectively unique when the projective transformations act transitively on its realizations with labelled vertices: for each polytope `w` and each isomorphism `σ` of the face lattices, a projective transformation carries `v i` to `w (σ i)` for all `i`.
- [`CountingPolytopes.LeastField.IsU`](#def-countingpolytopes-leastfield-isu): `u` is a zero of the polynomial (9.5) in the interval `(1, 5/4)`.
- [`CountingPolytopes.HubField.IsOmega`](#def-countingpolytopes-hubfield-isomega): `ω` is a positive zero of the polynomial `R55` of degree 55.
- [`CountingPolytopes.HubField.IsLeastField`](#def-countingpolytopes-hubfield-isleastfield): `K` is the least field of the type of `v`: for each subfield `L` of `ℝ`, some polytope that is combinatorially equivalent to `v` has all vertex coordinates in `L` if and only if `K ⊆ L`.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`PU6.IsCombIso`](#def-pu6-iscombiso): The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.
- [`PU6.IsProjIso`](#def-pu6-isprojiso): A projective transformation carries each vertex `v i` to the vertex `w (σ i)`: an invertible linear map of `ℝ × ℝ^d` carries the homogenized vertex `(1, v i)` to a positive multiple of the homogenized vertex `(1, w (σ i))`, for each `i`.
- [`PU6.IsFace`](#def-pu6-isface): `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.
- [`CountingPolytopes.HubField.R55`](#def-countingpolytopes-hubfield-r55): The polynomial `R` of degree 55 for the number `ω`; the entry number `i` is the coefficient of `X ^ i`.
- [`PT4.HubN.evZ`](#def-pt4-hubn-evz): The value at a real number of the polynomial with the given list of integer coefficients; the constant term is first.
- [`PU6.CombEquiv`](#def-pu6-combequiv): Combinatorial equivalence.

**5. Output of `#print axioms`:**

```text
'CountingPolytopes.HubField.least_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CountingPolytopes.LeastField.IsU u` (named `hu`)
  - `CountingPolytopes.HubField.IsOmega w` (named `hw`)

So the theorem assumes no published result. Some of the conditions above are additions of the Lean form; "Differences from the print" names them.

**7. Commit and toolchain.** Release `counting-polytopes-v1.3` of <https://github.com/latitude441/counting-polytopes-lean>; `git rev-parse 'counting-polytopes-v1.3^{commit}'` prints its commit (Section 4 says how to compare it). Lean `leanprover/lean4:v4.36.0-rc1`, Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**8. Reproduction.** `bash check.sh CountingPolytopes` builds everything and lists the axioms (Section 5). For this theorem alone, after the build:

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Remarks.HubFieldAllDimensions
#check @CountingPolytopes.HubField.least_fields
#print axioms CountingPolytopes.HubField.least_fields
EOF
lake env lean .lake/look.lean
```

**Hand proof.** In words, in the comments of `CountingPolytopes/Remarks/HubFieldAllDimensions.lean`. The files that it imports have the hand proofs of the lemmas.

**Differences from the print.** `IsU u` and `IsOmega w` say which numbers `u` and `ω` are. The theorem adds the types with `d + 17` and `d + 18` vertices, with the least field `ℚ(u)` of Proposition 9.9. This theorem has no copy in `Challenge.lean`, so the comparison program of Section 5 does not cover it. `check.sh` checks that it is proved and lists its axioms; it does not compare the statement. To check the statement, compare the output of part 8 with part 3; the hashes of Section 4 cover the statement and all definitions.

## 2. The other statements of the paper

They are in the file [`VERIFY-OTHER.md`](VERIFY-OTHER.md), one entry for each row of `CLAIMS.tsv` that Section 1 does not cover, with the further definitions.

## 3. The definitions

Each definition of the project that a statement above uses, directly or through another definition: first those of `Challenge.lean`, then the others by file. The text is what Lean prints for the compiled definition. `SpecificationAudit.md` compares the main ones with the literature and gives examples on which you can test them.

### File `CountingPolytopes/Challenge.lean`

<a id="def-countingpolytopes-challenge-ispolytope"></a>
**`CountingPolytopes.Challenge.IsPolytope`** (line 29). `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.

```lean
def CountingPolytopes.Challenge.IsPolytope : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦ affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v
```

<a id="def-countingpolytopes-challenge-isface"></a>
**`CountingPolytopes.Challenge.IsFace`** (line 33). `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.

```lean
def CountingPolytopes.Challenge.IsFace : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Set ι → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) ↦
  ∃ (b : ℝ) (a : Fin d → ℝ),
    (∀ (i : ι), 0 ≤ b + ∑ k : Fin d, a k * v i k) ∧ Z = {i : ι | b + ∑ k : Fin d, a k * v i k = 0}
```

<a id="def-countingpolytopes-challenge-iscombiso"></a>
**`CountingPolytopes.Challenge.IsCombIso`** (line 38). The bijection `σ` of the vertices is an isomorphism of the face lattices.

```lean
def CountingPolytopes.Challenge.IsCombIso : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → ι ≃ κ → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) ↦
  ∀ (Z : Set ι), IsFace v Z ↔ IsFace w (⇑σ '' Z)
```

Uses: [`CountingPolytopes.Challenge.IsFace`](#def-countingpolytopes-challenge-isface).

<a id="def-countingpolytopes-challenge-combequiv"></a>
**`CountingPolytopes.Challenge.CombEquiv`** (line 42). Combinatorial equivalence: the face lattices are isomorphic.

```lean
def CountingPolytopes.Challenge.CombEquiv : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) ↦ ∃ (σ : ι ≃ κ), IsCombIso v w σ
```

Uses: [`CountingPolytopes.Challenge.IsCombIso`](#def-countingpolytopes-challenge-iscombiso).

<a id="def-countingpolytopes-challenge-isprojiso"></a>
**`CountingPolytopes.Challenge.IsProjIso`** (line 46). `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.

```lean
def CountingPolytopes.Challenge.IsProjIso : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → ι ≃ κ → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) ↦
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (k : ι → ℝ), ∀ (i : ι), 0 < k i ∧ g (1, v i) = k i • (1, w (σ i))
```

<a id="def-countingpolytopes-challenge-projectivelyunique"></a>
**`CountingPolytopes.Challenge.ProjectivelyUnique`** (line 52). `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a polytope is induced by a projective map.

```lean
def CountingPolytopes.Challenge.ProjectivelyUnique : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ), IsPolytope w → ∀ (σ : ι ≃ κ), IsCombIso v w σ → IsProjIso v w σ
```

Uses: [`CountingPolytopes.Challenge.IsCombIso`](#def-countingpolytopes-challenge-iscombiso), [`CountingPolytopes.Challenge.IsPolytope`](#def-countingpolytopes-challenge-ispolytope), [`CountingPolytopes.Challenge.IsProjIso`](#def-countingpolytopes-challenge-isprojiso).

### File `CountingPolytopes/PrintedTables.lean`

<a id="def-countingpolytopes-printedtables-tableof"></a>
**`CountingPolytopes.PrintedTables.tableOf`** (line 44). The incidence table with the vertices `a` with `okA a`, the rows `b` with `okB b`, and `a` on `b` if `I b a`.

```lean
def CountingPolytopes.PrintedTables.tableOf : {A B : Type} →
  (okA : A → Prop) →
    (okB : B → Prop) → (B → A → Prop) → Short.Table.IncidenceTable { a : A // okA a } { b : B // okB b } :=
fun {A B : Type} (okA : A → Prop) (okB : B → Prop) (I : B → A → Prop) (b : { b : B // okB b }) ↦
  {a : { a : A // okA a } | I ↑b ↑a}
```

Uses: [`Short.Table.IncidenceTable`](#def-short-table-incidencetable).

<a id="def-countingpolytopes-printedtables-hubtable"></a>
**`CountingPolytopes.PrintedTables.hubTable`** (line 103). The table `ℋ_n`.

```lean
def CountingPolytopes.PrintedTables.hubTable : (n : ℕ) →
  Short.Table.IncidenceTable { v : PT4.HubN.V // PT4.HubN.Ok n v } { f : PT4.HubN.F // PT4.HubN.OkF n f } :=
fun (n : ℕ) ↦
  CountingPolytopes.PrintedTables.tableOf (PT4.HubN.Ok n) (PT4.HubN.OkF n) fun (f : PT4.HubN.F) (v : PT4.HubN.V) ↦
    PT4.HubS.Inc n f v = true
```

Uses: [`PT4.HubN.OkF`](#def-pt4-hubn-okf), [`PT4.HubN.V`](#def-pt4-hubn-v), [`PT4.HubN.Ok`](#def-pt4-hubn-ok), [`CountingPolytopes.PrintedTables.tableOf`](#def-countingpolytopes-printedtables-tableof), [`PT4.HubS.Inc`](#def-pt4-hubs-inc), [`PT4.HubN.F`](#def-pt4-hubn-f), [`Short.Table.IncidenceTable`](#def-short-table-incidencetable).

<a id="def-countingpolytopes-printedtables-listtable"></a>
**`CountingPolytopes.PrintedTables.listTable`** (line 130). The table with the vertices `0, …, nv - 1`, the rows `f` in the list `fs`, and `v` on `f` if `v` is in the list number `f` of `T`.

```lean
def CountingPolytopes.PrintedTables.listTable : List (List ℕ) →
  (nv : ℕ) → (fs : List ℕ) → Short.Table.IncidenceTable { v : ℕ // v < nv } { f : ℕ // f ∈ fs } :=
fun (T : List (List ℕ)) (nv : ℕ) (fs : List ℕ) ↦
  CountingPolytopes.PrintedTables.tableOf (fun (x : ℕ) ↦ x < nv) (fun (x : ℕ) ↦ x ∈ fs) fun (f v : ℕ) ↦
    (T.getD f []).contains v = true
```

Uses: [`CountingPolytopes.PrintedTables.tableOf`](#def-countingpolytopes-printedtables-tableof), [`Short.Table.IncidenceTable`](#def-short-table-incidencetable).

<a id="def-countingpolytopes-printedtables-table21"></a>
**`CountingPolytopes.PrintedTables.table21`** (line 148). The table `𝒯₂₁`: 21 vertices and 25 rows.

```lean
def CountingPolytopes.PrintedTables.table21 : Short.Table.IncidenceTable { v : ℕ // v < 21 }
  { f : ℕ // f ∈ PT4.T21.F21 } :=
CountingPolytopes.PrintedTables.listTable PT4.T21.Tab 21 PT4.T21.F21
```

Uses: [`PT4.T21.Tab`](#def-pt4-t21-tab), [`CountingPolytopes.PrintedTables.listTable`](#def-countingpolytopes-printedtables-listtable), [`PT4.T21.F21`](#def-pt4-t21-f21), [`Short.Table.IncidenceTable`](#def-short-table-incidencetable).

<a id="def-countingpolytopes-printedtables-table22"></a>
**`CountingPolytopes.PrintedTables.table22`** (line 151). The table `𝒯₂₂`: 22 vertices and 24 rows.

```lean
def CountingPolytopes.PrintedTables.table22 : Short.Table.IncidenceTable { v : ℕ // v < 22 }
  { f : ℕ // f ∈ PT4.T21.F22 } :=
CountingPolytopes.PrintedTables.listTable PT4.T21.Tab22 22 PT4.T21.F22
```

Uses: [`CountingPolytopes.PrintedTables.listTable`](#def-countingpolytopes-printedtables-listtable), [`PT4.T21.Tab22`](#def-pt4-t21-tab22), [`Short.Table.IncidenceTable`](#def-short-table-incidencetable), [`PT4.T21.F22`](#def-pt4-t21-f22).

### File `CountingPolytopes/Remarks/HubFieldAllDimensions.lean`

<a id="def-countingpolytopes-hubfield-isleastfield"></a>
**`CountingPolytopes.HubField.IsLeastField`** (line 39). `K` is the least field of the type of `v`: for each subfield `L` of `ℝ`, some polytope that is combinatorially equivalent to `v` has all vertex coordinates in `L` if and only if `K ⊆ L`.

```lean
def CountingPolytopes.HubField.IsLeastField : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → IntermediateField ℚ ℝ → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (K : IntermediateField ℚ ℝ) ↦
  ∀ (L : Subfield ℝ),
    (∃ (κ : Type) (x : Fintype κ) (y : κ → Fin d → ℝ),
        PU6.IsPolytope y ∧ PU6.CombEquiv v y ∧ ∀ (i : κ) (j : Fin d), y i j ∈ L) ↔
      K.toSubfield ≤ L
```

Uses: [`PU6.CombEquiv`](#def-pu6-combequiv), [`PU6.IsPolytope`](#def-pu6-ispolytope).

### File `CountingPolytopes/Remarks/HubFieldDegree.lean`

<a id="def-countingpolytopes-hubfield-r55"></a>
**`CountingPolytopes.HubField.R55`** (line 261). The polynomial `R` of degree 55 for the number `ω`; the entry number `i` is the coefficient of `X ^ i`.

```lean
def CountingPolytopes.HubField.R55 : List ℤ :=
have y :=
  have y :=
    have y := [-6599924586, -701920737, -59910905, -3934732, -185976, -5600, -80];
    -479886297270492 ::
      -144958621658612 :: -38777565196920 :: -9134283065715 :: -1881042594985 :: -335568255206 :: -51252920291 :: y;
  have y :=
    -90127684959757474 ::
      -59254664027155118 ::
        -34896260397559680 :: -18437260552099618 :: -8740826078261560 :: -3715147764073528 :: -1413228237436056 :: y;
  17275741443400730 ::
    -41851212895513218 ::
      -98287384476239290 ::
        -138637727957513501 :: -154945544390743337 :: -147240370615399450 :: -122358969534118770 :: y;
have y :=
  have y :=
    30834148052625999 ::
      49217913517356222 ::
        70605039645448106 :: 90105002834235477 :: 100359535379530289 :: 93667256315823028 :: 65415438394450726 :: y;
  70024279271556 ::
    228741859160631 ::
      668277195595237 :: 1755909124403500 :: 4167114257998463 :: 8956988442621377 :: 17457577839199067 :: y;
have y :=
  425588278 :: 3781976655 :: 27920962915 :: 176148064605 :: 961465460656 :: 4571167672905 :: 19046771795999 :: y;
1 :: 75 :: 1416 :: 10468 :: 110859 :: 2366535 :: 37551415 :: y
```

### File `CountingPolytopes/Remarks/HubFieldElimination.lean`

<a id="def-countingpolytopes-hubfield-isomega"></a>
**`CountingPolytopes.HubField.IsOmega`** (line 724). `ω` is a positive zero of the polynomial `R55` of degree 55.

```lean
def CountingPolytopes.HubField.IsOmega : ℝ → Prop :=
fun (w : ℝ) ↦ 0 < w ∧ PT4.HubN.evZ CountingPolytopes.HubField.R55 w = 0
```

Uses: [`CountingPolytopes.HubField.R55`](#def-countingpolytopes-hubfield-r55), [`PT4.HubN.evZ`](#def-pt4-hubn-evz).

### File `CountingPolytopes/Remarks/LabelledTypes.lean`

<a id="def-countingpolytopes-labelled-faces"></a>
**`CountingPolytopes.Labelled.faces`** (line 447). The labelled type of a polytope with the vertices `v 0, …, v (N-1)`: the set of the vertex sets of its faces.

```lean
def CountingPolytopes.Labelled.faces : {N d : ℕ} → (Fin N → Fin d → ℝ) → Set (Set (Fin N)) :=
fun {N d : ℕ} (v : Fin N → Fin d → ℝ) ↦ {Z : Set (Fin N) | PU6.IsFace v Z}
```

Uses: [`PU6.IsFace`](#def-pu6-isface).

<a id="def-countingpolytopes-labelled-labelledtypes"></a>
**`CountingPolytopes.Labelled.LabelledTypes`** (line 450). The labelled types of the `d`-polytopes with the vertex labels `0, …, N-1` and the property `P`.

```lean
def CountingPolytopes.Labelled.LabelledTypes : (d N : ℕ) → ((Fin N → Fin d → ℝ) → Prop) → Type :=
fun (d N : ℕ) (P : (Fin N → Fin d → ℝ) → Prop) ↦
  { S : Set (Set (Fin N)) //
    ∃ (v : Fin N → Fin d → ℝ), PU6.IsPolytope v ∧ P v ∧ CountingPolytopes.Labelled.faces v = S }
```

Uses: [`CountingPolytopes.Labelled.faces`](#def-countingpolytopes-labelled-faces), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-countingpolytopes-labelled-typesetoid"></a>
**`CountingPolytopes.Labelled.typeSetoid`** (line 453). Combinatorial equivalence of `d`-polytopes with `N` vertices and the property `P`.

```lean
def CountingPolytopes.Labelled.typeSetoid : (d N : ℕ) →
  (P : (Fin N → Fin d → ℝ) → Prop) → Setoid { v : Fin N → Fin d → ℝ // PU6.IsPolytope v ∧ P v } :=
fun (d N : ℕ) (P : (Fin N → Fin d → ℝ) → Prop) ↦
  { r := fun (v w : { v : Fin N → Fin d → ℝ // PU6.IsPolytope v ∧ P v }) ↦ PU6.CombEquiv ↑v ↑w,
    iseqv := CountingPolytopes.Labelled.typeSetoid._proof_1 d N P }
```

Uses: [`PU6.CombEquiv`](#def-pu6-combequiv), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-countingpolytopes-labelled-types"></a>
**`CountingPolytopes.Labelled.Types`** (line 458). The combinatorial types of the `d`-polytopes with `N` vertices and the property `P`.

```lean
def CountingPolytopes.Labelled.Types : (d N : ℕ) → ((Fin N → Fin d → ℝ) → Prop) → Type :=
fun (d N : ℕ) (P : (Fin N → Fin d → ℝ) → Prop) ↦ Quotient (CountingPolytopes.Labelled.typeSetoid d N P)
```

Uses: [`CountingPolytopes.Labelled.typeSetoid`](#def-countingpolytopes-labelled-typesetoid), [`PU6.IsPolytope`](#def-pu6-ispolytope).

### File `CountingPolytopes/Remarks/LeastField.lean`

<a id="def-countingpolytopes-leastfield-isu"></a>
**`CountingPolytopes.LeastField.IsU`** (line 45). `u` is a zero of the polynomial (9.5) in the interval `(1, 5/4)`.

```lean
def CountingPolytopes.LeastField.IsU : ℝ → Prop :=
fun (u : ℝ) ↦
  1 < u ∧
    u < 5 / 4 ∧
      3 * u ^ 10 - 9 * u ^ 8 - 12 * u ^ 7 + 16 * u ^ 6 + 23 * u ^ 5 - 5 * u ^ 4 - 21 * u ^ 3 - u ^ 2 + 6 * u - 1 = 0
```

<a id="def-countingpolytopes-leastfield-ispolytopeof"></a>
**`CountingPolytopes.LeastField.IsPolytopeOf`** (line 673). `v` is a polytope of the table `T`: its vertices are the points of a realization of `T` in an affine chart.

```lean
def CountingPolytopes.LeastField.IsPolytopeOf : {V F : Type} →
  Short.Table.IncidenceTable V F → (V → Fin 4 → ℝ) → Prop :=
fun {V F : Type} (T : Short.Table.IncidenceTable V F) (v : V → Fin 4 → ℝ) ↦
  PU6.IsPolytope v ∧
    ∃ (x : V → Fin (4 + 1) → ℝ) (h : F → Module.Dual ℝ (Fin (4 + 1) → ℝ)),
      Short.Table.Realization T 4 x h ∧
        ∃ (Θ : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] Fin 5 → ℝ) (a : V → ℝ), ∀ (i : V), 0 < a i ∧ x i = a i • Θ (1, v i)
```

Uses: [`Short.Table.Realization`](#def-short-table-realization), [`Short.Table.IncidenceTable`](#def-short-table-incidencetable), [`PU6.IsPolytope`](#def-pu6-ispolytope).

### File `CountingPolytopes/Remarks/ManyFacets.lean`

<a id="def-countingpolytopes-manyfacets-rk"></a>
**`CountingPolytopes.ManyFacets.rk`** (line 33). One more than the dimension of the affine hull of the points of `Z`.

```lean
def CountingPolytopes.ManyFacets.rk : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Set ι → ℕ :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) ↦
  Module.finrank ℝ ↥(Submodule.span ℝ ((fun (i : ι) ↦ (1, v i)) '' Z))
```

<a id="def-countingpolytopes-manyfacets-facets"></a>
**`CountingPolytopes.ManyFacets.facets`** (line 36). The number of facets of a `d`-polytope: the faces with an affine hull of dimension `d - 1`.

```lean
def CountingPolytopes.ManyFacets.facets : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → ℕ :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  Nat.card { Z : Set ι // PU6.IsFace v Z ∧ CountingPolytopes.ManyFacets.rk v Z = d }
```

Uses: [`PU6.IsFace`](#def-pu6-isface), [`CountingPolytopes.ManyFacets.rk`](#def-countingpolytopes-manyfacets-rk).

### File `CountingPolytopes/Remarks/SameFlags.lean`

<a id="def-countingpolytopes-sameflags-rk"></a>
**`CountingPolytopes.SameFlags.rk`** (line 30). One more than the dimension of the affine hull of the points of `Z`.

```lean
def CountingPolytopes.SameFlags.rk : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Set ι → ℕ :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) ↦
  Module.finrank ℝ ↥(Submodule.span ℝ ((fun (i : ι) ↦ (1, v i)) '' Z))
```

<a id="def-countingpolytopes-sameflags-flags"></a>
**`CountingPolytopes.SameFlags.Flags`** (line 33). The chains of faces with the set `S` of dimensions; the entry is empty for a dimension that is not in `S`.

```lean
def CountingPolytopes.SameFlags.Flags : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Finset (Fin d) → Set (Fin d → Set ι) :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (S : Finset (Fin d)) ↦
  {F : Fin d → Set ι |
    (∀ i ∈ S, PU6.IsFace v (F i) ∧ CountingPolytopes.SameFlags.rk v (F i) = ↑i + 1) ∧
      (∀ i ∉ S, F i = ∅) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≤ j → F i ⊆ F j}
```

Uses: [`PU6.IsFace`](#def-pu6-isface), [`CountingPolytopes.SameFlags.rk`](#def-countingpolytopes-sameflags-rk).

<a id="def-countingpolytopes-sameflags-flagvector"></a>
**`CountingPolytopes.SameFlags.flagVector`** (line 37). The flag vector: the number of chains of faces for each set of dimensions.

```lean
def CountingPolytopes.SameFlags.flagVector : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Finset (Fin d) → ℕ :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (S : Finset (Fin d)) ↦ (CountingPolytopes.SameFlags.Flags v S).ncard
```

Uses: [`CountingPolytopes.SameFlags.Flags`](#def-countingpolytopes-sameflags-flags).

### File `CountingPolytopes/Remarks/SimplicialBase.lean`

<a id="def-countingpolytopes-simplicial-issimplicial"></a>
**`CountingPolytopes.Simplicial.IsSimplicial`** (line 28). A polytope with the vertices `v i` is simplicial: the vertices of each proper face are affinely independent.

```lean
def CountingPolytopes.Simplicial.IsSimplicial : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  ∀ (Z : Set ι), PU6.IsFace v Z → Z ≠ Set.univ → AffineIndependent ℝ fun (i : ↑Z) ↦ v ↑i
```

Uses: [`PU6.IsFace`](#def-pu6-isface).

### File `CountingPolytopes/ShortProofs/TableCriterion.lean`

<a id="def-short-table-incidencetable"></a>
**`Short.Table.IncidenceTable`** (line 36). An incidence table: `V` is the set of the vertices, `F` is the index set of the rows, and `T f` is the set of the vertices on the row `f`.

```lean
@[reducible] def Short.Table.IncidenceTable : Type → Type → Type :=
fun (V F : Type) ↦ F → Set V
```

<a id="def-short-table-realization"></a>
**`Short.Table.Realization`** (line 42). A realization of the table `T` in `ℝ^(d+1)`: a vector `x v` for each vertex and a linear form `h f` for each row.

```lean
structure Short.Table.Realization {V F : Type} (T : Short.Table.IncidenceTable V F) (d : ℕ) (x : V → Fin (d + 1) → ℝ)
  (h : F → Module.Dual ℝ (Fin (d + 1) → ℝ)) : Prop
number of parameters: 6
fields:
  Short.Table.Realization.span : Submodule.span ℝ (Set.range x) = ⊤
  Short.Table.Realization.zero : ∀ (f : F), ∀ v ∈ T f, (h f) (x v) = 0
  Short.Table.Realization.pos : ∀ (f : F), ∀ v ∉ T f, 0 < (h f) (x v)
constructor:
  Short.Table.Realization.mk {V F : Type} {T : Short.Table.IncidenceTable V F} {d : ℕ} {x : V → Fin (d + 1) → ℝ}
    {h : F → Module.Dual ℝ (Fin (d + 1) → ℝ)} (span : Submodule.span ℝ (Set.range x) = ⊤)
    (zero : ∀ (f : F), ∀ v ∈ T f, (h f) (x v) = 0) (pos : ∀ (f : F), ∀ v ∉ T f, 0 < (h f) (x v)) :
    Short.Table.Realization T d x h
```

Uses: [`Short.Table.IncidenceTable`](#def-short-table-incidencetable).

### File `Library/Caps/Defs.lean`

<a id="def-pt4-cap-e5"></a>
**`PT4.Cap.E5`** (line 35). The space `ℝ^5`, as the functions on five indices.

```lean
@[reducible] def PT4.Cap.E5 : Type :=
Fin 5 → ℝ
```

<a id="def-pt4-cap-cl"></a>
**`PT4.Cap.Cl`** (line 37). The cells: pairs of residues modulo `n`.

```lean
@[reducible] def PT4.Cap.Cl : ℕ → Type :=
fun (n : ℕ) ↦ ZMod n × ZMod n
```

<a id="def-pt4-cap-th"></a>
**`PT4.Cap.th`** (line 40). The angle `θ = 2π/n`.

```lean
def PT4.Cap.th : ℕ → ℝ :=
fun (n : ℕ) ↦ 2 * Real.pi / ↑n
```

<a id="def-pt4-cap-ang"></a>
**`PT4.Cap.ang`** (line 42). The angle of a residue.

```lean
def PT4.Cap.ang : {n : ℕ} → ZMod n → ℝ :=
fun {n : ℕ} (t : ZMod n) ↦ ↑t.val * PT4.Cap.th n
```

Uses: [`PT4.Cap.th`](#def-pt4-cap-th).

<a id="def-pt4-cap-ve"></a>
**`PT4.Cap.VE`** (line 54). The vertex `i` of the first regular `n`-gon, as a vector of `ℝ^5`.

```lean
def PT4.Cap.VE : {n : ℕ} → ZMod n → PT4.Cap.E5 :=
fun {n : ℕ} (i : ZMod n) ↦
  ![Real.cos (PT4.Cap.ang i + PT4.Cap.th n / 2), Real.sin (PT4.Cap.ang i + PT4.Cap.th n / 2), 0, 0,
    Real.cos (PT4.Cap.th n / 2)]
```

Uses: [`PT4.Cap.th`](#def-pt4-cap-th), [`PT4.Cap.ang`](#def-pt4-cap-ang), [`PT4.Cap.E5`](#def-pt4-cap-e5).

<a id="def-pt4-cap-vc"></a>
**`PT4.Cap.VC`** (line 56). The vector of the first polygon plane with the direction `ang i` and the last coordinate `cos θ`.

```lean
def PT4.Cap.VC : {n : ℕ} → ZMod n → PT4.Cap.E5 :=
fun {n : ℕ} (i : ZMod n) ↦ ![Real.cos (PT4.Cap.ang i), Real.sin (PT4.Cap.ang i), 0, 0, Real.cos (PT4.Cap.th n)]
```

Uses: [`PT4.Cap.th`](#def-pt4-cap-th), [`PT4.Cap.ang`](#def-pt4-cap-ang), [`PT4.Cap.E5`](#def-pt4-cap-e5).

<a id="def-pt4-cap-ue"></a>
**`PT4.Cap.UE`** (line 58). The vertex `j` of the second regular `n`-gon, as a vector of `ℝ^5`.

```lean
def PT4.Cap.UE : {n : ℕ} → ZMod n → PT4.Cap.E5 :=
fun {n : ℕ} (j : ZMod n) ↦
  ![0, 0, Real.cos (PT4.Cap.ang j + PT4.Cap.th n / 2), Real.sin (PT4.Cap.ang j + PT4.Cap.th n / 2),
    Real.cos (PT4.Cap.th n / 2)]
```

Uses: [`PT4.Cap.th`](#def-pt4-cap-th), [`PT4.Cap.ang`](#def-pt4-cap-ang), [`PT4.Cap.E5`](#def-pt4-cap-e5).

<a id="def-pt4-cap-uc"></a>
**`PT4.Cap.UC`** (line 60). The vector of the second polygon plane with the direction `ang j` and the last coordinate `cos θ`.

```lean
def PT4.Cap.UC : {n : ℕ} → ZMod n → PT4.Cap.E5 :=
fun {n : ℕ} (j : ZMod n) ↦ ![0, 0, Real.cos (PT4.Cap.ang j), Real.sin (PT4.Cap.ang j), Real.cos (PT4.Cap.th n)]
```

Uses: [`PT4.Cap.th`](#def-pt4-cap-th), [`PT4.Cap.ang`](#def-pt4-cap-ang), [`PT4.Cap.E5`](#def-pt4-cap-e5).

<a id="def-pt4-cap-ctr"></a>
**`PT4.Cap.ctr`** (line 62). The common centre.

```lean
def PT4.Cap.ctr : PT4.Cap.E5 :=
![0, 0, 0, 0, 1]
```

Uses: [`PT4.Cap.E5`](#def-pt4-cap-e5).

<a id="def-pt4-cap-p"></a>
**`PT4.Cap.p`** (line 71). The number `1 - cos θ`, a coefficient of the caps.

```lean
def PT4.Cap.p : ℕ → ℝ :=
fun (n : ℕ) ↦ 1 - Real.cos (PT4.Cap.th n)
```

Uses: [`PT4.Cap.th`](#def-pt4-cap-th).

<a id="def-pt4-cap-q"></a>
**`PT4.Cap.q`** (line 73). The number `cos θ - cos 2θ`, a coefficient of the caps.

```lean
def PT4.Cap.q : ℕ → ℝ :=
fun (n : ℕ) ↦ Real.cos (PT4.Cap.th n) - Real.cos (2 * PT4.Cap.th n)
```

Uses: [`PT4.Cap.th`](#def-pt4-cap-th).

<a id="def-pt4-cap-q-2"></a>
**`PT4.Cap.Q`** (line 75). The number `cos(θ/2) - cos(3θ/2)`, a coefficient of the caps.

```lean
def PT4.Cap.Q : ℕ → ℝ :=
fun (n : ℕ) ↦ Real.cos (PT4.Cap.th n / 2) - Real.cos (3 * PT4.Cap.th n / 2)
```

Uses: [`PT4.Cap.th`](#def-pt4-cap-th).

<a id="def-pt4-cap-kind"></a>
**`PT4.Cap.Kind`** (line 78). The kinds of caps in the coordinates of one pair of polygons: `D`, `D'`, `X`, `X'`, and `O`, whose hole is one cell.

```lean
inductive PT4.Cap.Kind : Type
number of parameters: 0
constructors:
PT4.Cap.Kind.D : PT4.Cap.Kind
PT4.Cap.Kind.D' : PT4.Cap.Kind
PT4.Cap.Kind.X : PT4.Cap.Kind
PT4.Cap.Kind.X' : PT4.Cap.Kind
PT4.Cap.Kind.O : PT4.Cap.Kind
```

<a id="def-pt4-cap-kind-hole"></a>
**`PT4.Cap.Kind.hole`** (line 81). The hole of a cap of each kind: the cells whose form is negative at the cap, as differences to its centre.

```lean
def PT4.Cap.Kind.hole : PT4.Cap.Kind → List (ℤ × ℤ) :=
fun (x : PT4.Cap.Kind) ↦
  match x with
  | PT4.Cap.Kind.D => [(0, 0), (1, 0)]
  | PT4.Cap.Kind.D' => [(0, 0), (0, 1)]
  | PT4.Cap.Kind.X => [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]
  | PT4.Cap.Kind.X' => [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]
  | PT4.Cap.Kind.O => [(0, 0)]
```

Uses: [`PT4.Cap.Kind`](#def-pt4-cap-kind).

<a id="def-pt4-cap-shift"></a>
**`PT4.Cap.shift`** (line 95). The cell `c`, moved by a pair of integers.

```lean
def PT4.Cap.shift : {n : ℕ} → PT4.Cap.Cl n → ℤ × ℤ → PT4.Cap.Cl n :=
fun {n : ℕ} (c : PT4.Cap.Cl n) (e : ℤ × ℤ) ↦ (c.1 + ↑e.1, c.2 + ↑e.2)
```

Uses: [`PT4.Cap.Cl`](#def-pt4-cap-cl).

<a id="def-pt4-cap-inhole"></a>
**`PT4.Cap.InHole`** (line 97). The cell s is in the hole of the cap of kind k with centre c.

```lean
def PT4.Cap.InHole : {n : ℕ} → PT4.Cap.Kind → PT4.Cap.Cl n → PT4.Cap.Cl n → Prop :=
fun {n : ℕ} (k : PT4.Cap.Kind) (c s : PT4.Cap.Cl n) ↦ ∃ e ∈ k.hole, s = PT4.Cap.shift c e
```

Uses: [`PT4.Cap.shift`](#def-pt4-cap-shift), [`PT4.Cap.Cl`](#def-pt4-cap-cl), [`PT4.Cap.Kind.hole`](#def-pt4-cap-kind-hole), [`PT4.Cap.Kind`](#def-pt4-cap-kind).

<a id="def-pt4-cap-cap"></a>
**`PT4.Cap.cap`** (line 103). The vertex of a cap.

```lean
def PT4.Cap.cap : {n : ℕ} → PT4.Cap.Kind → PT4.Cap.Cl n → PT4.Cap.E5 :=
fun {n : ℕ} (x : PT4.Cap.Kind) (x_1 : PT4.Cap.Cl n) ↦
  match x, x_1 with
  | PT4.Cap.Kind.D, c => PT4.Cap.p n • PT4.Cap.VE c.1 + PT4.Cap.Q n • PT4.Cap.UC c.2
  | PT4.Cap.Kind.D', c => PT4.Cap.Q n • PT4.Cap.VC c.1 + PT4.Cap.p n • PT4.Cap.UE c.2
  | PT4.Cap.Kind.X, c => PT4.Cap.p n • PT4.Cap.VC c.1 + PT4.Cap.q n • PT4.Cap.UC c.2
  | PT4.Cap.Kind.X', c => PT4.Cap.q n • PT4.Cap.VC c.1 + PT4.Cap.p n • PT4.Cap.UC c.2
  | PT4.Cap.Kind.O, c => PT4.Cap.VC c.1 + PT4.Cap.UC c.2 + PT4.Cap.p n • PT4.Cap.ctr
```

Uses: [`PT4.Cap.VC`](#def-pt4-cap-vc), [`PT4.Cap.Cl`](#def-pt4-cap-cl), [`PT4.Cap.VE`](#def-pt4-cap-ve), [`PT4.Cap.UC`](#def-pt4-cap-uc), [`PT4.Cap.UE`](#def-pt4-cap-ue), [`PT4.Cap.q`](#def-pt4-cap-q), [`PT4.Cap.ctr`](#def-pt4-cap-ctr), [`PT4.Cap.p`](#def-pt4-cap-p), [`PT4.Cap.Kind`](#def-pt4-cap-kind), [`PT4.Cap.Q`](#def-pt4-cap-q-2), [`PT4.Cap.E5`](#def-pt4-cap-e5).

<a id="def-pt4-cap-fam"></a>
**`PT4.Cap.fam`** (line 112). The eight forced families: kind and class.

```lean
def PT4.Cap.fam : Fin 8 → PT4.Cap.Kind × ℕ :=
![(PT4.Cap.Kind.D, 0), (PT4.Cap.Kind.D, 5), (PT4.Cap.Kind.D, 10), (PT4.Cap.Kind.D', 18), (PT4.Cap.Kind.D', 23),
  (PT4.Cap.Kind.D', 28), (PT4.Cap.Kind.X, 35), (PT4.Cap.Kind.X', 45)]
```

Uses: [`PT4.Cap.Kind`](#def-pt4-cap-kind).

### File `Library/CapsAllDims/Defs.lean`

<a id="def-pt4-dim-sp"></a>
**`PT4.Dim.Sp`** (line 47). Homogeneous coordinates of R^(2k): k planes and the height.

```lean
@[reducible] def PT4.Dim.Sp : ℕ → Type :=
fun (k : ℕ) ↦ (Fin k → Fin 2 → ℝ) × ℝ
```

<a id="def-pt4-dim-ce"></a>
**`PT4.Dim.Ce`** (line 49). Cells of the free sum of k regular n-gons.

```lean
@[reducible] def PT4.Dim.Ce : ℕ → ℕ → Type :=
fun (k n : ℕ) ↦ Fin k → ZMod n
```

<a id="def-pt4-dim-dt"></a>
**`PT4.Dim.dt`** (line 52). The linear form d(t th) . y of one plane.

```lean
def PT4.Dim.dt : {n : ℕ} → ZMod n → Module.Dual ℝ (Fin 2 → ℝ) :=
fun {n : ℕ} (t : ZMod n) ↦ Real.cos (PT4.Cap.ang t) • LinearMap.proj 0 + Real.sin (PT4.Cap.ang t) • LinearMap.proj 1
```

Uses: [`PT4.Cap.ang`](#def-pt4-cap-ang).

<a id="def-pt4-dim-tt"></a>
**`PT4.Dim.TT`** (line 57). The form of a cell: h - sum of d(t_l th) . y_l.

```lean
def PT4.Dim.TT : {k n : ℕ} → PT4.Dim.Ce k n → Module.Dual ℝ (PT4.Dim.Sp k) :=
fun {k n : ℕ} (t : PT4.Dim.Ce k n) ↦
  LinearMap.snd ℝ (Fin k → Fin 2 → ℝ) ℝ -
    ∑ l : Fin k, PT4.Dim.dt (t l) ∘ₗ LinearMap.proj l ∘ₗ LinearMap.fst ℝ (Fin k → Fin 2 → ℝ) ℝ
```

Uses: [`PT4.Dim.Sp`](#def-pt4-dim-sp), [`PT4.Dim.Ce`](#def-pt4-dim-ce), [`PT4.Dim.dt`](#def-pt4-dim-dt).

<a id="def-pt4-dim-ctrs"></a>
**`PT4.Dim.ctrS`** (line 62). The common centre.

```lean
def PT4.Dim.ctrS : (k : ℕ) → PT4.Dim.Sp k :=
fun (k : ℕ) ↦ (0, 1)
```

Uses: [`PT4.Dim.Sp`](#def-pt4-dim-sp).

<a id="def-pt4-dim-pv"></a>
**`PT4.Dim.pv`** (line 64). The vertex j of the polygon l.

```lean
def PT4.Dim.pv : {k n : ℕ} → Fin k → ZMod n → PT4.Dim.Sp k :=
fun {k n : ℕ} (l : Fin k) (j : ZMod n) ↦
  (Pi.single l ![Real.cos (PT4.Cap.ang j + PT4.Cap.th n / 2), Real.sin (PT4.Cap.ang j + PT4.Cap.th n / 2)],
    Real.cos (PT4.Cap.th n / 2))
```

Uses: [`PT4.Dim.Sp`](#def-pt4-dim-sp), [`PT4.Cap.th`](#def-pt4-cap-th), [`PT4.Cap.ang`](#def-pt4-cap-ang).

<a id="def-pt4-dim-emb"></a>
**`PT4.Dim.emb`** (line 67). The 4-space of the pair (0, l.succ).

```lean
def PT4.Dim.emb : {m : ℕ} → Fin m → PT4.Cap.E5 →ₗ[ℝ] PT4.Dim.Sp (m + 1) :=
fun {m : ℕ} (l : Fin m) ↦
  { toFun := fun (x : PT4.Cap.E5) ↦ (Pi.single 0 ![x 0, x 1] + Pi.single l.succ ![x 2, x 3], x 4),
    map_add' := PT4.Dim.emb._proof_3 l, map_smul' := PT4.Dim.emb._proof_4 l }
```

Uses: [`PT4.Dim.Sp`](#def-pt4-dim-sp), [`PT4.Cap.E5`](#def-pt4-cap-e5).

<a id="def-pt4-dim-bs-2"></a>
**`PT4.Dim.Bs`** (line 87). Labels of the forced vectors: polygon vertices (l, j) and pair caps (l, (family, row)).

```lean
@[reducible] def PT4.Dim.Bs : ℕ → ℕ → Type :=
fun (m n : ℕ) ↦ Fin (m + 1) × ZMod n ⊕ Fin m × Fin 8 × ZMod n
```

<a id="def-pt4-dim-bs"></a>
**`PT4.Dim.bs`** (line 89). The forced vectors.

```lean
def PT4.Dim.bs : {m n : ℕ} → PT4.Dim.Bs m n → PT4.Dim.Sp (m + 1) :=
fun {m n : ℕ} (x : PT4.Dim.Bs m n) ↦
  match x with
  | Sum.inl a => PT4.Dim.pv a.1 a.2
  | Sum.inr b => (PT4.Dim.emb b.1) (PT4.Cap.cap (PT4.Cap.fam b.2.1).1 (PT4.Cap.fce b.2))
```

Uses: [`PT4.Cap.fce`](#def-pt4-cap-fce), [`PT4.Dim.pv`](#def-pt4-dim-pv), [`PT4.Dim.Sp`](#def-pt4-dim-sp), [`PT4.Cap.fam`](#def-pt4-cap-fam), [`PT4.Cap.cap`](#def-pt4-cap-cap), [`PT4.Dim.Bs`](#def-pt4-dim-bs-2), [`PT4.Cap.Kind`](#def-pt4-cap-kind), [`PT4.Dim.emb`](#def-pt4-dim-emb), [`PT4.Cap.E5`](#def-pt4-cap-e5).

<a id="def-pt4-dim-fvd"></a>
**`PT4.Dim.FVd`** (line 93). The cell is in no hole of a pair cap.

```lean
def PT4.Dim.FVd : {m n : ℕ} → PT4.Dim.Ce (m + 1) n → Prop :=
fun {m n : ℕ} (t : PT4.Dim.Ce (m + 1) n) ↦ ∀ (l : Fin m), PT4.Cap.FV (t 0, t l.succ)
```

Uses: [`PT4.Cap.FV`](#def-pt4-cap-fv), [`PT4.Dim.Ce`](#def-pt4-dim-ce).

<a id="def-pt4-dim-fr"></a>
**`PT4.Dim.Fr`** (line 95). The free region: all classes t_0 - 3 t_l are in 52, .., n - 5.

```lean
def PT4.Dim.Fr : {m n : ℕ} → PT4.Dim.Ce (m + 1) n → Prop :=
fun {m n : ℕ} (t : PT4.Dim.Ce (m + 1) n) ↦ ∀ (l : Fin m), ∃ (c : ℕ), 52 ≤ c ∧ c + 5 ≤ n ∧ t 0 - 3 * t l.succ = ↑c
```

Uses: [`PT4.Dim.Ce`](#def-pt4-dim-ce).

<a id="def-pt4-dim-vd"></a>
**`PT4.Dim.Vd`** (line 118). The labels of all vertices in an even dimension: the forced vectors and the general caps.

```lean
@[reducible] def PT4.Dim.Vd : ℕ → ℕ → Type → Type :=
fun (m n : ℕ) (κ : Type) ↦ PT4.Dim.Bs m n ⊕ κ
```

Uses: [`PT4.Dim.Bs`](#def-pt4-dim-bs-2).

<a id="def-pt4-dim-gd"></a>
**`PT4.Dim.gd`** (line 119). The vectors with the labels `Vd`: the forced vectors and the general caps `w`.

```lean
def PT4.Dim.gd : (n : ℕ) → {m : ℕ} → {κ : Type} → (κ → PT4.Dim.Sp (m + 1)) → PT4.Dim.Vd m n κ → PT4.Dim.Sp (m + 1) :=
fun (n : ℕ) {m : ℕ} {κ : Type} (w : κ → PT4.Dim.Sp (m + 1)) ↦ Sum.elim PT4.Dim.bs w
```

Uses: [`PT4.Dim.Sp`](#def-pt4-dim-sp), [`PT4.Dim.bs`](#def-pt4-dim-bs), [`PT4.Dim.Bs`](#def-pt4-dim-bs-2), [`PT4.Dim.Vd`](#def-pt4-dim-vd).

<a id="def-pt4-dim-vl"></a>
**`PT4.Dim.Vl`** (line 120). The cell `t` is valid in an even dimension: it is in no hole of a pair cap, and its form is `≥ 0` at each general cap.

```lean
def PT4.Dim.Vl : {m n : ℕ} → {κ : Type} → (κ → PT4.Dim.Sp (m + 1)) → PT4.Dim.Ce (m + 1) n → Prop :=
fun {m n : ℕ} {κ : Type} (w : κ → PT4.Dim.Sp (m + 1)) (t : PT4.Dim.Ce (m + 1) n) ↦
  PT4.Dim.FVd t ∧ ∀ (a : κ), 0 ≤ (PT4.Dim.TT t) (w a)
```

Uses: [`PT4.Dim.Sp`](#def-pt4-dim-sp), [`PT4.Dim.Ce`](#def-pt4-dim-ce), [`PT4.Dim.TT`](#def-pt4-dim-tt), [`PT4.Dim.FVd`](#def-pt4-dim-fvd).

<a id="def-pt4-dim-adme"></a>
**`PT4.Dim.AdmE`** (line 122). The conditions of Definition 3.2 on the general caps `w` for even `d`, that is, (i) and (ii), in the form that the proofs use; `CountingPolytopes/AdmissibleCaps.lean` joins it to the printed form.

```lean
structure PT4.Dim.AdmE (n : ℕ) {m : ℕ} {κ : Type} (w : κ → PT4.Dim.Sp (m + 1)) : Prop
number of parameters: 4
fields:
  PT4.Dim.AdmE.ht : ∀ (a : κ), 0 < (w a).2
  PT4.Dim.AdmE.ne : ∀ (a : κ), ∃ (t : PT4.Dim.Ce (m + 1) n), (PT4.Dim.TT t) (w a) < 0
  PT4.Dim.AdmE.dj : ∀ (a b : κ) (t : PT4.Dim.Ce (m + 1) n), (PT4.Dim.TT t) (w a) < 0 → (PT4.Dim.TT t) (w b) < 0 → a = b
  PT4.Dim.AdmE.fr : ∀ (a : κ) (t : PT4.Dim.Ce (m + 1) n), (PT4.Dim.TT t) (w a) < 0 → PT4.Dim.Fr t
  PT4.Dim.AdmE.ker : ∀ (a : κ) (x : PT4.Dim.Sp (m + 1)),
      (∀ (t : PT4.Dim.Ce (m + 1) n), PT4.Dim.Vl w t → (PT4.Dim.TT t) (w a) = 0 → (PT4.Dim.TT t) x = 0) →
        ∃ (c : ℝ), x = c • w a
constructor:
  PT4.Dim.AdmE.mk {n m : ℕ} {κ : Type} {w : κ → PT4.Dim.Sp (m + 1)} (ht : ∀ (a : κ), 0 < (w a).2)
    (ne : ∀ (a : κ), ∃ (t : PT4.Dim.Ce (m + 1) n), (PT4.Dim.TT t) (w a) < 0)
    (dj : ∀ (a b : κ) (t : PT4.Dim.Ce (m + 1) n), (PT4.Dim.TT t) (w a) < 0 → (PT4.Dim.TT t) (w b) < 0 → a = b)
    (fr : ∀ (a : κ) (t : PT4.Dim.Ce (m + 1) n), (PT4.Dim.TT t) (w a) < 0 → PT4.Dim.Fr t)
    (ker :
      ∀ (a : κ) (x : PT4.Dim.Sp (m + 1)),
        (∀ (t : PT4.Dim.Ce (m + 1) n), PT4.Dim.Vl w t → (PT4.Dim.TT t) (w a) = 0 → (PT4.Dim.TT t) x = 0) →
          ∃ (c : ℝ), x = c • w a) :
    PT4.Dim.AdmE n w
```

Uses: [`PT4.Dim.Vl`](#def-pt4-dim-vl), [`PT4.Dim.Sp`](#def-pt4-dim-sp), [`PT4.Dim.Ce`](#def-pt4-dim-ce), [`PT4.Dim.Fr`](#def-pt4-dim-fr), [`PT4.Dim.TT`](#def-pt4-dim-tt).

<a id="def-pt4-dim-to"></a>
**`PT4.Dim.TO`** (line 132). The form of a cell with a sign: `false` is +, `true` is -.

```lean
def PT4.Dim.TO : {k n : ℕ} → PT4.Dim.Ce k n × Bool → Module.Dual ℝ (PT4.Dim.Sp k × ℝ) :=
fun {k n : ℕ} (s : PT4.Dim.Ce k n × Bool) ↦
  PT4.Dim.TT s.1 ∘ₗ LinearMap.fst ℝ (PT4.Dim.Sp k) ℝ + if s.2 = true then LinearMap.snd ℝ (PT4.Dim.Sp k) ℝ else 0
```

Uses: [`PT4.Dim.Sp`](#def-pt4-dim-sp), [`PT4.Dim.Ce`](#def-pt4-dim-ce), [`PT4.Dim.TT`](#def-pt4-dim-tt).

<a id="def-pt4-dim-ap"></a>
**`PT4.Dim.ap`** (line 137). The two apexes.

```lean
def PT4.Dim.ap : (k : ℕ) → Bool → PT4.Dim.Sp k × ℝ :=
fun (k : ℕ) (x : Bool) ↦
  match x with
  | false => (0, 1)
  | true => (PT4.Dim.ctrS k, -1)
```

Uses: [`PT4.Dim.Sp`](#def-pt4-dim-sp), [`PT4.Dim.ctrS`](#def-pt4-dim-ctrs).

<a id="def-pt4-dim-vo"></a>
**`PT4.Dim.Vo`** (line 141). The labels of all vertices in an odd dimension: the two apexes, the forced vectors and the general caps.

```lean
@[reducible] def PT4.Dim.Vo : ℕ → ℕ → Type → Type :=
fun (m n : ℕ) (κ : Type) ↦ (Bool ⊕ PT4.Dim.Bs m n) ⊕ κ
```

Uses: [`PT4.Dim.Bs`](#def-pt4-dim-bs-2).

<a id="def-pt4-dim-go"></a>
**`PT4.Dim.go`** (line 142). The vectors with the labels `Vo`: the two apexes, the forced vectors with 0 in the added coordinate, and the general caps `w`.

```lean
def PT4.Dim.go : (n : ℕ) →
  {m : ℕ} → {κ : Type} → (κ → PT4.Dim.Sp (m + 1) × ℝ) → PT4.Dim.Vo m n κ → PT4.Dim.Sp (m + 1) × ℝ :=
fun (n : ℕ) {m : ℕ} {κ : Type} (w : κ → PT4.Dim.Sp (m + 1) × ℝ) ↦
  Sum.elim (Sum.elim (PT4.Dim.ap (m + 1)) fun (a : PT4.Dim.Bs m n) ↦ (PT4.Dim.bs a, 0)) w
```

Uses: [`PT4.Dim.ap`](#def-pt4-dim-ap), [`PT4.Dim.Sp`](#def-pt4-dim-sp), [`PT4.Dim.Vo`](#def-pt4-dim-vo), [`PT4.Dim.bs`](#def-pt4-dim-bs), [`PT4.Dim.Bs`](#def-pt4-dim-bs-2).

<a id="def-pt4-dim-vlo"></a>
**`PT4.Dim.Vlo`** (line 144). The cell with a sign is valid in an odd dimension: the cell is in no hole of a pair cap, and its form is `≥ 0` at each general cap.

```lean
def PT4.Dim.Vlo : {m n : ℕ} → {κ : Type} → (κ → PT4.Dim.Sp (m + 1) × ℝ) → PT4.Dim.Ce (m + 1) n × Bool → Prop :=
fun {m n : ℕ} {κ : Type} (w : κ → PT4.Dim.Sp (m + 1) × ℝ) (s : PT4.Dim.Ce (m + 1) n × Bool) ↦
  PT4.Dim.FVd s.1 ∧ ∀ (a : κ), 0 ≤ (PT4.Dim.TO s) (w a)
```

Uses: [`PT4.Dim.TO`](#def-pt4-dim-to), [`PT4.Dim.Sp`](#def-pt4-dim-sp), [`PT4.Dim.Ce`](#def-pt4-dim-ce), [`PT4.Dim.FVd`](#def-pt4-dim-fvd).

<a id="def-pt4-dim-lk"></a>
**`PT4.Dim.Lk`** (line 146). A linking cap: on the valid cells of each sign it is determined by its level set.

```lean
def PT4.Dim.Lk : ℕ → {m : ℕ} → {κ : Type} → (κ → PT4.Dim.Sp (m + 1) × ℝ) → κ → Prop :=
fun (n : ℕ) {m : ℕ} {κ : Type} (w : κ → PT4.Dim.Sp (m + 1) × ℝ) (a : κ) ↦
  (w a).2 ≠ 0 ∧
    (∀ (x : PT4.Dim.Sp (m + 1)),
        (∀ (t : PT4.Dim.Ce (m + 1) n),
            PT4.Dim.Vlo w (t, false) → (PT4.Dim.TO (t, false)) (w a) = 0 → (PT4.Dim.TT t) x = 0) →
          ∃ (c : ℝ), x = c • (w a).1) ∧
      ∀ (x : PT4.Dim.Sp (m + 1)),
        (∀ (t : PT4.Dim.Ce (m + 1) n),
            PT4.Dim.Vlo w (t, true) → (PT4.Dim.TO (t, true)) (w a) = 0 → (PT4.Dim.TT t) x = 0) →
          ∃ (c : ℝ), x = c • ((w a).1 + (w a).2 • PT4.Dim.ctrS (m + 1))
```

Uses: [`PT4.Dim.Vlo`](#def-pt4-dim-vlo), [`PT4.Dim.TO`](#def-pt4-dim-to), [`PT4.Dim.Sp`](#def-pt4-dim-sp), [`PT4.Dim.ctrS`](#def-pt4-dim-ctrs), [`PT4.Dim.Ce`](#def-pt4-dim-ce), [`PT4.Dim.TT`](#def-pt4-dim-tt).

<a id="def-pt4-dim-admo"></a>
**`PT4.Dim.AdmO`** (line 152). The conditions of Definition 3.2 on the general caps `w` for odd `d`, that is, (i) to (iii), in the form that the proofs use; `CountingPolytopes/AdmissibleCaps.lean` joins it to the printed form.

```lean
structure PT4.Dim.AdmO (n : ℕ) {m : ℕ} {κ : Type} (w : κ → PT4.Dim.Sp (m + 1) × ℝ) : Prop
number of parameters: 4
fields:
  PT4.Dim.AdmO.ht : ∀ (a : κ), 0 < 2 * (w a).1.2 + (w a).2
  PT4.Dim.AdmO.ne : ∀ (a : κ), ∃ (s : PT4.Dim.Ce (m + 1) n × Bool), (PT4.Dim.TO s) (w a) < 0
  PT4.Dim.AdmO.dj : ∀ (a b : κ) (s : PT4.Dim.Ce (m + 1) n × Bool),
      (PT4.Dim.TO s) (w a) < 0 → (PT4.Dim.TO s) (w b) < 0 → a = b
  PT4.Dim.AdmO.fr : ∀ (a : κ) (s : PT4.Dim.Ce (m + 1) n × Bool), (PT4.Dim.TO s) (w a) < 0 → PT4.Dim.Fr s.1
  PT4.Dim.AdmO.ker : ∀ (a : κ) (x : PT4.Dim.Sp (m + 1) × ℝ),
      (∀ (s : PT4.Dim.Ce (m + 1) n × Bool), PT4.Dim.Vlo w s → (PT4.Dim.TO s) (w a) = 0 → (PT4.Dim.TO s) x = 0) →
        ∃ (c : ℝ), x = c • w a
  PT4.Dim.AdmO.lk : ∃ (a : κ) (b : κ),
      PT4.Dim.Lk n w a ∧ PT4.Dim.Lk n w b ∧ ∀ (r s : ℝ), r • (w a).1.1 = s • (w b).1.1 → r = 0 ∧ s = 0
constructor:
  PT4.Dim.AdmO.mk {n m : ℕ} {κ : Type} {w : κ → PT4.Dim.Sp (m + 1) × ℝ} (ht : ∀ (a : κ), 0 < 2 * (w a).1.2 + (w a).2)
    (ne : ∀ (a : κ), ∃ (s : PT4.Dim.Ce (m + 1) n × Bool), (PT4.Dim.TO s) (w a) < 0)
    (dj : ∀ (a b : κ) (s : PT4.Dim.Ce (m + 1) n × Bool), (PT4.Dim.TO s) (w a) < 0 → (PT4.Dim.TO s) (w b) < 0 → a = b)
    (fr : ∀ (a : κ) (s : PT4.Dim.Ce (m + 1) n × Bool), (PT4.Dim.TO s) (w a) < 0 → PT4.Dim.Fr s.1)
    (ker :
      ∀ (a : κ) (x : PT4.Dim.Sp (m + 1) × ℝ),
        (∀ (s : PT4.Dim.Ce (m + 1) n × Bool), PT4.Dim.Vlo w s → (PT4.Dim.TO s) (w a) = 0 → (PT4.Dim.TO s) x = 0) →
          ∃ (c : ℝ), x = c • w a)
    (lk :
      ∃ (a : κ) (b : κ),
        PT4.Dim.Lk n w a ∧ PT4.Dim.Lk n w b ∧ ∀ (r s : ℝ), r • (w a).1.1 = s • (w b).1.1 → r = 0 ∧ s = 0) :
    PT4.Dim.AdmO n w
```

Uses: [`PT4.Dim.Lk`](#def-pt4-dim-lk), [`PT4.Dim.Vlo`](#def-pt4-dim-vlo), [`PT4.Dim.TO`](#def-pt4-dim-to), [`PT4.Dim.Sp`](#def-pt4-dim-sp), [`PT4.Dim.Ce`](#def-pt4-dim-ce), [`PT4.Dim.Fr`](#def-pt4-dim-fr).

### File `Library/CapsFour/Defs.lean`

<a id="def-pt4-cap-fce"></a>
**`PT4.Cap.fce`** (line 33). The centre of a forced cap (family, row).

```lean
def PT4.Cap.fce : {n : ℕ} → Fin 8 × ZMod n → PT4.Cap.Cl n :=
fun {n : ℕ} (a : Fin 8 × ZMod n) ↦ (3 * a.2 + ↑(PT4.Cap.fam a.1).2, a.2)
```

Uses: [`PT4.Cap.Cl`](#def-pt4-cap-cl), [`PT4.Cap.fam`](#def-pt4-cap-fam), [`PT4.Cap.Kind`](#def-pt4-cap-kind).

<a id="def-pt4-cap-fv"></a>
**`PT4.Cap.FV`** (line 36). The cell is in no hole of a forced cap.

```lean
def PT4.Cap.FV : {n : ℕ} → PT4.Cap.Cl n → Prop :=
fun {n : ℕ} (s : PT4.Cap.Cl n) ↦ ∀ (a : Fin 8 × ZMod n), ¬PT4.Cap.InHole (PT4.Cap.fam a.1).1 (PT4.Cap.fce a) s
```

Uses: [`PT4.Cap.fce`](#def-pt4-cap-fce), [`PT4.Cap.InHole`](#def-pt4-cap-inhole), [`PT4.Cap.Cl`](#def-pt4-cap-cl), [`PT4.Cap.fam`](#def-pt4-cap-fam), [`PT4.Cap.Kind`](#def-pt4-cap-kind).

### File `Library/CompanionPaper/Definitions.lean`

<a id="def-uniquepolytopes-challenge-ispolytope"></a>
**`UniquePolytopes.Challenge.IsPolytope`** (line 25). `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.

```lean
def UniquePolytopes.Challenge.IsPolytope : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦ affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v
```

<a id="def-uniquepolytopes-challenge-isface"></a>
**`UniquePolytopes.Challenge.IsFace`** (line 29). `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.

```lean
def UniquePolytopes.Challenge.IsFace : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Set ι → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) ↦
  ∃ (b : ℝ) (a : Fin d → ℝ),
    (∀ (i : ι), 0 ≤ b + ∑ k : Fin d, a k * v i k) ∧ Z = {i : ι | b + ∑ k : Fin d, a k * v i k = 0}
```

<a id="def-uniquepolytopes-challenge-iscombiso"></a>
**`UniquePolytopes.Challenge.IsCombIso`** (line 34). The bijection `σ` of the vertices is an isomorphism of the face lattices.

```lean
def UniquePolytopes.Challenge.IsCombIso : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → ι ≃ κ → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) ↦
  ∀ (Z : Set ι), UniquePolytopes.Challenge.IsFace v Z ↔ UniquePolytopes.Challenge.IsFace w (⇑σ '' Z)
```

Uses: [`UniquePolytopes.Challenge.IsFace`](#def-uniquepolytopes-challenge-isface).

<a id="def-uniquepolytopes-challenge-combequiv"></a>
**`UniquePolytopes.Challenge.CombEquiv`** (line 38). Combinatorial equivalence: the face lattices are isomorphic.

```lean
def UniquePolytopes.Challenge.CombEquiv : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) ↦
  ∃ (σ : ι ≃ κ), UniquePolytopes.Challenge.IsCombIso v w σ
```

Uses: [`UniquePolytopes.Challenge.IsCombIso`](#def-uniquepolytopes-challenge-iscombiso).

<a id="def-uniquepolytopes-challenge-isprojiso"></a>
**`UniquePolytopes.Challenge.IsProjIso`** (line 42). `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.

```lean
def UniquePolytopes.Challenge.IsProjIso : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → ι ≃ κ → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) ↦
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (k : ι → ℝ), ∀ (i : ι), 0 < k i ∧ g (1, v i) = k i • (1, w (σ i))
```

<a id="def-uniquepolytopes-challenge-projectivelyunique"></a>
**`UniquePolytopes.Challenge.ProjectivelyUnique`** (line 48). `v` is projectively unique: each isomorphism from its face lattice to the face lattice of a polytope is induced by a projective map.

```lean
def UniquePolytopes.Challenge.ProjectivelyUnique : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ),
    UniquePolytopes.Challenge.IsPolytope w →
      ∀ (σ : ι ≃ κ), UniquePolytopes.Challenge.IsCombIso v w σ → UniquePolytopes.Challenge.IsProjIso v w σ
```

Uses: [`UniquePolytopes.Challenge.IsPolytope`](#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.IsCombIso`](#def-uniquepolytopes-challenge-iscombiso), [`UniquePolytopes.Challenge.IsProjIso`](#def-uniquepolytopes-challenge-isprojiso).

<a id="def-uniquepolytopes-challenge-hasrealizationover"></a>
**`UniquePolytopes.Challenge.HasRealizationOver`** (line 52). `v` has a realization over the subfield `L` of `ℝ`: a polytope with the same face lattice whose vertices have all coordinates in `L`.

```lean
def UniquePolytopes.Challenge.HasRealizationOver : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Subfield ℝ → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (L : Subfield ℝ) ↦
  ∃ (κ : Type) (x : Fintype κ) (w : κ → Fin d → ℝ),
    UniquePolytopes.Challenge.IsPolytope w ∧ UniquePolytopes.Challenge.CombEquiv v w ∧ ∀ (i : κ) (j : Fin d), w i j ∈ L
```

Uses: [`UniquePolytopes.Challenge.IsPolytope`](#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.CombEquiv`](#def-uniquepolytopes-challenge-combequiv).

### File `Library/CompanionPaper/TypeNumbers.lean`

<a id="def-uniquepolytopes-remark13-pol"></a>
**`UniquePolytopes.Remark13.Pol`** (line 48). The labelled `d`-polytopes with `N` vertices: the vertices are named by `0, .., N - 1`.

```lean
@[reducible] def UniquePolytopes.Remark13.Pol : ℕ → ℕ → Type :=
fun (N d : ℕ) ↦ { p : Fin N → Fin d → ℝ // PU6.IsPolytope p }
```

Uses: [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-uniquepolytopes-remark13-labelled"></a>
**`UniquePolytopes.Remark13.Labelled`** (line 51). The labelled types: a labelled type is the family of the vertex sets of the faces.

```lean
def UniquePolytopes.Remark13.Labelled : (N : ℕ) → ℕ → Set (Set (Set (Fin N))) :=
fun (N d : ℕ) ↦
  {T : Set (Set (Fin N)) | ∃ (p : UniquePolytopes.Remark13.Pol N d), T = {Z : Set (Fin N) | PU6.IsFace (↑p) Z}}
```

Uses: [`PU6.IsFace`](#def-pu6-isface), [`UniquePolytopes.Remark13.Pol`](#def-uniquepolytopes-remark13-pol), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-uniquepolytopes-remark13-typesetoid"></a>
**`UniquePolytopes.Remark13.typeSetoid`** (line 64). Two polytopes have the same type if their face lattices are isomorphic.

```lean
@[instance_reducible] def UniquePolytopes.Remark13.typeSetoid : (N d : ℕ) → Setoid (UniquePolytopes.Remark13.Pol N d) :=
fun (N d : ℕ) ↦
  { r := fun (p q : UniquePolytopes.Remark13.Pol N d) ↦ PU6.CombEquiv ↑p ↑q,
    iseqv := UniquePolytopes.Remark13.typeSetoid._proof_1 N d }
```

Uses: [`PU6.CombEquiv`](#def-pu6-combequiv), [`UniquePolytopes.Remark13.Pol`](#def-uniquepolytopes-remark13-pol), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-uniquepolytopes-remark13-types"></a>
**`UniquePolytopes.Remark13.Types`** (line 67). The types without labels of the `d`-polytopes with `N` vertices.

```lean
@[reducible] def UniquePolytopes.Remark13.Types : ℕ → ℕ → Type :=
fun (N d : ℕ) ↦ Quotient (UniquePolytopes.Remark13.typeSetoid N d)
```

Uses: [`UniquePolytopes.Remark13.Pol`](#def-uniquepolytopes-remark13-pol), [`UniquePolytopes.Remark13.typeSetoid`](#def-uniquepolytopes-remark13-typesetoid).

<a id="def-uniquepolytopes-remark13-labellednumber"></a>
**`UniquePolytopes.Remark13.labelledNumber`** (line 70). The number of the labelled types.

```lean
def UniquePolytopes.Remark13.labelledNumber : ℕ → ℕ → ℕ :=
fun (N d : ℕ) ↦ (UniquePolytopes.Remark13.Labelled N d).ncard
```

Uses: [`UniquePolytopes.Remark13.Labelled`](#def-uniquepolytopes-remark13-labelled).

<a id="def-uniquepolytopes-remark13-uniquenumber"></a>
**`UniquePolytopes.Remark13.uniqueNumber`** (line 74). The number of the types without labels of the projectively unique polytopes.

```lean
def UniquePolytopes.Remark13.uniqueNumber : ℕ → ℕ → ℕ :=
fun (N d : ℕ) ↦
  {t : UniquePolytopes.Remark13.Types N d |
      ∃ (p : UniquePolytopes.Remark13.Pol N d), PU6.ProjectivelyUnique ↑p ∧ t = ⟦p⟧}.ncard
```

Uses: [`UniquePolytopes.Remark13.Types`](#def-uniquepolytopes-remark13-types), [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique), [`UniquePolytopes.Remark13.Pol`](#def-uniquepolytopes-remark13-pol), [`UniquePolytopes.Remark13.typeSetoid`](#def-uniquepolytopes-remark13-typesetoid), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-uniquepolytopes-remark13-alon-theorem-5-1"></a>
**`UniquePolytopes.Remark13.Alon_Theorem_5_1`** (line 132). The statement of a published theorem, Alon 1986, Theorem 5.1: an upper bound for the number of the labelled types. `SignPatterns.alon` proves it. No theorem of `CLAIMS.tsv` assumes it; only the library theorem `UniquePolytopes.Remark13.remark_1_3_comparison` has it as an assumption.

```lean
def UniquePolytopes.Remark13.Alon_Theorem_5_1 : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    ∀ (ε : ℝ),
      0 < ε → ∃ (N0 : ℕ), ∀ (N : ℕ), N0 ≤ N → ↑(UniquePolytopes.Remark13.labelledNumber N d) ≤ ↑N ^ ((↑d ^ 2 + ε) * ↑N)
```

Uses: [`UniquePolytopes.Remark13.labelledNumber`](#def-uniquepolytopes-remark13-labellednumber).

### File `Library/DimSix/Main.lean`

<a id="def-pu6-ispolytope"></a>
**`PU6.IsPolytope`** (line 54). `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.

```lean
def PU6.IsPolytope : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦ affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v
```

<a id="def-pu6-isface"></a>
**`PU6.IsFace`** (line 58). `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.

```lean
def PU6.IsFace : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Set ι → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) ↦
  ∃ (b : ℝ) (a : Fin d → ℝ),
    (∀ (i : ι), 0 ≤ b + ∑ k : Fin d, a k * v i k) ∧ Z = {i : ι | b + ∑ k : Fin d, a k * v i k = 0}
```

<a id="def-pu6-iscombiso"></a>
**`PU6.IsCombIso`** (line 62). The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.

```lean
def PU6.IsCombIso : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → ι ≃ κ → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) ↦
  ∀ (Z : Set ι), PU6.IsFace v Z ↔ PU6.IsFace w (⇑σ '' Z)
```

Uses: [`PU6.IsFace`](#def-pu6-isface).

<a id="def-pu6-combequiv"></a>
**`PU6.CombEquiv`** (line 66). Combinatorial equivalence.

```lean
def PU6.CombEquiv : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) ↦ ∃ (σ : ι ≃ κ), PU6.IsCombIso v w σ
```

Uses: [`PU6.IsCombIso`](#def-pu6-iscombiso).

<a id="def-pu6-isprojiso"></a>
**`PU6.IsProjIso`** (line 70). A projective transformation carries each vertex `v i` to the vertex `w (σ i)`: an invertible linear map of `ℝ × ℝ^d` carries the homogenized vertex `(1, v i)` to a positive multiple of the homogenized vertex `(1, w (σ i))`, for each `i`.

```lean
def PU6.IsProjIso : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → ι ≃ κ → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) ↦
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (k : ι → ℝ), ∀ (i : ι), 0 < k i ∧ g (1, v i) = k i • (1, w (σ i))
```

<a id="def-pu6-projectivelyunique"></a>
**`PU6.ProjectivelyUnique`** (line 80). A polytope is projectively unique when the projective transformations act transitively on its realizations with labelled vertices: for each polytope `w` and each isomorphism `σ` of the face lattices, a projective transformation carries `v i` to `w (σ i)` for all `i`.

```lean
def PU6.ProjectivelyUnique : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ),
    PU6.IsPolytope w → ∀ (σ : ι ≃ κ), PU6.IsCombIso v w σ → PU6.IsProjIso v w σ
```

Uses: [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PU6.IsProjIso`](#def-pu6-isprojiso), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-pu6-hpu"></a>
**`PU6.HPU`** (line 96). Homogeneous projective uniqueness (strong form: only one direction of the face correspondence is used).

```lean
def PU6.HPU : {ι E : Type} → [inst : AddCommGroup E] → [_root_.Module ℝ E] → (ι → E) → Prop :=
fun {ι E : Type} [AddCommGroup E] [_root_.Module ℝ E] (x : ι → E) ↦
  ∀ (E' : Type) [inst_2 : AddCommGroup E'] [inst_3 : _root_.Module ℝ E'] [FiniteDimensional ℝ E'],
    Module.finrank ℝ E' = Module.finrank ℝ E →
      ∀ (x' : ι → E'),
        (∀ (H : Module.Dual ℝ E),
            (∀ (i : ι), 0 ≤ H (x i)) →
              ∃ (H' : Module.Dual ℝ E'), ∀ (i : ι), 0 ≤ H' (x' i) ∧ (H' (x' i) = 0 ↔ H (x i) = 0)) →
          ∃ (g : E ≃ₗ[ℝ] E') (k : ι → ℝ), ∀ (i : ι), 0 < k i ∧ x' i = k i • g (x i)
```

<a id="def-pu6-hpoly"></a>
**`PU6.HPoly`** (line 103). Homogeneous polytopes: the vectors span, lie in an open half-space, and each of them is an exposed ray.

```lean
structure PU6.HPoly {ι E : Type} [AddCommGroup E] [_root_.Module ℝ E] (x : ι → E) : Prop
number of parameters: 5
fields:
  PU6.HPoly.span : Submodule.span ℝ (Set.range x) = ⊤
  PU6.HPoly.pos : ∃ (l : Module.Dual ℝ E), ∀ (i : ι), 0 < l (x i)
  PU6.HPoly.vert : ∀ (i : ι), ∃ (H : Module.Dual ℝ E), H (x i) = 0 ∧ ∀ (j : ι), j ≠ i → 0 < H (x j)
constructor:
  PU6.HPoly.mk {ι E : Type} [AddCommGroup E] [_root_.Module ℝ E] {x : ι → E} (span : Submodule.span ℝ (Set.range x) = ⊤)
    (pos : ∃ (l : Module.Dual ℝ E), ∀ (i : ι), 0 < l (x i))
    (vert : ∀ (i : ι), ∃ (H : Module.Dual ℝ E), H (x i) = 0 ∧ ∀ (j : ι), j ≠ i → 0 < H (x j)) : PU6.HPoly x
```

### File `Library/Hub/Defs.lean`

<a id="def-pt4-hubn-v"></a>
**`PT4.HubN.V`** (line 39). The names of the vertices of the table `H_n` of Section 8.1 of the paper: `s i` for the fixed vertices, `A k` and `Z k` for the vertices of the two chains.

```lean
inductive PT4.HubN.V : Type
number of parameters: 0
constructors:
PT4.HubN.V.s : ℕ → PT4.HubN.V
PT4.HubN.V.A : ℕ → PT4.HubN.V
PT4.HubN.V.Z : ℕ → PT4.HubN.V
```

<a id="def-pt4-hubn-f"></a>
**`PT4.HubN.F`** (line 42). The names of the rows of the table `H_n` of Section 8.1 of the paper: `f i` for the fixed rows, `L k` and `M k` for the two chains of rows, and the closing rows `Om` (`J` in the paper), `W` and `U`.

```lean
inductive PT4.HubN.F : Type
number of parameters: 0
constructors:
PT4.HubN.F.f : ℕ → PT4.HubN.F
PT4.HubN.F.L : ℕ → PT4.HubN.F
PT4.HubN.F.M : ℕ → PT4.HubN.F
PT4.HubN.F.Om : PT4.HubN.F
PT4.HubN.F.W : PT4.HubN.F
PT4.HubN.F.U : PT4.HubN.F
```

<a id="def-pt4-hubn-ts"></a>
**`PT4.HubN.tS`** (line 45). Fixed points on the fixed forms.

```lean
def PT4.HubN.tS : ℕ → List ℕ :=
fun (x : ℕ) ↦
  match x with
  | 0 => [0, 4, 5, 6, 7]
  | 1 => [5, 7, 10, 11, 13]
  | 2 => [1, 4]
  | 3 => [4, 5, 6]
  | 4 => [0, 1, 2, 3, 4, 5, 9, 10, 12]
  | 5 => [0, 1, 4, 6]
  | 6 => [0, 1, 13]
  | 7 => [2, 3]
  | 8 => [2, 3, 13, 14]
  | 9 => [2, 3, 8, 13, 14]
  | 10 => [2, 3, 8]
  | 11 => [2, 6, 7, 8, 9, 12, 14]
  | 12 => [2, 3, 6, 7, 12]
  | 13 => [6, 7, 8, 9, 11, 14]
  | 14 => [13, 14]
  | 15 => [5, 6, 7, 10, 11]
  | 16 => [8, 9, 10, 11]
  | 17 => [8, 9, 10]
  | 18 => [3, 10, 13]
  | 19 => [3, 9, 10, 11, 12, 13]
  | 20 => [7, 9, 11, 12]
  | x => []
```

<a id="def-pt4-hubn-ta"></a>
**`PT4.HubN.tA`** (line 52). Points A_k on the fixed forms 2, 3, ...

```lean
def PT4.HubN.tA : ℕ → List ℕ :=
fun (x : ℕ) ↦
  match x with
  | 5 => [0, 1]
  | 6 => [1, 2]
  | 7 => [0, 1]
  | 8 => [1]
  | 9 => [2]
  | 10 => [2, 3]
  | 12 => [0]
  | 14 => [2]
  | 18 => [2, 3]
  | 19 => [0, 1]
  | 20 => [0]
  | x => []
```

<a id="def-pt4-hubn-tz"></a>
**`PT4.HubN.tZ`** (line 57). Points Z_k on the fixed forms other than 2 and 3 (which hold all of them).

```lean
def PT4.HubN.tZ : ℕ → List ℕ :=
fun (x : ℕ) ↦
  match x with
  | 5 => [0]
  | 6 => [0, 1]
  | 7 => [0, 1]
  | 8 => [1]
  | 9 => [2]
  | 10 => [2, 3]
  | 11 => [0, 1]
  | 12 => [0]
  | 13 => [1, 2]
  | 14 => [1, 2]
  | 15 => [2, 3]
  | 16 => [2, 3]
  | 17 => [3, 4]
  | x => []
```

<a id="def-pt4-hubn-ok"></a>
**`PT4.HubN.Ok`** (line 62). The vertices and forms that are present at length n.

```lean
def PT4.HubN.Ok : ℕ → PT4.HubN.V → Prop :=
fun (n : ℕ) (x : PT4.HubN.V) ↦
  match x with
  | PT4.HubN.V.s i => i < 15
  | PT4.HubN.V.A k => 2 * k ≤ n + 1
  | PT4.HubN.V.Z k => 2 * k ≤ n
```

Uses: [`PT4.HubN.V`](#def-pt4-hubn-v).

<a id="def-pt4-hubn-okf"></a>
**`PT4.HubN.OkF`** (line 66). The form with this name is present at the length `n`: `f i` for `i < 21`, `L k` for `1 ≤ k` and `2k + 2 ≤ n`, `M k` for `3 ≤ k` and `2k + 1 ≤ n`, `Om` always, `W` for even `n`, `U` for odd `n`.

```lean
def PT4.HubN.OkF : ℕ → PT4.HubN.F → Prop :=
fun (n : ℕ) (x : PT4.HubN.F) ↦
  match x with
  | PT4.HubN.F.f i => i < 21
  | PT4.HubN.F.L k => 1 ≤ k ∧ 2 * k + 2 ≤ n
  | PT4.HubN.F.M k => 3 ≤ k ∧ 2 * k + 1 ≤ n
  | PT4.HubN.F.Om => True
  | PT4.HubN.F.W => n % 2 = 0
  | PT4.HubN.F.U => n % 2 = 1
```

Uses: [`PT4.HubN.F`](#def-pt4-hubn-f).

### File `Library/Hub/State.lean`

<a id="def-pt4-hubn-evz"></a>
**`PT4.HubN.evZ`** (line 53). The value at a real number of the polynomial with the given list of integer coefficients; the constant term is first.

```lean
def PT4.HubN.evZ : List ℤ → ℝ → ℝ :=
fun (x : List ℤ) (x_1 : ℝ) ↦ List.brecOn (motive := fun (x : List ℤ) ↦ ℝ → ℝ) x PT4.HubN.evZ._f x_1
```

<a id="def-pt4-hubn-e1"></a>
**`PT4.HubN.E1`** (line 407). First equation (y9 on the form of A0, A1, y7, y8).

```lean
def PT4.HubN.E1 : ℝ → ℝ → ℝ → ℝ :=
fun (H D s : ℝ) ↦
  -H ^ 5 - 4 * H ^ 4 * D - 5 * H ^ 3 * D ^ 2 + 3 * H ^ 3 * D + H ^ 2 * D ^ 4 * s - 2 * H ^ 2 * D ^ 3 +
                  7 * H ^ 2 * D ^ 2 +
                2 * H * D ^ 5 * s +
              H * D ^ 4 * s +
            3 * H * D ^ 3 -
          2 * H * D ^ 2 +
        D ^ 6 * s +
      D ^ 4 * s -
    D ^ 3
```

<a id="def-pt4-hubn-e2"></a>
**`PT4.HubN.E2`** (line 409). Second equation (y9 on G1 - G1(A0) alpha).

```lean
def PT4.HubN.E2 : ℝ → ℝ → ℝ → ℝ :=
fun (H D s : ℝ) ↦
  -H ^ 4 * D ^ 2 + H ^ 3 * D ^ 4 * s - 2 * H ^ 3 * D ^ 3 + H ^ 3 * D ^ 2 * s + H ^ 3 * D ^ 2 + H ^ 3 +
                                        2 * H ^ 2 * D ^ 5 * s -
                                      H ^ 2 * D ^ 4 +
                                    2 * H ^ 2 * D ^ 3 * s +
                                  4 * H ^ 2 * D ^ 3 +
                                2 * H ^ 2 * D -
                              H ^ 2 +
                            H * D ^ 6 * s -
                          2 * H * D ^ 5 * s +
                        H * D ^ 4 * s +
                      2 * H * D ^ 4 -
                    2 * H * D ^ 3 * s -
                  2 * H * D ^ 3 +
                H * D ^ 2 -
              3 * H * D -
            D ^ 6 * s -
          2 * D ^ 4 * s -
        D ^ 4 -
      D ^ 2 +
    D
```

<a id="def-pt4-hubn-c2"></a>
**`PT4.HubN.c2`** (line 412). The coefficients of the third equation (y12 on G1): E3 = c2 s^2 - c1 s - c0.

```lean
def PT4.HubN.c2 : ℝ → ℝ → ℝ :=
fun (H D : ℝ) ↦
  D ^ 3 *
    ((D ^ 3 + D ^ 2 + 2 * D + 1) * H ^ 5 + (6 * D ^ 4 + 6 * D ^ 3 + 13 * D ^ 2 + 7 * D + 1) * H ^ 4 +
            (14 * D ^ 5 + 14 * D ^ 4 + 32 * D ^ 3 + 16 * D ^ 2 + 2 * D) * H ^ 3 +
          (16 * D ^ 6 + 15 * D ^ 5 + 39 * D ^ 4 + 12 * D ^ 3 - 2 * D ^ 2 - 2 * D) * H ^ 2 +
        (9 * D ^ 7 + 7 * D ^ 6 + 24 * D ^ 5 - D ^ 4 - 6 * D ^ 3 - 3 * D ^ 2) * H +
      (2 * D ^ 8 + D ^ 7 + 6 * D ^ 6 - 3 * D ^ 5 - 2 * D ^ 4 - D ^ 3 + D ^ 2))
```

<a id="def-pt4-hubn-c1"></a>
**`PT4.HubN.c1`** (line 414). The coefficient `c_1` in the parameters `H` and `D`, a polynomial.

```lean
def PT4.HubN.c1 : ℝ → ℝ → ℝ :=
fun (H D : ℝ) ↦
  1 * H ^ 8 + (6 * D + 1) * H ^ 7 + (D ^ 4 + 18 * D ^ 2 + 2 * D) * H ^ 6 +
              (5 * D ^ 5 + 2 * D ^ 4 + 36 * D ^ 3 - D ^ 2 - 3 * D) * H ^ 5 +
            (10 * D ^ 6 + 6 * D ^ 5 + 50 * D ^ 4 - 12 * D ^ 3 - 7 * D ^ 2) * H ^ 4 +
          (10 * D ^ 7 + 5 * D ^ 6 + 41 * D ^ 5 - 29 * D ^ 4 - 8 * D ^ 3 + 3 * D ^ 2) * H ^ 3 +
        (5 * D ^ 8 - D ^ 7 + 14 * D ^ 6 - 34 * D ^ 5 - 2 * D ^ 4 + 4 * D ^ 3) * H ^ 2 +
      (D ^ 9 - 3 * D ^ 8 - D ^ 7 - 17 * D ^ 6 + 5 * D ^ 5 + 3 * D ^ 4 - D ^ 3) * H +
    (-D ^ 9 - D ^ 8 - 3 * D ^ 7 + 3 * D ^ 6)
```

<a id="def-pt4-hubn-c0"></a>
**`PT4.HubN.c0`** (line 415). The coefficient `c_0` in the parameters `H` and `D`, a polynomial written as a product.

```lean
def PT4.HubN.c0 : ℝ → ℝ → ℝ :=
fun (H D : ℝ) ↦ H * (H * (H + D) - D) * ((H + D) ^ 2 - D) * (H * (H + D) ^ 2 - 2 * H * D - D ^ 2)
```

<a id="def-pt4-hubn-e3"></a>
**`PT4.HubN.E3`** (line 416). Third equation (y12 on G1).

```lean
def PT4.HubN.E3 : ℝ → ℝ → ℝ → ℝ :=
fun (H D s : ℝ) ↦ PT4.HubN.c2 H D * s ^ 2 - PT4.HubN.c1 H D * s - PT4.HubN.c0 H D
```

Uses: [`PT4.HubN.c1`](#def-pt4-hubn-c1), [`PT4.HubN.c0`](#def-pt4-hubn-c0), [`PT4.HubN.c2`](#def-pt4-hubn-c2).

### File `Library/HubSix/Defs.lean`

<a id="def-pt4-hubs-inc"></a>
**`PT4.HubS.Inc`** (line 58). The table; the one difference to `HubN.Inc` is the point s 8 = y6 on Om for n < 8.

```lean
def PT4.HubS.Inc : ℕ → PT4.HubN.F → PT4.HubN.V → Bool :=
fun (n : ℕ) (x : PT4.HubN.F) (x_1 : PT4.HubN.V) ↦
  match x, x_1 with
  | PT4.HubN.F.f i, PT4.HubN.V.s j => (PT4.HubN.tS i).contains j
  | PT4.HubN.F.f i, PT4.HubN.V.A k => if i ≤ 1 then true else (PT4.HubN.tA i).contains k
  | PT4.HubN.F.f i, PT4.HubN.V.Z k => if i = 2 ∨ i = 3 then true else (PT4.HubN.tZ i).contains k
  | PT4.HubN.F.L k, PT4.HubN.V.s j => decide (j < 2)
  | PT4.HubN.F.L k, PT4.HubN.V.A j => decide (j = k + 1 ∨ j = k + 2)
  | PT4.HubN.F.L k, PT4.HubN.V.Z j => decide (j = k ∨ j = k + 1)
  | PT4.HubN.F.M k, PT4.HubN.V.s j => decide (j = 2 ∨ j = 3)
  | PT4.HubN.F.M k, PT4.HubN.V.A j => decide (j = k ∨ j = k + 1)
  | PT4.HubN.F.M k, PT4.HubN.V.Z j => decide (j = k ∨ j = k + 1)
  | PT4.HubN.F.Om, PT4.HubN.V.s j => [1, 2, 4, 5, 9, 10].contains j || decide (j = 8) && decide (n < 8)
  | PT4.HubN.F.Om, PT4.HubN.V.A k => false
  | PT4.HubN.F.Om, PT4.HubN.V.Z j => decide (j = n / 2)
  | PT4.HubN.F.W, PT4.HubN.V.s j => [0, 2, 3].contains j
  | PT4.HubN.F.W, PT4.HubN.V.A j => decide (2 * j = n)
  | PT4.HubN.F.W, PT4.HubN.V.Z j => decide (2 * j = n)
  | PT4.HubN.F.U, PT4.HubN.V.s j => decide (j < 3)
  | PT4.HubN.F.U, PT4.HubN.V.A j => decide (2 * j = n + 1)
  | PT4.HubN.F.U, PT4.HubN.V.Z j => decide (2 * j + 1 = n)
```

Uses: [`PT4.HubN.V`](#def-pt4-hubn-v), [`PT4.HubN.tS`](#def-pt4-hubn-ts), [`PT4.HubN.tZ`](#def-pt4-hubn-tz), [`PT4.HubN.F`](#def-pt4-hubn-f), [`PT4.HubN.tA`](#def-pt4-hubn-ta).

### File `Library/TwentyOne/Closure.lean`

<a id="def-pt4-t21-tab"></a>
**`PT4.T21.Tab`** (line 50). The rows of the table `𝒯₂₁`.

```lean
def PT4.T21.Tab : List (List ℕ) :=
[[0, 1, 3, 6, 7, 8], [0, 2, 3, 9, 10, 11, 12], [0, 2, 6, 8, 9, 13, 14], [1, 3, 5, 7, 8, 10, 15],
  [0, 3, 8, 13, 14, 15, 16], [0, 3, 9, 10, 11, 13, 17], [1, 11, 13, 14, 17], [3, 10, 13, 14, 15, 16, 17],
  [4, 5, 10, 11, 18], [1, 4, 5, 9, 11, 12, 13, 18], [1, 4, 7, 9, 12, 13, 14, 18], [1, 5, 7, 10, 11, 15, 19],
  [1, 7, 11, 14, 16, 17, 19], [10, 11, 15, 16, 17, 19], [4, 6, 7, 8, 15, 18, 19], [7, 12, 14, 16, 18, 19],
  [0, 1, 2, 3, 4, 5, 20], [0, 1, 2, 6, 20], [1, 4, 6, 7, 20], [2, 3, 4, 5, 10, 20], [2, 6, 8, 9, 12, 14, 16, 20],
  [4, 6, 18, 20], [4, 10, 18, 20], [2, 10, 11, 12, 18, 20], [6, 8, 12, 15, 16, 18, 19, 20]]
```

### File `Library/TwentyOne/Model.lean`

<a id="def-pt4-t21-tab22"></a>
**`PT4.T21.Tab22`** (line 56). The rows of the table `𝒯₂₂`: the table `𝒯₂₁` with the vertex 21 on the rows 14, 18, 22, 24; the row 21 is not used.

```lean
def PT4.T21.Tab22 : List (List ℕ) :=
[[0, 1, 3, 6, 7, 8], [0, 2, 3, 9, 10, 11, 12], [0, 2, 6, 8, 9, 13, 14], [1, 3, 5, 7, 8, 10, 15],
  [0, 3, 8, 13, 14, 15, 16], [0, 3, 9, 10, 11, 13, 17], [1, 11, 13, 14, 17], [3, 10, 13, 14, 15, 16, 17],
  [4, 5, 10, 11, 18], [1, 4, 5, 9, 11, 12, 13, 18], [1, 4, 7, 9, 12, 13, 14, 18], [1, 5, 7, 10, 11, 15, 19],
  [1, 7, 11, 14, 16, 17, 19], [10, 11, 15, 16, 17, 19], [4, 6, 7, 8, 15, 18, 19, 21], [7, 12, 14, 16, 18, 19],
  [0, 1, 2, 3, 4, 5, 20], [0, 1, 2, 6, 20], [1, 4, 6, 7, 20, 21], [2, 3, 4, 5, 10, 20], [2, 6, 8, 9, 12, 14, 16, 20],
  [4, 6, 18, 20], [4, 10, 18, 20, 21], [2, 10, 11, 12, 18, 20], [6, 8, 12, 15, 16, 18, 19, 20, 21]]
```

<a id="def-pt4-t21-f21"></a>
**`PT4.T21.F21`** (line 58). The numbers of the 25 rows of the table `𝒯₂₁`: all numbers from 0 to 24.

```lean
def PT4.T21.F21 : List ℕ :=
[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
```

<a id="def-pt4-t21-f22"></a>
**`PT4.T21.F22`** (line 60). The numbers of the 24 rows of the table `𝒯₂₂`: all numbers from 0 to 24 except 21.

```lean
def PT4.T21.F22 : List ℕ :=
[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24]
```


## 4. Commit, toolchain and versions

| What | Value |
|---|---|
| Release tag | `counting-polytopes-v1.3` |
| Lean toolchain | `leanprover/lean4:v4.36.0-rc1` |
| Mathlib | `957aaac3eedba59f06dde6e25469a7a0c556097c` |
| Address | <https://github.com/latitude441/counting-polytopes-lean> |

All packages, from `lake-manifest.json`:

| Package | Commit |
|---|---|
| mathlib | `957aaac3eedba59f06dde6e25469a7a0c556097c` |
| plausible | `c2d7840c65673533e15b499f25beecdc6227f7d8` |
| LeanSearchClient | `9d39f9bb0c30aa2f6200808805ff16e6ce950890` |
| importGraph | `19a8e822bfeace1ae4e090045aad81e0c930e6cf` |
| proofwidgets | `eef6bb95363c38103535ac2df08b6bb141f0a764` |
| aesop | `29c64c56cc38211d39b306db2df11701e3d3de11` |
| Qq | `6d26f8bb4b2bb78f929ad160feac508866821316` |
| batteries | `8e746d768c73b716c7d4bc07bd8e73f2a75bdb60` |
| Cli | `34d2efffcb6dc8d5f3537cf6a7f88bfaa999ec49` |

**Fingerprints.** After `git checkout counting-polytopes-v1.3`:

```bash
git rev-parse 'HEAD^{commit}'
for f in check.sh lakefile.toml lake-manifest.json lean-toolchain Library CountingPolytopes AuditExtra; do echo "$(git rev-parse "HEAD:$f")  $f"; done
```

The second command must print these lines:

```text
ffe10d0dd100325fb4e1b670351066e2f9a891b8  check.sh
20721af1261cb08ee88eb7d0604657ff4f61ff54  lakefile.toml
39993ff45149b9fdbcfec00f2ea0564ba5b5690c  lake-manifest.json
2afd38716ad6182657562d3dac3c98461c1385f2  lean-toolchain
0f2162864f7bbf385cb3f09be436aff7649e0895  Library
ccf9a142157d1226aff702ba218422b06b774ab2  CountingPolytopes
ab34c0e45b1a4b3c047ea716bfc1c8041bf4b4a3  AuditExtra
```

They cover every Lean file. Only the commit also covers the guides and licences; this file cannot contain it.

## 5. How to repeat the check

You need Linux or macOS, `git`, `curl` and `bash`. The first two lines install [elan](https://github.com/leanprover/elan), which fetches the Lean version that `lean-toolchain` names; leave them out if you have it. The comparison program below also needs Linux and `bwrap` (package `bubblewrap`).

```bash
curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y
. "$HOME/.elan/env"
git clone https://github.com/latitude441/counting-polytopes-lean
cd counting-polytopes-lean
git checkout counting-polytopes-v1.3
lake exe cache get                          # compiled Mathlib
LEAN_NUM_THREADS=4 bash check.sh CountingPolytopes
```

The committed `CountingPolytopes/AXIOMS.txt` lists 263 theorems with the three standard axioms only; it was written on 29 December 2026 by `bash check.sh CountingPolytopes --write`, on the files of this release.

A successful check ends with `CHECK PASS: CountingPolytopes`. Read the statements and compare them with the paper separately.

**Earlier measurements.** These figures describe `counting-polytopes-v1.1`. On 29 December 2026 the check of `counting-polytopes-v1.2` took about 17 minutes with 8 threads on another rented server. The time and the memory for the present files were not measured.

| What | Measured |
|---|---|
| Memory, largest file | `Library/TwentyOne/RunC.lean`: 17.8 GB at its peak (resident memory; about 3 GB of it are shared files of Mathlib). The next one, `Library/TwentyOne/Elim4.lean`, needed 14 GB in one of our runs. |
| Memory, whole build | with `LEAN_NUM_THREADS=4`: 20 GB at the peak for all Lean processes together, without the shared files |
| Time, `check.sh` with `LEAN_NUM_THREADS=4` | 33 minutes (115 minutes of processor time) |
| Time, `check.sh` with `LEAN_NUM_THREADS=8` | 11 minutes (66 minutes of processor time) |
| Time, download of Lean and of the compiled Mathlib | 1 minute on a fast line |
| Disk | 14 GB in total: 7.3 GB for Mathlib and its packages, 3.0 GB for the build folder, 3.1 GB for Lean (in `~/.elan`), 0.5 GB for the downloaded archives (in `~/.cache`) |

Both times are for the 302 Lean files of `counting-polytopes-v1.1`, from an empty build folder with the compiled Mathlib in place, on 28 December 2026. The machine was a rented Linux server with 32 processors that did much other work at the same time (Ubuntu 22.04). We have no time for a laptop. The build was not tried on macOS.

**Memory and threads.** `LEAN_NUM_THREADS` sets how many Lean processes run at one time. Without it Lean uses every processor, and on a machine with many processors this can take all the memory. With 16 GB the build fails, also with one thread, because one file alone needs more. If a process is "killed" or the machine stops to answer, use a smaller number; a second call of `check.sh` goes on with the files that are ready.

**Look at one theorem yourself.** This prints the type, the statement and the axioms from the compiled files. `#check` writes the conditions of a theorem with `∀` and `→`, and Section 1 writes them as named arguments; the content must be the same.

```bash
cat > .lake/look.lean <<'EOF'
import CountingPolytopes.Solution
#check @CountingPolytopes.Solution.theorem_1_1
#print CountingPolytopes.Challenge.Theorem_1_1
#print axioms CountingPolytopes.Solution.theorem_1_1
EOF
lake env lean .lake/look.lean
```

**Optional: compare the solution with the challenge.** `check.sh` does not need this step. The Lean toolchain has a program for this, `lake comparator`. It checks that each main theorem of `Solution.lean` has exactly the statement in
`Challenge.lean`, that it uses only the three standard axioms, and that the kernel of Lean accepts the whole proof again from an export. The first file below states the main theorems again, from `Challenge.lean` only, without a proof.
The `sorry` in it is the place of the proof that the solution must give.

```bash
mkdir -p .lake/compare
cat > .lake/compare/VerifyChallenge.lean <<'EOF'
import CountingPolytopes.Challenge
theorem CountingPolytopes.Solution.theorem_1_1 : CountingPolytopes.Challenge.Theorem_1_1 := sorry
theorem CountingPolytopes.Solution.theorem_1_2 : CountingPolytopes.Challenge.Theorem_1_2 := sorry
EOF
cat > .lake/compare/comparator.json <<'EOF'
{"challenge_module": "VerifyChallenge", "solution_module": "CountingPolytopes.Solution",
 "theorem_names": ["CountingPolytopes.Solution.theorem_1_1", "CountingPolytopes.Solution.theorem_1_2"],
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]}
EOF
KERNEL="Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"
THEOREMS="$(sed -n 's/^theorem \([^ ]*\) .*/\1/p' .lake/compare/VerifyChallenge.lean | tr '\n' ' ')"
BIN="$(dirname "$(elan which lean)")"
lake env lean -o .lake/compare/VerifyChallenge.olean .lake/compare/VerifyChallenge.lean
export LEAN_PATH="$(lake env printenv LEAN_PATH):$PWD/.lake/compare"
"$BIN/leanexport" VerifyChallenge -- $KERNEL $THEOREMS > .lake/compare/VerifyChallenge.ndjson
"$BIN/leanexport" CountingPolytopes.Solution -- $KERNEL $THEOREMS > .lake/compare/Solution.ndjson
unset LEAN_PATH
lake comparator --config .lake/compare/comparator.json --challenge-from-export .lake/compare/VerifyChallenge.ndjson --solution-from-export .lake/compare/Solution.ndjson
```

**The run of 29 December 2026.** On the present files the program accepted the solutions of Theorems 1.1 and 1.2 and ended with `Your solution is okay!`. It ran in a container, once with `--inadvisably-no-sandbox` and once with the sandbox on (see point 3 below). As a test we put the statement of Theorem 1.1 in the place of that of Theorem 1.2 in the challenge. The program refused this: `Challenge and solution theorem statement do not match`. The second pair of statements was compared in the same way, with `AuditExtra.Challenge` and `AuditExtra.Solution` in the place of the two modules, and the program accepted it.

**In a container.** The program judges the files inside a sandbox, for which it needs `bwrap` (Ubuntu and Debian: `apt-get install bubblewrap`). In a container, for example on a rented machine, `bwrap` often cannot start; ours said `bwrap: Creating new namespace failed: Operation not permitted`, also for root. You then have three ways:

1. Run the step on a Linux machine or a virtual machine that is not a container. Only the two exported files and the clone with its settings are needed there.
2. Start the container with the right to make namespaces. With Docker this is `--privileged`, or `--cap-add SYS_ADMIN --security-opt seccomp=unconfined`. We did not test this.
3. Add `--inadvisably-no-sandbox` to the last line. Lean then prints `WARNING: Sandbox disabled, this run is not trustworthy.` The sandbox protects the verdict against files that attack the program while it runs. So this way is good enough only if you have compared the hashes of Section 4 and do not suspect such an attack. We used this way for `counting-polytopes-v1.2` and earlier. For the present files we also ran the program with the sandbox on. `bwrap` could not mount a new `/proc` in the container. So the variable `COMPARATOR_BWRAP` named a small script that starts `bwrap` with the options of Lean, but with a read-only view of a private `/proc`.

**Optional: the other checkers.** The Lean toolchain also brings `nanoda_bin`, a checker for Lean proofs written in Rust, and the checkers `lean4lean`, `con-leche` and `con-ron`. `leanchecker-paranoid` is a form of the kernel of Lean. After the export above, these lines give them the same exported proof. They need no sandbox and no `bwrap`:

```bash
cat > .lake/compare/nanoda.json <<'EOF'
{"export_file_path": ".lake/compare/Solution.ndjson",
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
 "nat_extension": true, "string_extension": true, "num_threads": 4, "print_success_message": true}
EOF
"$BIN/nanoda_bin" .lake/compare/nanoda.json; echo "exit $?"
"$BIN/lean4lean" --import .lake/compare/Solution.ndjson; echo "exit $?"
"$BIN/con-leche" --jobs=4 .lake/compare/Solution.ndjson; echo "exit $?"
"$BIN/con-ron" --jobs=4 .lake/compare/Solution.ndjson; echo "exit $?"
"$BIN/leanchecker-paranoid" --silent --from-export .lake/compare/Solution.ndjson; echo "exit $?"
```

**The runs of 29 December 2026.** On the present files all of them accept the exported proof of Theorems 1.1 and 1.2 and end with `exit 0`:

| Program | Declarations checked |
|---|---|
| `nanoda_bin` | 57162 |
| `lean4lean` | 55124 |
| `con-leche` | 55123 |
| `con-ron` | 55123 |
| `leanchecker-paranoid` | it prints no number |

The programs count in different ways. `nanoda_bin` notes one pretty printer error; this is about printing. The runs took from 37 to 74 minutes, all at the same time on a busy server.

In `counting-polytopes-v1.2`, `lean4lean`, `con-leche` and `con-ron` accepted Theorem 1.1 when it was exported alone, but they stopped in the proof of Theorem 1.2, at the table lemma `PT4.R19.A.c443`. The messages were `(kernel) deterministic timeout` and `internal error: fuel exhausted: defeq loop`. The cause was a fixed limit inside these programs, not the load of the machine, and 12 declarations depended on this lemma. The two kernels of Lean and `nanoda_bin` accepted it. In the present files the lemma is split into `c443a` and `c443` (`Library/Nineteen/MainTree14.lean`), and no program stops there.

These programs check the proofs of Theorems 1.1 and 1.2 with everything that these use. They do not compare the statements with `Challenge.lean`; the comparison program does that. `nanoda_bin` also accepts the proofs of all 263 theorems of `AXIOMS.txt` together (81959 declarations). As a test on 28 December 2026 we gave `nanoda_bin` and `con-leche` a file with a proof of `False` that was added without the kernel; both refused it.

**Optional: run the kernel again on the compiled files.**

```bash
lake env bash -c '
  find Library CountingPolytopes -name "*.lean" | while read -r f; do [ -d "${f%.lean}" ] || echo "${f%.lean}"; done | tr / . | sort > .lake/modules.txt
  xargs -P 4 -I{} sh -c "leanchecker {} > /dev/null 2>&1 || echo FAIL {}" < .lake/modules.txt
  echo "END: $(wc -l < .lake/modules.txt) modules"'
```

The command prints nothing until its end. On 29 December 2026 it ran on the present files and on the four files of `AuditExtra/`: 372 modules, none refused, 13 minutes with 24 processes. The module list leaves out `CountingPolytopes.Remarks`, which has only imports, because `leanchecker` takes with a name also the modules in the folder of the same name; a copy of it under another name, as below, was not refused. The module `Library.TwentyOne.RunC` alone needs about 17 GB of memory. With less memory, use a smaller number after `-P`.

For `CountingPolytopes.Remarks`, copy the file under another name and check the copy. The last line must be `exit 0`:

```bash
mkdir -p .lake/renamed
cp CountingPolytopes/Remarks.lean .lake/renamed/OnlyImportsRemarks.lean
lake env lean -o .lake/renamed/OnlyImportsRemarks.olean .lake/renamed/OnlyImportsRemarks.lean
lake env bash -c 'LEAN_PATH=$LEAN_PATH:.lake/renamed leanchecker OnlyImportsRemarks'; echo "exit $?"
```

This is the same kernel, not an independent one. It finds a file in which something other than the kernel put a theorem.

## 6. What this does not show

**No program checks the meaning.** Lean shows that the statements above follow from the definitions above. Whether they say what the paper says is a question for a reader. `CORRESPONDENCE.md` and `SpecificationAudit.md` are our answer; they are not a proof. `WhatTheStatementsMean.md` says in words what each main statement means.

**Who wrote and who compared.** AI systems wrote the formal statements, the formal proofs and the hand proofs in the comments. A line "Reader verdict" or "Reader verdicts" gives the result of a comparison of the Lean text with the printed text by another AI system: SAME or FAITHFUL (the Lean statement says the same), STRONGER, WEAKER or DIFFERENT. For twelve theorems on Section 1 and Table 1.1 there is a second reading, with everything that the reader had, in `CountingPolytopes/Readings/`. For Theorems 1.1 and 1.2 the folder `CountingPolytopes/Readings/MainTheorems/` has a blind reading by two AI systems of different makers. For the thirteen statements that are new or changed in `counting-polytopes-v1.3` the folder `CountingPolytopes/Readings/ChangedStatements/` has a blind reading by one AI system. None of this is a check by a person, and no human auditor has compared the statements. For the main theorems, please compare Section 1 with the paper yourself.

**Published theorems.** No theorem of `CLAIMS.tsv` assumes a published theorem. The paper cites the bound of Alon (1986, Theorem 5.1) for the upper bounds of display (1.2), of Table 1.1, of Proposition 5.6 (c) and of the display in Section 10, and for the order `N log N`; `SignPatterns.alon` proves it in the form of the citation. The paper cites the bound of Padrol, Philippe and Santos (2024, Theorem 1.1) for the first row of Table 1.1 and for the comparison with the published lower bound; `CountingPolytopes.TypeBounds.published_lower` proves the inequality. The two proofs are not those of the authors, and Lean does not check that the two bounds are stated here as in the articles.

**Printed text without a Lean statement.** The sentences on published results and on the history are citations, and Lean does not state them. The steps inside a printed proof have an entry only if `CLAIMS.tsv` lists them. We do not say that the list is complete for text without a number. The open questions of Section 10 are not claims. The last section of `CORRESPONDENCE.md` names five parts of the paper without a Lean theorem of their own, among them Tables B.3 and B.4 and the count in Section 10 for disjoint sets of facets.

**Where Lean and print differ.** *Projectively unique* has two forms in the literature. The Lean form, with labels, is the form of the paper. It implies the form without labels, so the theorems that give such polytopes are true in both forms. Lemma 2.1 assumes the notion, and there Lean covers the form with labels only. The other differences are in the notes of each entry, which come from `CORRESPONDENCE.md`.

**Theorem 6.2.** The hand proof is in the comments of `CountingPolytopes/Remarks/GivenField/`. The printed proof takes the same way; nobody has compared the two line by line.

**The companion paper.** The folder `Library/CompanionPaper/` has the parts of the Lean proofs of the companion paper that this paper uses. The table `CLAIMS.tsv` has no rows for that paper; its own repository has them.

**Computations.** The paper has finite computations with polynomials and intervals. In Lean the kernel checks them inside the proofs. The programs in the ancillary files of the paper are not used here.

**What the check of the proofs trusts.** The kernel of Lean, the three standard axioms, Mathlib's definitions, and the compiled Mathlib files that `lake exe cache get` downloads. To remove the last point, build Mathlib yourself (`lake build` without the cache step; this takes hours).
