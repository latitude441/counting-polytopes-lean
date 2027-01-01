/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.OneField.Main
public import Library.AlgebraicReal.Main
public import CountingPolytopes.Remarks.HubFieldAllDimensions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Two small nonrational 4-polytopes are not projectively unique

Lemma 9.12 and Proposition 9.13: the 4-polytopes of Folkerts with 15 vertices and of Xu with 13 vertices, which have no realization with rational coordinates, are not projectively unique.

=== HAND PROOF
A form is a linear form on `ℝ × ℝ^d`, and its value at a point `p` is its value at `(1, p)`. The faces of a polytope are the zero sets of the forms that are nonnegative at the vertices.
1. Lemma (`same_faces`). Let `w`, `z` be two vertices of a polytope `P`. Suppose (F): for each form `h ≥ 0` with `h(w) = 0 < h(z)` there is a form `k` with `k(w) > 0` that is zero at all other vertices at which `h` is zero. For `0 < r < 1` let `P_r` have
   the vertex `w_r = (1-r) w + r z` in the place of `w`. Then `P_r` has the same faces as `P` for some `r > 0`.
   (a) A face of `P` is a face of `P_r` for all small `r` (`forth`). Let `h` be its form. If `h(w) > 0`, then `h(w_r) > 0`. If `h(w) = h(z) = 0`, then `h(w_r) = 0`. If `h(w) = 0 < h(z)`, take `k` from (F) and the form `h - c k` with `c = h(w_r)/k(w_r)`,
       which is zero at `w_r`; `c` tends to 0 with `r`.
   (b) Let `Y` be a set with `w ∈ Y`, `z ∉ Y`. If `Y` is a face of `P_r` for arbitrarily small `r`, then `Y` is a face of `P` (`back`). Induction on the number of vertices. Let `h_n` be the forms, with the sum 1 of the values at the vertices other than `w`,
       and let `h_0` be a limit of a subsequence. Its zero set `T` is a face of `P` that contains `Y` and is not everything. If `z ∈ T`, then (F) holds for `T`, and by induction `Y` is a face of `T`, and so of `P`. If `z ∉ T`, take `k` from (F) for `h_0`. The form
       `h_n + c k` with `c = -h_n(w)/k(w)` is zero on `Y` and positive on the rest of `T`. So `Y` is a face of `T`, and so of `P`.
   (c) By (b) there is an `ε > 0` such that for all `r < ε` the faces `Y` of `P_r` with `w ∈ Y`, `z ∉ Y` are faces of `P`. Let `h` be the form of another face `Y` of `P_r`. If `w, z ∈ Y`, then `h(w) = 0`. If `w ∉ Y` and `h(w) > 0`, then `h` is a form for `P`.
       If `h(w) = 0`, then `h(z) > 0`, and `k + M h` is a form for `Y` with `k` from (F) and a large `M`. If `h(w) < 0`, then `h` is zero at `w_s` for some `s < r`. So `Y ∪ {w}` is a face of `P_s` and by (b) a face of `P`, with a form `g`, and `-h + M g` is a
       form for `Y`.
2. (`not_unique`) If the vertices other than `w` contain a projective frame, then a projective map from `P` to `P_r` that keeps the names is the identity, but `w_r ≠ w`. So `P` is not projectively unique.
   (`frame_of_general_position`) `d + 2` points in general position are a projective frame: `d + 1` of the vectors `(1, v i)` are a basis, all coordinates of the last one in this basis are different from 0, and so all factors of the map are equal.
   (`not_unique_printed`) So the second claim of the lemma holds with the hypotheses as they are printed. (F) follows from the condition on the affine hulls (`free_of_hull`).
3. The two examples: `xu_not_unique` and `folkerts_not_unique`. Condition (F) follows from a few linear relations between the vertices.

=== STATEMENTS AND FIDELITY
Printed text (Lemma 9.12; `w`, `z` of this file are `p`, `q` there): "Let p and q be two different vertices of a polytope P ⊂ ℝ^d. Suppose that for each face of P that contains p but not q, the point p is not in the affine hull of the other vertices of the face. Then there is a number r ∈ (0,1) such that P stays in its combinatorial type if p moves to (1-r)p+rq and the other vertices stay.
If also d+2 of the vertices other than p are in general position, that is, each d+1 of them are affinely independent, then P is not projectively unique." and (Proposition 9.13) "The 4-polytopes of Folkerts with 15 vertices and the 4-polytope of Xu with 13 vertices, given by the exact model in Table 3 of his preprint, are not projectively unique."
* not_unique_printed : the second claim of the first text, with the printed hypotheses.
* same_faces, not_unique : the first text with other hypotheses. (F) writes "w is not in the affine hull of the other vertices of the face" with the form `k`. The frame is written as the property that is used: a linear map that maps each `(1, v i)`, `i ≠ w`, to a multiple of
  itself is a multiple of the identity. The points in general position have this property (`frame_of_general_position`).
* xu_not_unique, folkerts_not_unique : the second text; see the comments there. The two theorems do not contain the claims of the preprints on rational coordinates.
No published result is assumed.
Reader. A separate AI reader compared each Lean statement, without its proof, with the printed text; SAME, STRONGER, WEAKER are the words of the result.
`same_faces`: STRONGER than the first claim of the lemma (any finite family of vectors). `not_unique`: STRONGER than the second claim (the frame hypothesis is weaker). `not_unique_printed` and `frame_of_general_position` are newer, and no separate reader has compared them with the print. `xu_not_unique`, `folkerts_not_unique`: SAME, each for its half of the proposition.
-/

open Module Filter Topology

namespace CountingPolytopes.Slide

section
variable {E ι : Type} [AddCommGroup E] [Module ℝ E]

/-- `Y` is the set of the vectors `x i`, `i ∈ S`, at which some linear form is zero that is nonnegative at all `x i`, `i ∈ S` -/
def FaceOn (x : ι → E) (S Y : Finset ι) : Prop := Y ⊆ S ∧ ∃ h : Dual ℝ E, (∀ i ∈ Y, h (x i) = 0) ∧ ∀ i ∈ S, i ∉ Y → 0 < h (x i)

/-- the vector `x w` moves to `(1 - r) x w + r x z`, and the other vectors stay -/
def slide [DecidableEq ι] (x : ι → E) (w z : ι) (r : ℝ) : ι → E := Function.update x w ((1 - r) • x w + r • x z)

/-- each face that contains `w` and does not contain `z` has the vector `x w` outside the span of its other vectors; the form `k` shows this -/
def Free (x : ι → E) (S : Finset ι) (w z : ι) : Prop :=
  ∀ h : Dual ℝ E, (∀ i ∈ S, 0 ≤ h (x i)) → h (x w) = 0 → 0 < h (x z) → ∃ k : Dual ℝ E, (∀ i ∈ S, i ≠ w → h (x i) = 0 → k (x i) = 0) ∧ 0 < k (x w)

/-- a large multiple of `b` makes `a + M b` positive where `b` is positive -/
theorem big (S : Finset ι) (a b : ι → ℝ) (hb : ∀ i ∈ S, 0 ≤ b i) : ∃ M : ℝ, ∀ i ∈ S, 0 < b i → 0 < a i + M * b i := by
  refine ⟨∑ i ∈ S, |a i| / b i + 1, fun i hi h => ?_⟩
  have h1 : |a i| / b i ≤ ∑ i ∈ S, |a i| / b i := Finset.single_le_sum (f := fun i => |a i| / b i) (fun j hj => div_nonneg (abs_nonneg _) (hb j hj)) hi
  have h2 : |a i| / b i * b i = |a i| := div_mul_cancel₀ _ h.ne'
  have h3 := mul_le_mul_of_nonneg_right h1 h.le
  have h4 := neg_abs_le (a i)
  linarith

variable [DecidableEq ι] {x : ι → E} {w z : ι}

theorem slide_w (r : ℝ) (h : Dual ℝ E) : h (slide x w z r w) = (1 - r) * h (x w) + r * h (x z) := by simp [slide]

theorem slide_ne (r : ℝ) {i : ι} (hi : i ≠ w) : slide x w z r i = x i := by simp [slide, hi]

/-- the faces of a family stay faces under a small slide -/
theorem forth (wz : w ≠ z) {S : Finset ι} (hw : w ∈ S) (hz : z ∈ S) (F : Free x S w z) {Y : Finset ι} (hY : FaceOn x S Y) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), FaceOn (slide x w z r) S Y := by
  obtain ⟨sub, g, g0, g1⟩ := hY
  have g2 : ∀ i ∈ S, 0 ≤ g (x i) := fun i hi => by
    by_cases h : i ∈ Y
    · exact (g0 i h).ge
    · exact (g1 i hi h).le
  have small : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 := eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos)
  have pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := eventually_mem_nhdsWithin
  by_cases c1 : w ∈ Y
  · by_cases c2 : z ∈ Y
    · refine Eventually.of_forall fun r => ⟨sub, g, fun i hi => ?_, fun i hi hn => ?_⟩
      · by_cases e : i = w
        · subst e; rw [slide_w, g0 _ c1, g0 _ c2]; ring
        · rw [slide_ne r e]; exact g0 i hi
      · rw [slide_ne r (ne_of_mem_of_not_mem c1 hn).symm]; exact g1 i hi hn
    · have gz := g1 z hz c2
      obtain ⟨k, k0, k1⟩ := F g g2 (g0 w c1) gz
      -- the multiple of `k` that is subtracted
      let D : ℝ → ℝ := fun r => (1 - r) * k (x w) + r * k (x z)
      have Dt : Tendsto D (𝓝 0) (𝓝 (k (x w))) := by
        have : Continuous D := by fun_prop
        have := this.tendsto 0
        simpa [D] using this
      have Dp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < D r := eventually_nhdsWithin_of_eventually_nhds (Dt.eventually_const_lt k1)
      have ct : Tendsto (fun r => r * g (x z) / D r) (𝓝 0) (𝓝 0) := by
        have h1 : Tendsto (fun r : ℝ => r * g (x z)) (𝓝 0) (𝓝 0) := by
          have : Continuous fun r : ℝ => r * g (x z) := by fun_prop
          simpa using this.tendsto 0
        have h2 := h1.div Dt k1.ne'
        rw [zero_div] at h2; exact h2
      have off : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i ∈ S, i ∉ Y → 0 < g (x i) - r * g (x z) / D r * k (x i) := by
        refine (Finset.eventually_all S).2 fun i hi => ?_
        by_cases hn : i ∈ Y
        · exact Eventually.of_forall fun r h => absurd hn h
        · have h1 : Tendsto (fun r => g (x i) - r * g (x z) / D r * k (x i)) (𝓝 0) (𝓝 (g (x i))) := by
            simpa using (ct.mul_const (k (x i))).const_sub (g (x i))
          exact (eventually_nhdsWithin_of_eventually_nhds (h1.eventually_const_lt (g1 i hi hn))).mono fun r h _ => h
      filter_upwards [Dp, off] with r h1 h2
      refine ⟨sub, g - (r * g (x z) / D r) • k, fun i hi => ?_, fun i hi hn => ?_⟩
      · by_cases e : i = w
        · subst e
          rw [slide_w]
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          have h3 : r * g (x z) / D r * D r = r * g (x z) := div_mul_cancel₀ _ h1.ne'
          have h4 : D r = (1 - r) * k (x i) + r * k (x z) := rfl
          rw [g0 _ c1]
          rw [h4] at h3
          linear_combination -h3
        · rw [slide_ne r e, LinearMap.sub_apply, LinearMap.smul_apply, g0 i hi, k0 i (sub hi) e (g0 i hi)]; simp
      · rw [slide_ne r (ne_of_mem_of_not_mem c1 hn).symm]; exact h2 i hi hn
  · filter_upwards [small, pos] with r h1 h2
    refine ⟨sub, g, fun i hi => ?_, fun i hi hn => ?_⟩
    · rw [slide_ne r (ne_of_mem_of_not_mem hi c1)]; exact g0 i hi
    · by_cases e : i = w
      · subst e
        rw [slide_w]
        have := mul_pos (sub_pos.2 h1) (g1 _ hw c1)
        have := mul_nonneg h2.le (g2 z hz)
        linarith
      · rw [slide_ne r e]; exact g1 i hi hn

variable [FiniteDimensional ℝ E] [Fintype ι]

/-- no new face that contains `w` and does not contain `z` appears under a small slide -/
theorem back (wz : w ≠ z) (Y : Finset ι) (hwY : w ∈ Y) (hzY : z ∉ Y) (S : Finset ι) : w ∈ S → z ∈ S → Free x S w z →
    ∀ᶠ r in 𝓝[>] (0 : ℝ), FaceOn (slide x w z r) S Y → FaceOn x S Y := by
  induction S using Finset.strongInduction with
  | H S ih =>
  intro hw hz F
  by_contra hn
  have fr : ∃ᶠ r in 𝓝[>] (0 : ℝ), FaceOn (slide x w z r) S Y ∧ ¬ FaceOn x S Y := by
    refine (not_eventually.1 hn).mono fun r h => ?_
    push Not at h; exact h
  have nF : ¬ FaceOn x S Y := fr.exists.choose_spec.2
  have small : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 / 2 := eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by norm_num))
  have pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := eventually_mem_nhdsWithin
  obtain ⟨r, rt, hr⟩ := exists_seq_forall_of_frequently (fr.and_eventually (small.and pos))
  have sub : Y ⊆ S := (hr 0).1.1.1
  choose H H0 H1 using fun n => (hr n).1.1.2
  have r1 : ∀ n, r n < 1 / 2 := fun n => (hr n).2.1
  have r0 : ∀ n, 0 < r n := fun n => (hr n).2.2
  have Hw : ∀ n, (1 - r n) * H n (x w) + r n * H n (x z) = 0 := fun n => by rw [← slide_w]; exact H0 n w hwY
  have Ho : ∀ n, ∀ i ∈ Y, i ≠ w → H n (x i) = 0 := fun n i hi e => by have := H0 n i hi; rwa [slide_ne _ e] at this
  have Hp : ∀ n, ∀ i ∈ S, i ∉ Y → 0 < H n (x i) := fun n i hi hY => by have := H1 n i hi hY; rwa [slide_ne _ (ne_of_mem_of_not_mem hwY hY).symm] at this
  have Hz : ∀ n, 0 < H n (x z) := fun n => Hp n z hz hzY
  have Hge : ∀ n, ∀ i ∈ S.erase w, 0 ≤ H n (x i) := fun n i hi => by
    obtain ⟨e, hi⟩ := Finset.mem_erase.1 hi
    by_cases h : i ∈ Y
    · exact (Ho n i h e).ge
    · exact (Hp n i hi h).le
  -- the values on `S`, with the sum 1 outside `w`
  let m : ℕ → ℝ := fun n => ∑ i ∈ S.erase w, H n (x i)
  have zS : z ∈ S.erase w := Finset.mem_erase.2 ⟨wz.symm, hz⟩
  have m0 : ∀ n, 0 < m n := fun n => Finset.sum_pos' (Hge n) ⟨z, zS, Hz n⟩
  let R : Dual ℝ E →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i => if i ∈ S then Dual.eval ℝ E (x i) else 0
  have Rin : ∀ h, ∀ i ∈ S, R h i = h (x i) := fun h i hi => by simp [R, hi]
  have Rout : ∀ h, ∀ i ∉ S, R h i = 0 := fun h i hi => by simp [R, hi]
  let b : ℕ → ι → ℝ := fun n => R ((m n)⁻¹ • H n)
  have bin : ∀ n, ∀ i ∈ S, b n i = (m n)⁻¹ * H n (x i) := fun n i hi => by simp only [b]; rw [Rin _ i hi]; rfl
  have bge : ∀ n, ∀ i ∈ S.erase w, 0 ≤ b n i := fun n i hi => by
    rw [bin n i (Finset.mem_of_mem_erase hi)]; exact mul_nonneg (inv_pos.2 (m0 n)).le (Hge n i hi)
  have bsum : ∀ n, ∑ i ∈ S.erase w, b n i = 1 := fun n => by
    rw [Finset.sum_congr rfl fun i hi => bin n i (Finset.mem_of_mem_erase hi), ← Finset.mul_sum]
    exact inv_mul_cancel₀ (m0 n).ne'
  have ble : ∀ n, ∀ i ∈ S.erase w, b n i ≤ 1 := fun n i hi => (Finset.single_le_sum (f := b n) (bge n) hi).trans (bsum n).le
  have bw : ∀ n, (1 - r n) * b n w + r n * b n z = 0 := fun n => by
    rw [bin n w hw, bin n z hz]; linear_combination (m n)⁻¹ * Hw n
  have mem : ∀ n, b n ∈ Set.Icc (-1 : ι → ℝ) 1 := by
    intro n
    have key : ∀ i, -1 ≤ b n i ∧ b n i ≤ 1 := by
      intro i
      by_cases hi : i ∈ S
      · by_cases e : i = w
        · subst e
          have h1 := bw n
          have h2 := bge n z zS
          have h3 := ble n z zS
          have h4 := r0 n
          have h5 := r1 n
          have h6 : r n * b n z ≤ r n := by nlinarith
          have h7 : 0 ≤ r n * b n z := mul_nonneg h4.le h2
          constructor <;> nlinarith
        · have hi' := Finset.mem_erase.2 ⟨e, hi⟩
          exact ⟨by linarith [bge n i hi'], ble n i hi'⟩
      · have : b n i = 0 := Rout _ i hi
        rw [this]; norm_num
    exact ⟨fun i => (key i).1, fun i => (key i).2⟩
  obtain ⟨a, -, φ, φm, φt⟩ := isCompact_Icc.tendsto_subseq mem
  have closed : IsClosed (LinearMap.range R : Set (ι → ℝ)) := (LinearMap.range R).closed_of_finiteDimensional
  obtain ⟨h0, rfl⟩ : a ∈ LinearMap.range R := closed.mem_of_tendsto φt (Eventually.of_forall fun n => LinearMap.mem_range_self R _)
  have lim : ∀ i, Tendsto (fun n => b (φ n) i) atTop (𝓝 (R h0 i)) := fun i => (tendsto_pi_nhds.1 φt) i
  have rl : Tendsto (fun n => r (φ n)) atTop (𝓝 0) := (rt.mono_right nhdsWithin_le_nhds).comp φm.tendsto_atTop
  have h0w : h0 (x w) = 0 := by
    have h1 : Tendsto (fun n => (1 - r (φ n)) * b (φ n) w + r (φ n) * b (φ n) z) atTop (𝓝 ((1 - 0) * R h0 w + 0 * R h0 z)) :=
      ((rl.const_sub 1).mul (lim w)).add (rl.mul (lim z))
    simp only [bw] at h1
    have := tendsto_nhds_unique h1 tendsto_const_nhds
    rw [Rin h0 w hw] at this
    linarith
  have h0ge : ∀ i ∈ S, 0 ≤ h0 (x i) := fun i hi => by
    by_cases e : i = w
    · subst e; exact h0w.ge
    · rw [← Rin h0 i hi]; exact ge_of_tendsto' (lim i) fun n => bge _ i (Finset.mem_erase.2 ⟨e, hi⟩)
  have h0Y : ∀ i ∈ Y, h0 (x i) = 0 := fun i hi => by
    by_cases e : i = w
    · subst e; exact h0w
    · rw [← Rin h0 i (sub hi)]
      refine tendsto_nhds_unique (lim i) ?_
      have : ∀ n, b (φ n) i = 0 := fun n => by rw [bin _ i (sub hi), Ho _ i hi e, mul_zero]
      simp only [this]; exact tendsto_const_nhds
  have h0s : ∑ i ∈ S.erase w, h0 (x i) = 1 := by
    have h1 : Tendsto (fun n => ∑ i ∈ S.erase w, b (φ n) i) atTop (𝓝 (∑ i ∈ S.erase w, R h0 i)) := tendsto_finsetSum _ fun i _ => lim i
    simp only [bsum] at h1
    rw [← tendsto_nhds_unique h1 tendsto_const_nhds]
    exact Finset.sum_congr rfl fun i hi => (Rin h0 i (Finset.mem_of_mem_erase hi)).symm
  -- the face of the limit form
  let T : Finset ι := S.filter fun i => h0 (x i) = 0
  have T1 : ∀ i, i ∈ T ↔ i ∈ S ∧ h0 (x i) = 0 := fun i => by simp [T]
  have YT : Y ⊆ T := fun i hi => (T1 i).2 ⟨sub hi, h0Y i hi⟩
  have TS : T ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun e => ?_⟩
    have : ∑ i ∈ S.erase w, h0 (x i) = 0 := Finset.sum_eq_zero fun i hi => ((T1 i).1 (e ▸ Finset.mem_of_mem_erase hi)).2
    rw [h0s] at this; exact one_ne_zero this
  have posT : ∀ i ∈ S, i ∉ T → 0 < h0 (x i) := fun i hi h => lt_of_le_of_ne (h0ge i hi) fun e => h ((T1 i).2 ⟨hi, e.symm⟩)
  -- a face of the face `T` is a face
  have lift : ∀ h : Dual ℝ E, (∀ i ∈ Y, h (x i) = 0) → (∀ i ∈ T, i ∉ Y → 0 < h (x i)) → FaceOn x S Y := by
    intro h k0 k1
    obtain ⟨M, hM⟩ := big S (fun i => h (x i)) (fun i => h0 (x i)) h0ge
    refine ⟨sub, h + M • h0, fun i hi => ?_, fun i hi hn => ?_⟩
    · rw [LinearMap.add_apply, LinearMap.smul_apply, k0 i hi, h0Y i hi]; simp
    · rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      by_cases c : i ∈ T
      · rw [((T1 i).1 c).2, mul_zero, add_zero]; exact k1 i c hn
      · exact hM i hi (posT i hi c)
  by_cases c : z ∈ T
  · have FT : Free x T w z := by
      intro h k1 k2 k3
      obtain ⟨M, hM⟩ := big S (fun i => h (x i)) (fun i => h0 (x i)) h0ge
      have val : ∀ i ∈ T, (h + M • h0) (x i) = h (x i) := fun i hi => by
        rw [LinearMap.add_apply, LinearMap.smul_apply, ((T1 i).1 hi).2]; simp
      obtain ⟨k, l1, l2⟩ := F (h + M • h0) (fun i hi => by
        by_cases c : i ∈ T
        · rw [val i c]; exact k1 i c
        · exact (hM i hi (posT i hi c)).le) (by rw [val w (YT hwY)]; exact k2) (by rw [val z c]; exact k3)
      exact ⟨k, fun i hi e h2 => l1 i (TS.1 hi) e (by rw [val i hi]; exact h2), l2⟩
    obtain ⟨n, hn⟩ := (rt.eventually (ih T TS (YT hwY) c FT)).exists
    obtain ⟨-, h, k0, k1⟩ := hn ⟨YT, H n, H0 n, fun i hi => H1 n i (TS.1 hi)⟩
    exact nF (lift h k0 k1)
  · obtain ⟨k, k0, k1⟩ := F h0 h0ge h0w (posT z hz c)
    refine nF (lift (H 0 + (-(H 0 (x w)) / k (x w)) • k) (fun i hi => ?_) fun i hi hn => ?_)
    · rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      by_cases e : i = w
      · subst e; rw [div_mul_cancel₀ _ k1.ne']; ring
      · rw [Ho 0 i hi e, k0 i (sub hi) e (h0Y i hi)]; ring
    · rw [LinearMap.add_apply, LinearMap.smul_apply, k0 i (TS.1 hi) (ne_of_mem_of_not_mem hwY hn).symm ((T1 i).1 hi).2, smul_zero, add_zero]
      exact Hp 0 i (TS.1 hi) hn

/-- **Sliding a vertex along an edge does not change the faces.** -/
theorem same_faces (wz : w ≠ z) (F : Free x Finset.univ w z) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ Y : Finset ι, FaceOn x Finset.univ Y ↔ FaceOn (slide x w z r) Finset.univ Y := by
  have e1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ Y : Finset ι, FaceOn x Finset.univ Y → FaceOn (slide x w z r) Finset.univ Y := by
    refine eventually_all.2 fun Y => ?_
    by_cases h : FaceOn x Finset.univ Y
    · exact (forth wz (Finset.mem_univ _) (Finset.mem_univ _) F h).mono fun r hr _ => hr
    · exact Eventually.of_forall fun r h' => absurd h' h
  have e2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ Y : Finset ι, w ∈ Y → z ∉ Y → FaceOn (slide x w z r) Finset.univ Y → FaceOn x Finset.univ Y := by
    refine eventually_all.2 fun Y => ?_
    by_cases h : w ∈ Y ∧ z ∉ Y
    · exact (back wz Y h.1 h.2 Finset.univ (Finset.mem_univ _) (Finset.mem_univ _) F).mono fun r hr _ _ => hr
    · exact Eventually.of_forall fun r h1 h2 => absurd ⟨h1, h2⟩ h
  obtain ⟨u, u0, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (e1.and e2)
  have u0 : 0 < u := u0
  let r := min (u / 2) (1 / 2)
  have r0 : 0 < r := lt_min (by linarith) (by norm_num)
  have ru : r < u := (min_le_left _ _).trans_lt (by linarith)
  have r1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have at_ : ∀ t, 0 < t → t < u → _ := fun t h1 h2 => hu ⟨h1, h2⟩
  refine ⟨r, r0, r1, fun Y => ⟨(at_ r r0 ru).1 Y, ?_⟩⟩
  rintro ⟨sub, h, k0, k1⟩
  by_cases c1 : w ∈ Y
  · by_cases c2 : z ∈ Y
    · refine ⟨sub, h, fun i hi => ?_, fun i hi hn => ?_⟩
      · by_cases e : i = w
        · subst e
          have h1 := k0 _ c1
          have h2 := k0 _ c2
          rw [slide_ne _ wz.symm] at h2
          rw [slide_w, h2, mul_zero, add_zero] at h1
          exact (mul_eq_zero.1 h1).resolve_left (by linarith)
        · have := k0 i hi; rwa [slide_ne _ e] at this
      · have := k1 i hi hn; rwa [slide_ne _ (ne_of_mem_of_not_mem c1 hn).symm] at this
    · exact (at_ r r0 ru).2 Y c1 c2 ⟨sub, h, k0, k1⟩
  · have l0 : ∀ i ∈ Y, h (x i) = 0 := fun i hi => by have := k0 i hi; rwa [slide_ne _ (ne_of_mem_of_not_mem hi c1)] at this
    have l1 : ∀ i, i ∉ Y → i ≠ w → 0 < h (x i) := fun i hn e => by have := k1 i (Finset.mem_univ _) hn; rwa [slide_ne _ e] at this
    have l2 : ∀ i, i ≠ w → 0 ≤ h (x i) := fun i e => by
      by_cases c : i ∈ Y
      · exact (l0 i c).ge
      · exact (l1 i c e).le
    have hw' := k1 w (Finset.mem_univ _) c1
    rw [slide_w] at hw'
    rcases lt_trichotomy (h (x w)) 0 with c | c | c
    · -- the form is zero at the moving vector for some smaller parameter
      have hz : 0 < h (x z) := by
        by_contra hn
        have h1 := mul_neg_of_pos_of_neg (sub_pos.2 r1) c
        have h2 := mul_nonpos_of_nonneg_of_nonpos r0.le (not_lt.1 hn)
        linarith
      have zY : z ∉ Y := fun e => hz.ne' (l0 z e)
      have den : 0 < h (x z) - h (x w) := by linarith
      let t := -h (x w) / (h (x z) - h (x w))
      have t0 : 0 < t := div_pos (by linarith) den
      have te : t * (h (x z) - h (x w)) = -h (x w) := div_mul_cancel₀ _ den.ne'
      have tr : t < r := by
        rw [div_lt_iff₀ den]; linarith
      obtain ⟨-, g, g0, g1⟩ := (at_ t t0 (tr.trans ru)).2 (insert w Y) (Finset.mem_insert_self _ _) (by simp [wz.symm, zY])
        ⟨Finset.subset_univ _, h, fun i hi => by
          by_cases e : i = w
          · subst e; rw [slide_w]; linarith
          · rw [slide_ne _ e]; exact l0 i ((Finset.mem_insert.1 hi).resolve_left e), fun i _ hn => by
          rw [Finset.mem_insert, not_or] at hn
          rw [slide_ne _ hn.1]; exact l1 i hn.2 hn.1⟩
      have gge : ∀ i ∈ Finset.univ, 0 ≤ g (x i) := fun i hi => by
        by_cases c : i ∈ insert w Y
        · exact (g0 i c).ge
        · exact (g1 i hi c).le
      obtain ⟨M, hM⟩ := big Finset.univ (fun i => -h (x i)) (fun i => g (x i)) gge
      refine ⟨sub, -h + M • g, fun i hi => ?_, fun i hi hn => ?_⟩
      · rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, l0 i hi, g0 i (Finset.mem_insert_of_mem hi)]; simp
      · rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul]
        by_cases e : i = w
        · subst e; rw [g0 _ (Finset.mem_insert_self _ _), mul_zero, add_zero]; linarith
        · exact hM i hi (g1 i hi (by simp [e, hn]))
    · have hz : 0 < h (x z) := by
        rw [c, mul_zero, zero_add] at hw'
        exact (mul_pos_iff_of_pos_left r0).1 hw'
      have hge : ∀ i ∈ Finset.univ, 0 ≤ h (x i) := fun i _ => by
        by_cases e : i = w
        · subst e; exact c.ge
        · exact l2 i e
      obtain ⟨k, m0, m1⟩ := F h hge c hz
      obtain ⟨M, hM⟩ := big Finset.univ (fun i => k (x i)) (fun i => h (x i)) hge
      refine ⟨sub, k + M • h, fun i hi => ?_, fun i hi hn => ?_⟩
      · rw [LinearMap.add_apply, LinearMap.smul_apply, l0 i hi, m0 i (Finset.mem_univ _) (ne_of_mem_of_not_mem hi c1) (l0 i hi)]; simp
      · rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        by_cases e : i = w
        · subst e; rw [c, mul_zero, add_zero]; exact m1
        · exact hM i hi (l1 i hn e)
    · refine ⟨sub, h, l0, fun i _ hn => ?_⟩
      by_cases e : i = w
      · subst e; exact c
      · exact l1 i hn e

end

/-! ## Polytopes -/

section
variable {ι : Type} [Fintype ι] {d : ℕ}

theorem face_iff (v : ι → Fin d → ℝ) (Z : Set ι) [DecidablePred (· ∈ Z)] :
    PU6.IsFace v Z ↔ FaceOn (fun i => ((1, v i) : ℝ × (Fin d → ℝ))) Finset.univ (Finset.univ.filter (· ∈ Z)) := by
  constructor
  · rintro ⟨b, a, h1, h2⟩
    let f : Dual ℝ (ℝ × (Fin d → ℝ)) := b • LinearMap.fst ℝ ℝ (Fin d → ℝ) + ∑ k, a k • (LinearMap.proj k).comp (LinearMap.snd ℝ ℝ (Fin d → ℝ))
    have hf : ∀ i, f (1, v i) = b + ∑ k, a k * v i k := fun i => by simp [f, LinearMap.sum_apply]
    refine ⟨Finset.subset_univ _, f, fun i hi => ?_, fun i _ hn => ?_⟩
    · have hi : i ∈ Z := by simpa using hi
      rw [h2] at hi
      rw [hf]; exact hi
    · have hn : i ∉ Z := by simpa using hn
      rw [h2] at hn
      rw [hf]; exact lt_of_le_of_ne (h1 i) fun e => hn e.symm
  · rintro ⟨-, f, h1, h2⟩
    have hf : ∀ i, f (1, v i) = f (1, 0) + ∑ k, f (0, Pi.single k 1) * v i k := fun i => by rw [PU6.dual_coord, one_mul]
    have h1 : ∀ i ∈ Z, f (1, v i) = 0 := fun i hi => h1 i (by simpa using hi)
    have h2 : ∀ i ∉ Z, 0 < f (1, v i) := fun i hi => h2 i (Finset.mem_univ _) (by simpa using hi)
    refine ⟨f (1, 0), fun k => f (0, Pi.single k 1), fun i => ?_, Set.ext fun i => ?_⟩
    · rw [← hf]
      by_cases c : i ∈ Z
      · exact (h1 i c).ge
      · exact (h2 i c).le
    · show i ∈ Z ↔ f (1, 0) + ∑ k, f (0, Pi.single k 1) * v i k = 0
      rw [← hf]
      exact ⟨h1 i, fun h => by by_contra c; exact (h2 i c).ne' h⟩

/-- **A polytope with a vertex that can slide along an edge is not projectively unique.** Let `w` and `z` be two vertices of the polytope `v`, and suppose that each face that contains `w` and not `z` has `w` outside the affine hull of
its other vertices (`Free`). Suppose also that a linear map that maps each vector `(1, v i)`, `i ≠ w`, to a multiple of itself is a multiple of the identity. Then `v` is not projectively unique. -/
theorem not_unique [DecidableEq ι] {v : ι → Fin d → ℝ} (hv : PU6.IsPolytope v) {w z : ι} (wz : w ≠ z) (F : Free (fun i => ((1, v i) : ℝ × (Fin d → ℝ))) Finset.univ w z)
    (frame : ∀ g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ × (Fin d → ℝ), (∀ i, i ≠ w → ∃ k : ℝ, g (1, v i) = k • ((1, v i) : ℝ × (Fin d → ℝ))) → ∃ r : ℝ, ∀ y, g y = r • y) :
    ¬ PU6.ProjectivelyUnique v := by
  classical
  intro hu
  obtain ⟨r, r0, r1, same⟩ := same_faces wz F
  let v' : ι → Fin d → ℝ := Function.update v w ((1 - r) • v w + r • v z)
  have vw : v' w = (1 - r) • v w + r • v z := by simp [v']
  have vn : ∀ i, i ≠ w → v' i = v i := fun i hi => by simp [v', hi]
  have ev : slide (fun i => ((1, v i) : ℝ × (Fin d → ℝ))) w z r = fun i => ((1, v' i) : ℝ × (Fin d → ℝ)) := by
    funext i
    by_cases e : i = w
    · subst e
      rw [vw]; simp only [slide, Function.update_self]
      refine Prod.ext ?_ ?_ <;> simp
    · rw [slide_ne _ e, vn i e]
  have faces : ∀ Z : Set ι, PU6.IsFace v Z ↔ PU6.IsFace v' Z := fun Z => by rw [face_iff, face_iff, same, ev]
  have hp : PU6.IsPolytope v' := by
    refine PT4.Irr.poly_of_chart (LinearEquiv.refl ℝ _) (fun i => ((1, v' i) : ℝ × (Fin d → ℝ))) ⟨?_, ⟨LinearMap.fst ℝ ℝ _, fun i => ?_⟩, fun i => ?_⟩ v' (fun _ => 1) (fun _ => one_pos) (fun i => by simp)
    · rw [eq_top_iff, ← PT4.Face.hat_span hv.1, Submodule.span_le]
      have sp : ∀ i, i ≠ w → ((1, v i) : ℝ × (Fin d → ℝ)) ∈ Submodule.span ℝ (Set.range fun i => ((1, v' i) : ℝ × (Fin d → ℝ))) := fun i hi =>
        Submodule.subset_span ⟨i, by simp only [vn i hi]⟩
      rintro _ ⟨i, rfl⟩
      by_cases e : i = w
      · subst e
        have h1 : ((1, v' i) : ℝ × (Fin d → ℝ)) ∈ Submodule.span ℝ (Set.range fun i => ((1, v' i) : ℝ × (Fin d → ℝ))) := Submodule.subset_span ⟨i, rfl⟩
        have h2 := Submodule.smul_mem _ (1 - r)⁻¹ (Submodule.sub_mem _ h1 (Submodule.smul_mem _ r (sp z wz.symm)))
        have h3 : (1 - r) ≠ 0 := by linarith
        have h4 : ((1, v i) : ℝ × (Fin d → ℝ)) = (1 - r)⁻¹ • ((1, v' i) - r • (1, v z)) := by
          rw [vw, eq_inv_smul_iff₀ h3]
          refine Prod.ext ?_ ?_ <;> simp
        show ((1, v i) : ℝ × (Fin d → ℝ)) ∈ _
        rw [h4]; exact h2
      · exact sp i e
    · simp
    · obtain ⟨-, h, h1, h2⟩ := (face_iff v' {i}).1 ((faces _).1 (PT4.Face.point_face hv.2 i))
      exact ⟨h, h1 i (by simp), fun j hj => h2 j (Finset.mem_univ _) (by simpa using hj)⟩
  obtain ⟨g, k, hg⟩ := hu ι v' hp (Equiv.refl ι) (fun Z => by rw [faces]; simp)
  obtain ⟨s, hs⟩ := frame g.toLinearMap fun i hi => ⟨k i, by have := (hg i).2; rw [Equiv.refl_apply, vn i hi] at this; exact this⟩
  have h1 := (hg w).2
  rw [show g (1, v w) = s • ((1, v w) : ℝ × (Fin d → ℝ)) from hs _, Equiv.refl_apply] at h1
  have h2 : s = k w := by simpa using congrArg Prod.fst h1
  have h3 : v w = v' w := by
    have := congrArg Prod.snd h1
    rw [h2] at this
    exact smul_right_injective _ (hg w).1.ne' this
  refine wz (hv.2.injective ?_)
  rw [vw] at h3
  have h4 : r • (v z - v w) = 0 := by
    funext j
    have := congrFun h3 j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply] at this ⊢
    linarith
  exact (sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_left r0.ne')).symm

/-! ### The printed hypotheses: affine hulls, and points in general position -/

/-- Points that are affinely independent have linearly independent vectors `(1, v i)`.
HAND PROOF. Let `∑ g i (1, v i) = 0`. The first coordinate gives `∑ g i = 0`, and the others give `∑ g i v i = 0`. So all `g i` are `0`, because the points are affinely independent.
FIDELITY. This is a step of the proof of `not_unique_printed`; the paper uses it without a separate statement. -/
theorem hat_independent {κ : Type} {v : κ → Fin d → ℝ} (h : AffineIndependent ℝ v) : LinearIndependent ℝ fun i => ((1, v i) : ℝ × (Fin d → ℝ)) := by
  rw [affineIndependent_iff] at h
  rw [linearIndependent_iff']
  intro s g hg i hi
  refine h s g ?_ ?_ i hi
  · simpa [Prod.fst_sum] using congrArg Prod.fst hg
  · simpa [Prod.snd_sum] using congrArg Prod.snd hg

/-- **`d + 2` points in general position are a projective frame.** Let `T` be a set of `d + 2` names such that the points of each `d + 1` of them are affinely independent. If a linear map maps each vector `(1, v i)`, `i ∈ T`, to a multiple of itself, then it is a
multiple of the identity.
HAND PROOF. Write `x i = (1, v i)`, and let `g (x i) = k i x i`. Take `a ∈ T`. The other `d + 1` vectors are linearly independent (`hat_independent`), so they are a basis of `ℝ × ℝ^d`. Write `x a = ∑ β i x i` in this basis. If `β j = 0`, then `x a` is in the span
of the `x i` with `i ≠ a, j`; but the `d + 1` vectors `x i`, `i ≠ j`, are linearly independent too, a contradiction. So each `β i` is different from `0`. The map `g` gives `k a β i = k i β i` for each `i`, so `k i = k a`. Thus `g` is `k a` times the identity on the basis.
FIDELITY. General position is the condition of Lemma 9.12: each `d + 1` of the `d + 2` points are affinely independent. The conclusion is the hypothesis `frame` of `not_unique`; the paper says that a projective transformation that fixes these points is the identity. -/
theorem frame_of_general_position {κ : Type} {v : κ → Fin d → ℝ} {T : Finset κ} (card : T.card = d + 2)
    (general : ∀ S ⊆ T, S.card = d + 1 → AffineIndependent ℝ fun i : S => v i) (g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ × (Fin d → ℝ))
    (hg : ∀ i ∈ T, ∃ k : ℝ, g (1, v i) = k • ((1, v i) : ℝ × (Fin d → ℝ))) : ∃ r : ℝ, ∀ y, g y = r • y := by
  classical
  obtain ⟨a, ha⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
  have ce : ∀ j ∈ T, (T.erase j).card = d + 1 := fun j hj => by rw [Finset.card_erase_of_mem hj, card]; omega
  have li := hat_independent (general _ (Finset.erase_subset a T) (ce a ha))
  have fr : Fintype.card (T.erase a) = Module.finrank ℝ (ℝ × (Fin d → ℝ)) := by
    rw [Fintype.card_coe, ce a ha, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]; omega
  have : Nonempty (T.erase a) := Fintype.card_pos_iff.1 (by rw [Fintype.card_coe, ce a ha]; omega)
  let b := basisOfLinearIndependentOfCardEqFinrank li fr
  have hb : ∀ i : T.erase a, b i = ((1, v i) : ℝ × (Fin d → ℝ)) := fun i => by simp [b]
  choose! k hk using hg
  let β : T.erase a → ℝ := fun i => b.repr (1, v a) i
  have ex : ∑ i, β i • b i = ((1, v a) : ℝ × (Fin d → ℝ)) := b.sum_repr _
  have β0 : ∀ j, β j ≠ 0 := by
    intro j hj
    have aj : a ≠ (j : κ) := (Finset.ne_of_mem_erase j.2).symm
    have lj := hat_independent (general _ (Finset.erase_subset (j : κ) T) (ce _ (Finset.mem_of_mem_erase j.2)))
    refine lj.notMem_span_image (s := {i | (i : κ) ≠ a}) (x := ⟨a, Finset.mem_erase.2 ⟨aj, ha⟩⟩) (fun h => h rfl) ?_
    show ((1, v a) : ℝ × (Fin d → ℝ)) ∈ _
    rw [← ex]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases e : i = j
    · rw [e, hj, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, Finset.mem_erase.2 ⟨fun h => e (Subtype.ext h), Finset.mem_of_mem_erase i.2⟩⟩, Finset.ne_of_mem_erase i.2, ?_⟩)
      exact (hb i).symm
  have g1 : g (1, v a) = ∑ i : T.erase a, (k i * β i) • b i := by
    conv_lhs => rw [← ex]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hb i, hk i (Finset.mem_of_mem_erase i.2), smul_smul, mul_comm]
  have ki : ∀ i : T.erase a, k i = k a := fun i => by
    have e2 : b.repr (g (1, v a)) i = k i * β i := by rw [g1, b.repr_sum_self]
    have e3 : b.repr (g (1, v a)) i = k a * β i := by rw [hk a ha, map_smul]; rfl
    exact mul_right_cancel₀ (β0 i) (e2.symm.trans e3)
  have all : g = k a • LinearMap.id := b.ext fun i => by
    rw [hb i, hk i (Finset.mem_of_mem_erase i.2), ki i]; rfl
  exact ⟨k a, fun y => by rw [all]; rfl⟩

/-- A point `x` whose vector `(1, x)` is in the span of the vectors `(1, v i)`, `i ∈ s`, is in the affine hull of the points `v i`, `i ∈ s`.
HAND PROOF. If `s` is empty, the span is `0`, but the first coordinate of `(1, x)` is `1`. Else take `p = v j` with `j ∈ s`. For each vector `(c, y)` of the span, `y - c p` is in the direction of the affine hull: this is true for the vectors `(1, v i)`, and it stays true for
sums and multiples. For `(1, x)` it says that `x - p` is in the direction, so `x` is in the affine hull.
FIDELITY. This is a step of the proof of `free_of_hull`; the paper uses it without a separate statement. -/
theorem mem_hull {κ : Type} {v : κ → Fin d → ℝ} {s : Set κ} {x : Fin d → ℝ} (h : ((1, x) : ℝ × (Fin d → ℝ)) ∈ Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin d → ℝ))) '' s)) :
    x ∈ affineSpan ℝ (v '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · simp at h
  · have hp : v j ∈ affineSpan ℝ (v '' s) := subset_affineSpan ℝ _ ⟨j, hj, rfl⟩
    have key : ∀ y ∈ Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin d → ℝ))) '' s), y.2 - y.1 • v j ∈ (affineSpan ℝ (v '' s)).direction := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, hi, rfl⟩ := hy
        simpa using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ⟨i, hi, rfl⟩ : v i ∈ affineSpan ℝ (v '' s)) hp
      | zero => simp
      | add y z _ _ hy hz =>
        have e : (y + z).2 - (y + z).1 • v j = (y.2 - y.1 • v j) + (z.2 - z.1 • v j) := by rw [Prod.snd_add, Prod.fst_add, add_smul]; abel
        rw [e]; exact Submodule.add_mem _ hy hz
      | smul c y _ hy =>
        have e : (c • y).2 - (c • y).1 • v j = c • (y.2 - y.1 • v j) := by rw [Prod.smul_snd, Prod.smul_fst, smul_sub, smul_eq_mul, mul_smul]
        rw [e]; exact Submodule.smul_mem _ _ hy
    have := AffineSubspace.vadd_mem_of_mem_direction (key _ h) hp
    simpa using this

/-- The condition on the faces as the paper prints it gives the condition `Free`.
HAND PROOF. Let `h ≥ 0` at the vertices with `h(w) = 0 < h(z)`. The zeros of `h` are the vertices of a face that contains `w` and not `z`. So `v w` is not in the affine hull of the other vertices of the face, and `(1, v w)` is not in the span of their vectors (`mem_hull`). So some
linear form `f` is `0` at these vectors and different from `0` at `(1, v w)`. Take `k = f(1, v w) f`.
FIDELITY. The hypothesis is the one of Lemma 9.12: for each face of the polytope that contains `w` but not `z`, the point `v w` is not in the affine hull of the other vertices of the face. -/
theorem free_of_hull {v : ι → Fin d → ℝ} {w z : ι} (hull : ∀ Z : Set ι, PU6.IsFace v Z → w ∈ Z → z ∉ Z → v w ∉ affineSpan ℝ (v '' (Z \ {w}))) :
    Free (fun i => ((1, v i) : ℝ × (Fin d → ℝ))) Finset.univ w z := by
  classical
  intro h h1 h2 h3
  let Z : Set ι := {i | h (1, v i) = 0}
  have face : PU6.IsFace v Z := (face_iff v Z).2 ⟨Finset.subset_univ _, h, fun i hi => by simpa [Z] using hi, fun i hi hn =>
    lt_of_le_of_ne (h1 i hi) fun e => hn (by simp [Z, ← e])⟩
  have out : ((1, v w) : ℝ × (Fin d → ℝ)) ∉ Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin d → ℝ))) '' (Z \ {w})) := fun m => hull Z face h2 (fun e => h3.ne' e) (mem_hull m)
  obtain ⟨f, f0, f1⟩ := Submodule.exists_le_ker_of_notMem out
  refine ⟨f (1, v w) • f, fun i _ hi h0 => ?_, ?_⟩
  · have : f (1, v i) = 0 := f1 (Submodule.subset_span ⟨i, ⟨h0, hi⟩, rfl⟩)
    simp [this]
  · simpa using f0

/-- **Lemma 9.12, second claim, with the printed hypotheses.** Let `w` and `z` be two different vertices of the polytope `v` in `ℝ^d`. Suppose that for each face that contains `w` but not `z`, the point `v w` is not in the affine hull of the other vertices of the face. Suppose
also that `d + 2` of the vertices other than `w` (the set `T`) are in general position: each `d + 1` of them are affinely independent. Then `v` is not projectively unique.
HAND PROOF. The condition on the faces gives `Free` (`free_of_hull`). The points of `T` are a projective frame, so a linear map that maps the vectors `(1, v i)`, `i ≠ w`, to multiples of themselves is a multiple of the identity (`frame_of_general_position`). So `not_unique` applies.
FIDELITY. The names `w`, `z` are `p`, `q` in the paper. The hypotheses and the conclusion are those of the second claim of the lemma, and there is no other hypothesis. A face is given by the set of its vertices. -/
theorem not_unique_printed {v : ι → Fin d → ℝ} (hv : PU6.IsPolytope v) {w z : ι} (wz : w ≠ z)
    (hull : ∀ Z : Set ι, PU6.IsFace v Z → w ∈ Z → z ∉ Z → v w ∉ affineSpan ℝ (v '' (Z \ {w}))) {T : Finset ι} (hT : w ∉ T) (card : T.card = d + 2)
    (general : ∀ S ⊆ T, S.card = d + 1 → AffineIndependent ℝ fun i : S => v i) : ¬ PU6.ProjectivelyUnique v := by
  classical
  exact not_unique hv wz (free_of_hull hull) fun g hg => frame_of_general_position card general g fun i hi => hg i fun e => hT (e ▸ hi)

end

/-! ## The transfer to homogeneous coordinates -/

/-- `not_unique` for the vertex vectors in another chart, and for all polytopes of the type -/
theorem not_unique_homog {ι E : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E] {d : ℕ} {v : ι → Fin d → ℝ} (Θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] E)
    {p : ι → E} (a : ι → ℝ) (ha : ∀ i, 0 < a i) (hp : ∀ i, p i = a i • Θ (1, v i)) (HP : PU6.HPoly p) {w z : ι} (wz : w ≠ z) (F : Free p Finset.univ w z)
    (frame : ∀ g : E →ₗ[ℝ] E, (∀ i, i ≠ w → ∃ k : ℝ, g (p i) = k • p i) → ∃ r : ℝ, ∀ y, g y = r • y) :
    PU6.IsPolytope v ∧ ∀ (κ : Type) (_ : Fintype κ) (y : κ → Fin d → ℝ), PU6.IsPolytope y → PU6.CombEquiv v y → ¬ PU6.ProjectivelyUnique y := by
  have hv : PU6.IsPolytope v := PT4.Irr.poly_of_chart Θ p HP v a ha hp
  have hq : ∀ i, Θ (1, v i) = (a i)⁻¹ • p i := fun i => by rw [hp i, smul_smul, inv_mul_cancel₀ (ha i).ne', one_smul]
  refine ⟨hv, fun κ _ y hy c hu => ?_⟩
  obtain ⟨σ, hσ⟩ := PT4.Cap.Cnt.ce_symm c
  refine not_unique hv wz (fun h h1 h2 h3 => ?_) (fun g hg => ?_) (PL.U3.proj_unique (hu ι v hv σ hσ) hu)
  · have val : ∀ i, (h ∘ₗ Θ.symm.toLinearMap) (p i) = a i * h (1, v i) := fun i => by
      rw [hp i, map_smul, smul_eq_mul]; simp
    obtain ⟨k, k0, k1⟩ := F (h ∘ₗ Θ.symm.toLinearMap) (fun i hi => by rw [val]; exact mul_nonneg (ha i).le (h1 i hi)) (by rw [val]; simp only at h2; rw [h2, mul_zero])
      (by rw [val]; exact mul_pos (ha z) h3)
    have val' : ∀ i, (k ∘ₗ Θ.toLinearMap) (1, v i) = (a i)⁻¹ * k (p i) := fun i => by
      show k (Θ (1, v i)) = _
      rw [hq, map_smul, smul_eq_mul]
    refine ⟨k ∘ₗ Θ.toLinearMap, fun i hi e h0 => ?_, ?_⟩
    · simp only at h0 ⊢
      rw [val', k0 i hi e (by rw [val, h0, mul_zero]), mul_zero]
    · simp only
      rw [val']; exact mul_pos (inv_pos.2 (ha w)) k1
  · obtain ⟨r, hr⟩ := frame (Θ.toLinearMap ∘ₗ g ∘ₗ Θ.symm.toLinearMap) (fun i hi => by
      obtain ⟨k, hk⟩ := hg i hi
      refine ⟨k, ?_⟩
      show Θ (g (Θ.symm (p i))) = _
      rw [hp i, map_smul, LinearEquiv.symm_apply_apply, map_smul, hk, map_smul, map_smul, smul_comm])
    refine ⟨r, fun y => ?_⟩
    apply Θ.injective
    have := hr (Θ y)
    rw [map_smul, ← this]
    show _ = Θ (g (Θ.symm (Θ y)))
    rw [LinearEquiv.symm_apply_apply]

theorem pos_right {a b : ℝ} (h : 0 < a * b) (ha : 0 ≤ a) : 0 < b := by
  by_contra hn
  exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos ha (not_lt.1 hn)))

/-- the linear form with the coefficients `u` -/
noncomputable def frm (u : Fin 5 → ℝ) : Dual ℝ (Fin 5 → ℝ) := ∑ j, u j • LinearMap.proj j

theorem frm_apply (u y : Fin 5 → ℝ) : frm u y = u 0 * y 0 + u 1 * y 1 + u 2 * y 2 + u 3 * y 3 + u 4 * y 4 := by
  simp [frm, Fin.sum_univ_five]

/-- five vectors that span, with one factor, determine the linear map -/
theorem span_five {ι : Type} {p : ι → Fin 5 → ℝ} {c : Fin 5 → ι} (sp : ∀ y : Fin 5 → ℝ, ∃ b : Fin 5 → ℝ, y = ∑ j, b j • p (c j)) :
    Submodule.span ℝ (Set.range p) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨b, rfl⟩ := sp y
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem frame_five {ι : Type} {p : ι → Fin 5 → ℝ} {c : Fin 5 → ι} (sp : ∀ y : Fin 5 → ℝ, ∃ b : Fin 5 → ℝ, y = ∑ j, b j • p (c j)) (g : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) {r : ℝ}
    (hg : ∀ j, g (p (c j)) = r • p (c j)) (y : Fin 5 → ℝ) : g y = r • y := by
  obtain ⟨b, rfl⟩ := sp y
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hg, smul_comm]

/-! ## The example of Xu with 13 vertices -/

/-- the number `t = (√5 - 1)/2` -/
noncomputable def gold : ℝ := (√5 - 1) / 2

theorem gold_sq : gold ^ 2 = 1 - gold := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold gold; linear_combination this / 4

theorem gold_lo : 0.6180339 < gold := by
  have : (2.2360678 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold gold; linarith

theorem gold_hi : gold < 0.6180340 := by
  have : √5 < (2.2360680 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold gold; linarith

/-- The 13 vectors of the exact model in Table 3 of Xu's preprint, in his order `X, Y, Z, A, B, C, D, E, F, z, U, V, W`. The first coordinate is the affine denominator. -/
noncomputable def xuVec (t : ℝ) : Fin 13 → Fin 5 → ℝ := ![
  ![3 * t, 1, t, 1, t],
  ![5 * t, 1, 1, 0, 2],
  ![1, 0, 0, t, 0],
  ![1 + 4 * t, 1 + t, t, 1, 2 * t],
  ![1 + t, 1 - t, 0, 1 - t, 0],
  ![6 - 2 * t, 1 + t, 1 + t, 2 + 2 * t, 1],
  ![1 + 3 * t, t, 0, 0, 3 * t],
  ![1 + t, 0, t, 0, t],
  ![1 + 6 * t, 2 * t, -2 + 4 * t, 4 * t, 0],
  ![1 + 3 * t, 0, 0, t, 4 * t],
  ![1, 0, 0, 0, 0],
  ![1, 0, 0, 0, 1],
  ![2 + 5 * t, 0, 1, 4, 0]]

/-- The 15 vectors in Section 3 of Folkerts's preprint, in the order `A, B, C, D, E, F, U, V, X₀, X₁, X₂, Y₁, Y₂, Z₁, Z₂`, with the parameters `a₁, a₂` of `X₁, X₂`, `b₁, b₂` of `Y₁, Y₂` and `c₁, c₂` of `Z₁, Z₂` -/
noncomputable def foVec (t a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) : Fin 15 → Fin 5 → ℝ := ![
  ![1, 1, 1, 0, 0], ![1, 1 + t, 1, 0, 0], ![0, 1, 1, 1, 1], ![t, 1, 1, 0, 0], ![t, 1 + t, 1, 0, t], ![1, 1, 0, t, 0], ![0, 0, 0, 3 + t, 1], ![0, 0, 0, 1, 1],
  ![1, 0, 0, 1, 1], ![1, 0, 0, 4 * (1 + t + a₁), a₁], ![1, 0, 0, 4 * (1 + t + a₂), a₂], ![0, 1, 0, 0, b₁], ![0, 1, 0, 0, b₂], ![0, 0, 1, c₁, 0], ![0, 0, 1, c₂, 0]]

/-- the value of a form with given coefficients at one of the listed vectors -/
local macro "value" : tactic => `(tactic| first | (simp [xuVec, foVec]; done) | (simp [xuVec, foVec]; linarith))

/-- for each vertex the coefficients of a form that is zero at this vertex and positive at the other ones; each is the sum of two rows of the same table -/
noncomputable def xuForm (t : ℝ) : Fin 13 → Fin 5 → ℝ := ![
  ![t, -1 - t, -t, -1 + 2 * t, 1],
  ![1 + t, -4 + 2 * t, -1, 2, -t],
  ![4 + 2 * t, -7 + 2 * t, 7 + 2 * t, -6 - 4 * t, -3 + 5 * t],
  ![4 * t, -7 - t, 10 - t, -1, 1 - 3 * t],
  ![2 * t, -5 + t, 4 + t, 1 - 3 * t, 3 - 3 * t],
  ![1 + t, 1 - 2 * t, -6, 0, 3 - t],
  ![4 - 4 * t, -3 - t, 1 + 10 * t, 1 - 4 * t, -3 + 3 * t],
  ![2 + t, 3 - 3 * t, -3 - 4 * t, -2 + 2 * t, -2 + t],
  ![2 * t, -3 - 3 * t, -1 + t, 2 - 3 * t, 7 - 3 * t],
  ![1 + 5 * t, -5 + 2 * t, 7 - 2 * t, -5, -1 - 4 * t],
  ![0, 0, 0, 1, 1],
  ![2 + t, -2 - 2 * t, 2 - t, 2 - 3 * t, -2 - t],
  ![34 + 17 * t, 51 - 9 * t, -53 - 35 * t, -25 - 21 * t, -31 - 16 * t]]

/-- the 13 points in `ℝ⁴` -/
noncomputable def xuPoint (i : Fin 13) (j : Fin 4) : ℝ := xuVec gold i j.succ / xuVec gold i 0

set_option maxHeartbeats 4000000 in
theorem xu_vert {t : ℝ} (h : t ^ 2 = 1 - t) (l : 0.6180339 < t) (u : t < 0.6180340) (i j : Fin 13) :
    (i = j → frm (xuForm t i) (xuVec t j) = 0) ∧ (i ≠ j → 0 < frm (xuForm t i) (xuVec t j)) := by
  rw [frm_apply]
  fin_cases i <;> fin_cases j <;> (refine ⟨fun e => ?_, fun e => ?_⟩ <;>
    first
    | exact absurd e (by decide)
    | (simp [xuForm, xuVec]; done)
    | (simp [xuForm, xuVec]; linarith))

theorem xu_pos {t : ℝ} (l : 0.6180339 < t) (u : t < 0.6180340) (i : Fin 13) : 0 < xuVec t i 0 := by
  fin_cases i <;> simp [xuVec] <;> linarith

theorem xu_span {t : ℝ} (l : 0.6180339 < t) (y : Fin 5 → ℝ) : ∃ b : Fin 5 → ℝ, y = ∑ j, b j • xuVec t (![6, 7, 2, 11, 10] j) := by
  have t0 : t ≠ 0 := by linarith
  refine ⟨![y 1 / t, y 2 / t, y 3 / t, y 4 - 3 * y 1 - y 2, y 0 - (1 + 3 * t) * (y 1 / t) - (1 + t) * (y 2 / t) - y 3 / t - (y 4 - 3 * y 1 - y 2)], ?_⟩
  funext k
  fin_cases k <;> simp [Fin.sum_univ_five, xuVec] <;> field_simp
  · ring
  · ring

theorem xu_frame {t : ℝ} (h : t ^ 2 = 1 - t) (l : 0.6180339 < t) (g : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) (hg : ∀ i, i ≠ (12 : Fin 13) → ∃ k : ℝ, g (xuVec t i) = k • xuVec t i) :
    ∃ r : ℝ, ∀ y, g y = r • y := by
  have t0 : 0 < t := by linarith
  obtain ⟨kX, eX⟩ := hg 0 (by decide)
  obtain ⟨kD, eD⟩ := hg 6 (by decide)
  obtain ⟨kE, eE⟩ := hg 7 (by decide)
  obtain ⟨kZ, eZ⟩ := hg 2 (by decide)
  obtain ⟨kV, eV⟩ := hg 11 (by decide)
  obtain ⟨kU, eU⟩ := hg 10 (by decide)
  have rel : t • xuVec t 0 = xuVec t 6 + t • xuVec t 7 + xuVec t 2 - (3 * t) • xuVec t 11 - (3 * t) • xuVec t 10 := by
    funext k
    fin_cases k <;> simp [xuVec] <;> linarith
  have e := congrArg g rel
  simp only [map_add, map_sub, map_smul, eX, eD, eE, eZ, eV, eU] at e
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  have e3 := congrFun e 3
  have e4 := congrFun e 4
  simp [xuVec] at e0 e1 e2 e3 e4
  have h1 : kD = kX := by
    apply mul_left_cancel₀ t0.ne'; linarith
  have h2 : kE = kX := (e2.resolve_right t0.ne').symm
  have h3 : kZ = kX := by
    apply mul_left_cancel₀ t0.ne'; linarith
  subst h1 h2 h3
  have h4 : kV = kZ := by
    apply mul_left_cancel₀ t0.ne'; linarith
  subst h4
  have h5 : kU = kV := by
    apply mul_left_cancel₀ t0.ne'; linear_combination (1 / 3 : ℝ) * e0 - kV * h * (2 / 3)
  subst h5
  refine ⟨kU, frame_five (c := ![6, 7, 2, 11, 10]) (xu_span l) g fun j => ?_⟩
  fin_cases j
  exacts [eD, eE, eZ, eV, eU]

/-- each face that contains `W` and not `Z` lies in the facet `C E F U W` or in the facet `C E z W`, up to the vertices on the rows 9 and 18 of the table -/
theorem xu_free {t : ℝ} (h : t ^ 2 = 1 - t) (l : 0.6180339 < t) (u : t < 0.6180340) : Free (xuVec t) Finset.univ 12 2 := by
  intro f f0 fW fZ
  have t0 : 0 < t := by linarith
  have rX : xuVec t 0 = t • xuVec t 5 + (-1 + 3 * t) • xuVec t 2 + (-1 + t) • xuVec t 12 := by
    funext k; fin_cases k <;> simp [xuVec] <;> linarith
  have rA : xuVec t 3 = xuVec t 5 + (1 - t) • xuVec t 7 + (5 - t) • xuVec t 2 - (2 * t) • xuVec t 12 := by
    funext k; fin_cases k <;> simp [xuVec] <;> linarith
  have rV : (17 : ℝ) • xuVec t 11 = (1 + t) • xuVec t 7 + xuVec t 10 + (4 + 4 * t) • xuVec t 9 - xuVec t 12 := by
    funext k; fin_cases k <;> simp [xuVec] <;> linarith
  have rU : xuVec t 10 = (4 : ℝ) • xuVec t 11 + (1 + t) • xuVec t 2 - (1 + t) • xuVec t 9 := by
    funext k; fin_cases k <;> simp [xuVec] <;> linarith
  have rD : xuVec t 6 = (1 - t) • xuVec t 5 + (-3 + 6 * t) • xuVec t 10 + (-1 + 4 * t) • xuVec t 11 + (2 : ℝ) • xuVec t 2 - t • xuVec t 12 := by
    funext k; fin_cases k <;> simp [xuVec] <;> linarith
  have rY : (3 : ℝ) • xuVec t 1 = (3 * t) • xuVec t 5 + (2 + 2 * t) • xuVec t 7 + (4 - 3 * t) • xuVec t 11 + (2 + 2 * t) • xuVec t 2 - (2 : ℝ) • xuVec t 12 := by
    funext k; fin_cases k <;> simp [xuVec] <;> linarith
  have rB : xuVec t 4 = t • xuVec t 6 + (1 - t) • xuVec t 11 + (2 * t) • xuVec t 2 - t • xuVec t 9 := by
    funext k; fin_cases k <;> simp [xuVec] <;> linarith
  have rF : xuVec t 8 = (2 - 2 * t) • xuVec t 3 + (5 - 3 * t) • xuVec t 2 - (1 - t) • xuVec t 9 := by
    funext k; fin_cases k <;> simp [xuVec] <;> linarith
  replace rX := congrArg f rX
  replace rA := congrArg f rA
  replace rV := congrArg f rV
  replace rU := congrArg f rU
  replace rD := congrArg f rD
  replace rY := congrArg f rY
  replace rB := congrArg f rB
  replace rF := congrArg f rF
  simp only [map_add, map_sub, map_smul, smul_eq_mul, fW, mul_zero, add_zero, sub_zero] at rX rA rV rU rD rY rB rF
  have n : ∀ i, 0 ≤ f (xuVec t i) := fun i => f0 i (Finset.mem_univ i)
  have pX : 0 < f (xuVec t 0) := by
    have := mul_nonneg t0.le (n 5); have := mul_pos (show 0 < -1 + 3 * t by linarith) fZ; linarith
  have pA : 0 < f (xuVec t 3) := by
    have := mul_nonneg (show 0 ≤ 1 - t by linarith) (n 7); have := mul_pos (show 0 < 5 - t by linarith) fZ; have := n 5; linarith
  have pD : 0 < f (xuVec t 6) := by
    have := mul_nonneg (show 0 ≤ 1 - t by linarith) (n 5); have := mul_nonneg (show 0 ≤ -3 + 6 * t by linarith) (n 10)
    have := mul_nonneg (show 0 ≤ -1 + 4 * t by linarith) (n 11); linarith
  have pY : 0 < f (xuVec t 1) := by
    have := mul_nonneg (show 0 ≤ 3 * t by linarith) (n 5); have := mul_nonneg (show 0 ≤ 2 + 2 * t by linarith) (n 7)
    have := mul_nonneg (show 0 ≤ 4 - 3 * t by linarith) (n 11); have := mul_pos (show 0 < 2 + 2 * t by linarith) fZ; linarith
  rcases (n 9).eq_or_lt with c | c
  · rw [← c] at rU rB rF
    have pU : 0 < f (xuVec t 10) := by
      have := n 11; have := mul_pos (show 0 < 1 + t by linarith) fZ; linarith
    have pB : 0 < f (xuVec t 4) := by
      have := mul_pos t0 pD; have := mul_nonneg (show 0 ≤ 1 - t by linarith) (n 11); have := mul_pos (show 0 < 2 * t by linarith) fZ; linarith
    have pF : 0 < f (xuVec t 8) := by
      have := mul_pos (show 0 < 2 - 2 * t by linarith) pA; have := mul_pos (show 0 < 5 - 3 * t by linarith) fZ; linarith
    refine ⟨frm ![1 + t, -1 + 3 * t, -2 - t, -1, -1 - t], fun i _ hi h0 => ?_, ?_⟩
    · rw [frm_apply]
      fin_cases i
      · exact absurd h0 pX.ne'
      · exact absurd h0 pY.ne'
      · exact absurd h0 fZ.ne'
      · exact absurd h0 pA.ne'
      · exact absurd h0 pB.ne'
      · value
      · exact absurd h0 pD.ne'
      · value
      · exact absurd h0 pF.ne'
      · value
      · exact absurd h0 pU.ne'
      · value
      · exact absurd rfl hi
    · rw [frm_apply]; value
  · have pV : 0 < f (xuVec t 11) := by
      have := mul_nonneg (show 0 ≤ 1 + t by linarith) (n 7); have := n 10; have := mul_pos (show 0 < 4 + 4 * t by linarith) c; linarith
    refine ⟨frm ![0, -t, -1 - t, t, 1 + t], fun i _ hi h0 => ?_, ?_⟩
    · rw [frm_apply]
      fin_cases i
      · value
      · exact absurd h0 pY.ne'
      · exact absurd h0 fZ.ne'
      · exact absurd h0 pA.ne'
      · value
      · value
      · exact absurd h0 pD.ne'
      · value
      · value
      · exact absurd h0 c.ne'
      · value
      · exact absurd h0 pV.ne'
      · exact absurd rfl hi
    · rw [frm_apply]; value

/-- the chart in which the first coordinate is the denominator -/
noncomputable def chartFirst : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ) where
  toFun q := ![q.1, q.2 0, q.2 1, q.2 2, q.2 3]
  invFun y := (y 0, ![y 1, y 2, y 3, y 4])
  map_add' p q := by funext k; fin_cases k <;> simp
  map_smul' c p := by funext k; fin_cases k <;> simp
  left_inv q := by refine Prod.ext rfl (funext fun k => ?_); fin_cases k <;> simp
  right_inv y := by funext k; fin_cases k <;> simp

/-- **The example of Xu is not projectively unique.** The 13 points with the homogeneous coordinates of the exact model in Table 3 of the preprint are the vertices of a 4-polytope, and no polytope that is combinatorially equivalent to it
is projectively unique.

HAND PROOF. The row sums `xuForm` show that the points are the vertices of a polytope. Slide `W` along the edge from `W` to `Z`. Let `h ≥ 0` be a form with `h(W) = 0` and `h(Z) > 0`. The relations in `xu_free` give `h > 0` at `X, A, D, Y`.
If `h(z) > 0`, then `h(V) > 0`, and the form of row 9 is zero at `X, B, C, E, F, U` and positive at `W`. If `h(z) = 0`, then `h > 0` at `U, B, F`, and the form of row 18 is zero at `Y, C, E, z, V` and positive at `W`. So `not_unique` applies.
The points `D, E, Z, V, U, X` are a projective frame.

FIDELITY. Printed: "The example of Xu with 13 vertices is not projectively unique." Lean writes the points out, proves that they are the vertices of a polytope, and says the claim for each polytope of its combinatorial type. That this polytope has no
realization with rational coordinates is Xu's theorem; it is not used and not stated here. -/
theorem xu_not_unique : PU6.IsPolytope xuPoint ∧ ∀ (κ : Type) (_ : Fintype κ) (y : κ → Fin 4 → ℝ), PU6.IsPolytope y → PU6.CombEquiv xuPoint y → ¬ PU6.ProjectivelyUnique y := by
  have pos := xu_pos gold_lo gold_hi
  refine not_unique_homog chartFirst (p := xuVec gold) (fun i => xuVec gold i 0) pos (fun i => ?_) ⟨span_five (xu_span gold_lo), ⟨frm ![1, 0, 0, 0, 0], fun i => ?_⟩, fun i => ?_⟩
    (w := 12) (z := 2) (by decide) (xu_free gold_sq gold_lo gold_hi) (xu_frame gold_sq gold_lo)
  · have := (pos i).ne'
    funext k
    fin_cases k <;> simp [chartFirst, xuPoint] <;> field_simp
  · rw [frm_apply]; simpa using pos i
  · exact ⟨frm (xuForm gold i), (xu_vert gold_sq gold_lo gold_hi i i).1 rfl, fun j hj => (xu_vert gold_sq gold_lo gold_hi i j).2 hj.symm⟩

/-! ## The examples of Folkerts with 15 vertices -/

/-- the points of the affine section `x + y + z + u + v = 1`, in the coordinates `x, y, z, u` -/
noncomputable def foPoint (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (i : Fin 15) (j : Fin 4) : ℝ :=
  foVec gold a₁ a₂ b₁ b₂ c₁ c₂ i j.castSucc / ∑ k, foVec gold a₁ a₂ b₁ b₂ c₁ c₂ i k

/-- the conditions on the parameters: `X₁, X₂` with `0 < a₁ < a₂ < 1`, `Y₁, Y₂` with `2 - 1/(3 + t) < b₁ < b₂ < 2`, `Z₁, Z₂` with `2 < c₁ < c₂ < 2 + t` -/
structure FoPar (t a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) : Prop where
  a : 0 < a₁ ∧ a₁ < a₂ ∧ a₂ < 1
  b : 2 - 1 / (3 + t) < b₁ ∧ b₁ < b₂ ∧ b₂ < 2
  c : 2 < c₁ ∧ c₁ < c₂ ∧ c₂ < 2 + t

/-- for each vertex the coefficients of a form that is zero at this vertex and positive at the other ones. With `H = (4+3t, -4-2t, 2+t, -1, 3+t)`, `h_CF = H + (1,-1,1,0,0)`, `h_AC = (0,2,-2,1,-1)`,
`h_BE = 4H + (0,0,0,t²,0)` they are `u+v+h_AC+z-x`, `u+v+h_BE`, `h_CF+h_AC+x`, `u+v+h_AC+x-tz`, `u+h_CF`, `v+h_CF`, `y+h_CF`, `x+y+h_AC`, `y+z+u-x+h_AC`, `y+v-a₁x+h_BE`, `y+a₂x-v+h_BE`,
`2(x+z+u)+v-b₁y`, `2(x+z+u)+b₂y-v`, `2(x+y+v)+u-c₁z`, `8(x+y+v)+c₂z-u`. -/
noncomputable def foForm (t a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) : Fin 15 → Fin 5 → ℝ := ![
  ![-1, 2, -1, 2, 0], ![16 + 12 * t, -16 - 8 * t, 8 + 4 * t, -2 - t, 13 + 4 * t], ![6 + 3 * t, -3 - 2 * t, 1 + t, 0, 2 + t], ![1, 2, -2 - t, 2, 0], ![5 + 3 * t, -5 - 2 * t, 3 + t, 0, 3 + t],
  ![5 + 3 * t, -5 - 2 * t, 3 + t, -1, 4 + t], ![5 + 3 * t, -4 - 2 * t, 3 + t, -1, 3 + t], ![1, 3, -2, 1, -1], ![-1, 3, -1, 2, -1], ![16 + 12 * t - a₁, -15 - 8 * t, 8 + 4 * t, -3 - t, 13 + 4 * t],
  ![16 + 12 * t + a₂, -15 - 8 * t, 8 + 4 * t, -3 - t, 11 + 4 * t], ![2, -b₁, 2, 2, 1], ![2, b₂, 2, 2, -1], ![2, 2, -c₁, 1, 2], ![8, 8, c₂, -1, 8]]

section
variable {t a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}

theorem fo_low (l : 0 < t) (P : FoPar t a₁ a₂ b₁ b₂ c₁ c₂) : 5 + 2 * t < (3 + t) * b₁ := by
  have h3 : 0 < 3 + t := by linarith
  have := mul_lt_mul_of_pos_left P.b.1 h3
  rw [mul_sub, mul_one_div_cancel h3.ne'] at this
  linarith

set_option maxHeartbeats 8000000 in
theorem fo_vert (h : t ^ 2 = 1 - t) (l : 0.6180339 < t) (u : t < 0.6180340) (P : FoPar t a₁ a₂ b₁ b₂ c₁ c₂) (i j : Fin 15) :
    (i = j → frm (foForm t a₁ a₂ b₁ b₂ c₁ c₂ i) (foVec t a₁ a₂ b₁ b₂ c₁ c₂ j) = 0) ∧ (i ≠ j → 0 < frm (foForm t a₁ a₂ b₁ b₂ c₁ c₂ i) (foVec t a₁ a₂ b₁ b₂ c₁ c₂ j)) := by
  have low := fo_low (by linarith) P
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1, c2, c3⟩ := P
  have t0 : 0 < t := by linarith
  have b0 : 1.7 < b₁ := by nlinarith
  have s1 := mul_pos t0 a1
  have s2 := mul_pos t0 (sub_pos.2 a2)
  have s3 := mul_pos t0 (sub_pos.2 a3)
  have s4 := mul_pos t0 (sub_pos.2 b2)
  have s5 := mul_pos t0 (sub_pos.2 b3)
  have s6 := mul_pos t0 (sub_pos.2 c1)
  have s7 := mul_pos t0 (sub_pos.2 c2)
  have s8 := mul_pos t0 (sub_pos.2 c3)
  rw [frm_apply]
  fin_cases i <;> fin_cases j <;> (refine ⟨fun e => ?_, fun e => ?_⟩ <;>
    first
    | exact absurd e (by decide)
    | (simp [foForm, foVec]; done)
    | (simp [foForm, foVec]; linarith)
    | (simp [foForm, foVec]; nlinarith))

theorem fo_pos (l : 0 < t) (P : FoPar t a₁ a₂ b₁ b₂ c₁ c₂) (i : Fin 15) : 0 < ∑ k, foVec t a₁ a₂ b₁ b₂ c₁ c₂ i k := by
  have low := fo_low l P
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1, c2, c3⟩ := P
  have b0 : 0 < b₁ := by
    by_contra hn
    have := mul_nonneg (show 0 ≤ 3 + t by linarith) (neg_nonneg.2 (not_lt.1 hn))
    linarith
  rw [Fin.sum_univ_five]
  fin_cases i <;> simp [foVec] <;> linarith

theorem fo_span (l : 0 < t) (u : t < 1) (y : Fin 5 → ℝ) : ∃ b : Fin 5 → ℝ, y = ∑ j, b j • foVec t a₁ a₂ b₁ b₂ c₁ c₂ (![0, 1, 3, 6, 7] j) := by
  have t0 : t ≠ 0 := l.ne'
  have t1 : 1 - t ≠ 0 := by linarith
  have t2 : 2 + t ≠ 0 := by linarith
  refine ⟨![y 2 - (y 1 - y 2) / t - (y 2 - y 0) / (1 - t), (y 1 - y 2) / t, (y 2 - y 0) / (1 - t), (y 3 - y 4) / (2 + t), y 4 - (y 3 - y 4) / (2 + t)], ?_⟩
  funext k
  fin_cases k <;> simp [Fin.sum_univ_five, foVec] <;> field_simp <;> ring

theorem fo_frame (l : 0 < t) (u : t < 1) (g : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ))
    (hg : ∀ i, i ≠ (11 : Fin 15) → ∃ k : ℝ, g (foVec t a₁ a₂ b₁ b₂ c₁ c₂ i) = k • foVec t a₁ a₂ b₁ b₂ c₁ c₂ i) : ∃ r : ℝ, ∀ y, g y = r • y := by
  obtain ⟨kA, eA⟩ := hg 0 (by decide)
  obtain ⟨kB, eB⟩ := hg 1 (by decide)
  obtain ⟨kD, eD⟩ := hg 3 (by decide)
  obtain ⟨kE, eE⟩ := hg 4 (by decide)
  obtain ⟨kU, eU⟩ := hg 6 (by decide)
  obtain ⟨kV, eV⟩ := hg 7 (by decide)
  let p := foVec t a₁ a₂ b₁ b₂ c₁ c₂
  have rel : (2 + t) • p 4 = (2 + t) • p 3 + (2 + t) • p 1 - (2 + t) • p 0 - t • p 6 + (t * (3 + t)) • p 7 := by
    funext k
    fin_cases k <;> simp [p, foVec] <;> ring
  have e := congrArg g rel
  simp only [map_add, map_sub, map_smul, p, eA, eB, eD, eE, eU, eV] at e
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  have e3 := congrFun e 3
  have e4 := congrFun e 4
  simp only [foVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, mul_zero, mul_one, add_zero, sub_zero, zero_sub] at e0 e1 e2 e3 e4
  have t2 : 0 < 2 + t := by linarith
  -- first the plane of `A`, `B`, `D`, `E`
  have f0 : kE * t = kD * t + kB - kA := by apply mul_left_cancel₀ t2.ne'; linarith
  have f1 : kE * (1 + t) = kD + kB * (1 + t) - kA := by apply mul_left_cancel₀ t2.ne'; linarith
  have f2 : kE = kD + kB - kA := by apply mul_left_cancel₀ t2.ne'; linarith
  have h1 : kD = kE := by
    have : (1 - t) * (kD - kE) = 0 := by linear_combination f0 - f2
    have := (mul_eq_zero.1 this).resolve_left (by linarith)
    linarith
  have h2 : kB = kE := by
    have : t * (kB - kE) = 0 := by linear_combination f2 - f1
    have := (mul_eq_zero.1 this).resolve_left l.ne'
    linarith
  have h3 : kA = kE := by linarith
  have h4 : kU = kV := by
    have : t * (3 + t) * (kU - kV) = 0 := by linear_combination e3
    have := (mul_eq_zero.1 this).resolve_left (mul_pos l (by linarith)).ne'
    linarith
  have h5 : kV = kE := by
    subst h4
    have : t * (2 + t) * (kU - kE) = 0 := by linear_combination -e4
    have := (mul_eq_zero.1 this).resolve_left (mul_pos l t2).ne'
    linarith
  rw [h5] at h4
  refine ⟨kE, frame_five (p := foVec t a₁ a₂ b₁ b₂ c₁ c₂) (c := ![0, 1, 3, 6, 7]) (fo_span l u) g fun j => ?_⟩
  fin_cases j
  · exact h3 ▸ eA
  · exact h2 ▸ eB
  · exact h1 ▸ eD
  · exact h4 ▸ eU
  · exact h5 ▸ eV

/-- each face that contains `Y₁` and not `Y₂` has its other vertices among `C, E, F, U` or among `B, E, F` -/
theorem fo_free (h : t ^ 2 = 1 - t) (l : 0 < t) (u : t < 1) (P : FoPar t a₁ a₂ b₁ b₂ c₁ c₂) : Free (foVec t a₁ a₂ b₁ b₂ c₁ c₂) Finset.univ 11 12 := by
  have low := fo_low l P
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1, c2, c3⟩ := P
  intro f f0 fW fZ
  obtain ⟨e, he⟩ : ∃ e, e = b₂ - b₁ := ⟨_, rfl⟩
  have e0 : 0 < e := by linarith
  have t3 : 0 < 3 + t := by linarith
  have low' : 3 * b₁ + t * b₁ > 5 + 2 * t := by linarith
  have bb : 1 < b₁ := by
    by_contra hn
    have := mul_nonneg t3.le (sub_nonneg.2 (not_lt.1 hn))
    linarith
  let p := foVec t a₁ a₂ b₁ b₂ c₁ c₂
  have rD : e • p 3 = e • p 4 + (t * (b₁ - 1)) • p 12 - (t * (b₂ - 1)) • p 11 := by
    funext k; fin_cases k <;> simp [p, foVec, he] <;> ring
  have rA : e • p 0 = e • p 1 + (t * b₁) • p 12 - (t * b₂) • p 11 := by
    funext k; fin_cases k <;> simp [p, foVec, he] <;> ring
  have rV : (e * (3 + t)) • p 7 = e • p 6 + (2 + t) • p 12 - (2 + t) • p 11 := by
    funext k; fin_cases k <;> simp [p, foVec, he] <;> ring
  have rX0 : e • p 8 = e • p 5 + (e * (1 - t)) • p 7 + (b₁ + t) • p 12 - (b₂ + t) • p 11 := by
    funext k; fin_cases k <;> simp [p, foVec, he] <;> ring
  have rX1 : ((3 + t) * e) • p 9 = ((3 + t) * e) • p 5 + (e * (4 + 3 * t + 4 * a₁)) • p 6 + ((3 + t) * b₁ - (4 + 3 * t + (1 - t) * a₁)) • p 12 - ((3 + t) * b₂ - (4 + 3 * t + (1 - t) * a₁)) • p 11 := by
    funext k; fin_cases k <;> simp [p, foVec, he] <;> ring
  have rX2 : ((3 + t) * e) • p 10 = ((3 + t) * e) • p 5 + (e * (4 + 3 * t + 4 * a₂)) • p 6 + ((3 + t) * b₁ - (4 + 3 * t + (1 - t) * a₂)) • p 12 - ((3 + t) * b₂ - (4 + 3 * t + (1 - t) * a₂)) • p 11 := by
    funext k; fin_cases k <;> simp [p, foVec, he] <;> ring
  have rZ1 : ((3 + t) * e) • p 13 = ((3 + t) * e) • p 2 + (e * (c₁ - 1)) • p 6 + ((3 + t) * b₁ - (2 + t + c₁)) • p 12 - ((3 + t) * b₂ - (2 + t + c₁)) • p 11 := by
    funext k; fin_cases k <;> simp [p, foVec, he] <;> ring
  have rZ2 : ((3 + t) * e) • p 14 = ((3 + t) * e) • p 2 + (e * (c₂ - 1)) • p 6 + ((3 + t) * b₁ - (2 + t + c₂)) • p 12 - ((3 + t) * b₂ - (2 + t + c₂)) • p 11 := by
    funext k; fin_cases k <;> simp [p, foVec, he] <;> ring
  have rB : ((3 + t) * e) • p 1 + ((1 + t) * e) • p 6 = ((3 + t) * e) • p 2 + ((3 + t) * e) • p 5 + ((1 - t) * ((3 + t) * b₁) - 2) • p 12 - ((1 - t) * ((3 + t) * b₂) - 2) • p 11 := by
    funext k; fin_cases k <;> simp [p, foVec, he] <;> ring
  have rE : p 4 + (1 - t) • p 6 = t • p 5 + p 2 := by
    funext k; fin_cases k <;> simp [p, foVec] <;> linarith
  replace rD := congrArg f rD
  replace rA := congrArg f rA
  replace rV := congrArg f rV
  replace rX0 := congrArg f rX0
  replace rX1 := congrArg f rX1
  replace rX2 := congrArg f rX2
  replace rZ1 := congrArg f rZ1
  replace rZ2 := congrArg f rZ2
  replace rB := congrArg f rB
  replace rE := congrArg f rE
  have fW : f (p 11) = 0 := fW
  have fZ : 0 < f (p 12) := fZ
  simp only [map_add, map_sub, map_smul, smul_eq_mul, fW, mul_zero, sub_zero] at rD rA rV rX0 rX1 rX2 rZ1 rZ2 rB rE
  have n : ∀ i, 0 ≤ f (p i) := fun i => f0 i (Finset.mem_univ i)
  have s3 : 0 < (3 + t) * e := mul_pos t3 e0
  have pD : 0 < f (p 3) := by
    refine pos_right (a := e) ?_ e0.le
    have := mul_nonneg e0.le (n 4); have := mul_pos (mul_pos l (sub_pos.2 bb)) fZ; linarith
  have pA : 0 < f (p 0) := by
    refine pos_right (a := e) ?_ e0.le
    have := mul_nonneg e0.le (n 1); have := mul_pos (mul_pos l (zero_lt_one.trans bb)) fZ; linarith
  have pV : 0 < f (p 7) := by
    refine pos_right (a := e * (3 + t)) ?_ (mul_pos e0 t3).le
    have := mul_nonneg e0.le (n 6); have := mul_pos (show 0 < 2 + t by linarith) fZ; linarith
  have pX0 : 0 < f (p 8) := by
    refine pos_right (a := e) ?_ e0.le
    have := mul_nonneg e0.le (n 5); have := mul_nonneg (mul_pos e0 (sub_pos.2 u)).le (n 7); have := mul_pos (show 0 < b₁ + t by linarith) fZ; linarith
  have pX : ∀ a, 0 < a → a < 1 → 0 < ((3 + t) * e) * f (p 5) + (e * (4 + 3 * t + 4 * a)) * f (p 6) + ((3 + t) * b₁ - (4 + 3 * t + (1 - t) * a)) * f (p 12) := by
    intro a h1 h2
    have g1 := mul_nonneg s3.le (n 5)
    have g2 := mul_nonneg (mul_pos e0 (show 0 < 4 + 3 * t + 4 * a by linarith)).le (n 6)
    have g3 := mul_pos (sub_pos.2 u) (sub_pos.2 h2)
    have g4 := mul_pos (show 0 < (3 + t) * b₁ - (4 + 3 * t + (1 - t) * a) by linarith) fZ
    linarith
  have pX1 : 0 < f (p 9) := pos_right (a := (3 + t) * e) (by rw [rX1]; exact pX a₁ a1 (by linarith)) s3.le
  have pX2 : 0 < f (p 10) := pos_right (a := (3 + t) * e) (by rw [rX2]; exact pX a₂ (by linarith) a3) s3.le
  have pZ : ∀ c, 2 < c → c < 2 + t → 0 < ((3 + t) * e) * f (p 2) + (e * (c - 1)) * f (p 6) + ((3 + t) * b₁ - (2 + t + c)) * f (p 12) := by
    intro c h1 h2
    have g1 := mul_nonneg s3.le (n 2)
    have g2 := mul_nonneg (mul_pos e0 (show 0 < c - 1 by linarith)).le (n 6)
    have g4 := mul_pos (show 0 < (3 + t) * b₁ - (2 + t + c) by linarith) fZ
    linarith
  have pZ1 : 0 < f (p 13) := pos_right (a := (3 + t) * e) (by rw [rZ1]; exact pZ c₁ c1 (by linarith)) s3.le
  have pZ2 : 0 < f (p 14) := pos_right (a := (3 + t) * e) (by rw [rZ2]; exact pZ c₂ (by linarith) c3) s3.le
  have q0 : 0 < ((1 - t) * ((3 + t) * b₁) - 2) * f (p 12) := by
    refine mul_pos ?_ fZ
    have := mul_pos (sub_pos.2 u) (sub_pos.2 low)
    linarith
  obtain ⟨q, hq⟩ : ∃ q, q = ((1 - t) * ((3 + t) * b₁) - 2) * f (p 12) := ⟨_, rfl⟩
  rw [← hq] at rB q0
  rcases (n 1).eq_or_lt with c | c
  · rw [← c, mul_zero, zero_add] at rB
    have pU : 0 < f (p 6) := by
      refine pos_right (a := (1 + t) * e) ?_ (mul_pos (by linarith) e0).le
      have := mul_nonneg s3.le (n 2); have := mul_nonneg s3.le (n 5); linarith
    have pC : 0 < f (p 2) := by
      refine lt_of_le_of_ne (n 2) fun c2 => ?_
      rw [← c2, add_zero] at rE
      rw [← c2, mul_zero, zero_add] at rB
      have key : (1 - t) * (e * f (p 5)) + (1 - t) * q + (1 + t) * (e * f (p 4)) = 0 := by
        linear_combination (-(1 - t)) * rB + (1 + t) * e * rE + 2 * e * f (p 5) * h
      have := mul_nonneg (sub_pos.2 u).le (mul_nonneg e0.le (n 5))
      have := mul_pos (sub_pos.2 u) q0
      have := mul_nonneg (show 0 ≤ 1 + t by linarith) (mul_nonneg e0.le (n 4))
      linarith
    refine ⟨frm ![4 + 3 * t, -4 - 2 * t, 2 + t, -1, 3 + t], fun i _ hi h0 => ?_, ?_⟩
    · rw [frm_apply]
      fin_cases i
      · exact absurd h0 pA.ne'
      · value
      · exact absurd h0 pC.ne'
      · exact absurd h0 pD.ne'
      · value
      · value
      · exact absurd h0 pU.ne'
      · exact absurd h0 pV.ne'
      · exact absurd h0 pX0.ne'
      · exact absurd h0 pX1.ne'
      · exact absurd h0 pX2.ne'
      · exact absurd rfl hi
      · exact absurd h0 fZ.ne'
      · exact absurd h0 pZ1.ne'
      · exact absurd h0 pZ2.ne'
    · rw [frm_apply]; value
  · refine ⟨frm ![5 + 3 * t, -5 - 2 * t, 3 + t, -1, 3 + t], fun i _ hi h0 => ?_, ?_⟩
    · rw [frm_apply]
      fin_cases i
      · exact absurd h0 pA.ne'
      · exact absurd h0 c.ne'
      · value
      · exact absurd h0 pD.ne'
      · value
      · value
      · value
      · exact absurd h0 pV.ne'
      · exact absurd h0 pX0.ne'
      · exact absurd h0 pX1.ne'
      · exact absurd h0 pX2.ne'
      · exact absurd rfl hi
      · exact absurd h0 fZ.ne'
      · exact absurd h0 pZ1.ne'
      · exact absurd h0 pZ2.ne'
    · rw [frm_apply]; value

end

/-- the chart in which the sum of the coordinates is the denominator -/
noncomputable def chartSum : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ) where
  toFun q := ![q.2 0, q.2 1, q.2 2, q.2 3, q.1 - q.2 0 - q.2 1 - q.2 2 - q.2 3]
  invFun y := (y 0 + y 1 + y 2 + y 3 + y 4, ![y 0, y 1, y 2, y 3])
  map_add' p q := by funext k; fin_cases k <;> simp; ring
  map_smul' c p := by funext k; fin_cases k <;> simp; ring
  left_inv q := by
    refine Prod.ext ?_ (funext fun k => ?_)
    · simp
    · fin_cases k <;> simp
  right_inv y := by funext k; fin_cases k <;> simp; ring

/-- **The examples of Folkerts are not projectively unique**, for all admissible choices of his six free parameters.

HAND PROOF. The forms `foForm` show that the points are the vertices of a polytope. Slide `Y₁` along the edge from `Y₁` to `Y₂`. Let `h ≥ 0` be a form with `h(Y₁) = 0` and `h(Y₂) > 0`. The relations in `fo_free` give `h > 0` at `A, D, V, X₀, X₁, X₂, Z₁, Z₂`,
and `h(B), h(U)` are not both zero, and `h(B), h(C)` are not both zero. If `h(B) > 0`, then the form `h_CF` is zero at `C, E, F, U` and positive at `Y₁`. If `h(B) = 0`, then `h(C), h(U) > 0`, and the form `H` is zero at `B, E, F` and positive at `Y₁`.
So `not_unique` applies. The points `A, B, D, U, V, E` are a projective frame.

FIDELITY. Printed: "The examples of Folkerts with 15 vertices are not projectively unique." In the proof of Proposition 2 of the preprint `X₁, X₂` are two different points with a parameter in `(0, 1)`, `Y₁, Y₂` two different points with a parameter in
`(2 - 1/(3+t), 2)`, `Z₁, Z₂` two different points with a parameter in `(2, 2+t)`. Lean orders the two parameters of each pair, which is only a choice of names. It proves that the 15 points are the vertices of a polytope and says the claim for each polytope
of its combinatorial type. That the polytope has no realization with rational coordinates is Folkerts's theorem; it is not used and not stated here. -/
theorem folkerts_not_unique {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} (P : FoPar gold a₁ a₂ b₁ b₂ c₁ c₂) : PU6.IsPolytope (foPoint a₁ a₂ b₁ b₂ c₁ c₂) ∧
    ∀ (κ : Type) (_ : Fintype κ) (y : κ → Fin 4 → ℝ), PU6.IsPolytope y → PU6.CombEquiv (foPoint a₁ a₂ b₁ b₂ c₁ c₂) y → ¬ PU6.ProjectivelyUnique y := by
  have l : 0 < gold := by linarith [gold_lo]
  have u : gold < 1 := by linarith [gold_hi]
  have pos := fo_pos l P
  refine not_unique_homog chartSum (p := foVec gold a₁ a₂ b₁ b₂ c₁ c₂) (fun i => ∑ k, foVec gold a₁ a₂ b₁ b₂ c₁ c₂ i k) pos (fun i => ?_)
    ⟨span_five (fo_span l u), ⟨frm ![1, 1, 1, 1, 1], fun i => ?_⟩, fun i => ?_⟩ (w := 11) (z := 12) (by decide) (fo_free gold_sq l u P) (fo_frame l u)
  · have := (pos i).ne'
    funext k
    fin_cases k <;> simp only [chartSum, foPoint, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.castSucc_zero, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceCastSucc] <;> field_simp
    rw [Fin.sum_univ_five]; ring
  · rw [frm_apply]; have := pos i; rw [Fin.sum_univ_five] at this; simpa using this
  · exact ⟨frm (foForm gold a₁ a₂ b₁ b₂ c₁ c₂ i), (fo_vert gold_sq gold_lo gold_hi P i i).1 rfl, fun j hj => (fo_vert gold_sq gold_lo gold_hi P i j).2 hj.symm⟩

end CountingPolytopes.Slide
