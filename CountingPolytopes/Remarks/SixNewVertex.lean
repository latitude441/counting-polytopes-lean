/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.ShortProofs.SixNumbers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 9.5: the new vertex

=== HAND PROOF
The new vertex. For the realization of `𝒯₂₂` of the library the signs and the decimals are signs of polynomials at the zero `u*` of (9.5), which is known to 40 decimals.

=== FIDELITY
Printed text (Section 9.5): "In the polytope, we put a new vertex beyond the simplex facet F_21, on the hyperplanes of its four neighbours." and "z=(1, 0.548171..., -1.278531..., 3.239091..., 5.296396...).
Interval arithmetic shows that, for the correct sign of z, the form of F_21 is negative at z and the forms of the other 20 rows are positive at z." Lean: `new_vertex`, for one realization of `𝒯₂₁` in the
coordinates of Lemma 9.2 (the realization is unique up to the coordinates by the rigidity).

Reader verdict:
- `CountingPolytopes.SixNewVertex.new_vertex`: SAME, Section 9.5, the new vertex: One realization in the printed frame, z with the four printed decimals, zero on the four rows, negative on F21, positive on the other 20.
The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

open Module PT4 PT4.T21 PT4.T21.H Short.Table Short.Six

namespace CountingPolytopes.SixNewVertex

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- the form `y ↦ a ⬝ y` -/
def dotF (a : E5) : Dual ℝ E5 where
  toFun y := a ⬝ᵥ y
  map_add' := dotProduct_add a
  map_smul' c y := dotProduct_smul c a y
@[simp] theorem dotF_apply (a y : E5) : dotF a y = a ⬝ᵥ y := rfl

/-- the coordinates `1, 2, 3, 4` of the vector of the new vertex, as polynomials in `u` -/
def zc : Nat → H
  | 1 => (Md.pt 21).2.1
  | 2 => (Md.pt 21).2.2.1
  | 3 => (Md.pt 21).2.2.2.1
  | _ => (Md.pt 21).2.2.2.2
/-- the check of a decimal -/
def zlow (i : Nat) (n : Int) : H := H.add (H.smul 1000000 (zc i)) (H.smul (-n) (Md.pt 21).1)

theorem zsound {i : Nat} {n : Int} {u : ℝ} (e : 0 < ev (fun _ => u) (zlow i n)) : 0 < 1000000 * ev (fun _ => u) (zc i) - n * ev (fun _ => u) (Md.pt 21).1 := by
  rw [zlow, ev_add, ev_smul, ev_smul] at e; push_cast at e; linarith

/-- **The new vertex.** There is a realization of `𝒯₂₁` in the coordinates of Lemma 9.2 (`v₁, v₇, v₁₄, v₃, v₀` are the standard basis and `v₁₅ = (1,1,1,1,1)` up to factors) and a vector
`z = (1, 0.548171…, -1.278531…, 3.239091…, 5.296396…)` such that a positive multiple of `z` is 0 on the forms of `F₁₄, F₁₈, F₂₂, F₂₄`, the form of `F₂₁` is negative at it, and the forms of the other
`20` rows are positive at it. -/
theorem new_vertex : ∃ (x : Fin 21 → E5) (h : Fin 25 → Dual ℝ E5) (z : E5), Realization T21 4 x h ∧ Frame (LinearEquiv.refl ℝ E5) x ∧
    (z 0 = 1 ∧ (0.548171 < z 1 ∧ z 1 < 0.548172) ∧ (-1.278532 < z 2 ∧ z 2 < -1.278531) ∧ (3.239091 < z 3 ∧ z 3 < 3.239092) ∧ (5.296396 < z 4 ∧ z 4 < 5.296397)) ∧
    (h 14 z = 0 ∧ h 18 z = 0 ∧ h 22 z = 0 ∧ h 24 z = 0) ∧ h 21 z < 0 ∧ ∀ f, f ≠ 14 → f ≠ 18 → f ≠ 22 → f ≠ 24 → f ≠ 21 → 0 < h f z := by
  obtain ⟨u, a, b, w⟩ := Md.root
  obtain ⟨hA, -, hS⟩ := Md.AB
  have m21 := Md.real_of Md.c21 a b w
  have m22 := Md.real_of Md.c22 a b w
  have pos := fun {p : H} (e : ps Md.A Md.B Md.S p = true) => ps_sound hA.le hS a b e
  have z0 : 0 < ev (fun _ => u) (Md.pt 21).1 := pos (by decide +kernel)
  have l1 := zsound (pos (by decide +kernel : ps Md.A Md.B Md.S (zlow 1 548171) = true))
  have l2 := zsound (pos (by decide +kernel : ps Md.A Md.B Md.S (zlow 2 (-1278532)) = true))
  have l3 := zsound (pos (by decide +kernel : ps Md.A Md.B Md.S (zlow 3 3239091) = true))
  have l4 := zsound (pos (by decide +kernel : ps Md.A Md.B Md.S (zlow 4 5296396) = true))
  have h1 := pos (by decide +kernel : ps Md.A Md.B Md.S (H.smul (-1) (zlow 1 548172)) = true)
  have h2 := pos (by decide +kernel : ps Md.A Md.B Md.S (H.smul (-1) (zlow 2 (-1278531))) = true)
  have h3 := pos (by decide +kernel : ps Md.A Md.B Md.S (H.smul (-1) (zlow 3 3239092)) = true)
  have h4 := pos (by decide +kernel : ps Md.A Md.B Md.S (H.smul (-1) (zlow 4 5296397)) = true)
  have n21 := pos (by decide +kernel : ps Md.A Md.B Md.S (H.smul (-1) (dotH (Md.fm 21) (Md.pt 21))) = true)
  rw [ev_smul, zlow, ev_add, ev_smul, ev_smul] at h1 h2 h3 h4
  rw [ev_smul, ev_dotH] at n21
  push_cast at h1 h2 h3 h4 n21
  push_cast at l1 l2 l3 l4
  set c := ev (fun _ => u) (Md.pt 21).1 with hc
  have zv : ∀ f, dotF (evV (fun _ => u) (Md.fm f)) (c⁻¹ • evV (fun _ => u) (Md.pt 21)) = c⁻¹ * (evV (fun _ => u) (Md.fm f) ⬝ᵥ evV (fun _ => u) (Md.pt 21)) := fun f => by
    rw [map_smul, smul_eq_mul, dotF_apply]
  have ci : 0 < c⁻¹ := inv_pos.2 z0
  have fr : ∀ {v : Nat} {s : ℤ} {q : HV}, s ≠ 0 → eqV (Md.pt v) (sclV (H.c s) q) = true → ∀ {t : E5}, evV (fun _ => u) q = t → ∃ r : ℝ, r ≠ 0 ∧ evV (fun _ => u) (Md.pt v) = r • (LinearEquiv.refl ℝ E5) t := by
    intro v s q hs e t ht
    refine ⟨s, by exact_mod_cast hs, ?_⟩
    rw [ev_eqV e, ev_sclV, ht]; rfl
  refine ⟨fun v => evV (fun _ => u) (Md.pt v), fun f => dotF (evV (fun _ => u) (Md.fm f)), c⁻¹ • evV (fun _ => u) (Md.pt 21), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun f v hv => ?_, fun f v hv => ?_⟩
    · exact span_top (geoOf (by decide +kernel) m21) le_rfl
    · exact (m21 f ((by decide : ∀ f : Fin 25, (f : ℕ) ∈ F21) f) v v.2).2.2 (List.contains_iff_mem.2 hv)
    · have k := m21 f ((by decide : ∀ f : Fin 25, (f : ℕ) ∈ F21) f) v v.2
      exact lt_of_le_of_ne k.1 fun z => hv (List.contains_iff_mem.1 (k.2.1 z.symm))
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fr (v := 1) (s := 1) (q := (H.c 1, H.c 0, H.c 0, H.c 0, H.c 0)) (by decide) (by decide +kernel) (by simp [evV, ev])
    · exact fr (v := 7) (s := -1) (q := (H.c 0, H.c 1, H.c 0, H.c 0, H.c 0)) (by decide) (by decide +kernel) (by simp [evV, ev])
    · exact fr (v := 14) (s := -1) (q := (H.c 0, H.c 0, H.c 1, H.c 0, H.c 0)) (by decide) (by decide +kernel) (by simp [evV, ev])
    · exact fr (v := 3) (s := -1) (q := (H.c 0, H.c 0, H.c 0, H.c 1, H.c 0)) (by decide) (by decide +kernel) (by simp [evV, ev])
    · exact fr (v := 0) (s := 1) (q := (H.c 0, H.c 0, H.c 0, H.c 0, H.c 1)) (by decide) (by decide +kernel) (by simp [evV, ev])
    · exact fr (v := 15) (s := -1) (q := (H.c 1, H.c 1, H.c 1, H.c 1, H.c 1)) (by decide) (by decide +kernel) (by simp [evV, ev])
  · have e : ∀ {y n : ℝ}, (0 < 1000000 * y - n * c → n / 1000000 < c⁻¹ * y) ∧ (0 < -1 * (1000000 * y + -n * c) → c⁻¹ * y < n / 1000000) := by
      intro y n
      rw [inv_mul_eq_div]
      constructor <;> intro k
      · rw [lt_div_iff₀ z0]; linarith
      · rw [div_lt_iff₀ z0]; linarith
    refine ⟨inv_mul_cancel₀ z0.ne', ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · show _ < c⁻¹ * ev (fun _ => u) (zc 1); have := (e (y := ev (fun _ => u) (zc 1)) (n := 548171)).1 (by linarith); norm_num at this ⊢; linarith
    · show c⁻¹ * ev (fun _ => u) (zc 1) < _; have := (e (y := ev (fun _ => u) (zc 1)) (n := 548172)).2 (by linarith); norm_num at this ⊢; linarith
    · show _ < c⁻¹ * ev (fun _ => u) (zc 2); have := (e (y := ev (fun _ => u) (zc 2)) (n := -1278532)).1 (by linarith); norm_num at this ⊢; linarith
    · show c⁻¹ * ev (fun _ => u) (zc 2) < _; have := (e (y := ev (fun _ => u) (zc 2)) (n := -1278531)).2 (by linarith); norm_num at this ⊢; linarith
    · show _ < c⁻¹ * ev (fun _ => u) (zc 3); have := (e (y := ev (fun _ => u) (zc 3)) (n := 3239091)).1 (by linarith); norm_num at this ⊢; linarith
    · show c⁻¹ * ev (fun _ => u) (zc 3) < _; have := (e (y := ev (fun _ => u) (zc 3)) (n := 3239092)).2 (by linarith); norm_num at this ⊢; linarith
    · show _ < c⁻¹ * ev (fun _ => u) (zc 4); have := (e (y := ev (fun _ => u) (zc 4)) (n := 5296396)).1 (by linarith); norm_num at this ⊢; linarith
    · show c⁻¹ * ev (fun _ => u) (zc 4) < _; have := (e (y := ev (fun _ => u) (zc 4)) (n := 5296397)).2 (by linarith); norm_num at this ⊢; linarith
  · have k : ∀ f ∈ F22, (Tab22.getD f []).contains 21 = true → dotF (evV (fun _ => u) (Md.fm f)) (c⁻¹ • evV (fun _ => u) (Md.pt 21)) = 0 := fun f hf hi => by
      rw [zv, (m22 f hf 21 (by norm_num)).2.2 hi, mul_zero]
    exact ⟨k 14 (by decide) (by decide), k 18 (by decide) (by decide), k 22 (by decide) (by decide), k 24 (by decide) (by decide)⟩
  · show dotF (evV (fun _ => u) (Md.fm 21)) _ < 0
    rw [zv]; exact mul_neg_of_pos_of_neg ci (by linarith)
  · intro f f1 f2 f3 f4 f5
    have hf : (f : ℕ) ∈ F22 ∧ (Tab22.getD f []).contains 21 = false := by revert f; decide
    have k := m22 f hf.1 21 (by norm_num)
    show 0 < dotF (evV (fun _ => u) (Md.fm f)) _
    rw [zv]
    refine mul_pos ci (lt_of_le_of_ne k.1 fun z => ?_)
    have := k.2.1 z.symm
    rw [hf.2] at this; exact absurd this (by decide)

end CountingPolytopes.SixNewVertex

#print axioms CountingPolytopes.SixNewVertex.new_vertex
