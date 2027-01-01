/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.HubFieldElimination
public import CountingPolytopes.Remarks.HubSteps
public import CountingPolytopes.Remarks.LeastField
public import CountingPolytopes.Remarks.OneField

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

The least field of the polytopes with the table `ℋ_n`

=== HAND PROOF
Let ω be the positive zero of R55, let n ≥ 6, let v be a polytope of the table ℋ_n, and let L be a subfield of ℝ.
1. The table is rigid, so v is projectively unique.
2. From L to ω (`transfer`, `params_mem`, `omega_mem`). Let y be a polytope with coordinates in L of the type of v. As v is projectively unique, the vectors (1, y_i) belong to a realization of ℋ_n. By the normal
   form of Section 8.3 there are a linear bijection g and H, D, s with (8.9) and e₁ = e₂ = e₃ = 0 such that each vector is a positive multiple of the image of the normal vector. The normal vectors of the chain are, with T = H + D,
   A₀ = (1,0,0,0,0), A₁ = (1,1,0,1,0), A₂ = (1,1,1,1,1), Z₀ = (1,1,0,0,0), Z₁ = (1,1,1,1,0), Z₂ = (1,1-D,1+T,1,1), A₃ = (1,1-D,1+T,1-D,1+T). The first five are independent, and
   Z₂ = D A₀ - T A₁ + A₂ - D Z₀ + T Z₁,   A₃ = D A₀ - (D+T) A₁ + (1+T) A₂.
   Let a₀, a₁, a₂, a₃, z₀, z₁, z₂ > 0 be the factors of the vectors over L. By the rule of Cramer the coordinates of the vectors of Z₂ and A₃ in the basis of the other five are in L. So L contains
   z₂D/a₀, z₂T/a₁, z₂/a₂ and a₃D/a₀, a₃(D+T)/a₁, a₃(1+T)/a₂. Then
   1 + T = (a₃(1+T)/a₂)(z₂D/a₀) / ((z₂/a₂)(a₃D/a₀)) and (D+T)/T = (a₃(D+T)/a₁)(z₂D/a₀) / ((z₂T/a₁)(a₃D/a₀))
   are in L. So T, D and H = T - D are in L. The number H - 1 is a positive zero of R55, so H - 1 = ω.
3. From ω to L (`over_field`). If ω ∈ L, then H, D, s are in L. All normal vectors are polynomials in H, D, s with integer coefficients (`Pt_mem`). So in suitable coordinates the vectors of v are over L up to positive
   factors. A rational form that is positive at all of them gives an affine chart over L (`LeastField.descend`).

=== STATEMENTS AND FIDELITY
Reader verdicts. `hub_field`: STRONGER than part (a): each triple with the named properties is allowed. `least_field_hub`: STRONGER than part (b): it adds that the polytope exists and is projectively unique.
The statements and their definitions were read alone and then compared with the text of the proposition. The paper prints this text as Proposition 9.11.
Source: Proposition 9.11, the least field of the polytopes `ℋ_n` of Section 8, parts (a) and (b). The text finds H from the forms f₁ and h₁; the proof here uses seven chain vertices and no form.
Printed text of part (b): "Let n ≥ 6, and let P be a 4-polytope that Lemma 7.2 gives for a realization of ℋ_n. Then ℚ(ω) is the least field of P." The least field is defined in Section 2: K is the least field of P if for each subfield L
of ℝ there is a polytope that is combinatorially equivalent to P and has all its vertex coordinates in L if and only if K ⊆ L. Lean writes this out.
* hub_field : for H > 1, D > 0, Θ > 0 and e₁ = e₂ = e₃ = 0 the number H - 1 is the positive zero of R55, ℚ(H - 1) has degree 55, and D, s are in ℚ(H - 1). (Lemma 8.3 says that there is exactly one such triple.)
* least_field_hub : for each n ≥ 6 the table ℋ_n has a polytope (`IsPolytopeOf`, the polytope of Lemma 7.2), each polytope of the table is projectively unique, and for each subfield L of ℝ some 4-polytope with all vertex
  coordinates in L is combinatorially equivalent to it exactly if ℚ(ω) ⊆ L.
`Pt_mem` is in the module OneField.
-/

open Module PT4 PT4.HubN PT4.HubS Short.Table CountingPolytopes.PrintedTables CountingPolytopes.LeastField
open CountingPolytopes.OneField (ladd lsub lmul lneg lpow lone lzero lnat vec_mem Pt_mem)

namespace CountingPolytopes.HubField

local notation "E5" => (Fin 5 → ℝ)

/-! ## 2. The parameters from seven chain vertices -/

section
variable {L : Subfield ℝ} {n : ℕ}

/-- **If the vectors of the seven vertices `A₀, A₁, A₂, A₃, Z₀, Z₁, Z₂` are over `L`, then `T = H + D` and `D` are in `L`.** -/
theorem params_mem (g : E5 ≃ₗ[ℝ] E5) {T D : ℝ} (hT : 0 < T) (hD : 0 < D) {xa xz : ℕ → E5}
    (ha : ∀ k ≤ 3, ∃ c : ℝ, 0 < c ∧ xa k = c • g (PA T D k)) (hz : ∀ k ≤ 2, ∃ c : ℝ, 0 < c ∧ xz k = c • g (PZ T D k))
    (la : ∀ k ≤ 3, ∀ i, xa k i ∈ L) (lz : ∀ k ≤ 2, ∀ i, xz k i ∈ L) : T ∈ L ∧ D ∈ L := by
  obtain ⟨a0, p0, e0⟩ := ha 0 (by norm_num)
  obtain ⟨a1, p1, e1⟩ := ha 1 (by norm_num)
  obtain ⟨a2, p2, e2⟩ := ha 2 (by norm_num)
  obtain ⟨a3, p3, e3⟩ := ha 3 (by norm_num)
  obtain ⟨z0, q0, f0⟩ := hz 0 (by norm_num)
  obtain ⟨z1, q1, f1⟩ := hz 1 (by norm_num)
  obtain ⟨z2, q2, f2⟩ := hz 2 (by norm_num)
  have A0 : PA T D 0 = ![1, 0, 0, 0, 0] := by simp [PA, sg]
  have A1 : PA T D 1 = ![1, 1, 0, 1, 0] := by simp [PA, sg]
  have A2 : PA T D 2 = ![1, 1, 1, 1, 1] := by simp [PA, sg]
  have A3 : PA T D 3 = ![1, 1 - D, 1 + T, 1 - D, 1 + T] := by simp [PA, sg]
  have Z0 : PZ T D 0 = ![1, 1, 0, 0, 0] := by simp [PZ, sg]
  have Z1 : PZ T D 1 = ![1, 1, 1, 1, 0] := by simp [PZ, sg]
  have Z2 : PZ T D 2 = ![1, 1 - D, 1 + T, 1, 1] := by simp [PZ, sg]
  rw [A0] at e0; rw [A1] at e1; rw [A2] at e2; rw [A3] at e3; rw [Z0] at f0; rw [Z1] at f1; rw [Z2] at f2
  have li : LinearIndependent ℝ (![xa 0, xa 1, xa 2, xz 0, xz 1] : Fin 5 → E5) := by
    rw [Fintype.linearIndependent_iff]
    intro r hr
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hr
    rw [e0, e1, e2, f0, f1] at hr
    simp only [← map_smul, ← map_add] at hr
    have hr := (LinearEquiv.map_eq_zero_iff g).1 hr
    have k0 := congrFun hr 0
    have k1 := congrFun hr 1
    have k2 := congrFun hr 2
    have k3 := congrFun hr 3
    have k4 := congrFun hr 4
    simp at k0 k1 k2 k3 k4
    have r2 : r 2 = 0 := by rcases k4 with k | k; exacts [k, absurd k p2.ne']
    have r4 : r 4 = 0 := by rw [r2] at k2; simpa [q1.ne'] using k2
    have r1 : r 1 = 0 := by rw [r2, r4] at k3; simpa [p1.ne'] using k3
    have r3 : r 3 = 0 := by rw [r1, r2, r4] at k1; simpa [q0.ne'] using k1
    have r0 : r 0 = 0 := by rw [r1, r2, r3, r4] at k0; simpa [p0.ne'] using k0
    intro i; fin_cases i <;> assumption
  have lb : ∀ i j, (![xa 0, xa 1, xa 2, xz 0, xz 1] : Fin 5 → E5) i j ∈ L := by
    intro i j
    fin_cases i
    exacts [la 0 (by norm_num) j, la 1 (by norm_num) j, la 2 (by norm_num) j, lz 0 (by norm_num) j, lz 1 (by norm_num) j]
  have s1 : xz 2 = ∑ i, (![z2 / a0 * D, -(z2 / a1 * T), z2 / a2, -(z2 / z0 * D), z2 / z1 * T] : E5) i • (![xa 0, xa 1, xa 2, xz 0, xz 1] : Fin 5 → E5) i := by
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [e0, e1, e2, f0, f1, f2]
    simp only [← map_smul, ← map_add]
    congr 1
    refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp <;> field_simp <;> ring
  have s2 : xa 3 = ∑ i, (![a3 / a0 * D, -(a3 / a1 * (D + T)), a3 / a2 * (1 + T), 0, 0] : E5) i • (![xa 0, xa 1, xa 2, xz 0, xz 1] : Fin 5 → E5) i := by
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [e0, e1, e2, f0, f1, e3]
    simp only [← map_smul, ← map_add]
    congr 1
    refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp <;> field_simp <;> ring
  have c1 := LeastField.coeff_mem (L := L) lb li (lz 2 (by norm_num)) s1
  have c2 := LeastField.coeff_mem (L := L) lb li (la 3 (by norm_num)) s2
  have u0 : z2 / a0 * D ∈ L := c1 0
  have u1 : z2 / a1 * T ∈ L := by simpa using neg_mem (show -(z2 / a1 * T) ∈ L from c1 1)
  have u2 : z2 / a2 ∈ L := c1 2
  have v0 : a3 / a0 * D ∈ L := c2 0
  have v1 : a3 / a1 * (D + T) ∈ L := by simpa using neg_mem (show -(a3 / a1 * (D + T)) ∈ L from c2 1)
  have v2 : a3 / a2 * (1 + T) ∈ L := c2 2
  have t1 : 1 + T = (a3 / a2 * (1 + T)) * (z2 / a0 * D) / ((z2 / a2) * (a3 / a0 * D)) := by field_simp
  have t2 : (D + T) / T = (a3 / a1 * (D + T)) * (z2 / a0 * D) / ((z2 / a1 * T) * (a3 / a0 * D)) := by field_simp
  have TL : T ∈ L := by
    have : 1 + T ∈ L := by rw [t1]; exact div_mem (mul_mem v2 u0) (mul_mem u2 v0)
    simpa using sub_mem this (one_mem L)
  have DL : (D + T) / T ∈ L := by rw [t2]; exact div_mem (mul_mem v1 u0) (mul_mem u1 v0)
  refine ⟨TL, ?_⟩
  have := sub_mem (mul_mem DL TL) TL
  rwa [div_mul_cancel₀ _ hT.ne', add_sub_cancel_right] at this

/-- **From the field to `ω`.** If the vectors of a realization of `ℋ_n` are over `L`, then `L` contains `ω`. -/
theorem omega_mem {x : V → E5} {h : F → E5} (R : Real n x h) (hn : 6 ≤ n) (hL : ∀ v, Ok n v → ∀ i, x v i ∈ L) : ∃ w, IsOmega w ∧ w ∈ L := by
  obtain ⟨g, H, D, s, ⟨D0, s0, H1, -, -, -, J0⟩, ⟨e1, e2, e3⟩, hv, -⟩ := HubSteps.normal_form R hn
  obtain ⟨TL, DL⟩ := params_mem (L := L) g (T := H + D) (D := D) (by linarith) D0 (xa := fun k => x (.A k)) (xz := fun k => x (.Z k))
    (fun k hk => hv (.A k) (show 2 * k ≤ n + 1 by omega)) (fun k hk => hv (.Z k) (show 2 * k ≤ n by omega))
    (fun k hk => hL (.A k) (show 2 * k ≤ n + 1 by omega)) (fun k hk => hL (.Z k) (show 2 * k ≤ n by omega))
  have HL : H ∈ L := by simpa using sub_mem TL DL
  exact ⟨H - 1, (state H1 D0 J0 e1 e2 e3).1, sub_mem HL (one_mem L)⟩

/-- **From `ω` to the field.** If `L` contains `ω`, then in suitable coordinates all vectors of a realization of `ℋ_n` are over `L` up to factors. -/
theorem over_field {x : V → E5} {h : F → E5} (R : Real n x h) (hn : 6 ≤ n) {w : ℝ} (hw : IsOmega w) (wL : w ∈ L) : ∃ g : E5 ≃ₗ[ℝ] E5, ∀ v, Ok n v → Df L (g.symm (x v)) := by
  obtain ⟨g, H, D, s, ⟨D0, s0, H1, -, -, -, J0⟩, ⟨e1, e2, e3⟩, hv, -⟩ := HubSteps.normal_form R hn
  have e : H - 1 = w := (state H1 D0 J0 e1 e2 e3).1.eq hw
  obtain ⟨HL, DL, sL⟩ := state_mem (L := L) H1 D0 J0 e1 e2 e3 (by rw [e]; exact wL)
  refine ⟨g, fun v ok => ?_⟩
  obtain ⟨c, c0, ec⟩ := hv v ok
  exact ⟨c, Pt H D s v, c0.ne', Pt_mem HL DL sL v, by rw [ec, map_smul, LinearEquiv.symm_apply_apply]⟩

/-- a realization of the table `ℋ_n` as two families that are indexed by all names -/
theorem real_of (hn : 6 ≤ n) {x : {v // Ok n v} → E5} {h : {f // OkF n f} → Dual ℝ E5} (R : Realization (hubTable n) 4 x h) :
    ∃ X K, (∀ v : {v // Ok n v}, X v.1 = x v) ∧ Real n X K := by
  classical
  choose u hu using dl_surj
  let x1 : V → E5 := fun a => if ha : Ok n a then x ⟨a, ha⟩ else 0
  let h1 : F → E5 := fun b => if hb : OkF n b then u (h ⟨b, hb⟩) else 0
  have e1 : ∀ a : {a // Ok n a}, x1 a.1 = x a := fun a => dite_eq_left a.2
  have e2 : ∀ b : {b // OkF n b}, PT4.HubN.dl (h1 b.1) = h b := fun b => by
    rw [show h1 b.1 = u (h b) from dite_eq_left b.2, hu]
  refine ⟨x1, h1, e1, (hub_realization hn x1 h1).1 ?_⟩
  rw [show (fun a : {a // Ok n a} => x1 a.1) = x from funext e1, show (fun b : {b // OkF n b} => PT4.HubN.dl (h1 b.1)) = h from funext e2]
  exact R

end

/-! ## 3. The polytopes -/

/-- a polytope over `L` of the type of a projectively unique polytope of a table gives a realization of the table over `L` -/
theorem transfer {A B : Type} {T : IncidenceTable A B} {L : Subfield ℝ} {v : A → Fin 4 → ℝ} (hv : IsPolytopeOf T v) (pu : PU6.ProjectivelyUnique v)
    {κ : Type} [Fintype κ] {w : κ → Fin 4 → ℝ} (h1 : PU6.IsPolytope w) (h2 : PU6.CombEquiv v w) (h3 : ∀ i j, w i j ∈ L) :
    ∃ x h, Realization T 4 x h ∧ ∀ i j, x i j ∈ L := by
  obtain ⟨-, x, h, R, Θ, a, e⟩ := hv
  obtain ⟨σ, h2⟩ := h2
  obtain ⟨g0, k, hk⟩ := pu κ w h1 σ h2
  let J : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] E5 := Fin.consLinearEquiv ℝ fun _ : Fin 5 => ℝ
  let Φ : E5 ≃ₗ[ℝ] E5 := (Θ.symm.trans g0).trans J
  let x' : A → E5 := fun i => Fin.cons 1 (w (σ i))
  have ex : ∀ i, 0 < a i * k i ∧ Φ (x i) = (a i * k i) • x' i := fun i => by
    refine ⟨mul_pos (e i).1 (hk i).1, ?_⟩
    show J (g0 (Θ.symm (x i))) = _
    rw [(e i).2, map_smul, LinearEquiv.symm_apply_apply, map_smul, (hk i).2, map_smul, map_smul, smul_smul]; rfl
  have val : ∀ f i, h f (Φ.symm (x' i)) = (a i * k i)⁻¹ * h f (x i) := fun f i => by
    have : Φ.symm (x' i) = (a i * k i)⁻¹ • x i := by
      rw [LinearEquiv.symm_apply_eq, map_smul, (ex i).2, smul_smul, inv_mul_cancel₀ (ex i).1.ne', one_smul]
    rw [this, map_smul, smul_eq_mul]
  refine ⟨x', fun f => (h f).comp Φ.symm.toLinearMap, ⟨?_, fun f i hi => ?_, fun f i hi => ?_⟩, fun i j => ?_⟩
  · have h4 : (Submodule.span ℝ (Set.range x)).map Φ.toLinearMap = ⊤ := by
      rw [R.span, Submodule.map_top, LinearEquiv.range]
    rw [eq_top_iff, ← h4, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    show Φ (x i) ∈ _
    rw [(ex i).2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · show h f (Φ.symm (x' i)) = 0
    rw [val, R.zero f i hi, mul_zero]
  · show 0 < h f (Φ.symm (x' i))
    rw [val]; exact mul_pos (inv_pos.2 (ex i).1) (R.pos f i hi)
  · exact Fin.cases (one_mem _) (fun j => h3 _ j) j

open IntermediateField in
/-- **The least field of the polytopes `ℋ_n`.** Let `ω` be the positive zero of `R55` and `n ≥ 6`. The table `ℋ_n` has a polytope, and each polytope of the table is projectively unique.
For each subfield `L` of `ℝ`, the type of the polytope has a realization with all vertices over `L` if and only if `ℚ(ω) ⊆ L`. -/
theorem least_field_hub {w : ℝ} (hw : IsOmega w) {n : ℕ} (hn : 6 ≤ n) : (∃ v, IsPolytopeOf (hubTable n) v) ∧ ∀ v, IsPolytopeOf (hubTable n) v → PU6.ProjectivelyUnique v ∧
    ∀ L : Subfield ℝ, (∃ (κ : Type) (_ : Fintype κ) (y : κ → Fin 4 → ℝ), PU6.IsPolytope y ∧ PU6.CombEquiv v y ∧ ∀ i j, y i j ∈ L) ↔ (ℚ⟮w⟯).toSubfield ≤ L := by
  obtain ⟨card, hs, hr, hR⟩ := hub_table hn
  have fV : Finite {v // Ok n v} := Nat.finite_of_card_ne_zero (by rw [card]; omega)
  have fF : Finite {f // OkF n f} := Finite.of_equiv {f // f ∈ forms n} (Equiv.subtypeEquivRight fun f => mem_forms f)
  refine ⟨exists_polytope ⟨hs, hr, hR⟩, fun v hv => ?_⟩
  have pu := projUnique hs hr hv
  refine ⟨pu, fun L => Iff.trans ⟨?_, fun wL => ?_⟩ field_le.symm⟩
  · rintro ⟨κ, _, y, h1, h2, h3⟩
    obtain ⟨x, h, R, hL⟩ := transfer hv pu h1 h2 h3
    obtain ⟨X, K, e, R1⟩ := real_of hn R
    obtain ⟨w', hw', m⟩ := omega_mem (L := L) R1 hn fun v ok i => by rw [e ⟨v, ok⟩]; exact hL _ i
    rw [hw.eq hw']; exact m
  · have := Fintype.ofFinite {v // Ok n v}
    obtain ⟨hP, x, h, R, Θ, a, e⟩ := hv
    obtain ⟨X, K, e1, R1⟩ := real_of hn R
    obtain ⟨g, hg⟩   := over_field (L := L) R1 hn hw wL
    obtain ⟨y, w1, w2⟩ := descend (L := L) hP (Θ.trans g.symm) fun i => by
      obtain ⟨s, E, s0, sE, h1⟩ := hg i.1 i.2
      refine ⟨(a i)⁻¹ * s, E, mul_ne_zero (inv_ne_zero (e i).1.ne') s0, sE, ?_⟩
      have : Θ (1, v i) = (a i)⁻¹ • x i := by rw [(e i).2, smul_smul, inv_mul_cancel₀ (e i).1.ne', one_smul]
      rw [LinearEquiv.trans_apply, this, map_smul, ← e1 i, h1, smul_smul]
    exact ⟨_, inferInstance, y, PT4.Face.proj_polytope hP w2, ⟨Equiv.refl _, PL.U3.proj_combIso w2⟩, w1⟩

open IntermediateField in
/-- **The number `ω` and the solution of the system.** Let `H > 1`, `D > 0`, `Θ > 0` and `e₁ = e₂ = e₃ = 0`. Then `H - 1` is the positive zero of `R55`, the field `ℚ(H - 1)` has degree 55 over `ℚ`, and
it contains `D` and `s`. -/
theorem hub_field {H D s : ℝ} (h1 : 1 < H) (h2 : 0 < D) (h3 : 0 < H * (H + D) ^ 2 - 2 * H * D - D ^ 2) (e1 : E1 H D s = 0) (e2 : E2 H D s = 0) (e3 : E3 H D s = 0) :
    IsOmega (H - 1) ∧ finrank ℚ ℚ⟮H - 1⟯ = 55 ∧ D ∈ ℚ⟮H - 1⟯ ∧ s ∈ ℚ⟮H - 1⟯ := by
  have w := (state h1 h2 h3 e1 e2 e3).1
  have m := state_mem (L := (ℚ⟮H - 1⟯).toSubfield) h1 h2 h3 e1 e2 e3 (mem_adjoin_simple_self ℚ (H - 1))
  exact ⟨w, degree w.2, m.2.1, m.2.2⟩

end CountingPolytopes.HubField
