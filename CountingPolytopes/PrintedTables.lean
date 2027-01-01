/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.ShortProofs.TableCriterion
public import CountingPolytopes.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Definition 7.1 of "Projective uniqueness and the number of convex polytopes": the three tables of the paper are incidence tables in the sense of the definition

=== HAND PROOF
Definition 7.1 is in the imported file on the table criterion: `IncidenceTable`, `Realization`, `Separating` and `Rigid`. A definition has no proof. This file shows that the relations that the proofs of Propositions 8.1, 9.1 and 9.8 use are the printed definition for the tables ℋ_n, 𝒯_21 and 𝒯_22, and that these tables have the three properties that Lemma 7.2 needs.

1. The relation in the proofs is: h_f · x_v ≥ 0 for each row f and each vertex v, with the value 0 exactly if v is on f. This is condition (7.1) of the definition. Each linear form on ℝ⁵ is y ↦ h · y for one vector h (`dl_surj`). So a realization in the sense of the definition is a solution of the relation whose vectors x_v span ℝ⁵ (`realization_iff`).

2. The vectors x_v of each solution span ℝ⁵ for ℋ_n with n ≥ 6, for 𝒯_21 and for 𝒯_22: five of them have a triangular pattern with five rows. So the relation and the definition agree for these tables (`hub_realization`, `realization21`, `realization22`).

3. The tables are separating by Lemma 8.2 and by a finite check of the two lists. Two solutions of the relation are equal up to a linear bijection and positive factors; this is the uniqueness part of the proofs of the three propositions. So the tables are rigid (`rigid_of`). Each of the relations has a solution. So each table has a realization. The table ℋ_n has n + 17 vertices.

=== STATEMENTS
* hub_table, table21_properties, table22_properties : the three tables are separating and rigid in ℝ⁵, and have a realization in ℝ⁵.
  Reader verdict: SAME as the claims of the paper on the three tables, in the words of Definition 7.1. The tables are the printed ones: all rows of 𝒯_21 and 𝒯_22, and the rows of ℋ_n for n = 6, …, 60, were compared by a computation, and the rule for general n was read. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* hub_realization, realization21, realization22 : the relation of the proofs is Definition 7.1 for the three tables.
  Reader verdict: equivalences that connect Definition 7.1 with the relation of the proofs; the paper has no such sentence
Differences between the statement and the paper: (1) A list of rows is a family of sets of vertices with a finite index set. (2) The vertices and the rows of ℋ_n are the names that are present for n. The vertices of 𝒯_21 and 𝒯_22 are the numbers 0, …, 20 and 0, …, 21, and the rows are the numbers of the lists.
-/

open Module

namespace CountingPolytopes.PrintedTables

open Short.Table

local notation "E5" => (Fin 5 → ℝ)

/-! ## Tables that are given by a list of incidences -/

section

variable {A B : Type} (okA : A → Prop) (okB : B → Prop) (I : B → A → Prop)

/-- The incidence table with the vertices `a` with `okA a`, the rows `b` with `okB b`, and `a` on `b` if `I b a`. -/
def tableOf : IncidenceTable {a // okA a} {b // okB b} := fun b => {a | I b.1 a.1}

/-- The condition on the vectors `x a` and `h b` in the definitions `Real` and `Re`: `h b · x a ≥ 0`, with the value `0` exactly if `a` is on `b`. -/
def Satisfies (x : A → E5) (h : B → E5) : Prop := ∀ b a, okB b → okA a → 0 ≤ h b ⬝ᵥ x a ∧ (h b ⬝ᵥ x a = 0 ↔ I b a)

variable {okA okB I}

/-- A solution of the conditions whose vectors span is a realization of the table, and conversely. -/
theorem realization_iff (x : A → E5) (h : B → E5) : Realization (tableOf okA okB I) 4 (fun a => x a.1) (fun b => PT4.HubN.dl (h b.1)) ↔
    Submodule.span ℝ (Set.range fun a : {a // okA a} => x a.1) = ⊤ ∧ Satisfies okA okB I x h := by
  constructor
  · intro R
    refine ⟨R.span, fun b a hb ha => ?_⟩
    have h1 := R.zero ⟨b, hb⟩ ⟨a, ha⟩
    have h2 := R.pos ⟨b, hb⟩ ⟨a, ha⟩
    rw [PT4.HubN.dl_apply] at h1 h2
    by_cases hi : I b a
    · exact ⟨(h1 hi).ge, fun _ => hi, fun _ => h1 hi⟩
    · exact ⟨(h2 hi).le, fun h0 => absurd h0 (h2 hi).ne', fun h => absurd h hi⟩
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun b a hi => ?_, fun b a hi => ?_⟩
    · rw [PT4.HubN.dl_apply]; exact (h1 b.1 a.1 b.2 a.2).2.2 hi
    · rw [PT4.HubN.dl_apply]; exact lt_of_le_of_ne (h1 b.1 a.1 b.2 a.2).1 fun h => hi ((h1 b.1 a.1 b.2 a.2).2.1 h.symm)

/-- Each linear form on `ℝ⁵` is the scalar product with a vector. -/
theorem dl_surj (f : Dual ℝ E5) : ∃ u : E5, PT4.HubN.dl u = f := by
  refine ⟨fun i => f (Pi.single i 1), LinearMap.ext fun y => ?_⟩
  rw [PT4.HubN.dl_apply, LinearMap.pi_apply_eq_sum_univ f y]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  exact congrArg (y i * f ·) (funext fun j => by simp [Pi.single_apply, eq_comm])

/-- Uniqueness of the solutions of the conditions, up to a linear bijection and positive factors, gives that the table is rigid. -/
theorem rigid_of (H : ∀ x h x' h', Satisfies okA okB I x h → Satisfies okA okB I x' h' → ∃ (g : E5 ≃ₗ[ℝ] E5) (c : A → ℝ), ∀ a, okA a → 0 < c a ∧ x' a = c a • g (x a)) :
    Rigid (tableOf okA okB I) 4 := by
  classical
  have ext : ∀ (x : {a // okA a} → E5) (h : {b // okB b} → Dual ℝ E5), Realization (tableOf okA okB I) 4 x h → ∃ x1 h1, (∀ a : {a // okA a}, x1 a.1 = x a) ∧ Satisfies okA okB I x1 h1 := by
    intro x h R
    choose u hu using dl_surj
    let x1 : A → E5 := fun a => if ha : okA a then x ⟨a, ha⟩ else 0
    let h1 : B → E5 := fun b => if hb : okB b then u (h ⟨b, hb⟩) else 0
    have e1 : ∀ a : {a // okA a}, x1 a.1 = x a := fun a => dite_eq_left a.2
    have e2 : ∀ b : {b // okB b}, PT4.HubN.dl (h1 b.1) = h b := fun b => by
      rw [show h1 b.1 = u (h b) from dite_eq_left b.2, hu]
    refine ⟨x1, h1, e1, ((realization_iff x1 h1).1 ?_).2⟩
    rw [show (fun a : {a // okA a} => x1 a.1) = x from funext e1, show (fun b : {b // okB b} => PT4.HubN.dl (h1 b.1)) = h from funext e2]
    exact R
  intro x h x' h' R R'
  obtain ⟨x1, h1, e, S⟩ := ext x h R
  obtain ⟨x1', h1', e', S'⟩ := ext x' h' R'
  obtain ⟨g, c, hg⟩ := H _ _ _ _ S S'
  exact ⟨g, fun a => c a.1, fun a => by rw [← e, ← e']; exact hg a.1 a.2⟩

end

/-! ## The table `ℋ_n` of Section 8 -/

open PT4.HubN in
/-- The table `ℋ_n`. -/
def hubTable (n : ℕ) : IncidenceTable {v // Ok n v} {f // OkF n f} := tableOf (Ok n) (OkF n) fun f v => PT4.HubS.Inc n f v = true

/-- For `n ≥ 6` the relation `Real n` of the proof of Proposition 8.1 is the condition of a realization of `ℋ_n` in `ℝ⁵`; the vectors span the space by themselves. -/
theorem hub_realization {n : ℕ} (hn : 6 ≤ n) (x : PT4.HubN.V → E5) (h : PT4.HubN.F → E5) :
    Realization (hubTable n) 4 (fun v => x v.1) (fun f => PT4.HubN.dl (h f.1)) ↔ PT4.HubS.Real n x h := by
  refine (realization_iff x h).trans ⟨fun H => H.2, fun R => ⟨?_, R⟩⟩
  rw [← top_le_iff, ← PT4.HubS.span_top R hn]
  refine Submodule.span_mono ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨⟨PT4.HubN.toV v, PT4.HubN.toV_ok v⟩, rfl⟩

/-- For `n ≥ 6` the table `ℋ_n` has `n + 17` vertices, is separating and rigid, and has a realization in `ℝ⁵`. -/
theorem hub_table {n : ℕ} (hn : 6 ≤ n) : Nat.card {v // PT4.HubN.Ok n v} = n + 17 ∧ Separating (hubTable n) ∧ Rigid (hubTable n) 4 ∧ ∃ x h, Realization (hubTable n) 4 x h := by
  refine ⟨?_, fun v w ne => ?_, rigid_of fun x h x' h' R R' => PT4.HubS.unique R R' hn, ?_⟩
  · rw [← PT4.HubN.card_Vx n, ← Nat.card_eq_fintype_card]
    refine (Nat.card_congr (Equiv.ofBijective (fun v : PT4.HubN.Vx n => (⟨PT4.HubN.toV v, PT4.HubN.toV_ok v⟩ : {v // PT4.HubN.Ok n v})) ⟨fun a b h => ?_, fun v => ?_⟩)).symm
    · exact PT4.HubN.toV_inj (congrArg Subtype.val h)
    · obtain ⟨u, hu⟩ := PT4.HubN.toV_surj v.1 v.2
      exact ⟨u, Subtype.ext hu⟩
  · obtain ⟨f, h1, h2, h3⟩ := CountingPolytopes.lem_hubsep hn v.1 w.1 v.2 w.2 fun e => ne (Subtype.ext e)
    exact ⟨⟨f, h1⟩, h2, fun h => by rw [show PT4.HubS.Inc n f w.1 = true from h] at h3; exact absurd h3 (by decide)⟩
  · obtain ⟨x, h, R⟩ := PT4.HubS.model n hn
    exact ⟨_, _, (hub_realization hn x h).2 R⟩

/-! ## The tables of Section 9 -/

/-- The table with the vertices `0, …, nv - 1`, the rows `f` in the list `fs`, and `v` on `f` if `v` is in the list number `f` of `T`. -/
def listTable (T : List (List ℕ)) (nv : ℕ) (fs : List ℕ) : IncidenceTable {v // v < nv} {f // f ∈ fs} := tableOf (· < nv) (· ∈ fs) fun f v => (T.getD f []).contains v = true

theorem list_satisfies (T : List (List ℕ)) (nv : ℕ) (fs : List ℕ) (x h : ℕ → E5) :
    Satisfies (· < nv) (· ∈ fs) (fun f v => (T.getD f []).contains v = true) x h ↔ PT4.T21.Re T nv fs x h :=
  ⟨fun H f hf v hv => H f v hf hv, fun H f v hf hv => H f hf v hv⟩

theorem list_separating {T : List (List ℕ)} {nv : ℕ} {fs : List ℕ} (h : PT4.T21.sepOk T nv fs = true) : Separating (listTable T nv fs) := fun v w ne => by
  simp only [PT4.T21.sepOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨f, h1, h2, h3⟩ := (h.2 v.1 v.2 w.1 w.2).resolve_left fun e => ne (Subtype.ext e)
  exact ⟨⟨f, h1⟩, h2, fun h => by rw [show (T.getD f []).contains w.1 = true from h] at h3; exact absurd h3 (by decide)⟩

theorem list_span {nv : ℕ} {x : ℕ → E5} (h : PU6.HPoly fun v : Fin nv => x v) : Submodule.span ℝ (Set.range fun v : {v // v < nv} => x v.1) = ⊤ := by
  rw [← top_le_iff, ← h.span]
  refine Submodule.span_mono ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨⟨v.1, v.2⟩, rfl⟩

/-- The table `𝒯₂₁`: 21 vertices and 25 rows. -/
def table21 := listTable PT4.T21.Tab 21 PT4.T21.F21

/-- The table `𝒯₂₂`: 22 vertices and 24 rows. -/
def table22 := listTable PT4.T21.Tab22 22 PT4.T21.F22

/-- The relation `Re` of the proofs of Section 9 is the condition of a realization of `𝒯₂₁` in `ℝ⁵`; the vectors span the space by themselves. -/
theorem realization21 (x h : ℕ → E5) : Realization table21 4 (fun v => x v.1) (fun f => PT4.HubN.dl (h f.1)) ↔ PT4.T21.Re PT4.T21.Tab 21 PT4.T21.F21 x h :=
  (realization_iff x h).trans ⟨fun H => (list_satisfies _ _ _ x h).1 H.2, fun R => ⟨list_span (PT4.T21.hpoly (by decide +kernel) (by decide +kernel) R), (list_satisfies _ _ _ x h).2 R⟩⟩

/-- The same for `𝒯₂₂`. -/
theorem realization22 (x h : ℕ → E5) : Realization table22 4 (fun v => x v.1) (fun f => PT4.HubN.dl (h f.1)) ↔ PT4.T21.Re PT4.T21.Tab22 22 PT4.T21.F22 x h :=
  (realization_iff x h).trans ⟨fun H => (list_satisfies _ _ _ x h).1 H.2, fun R => ⟨list_span (PT4.T21.hpoly (by decide +kernel) (by decide +kernel) R), (list_satisfies _ _ _ x h).2 R⟩⟩

/-- `𝒯₂₁` is separating and rigid, and has a realization in `ℝ⁵`. -/
theorem table21_properties : Separating table21 ∧ Rigid table21 4 ∧ ∃ x h, Realization table21 4 x h := by
  refine ⟨list_separating (by decide +kernel), rigid_of fun x h x' h' R R' => PT4.T21.unique21 ((list_satisfies _ _ _ x h).1 R) ((list_satisfies _ _ _ x' h').1 R'), ?_⟩
  obtain ⟨x, h, R⟩ := PT4.T21.Md.model21
  exact ⟨_, _, (realization21 x h).2 R⟩

/-- `𝒯₂₂` is separating and rigid, and has a realization in `ℝ⁵`. -/
theorem table22_properties : Separating table22 ∧ Rigid table22 4 ∧ ∃ x h, Realization table22 4 x h := by
  refine ⟨list_separating (by decide +kernel), rigid_of fun x h x' h' R R' => PT4.T21.unique22 ((list_satisfies _ _ _ x h).1 R) ((list_satisfies _ _ _ x' h').1 R'), ?_⟩
  obtain ⟨x, h, R⟩ := PT4.T21.Md.model22
  exact ⟨_, _, (realization22 x h).2 R⟩

end CountingPolytopes.PrintedTables
