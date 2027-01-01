/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Flag vectors of polytopes with N vertices

=== HAND PROOF
1. A face is determined by the linear span of its vectors (1, v_i), because a face is the zero set of a linear form that is nonnegative on them (`face_eq`). This span has a basis of at most d + 1 of these vectors. So a d-polytope with N vertices has at most (N + 1)^(d+1) faces (`faces_le`).
2. An entry of the flag vector counts chains with at most d faces, so it is at most (N + 1)^((d+1)d) (`flag_le`). The flag vector has 2^d entries. So there are at most ((N + 1)^((d+1)d) + 1)^(2^d) flag vectors.
3. By the pigeonhole principle, of K polytopes at least K divided by this number have the same flag vector (`same_flags`).

=== STATEMENTS AND FIDELITY
An auxiliary module: the statements are steps of the proof of Proposition 5.8. The reader of Proposition 5.8 read the definition `flagVector`.
* flagVector v S : for a set S of dimensions in {0, ..., d-1}, the number of chains of faces with exactly the dimensions of S. A face is a set Z of vertices with `PU6.IsFace v Z`, and its dimension is the rank of the vectors (1, v i), i in Z, minus one.
* faces_le : at most (N + 1)^(d+1) faces.
* same_flags : of K > 0 families of N points in ℝ^d there are K' with one and the same flag vector and K ≤ (((N+1)^(d+1))^d + 1)^(2^d) K'.
-/

open Module

namespace CountingPolytopes.SameFlags

variable {ι : Type} {d : ℕ}

/-- one more than the dimension of the affine hull of the points of `Z` -/
noncomputable def rk (v : ι → Fin d → ℝ) (Z : Set ι) : ℕ := finrank ℝ (Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin d → ℝ))) '' Z))

/-- the chains of faces with the set `S` of dimensions; the entry is empty for a dimension that is not in `S` -/
def Flags (v : ι → Fin d → ℝ) (S : Finset (Fin d)) : Set (Fin d → Set ι) :=
  {F | (∀ i ∈ S, PU6.IsFace v (F i) ∧ rk v (F i) = i + 1) ∧ (∀ i ∉ S, F i = ∅) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≤ j → F i ⊆ F j}

/-- the flag vector: the number of chains of faces for each set of dimensions -/
noncomputable def flagVector (v : ι → Fin d → ℝ) (S : Finset (Fin d)) : ℕ := (Flags v S).ncard

/-- a face is determined by its span -/
theorem face_eq {v : ι → Fin d → ℝ} {Z : Set ι} (h : PU6.IsFace v Z) (i : ι) (hi : ((1, v i) : ℝ × (Fin d → ℝ)) ∈ Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin d → ℝ))) '' Z)) : i ∈ Z := by
  obtain ⟨b, a, h1, rfl⟩ := h
  let H : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ := (b • LinearMap.fst ℝ ℝ (Fin d → ℝ)) + (∑ k, a k • (LinearMap.proj k : (Fin d → ℝ) →ₗ[ℝ] ℝ)).comp (LinearMap.snd ℝ ℝ (Fin d → ℝ))
  have hH : ∀ j, H (1, v j) = b + ∑ k, a k * v j k := fun j => by simp [H]
  have le : Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin d → ℝ))) '' {i | b + ∑ k, a k * v i k = 0}) ≤ LinearMap.ker H := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact LinearMap.mem_ker.2 ((hH j).trans hj)
  exact (hH i).symm.trans (LinearMap.mem_ker.1 (le hi))

theorem empty_face (v : ι → Fin d → ℝ) : PU6.IsFace v ∅ := ⟨1, 0, fun i => by simp, by ext i; simp⟩

/-- a `d`-polytope with `N` vertices has at most `(N + 1) ^ (d + 1)` faces -/
theorem faces_le {N : ℕ} (v : Fin N → Fin d → ℝ) : Nat.card {Z : Set (Fin N) // PU6.IsFace v Z} ≤ (N + 1) ^ (d + 1) := by
  classical
  let x : Fin N → ℝ × (Fin d → ℝ) := fun i => (1, v i)
  have ex : ∀ Z : Set (Fin N), ∃ g : Fin (d + 1) → Option (Fin N), Submodule.span ℝ (x '' Z) = Submodule.span ℝ (x '' {i | some i ∈ Set.range g}) := by
    intro Z
    obtain ⟨b, hb1, hb2, hb3⟩ := exists_linearIndependent ℝ (x '' Z)
    have fb : b.Finite := (Set.toFinite (x '' Z)).subset hb1
    have cb : b.ncard ≤ d + 1 := by
      have : Fintype b := fb.fintype
      have h := hb3.fintype_card_le_finrank
      rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at h
      rw [← Nat.card_eq_fintype_card] at h
      rw [← Nat.card_coe_set_eq]
      exact le_trans (show Nat.card b ≤ _ from h) (by omega)
    rcases isEmpty_or_nonempty (Fin N) with hN | hN
    · exact ⟨fun _ => none, by rw [Set.eq_empty_of_isEmpty Z, Set.eq_empty_of_isEmpty {i : Fin N | _}]⟩
    choose! pre hp1 hp2 using fun y (hy : y ∈ b) => hb1 hy
    have ft : Finite (pre '' b) := Set.toFinite _
    have ct : (pre '' b).ncard ≤ d + 1 := (Set.ncard_image_le fb).trans cb
    obtain ⟨g, hg⟩ : ∃ g : Fin (d + 1) → Option (Fin N), ∀ i, (some i ∈ Set.range g ↔ i ∈ pre '' b) := by
      obtain ⟨T, hT⟩ : ∃ T : Finset (Fin N), (T : Set (Fin N)) = pre '' b := ⟨(Set.toFinite (pre '' b)).toFinset, Set.Finite.coe_toFinset _⟩
      have cT : T.card ≤ d + 1 := by rw [← Set.ncard_coe_finset, hT]; exact ct
      refine ⟨fun k => if h : k.1 < T.card then some (T.equivFin.symm ⟨k.1, h⟩ : Fin N) else none, fun i => ?_⟩
      rw [← hT]
      constructor
      · rintro ⟨k, hk⟩
        dsimp only at hk
        split_ifs at hk with h
        rw [← Option.some.inj hk]
        exact (T.equivFin.symm ⟨k.1, h⟩).2
      · intro hi
        refine ⟨⟨(T.equivFin ⟨i, hi⟩).1, by have := (T.equivFin ⟨i, hi⟩).2; omega⟩, ?_⟩
        dsimp only
        rw [dite_eq_left (T.equivFin ⟨i, hi⟩).2]
        simp
    refine ⟨g, ?_⟩
    have e : x '' {i | some i ∈ Set.range g} = b := by
      ext y
      constructor
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨z, hz, rfl⟩ := (hg i).1 hi
        rw [hp2 z hz]; exact hz
      · intro hy
        exact ⟨pre y, (hg _).2 ⟨y, hy, rfl⟩, hp2 y hy⟩
    rw [e, hb2]
  choose g hg using ex
  have inj : Function.Injective fun Z : {Z : Set (Fin N) // PU6.IsFace v Z} => g Z.1 := by
    intro Z Z' h
    have e : Submodule.span ℝ (x '' Z.1) = Submodule.span ℝ (x '' Z'.1) := by rw [hg, hg Z'.1]; simp only at h; rw [h]
    apply Subtype.ext
    ext i
    constructor
    · intro hi; exact face_eq Z'.2 i (by have := Submodule.subset_span (R := ℝ) (Set.mem_image_of_mem x hi); rw [e] at this; exact this)
    · intro hi; exact face_eq Z.2 i (by have := Submodule.subset_span (R := ℝ) (Set.mem_image_of_mem x hi); rw [← e] at this; exact this)
  have := Nat.card_le_card_of_injective _ inj
  simpa using this

/-- the number of flag vectors is bounded by a power of the number of vertices -/
theorem flag_le {N : ℕ} (v : Fin N → Fin d → ℝ) (S : Finset (Fin d)) : flagVector v S ≤ ((N + 1) ^ (d + 1)) ^ d := by
  classical
  let φ : Flags v S → Fin d → {Z : Set (Fin N) // PU6.IsFace v Z} := fun F i => ⟨F.1 i, by
    by_cases h : i ∈ S
    · exact (F.2.1 i h).1
    · rw [F.2.2.1 i h]; exact empty_face v⟩
  have inj : Function.Injective φ := fun F F' h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  have := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_fun, Nat.card_fin] at this
  exact (this : Nat.card (Flags v S) ≤ _).trans (Nat.pow_le_pow_left (faces_le v) d)

/-- **One flag vector for many types.** Of `K` polytopes with `N` vertices, at least `K / B` have the same flag vector, for `B = ((N + 1) ^ (d (d + 1)) + 1) ^ (2 ^ d)`. -/
theorem same_flags {N K : ℕ} (hK : 0 < K) (v : Fin K → Fin N → Fin d → ℝ) : ∃ (K' : ℕ) (φ : Fin K' → Fin K), Function.Injective φ ∧
    K ≤ (((N + 1) ^ (d + 1)) ^ d + 1) ^ 2 ^ d * K' ∧ ∀ t t', flagVector (v (φ t)) = flagVector (v (φ t')) := by
  classical
  obtain ⟨B, hB⟩ : ∃ B, B = ((N + 1) ^ (d + 1)) ^ d := ⟨_, rfl⟩
  let f : Fin K → (Finset (Fin d) → Fin (B + 1)) := fun t S => ⟨flagVector (v t) S, by have := flag_le (v t) S; omega⟩
  have : Nonempty (Finset (Fin d) → Fin (B + 1)) := ⟨f ⟨0, hK⟩⟩
  obtain ⟨y, -, hy⟩ := Finset.exists_max_image Finset.univ (fun y => (Finset.univ.filter fun t => f t = y).card) Finset.univ_nonempty
  have hc : K ≤ (B + 1) ^ 2 ^ d * (Finset.univ.filter fun t => f t = y).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    rw [Finset.card_univ, Fintype.card_fin] at h1
    calc K = _ := h1
      _ ≤ ∑ _b : Finset (Fin d) → Fin (B + 1), (Finset.univ.filter fun t => f t = y).card := Finset.sum_le_sum fun b hb => hy b hb
      _ = _ := by simp
  refine ⟨_, fun i => ((Finset.univ.filter fun t => f t = y).equivFin.symm i : Fin K), fun i j h => (Finset.univ.filter fun t => f t = y).equivFin.symm.injective (Subtype.ext h), hB ▸ hc, fun t t' => ?_⟩
  have h1 := (Finset.mem_filter.1 ((Finset.univ.filter fun t => f t = y).equivFin.symm t).2).2
  have h2 := (Finset.mem_filter.1 ((Finset.univ.filter fun t => f t = y).equivFin.symm t').2).2
  funext S
  exact congrArg Fin.val (congrFun (h1.trans h2.symm) S)

end CountingPolytopes.SameFlags

#print axioms CountingPolytopes.SameFlags.same_flags
