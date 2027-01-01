/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.ShortProofs.OneSignChange
public import Library.Hub.State

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Lemma 8.3 of "Projective uniqueness and the number of convex polytopes": one solution of the hub equations

=== HAND PROOF
Printed: Lemma 8.3. There is at most one triple (H, D, s) with H > 1, D > 0, Θ > 0 and e₁ = e₂ = e₃ = 0. Here T = H + D and Θ = H T² - 2 H D - D².

1. Elimination. Put ω = H - 1 > 0. The equations e₁ and e₂ are linear in s: eᵢ = aᵢ s - bᵢ, and a₁ = D⁴ (T² + H + 1) > 0. The equation e₃ is quadratic: e₃ = c₂ s² - c₁ s - c₀. Expansion gives two identities with two polynomials Φ and Ψ in ω and D:
  a₂ b₁ - a₁ b₂ = D² Φ(ω, D),   c₂ b₁² - c₁ a₁ b₁ - c₀ a₁² = D³ Θ Ψ(ω, D).
At s = b₁ / a₁ the left sides are a₁ e₂ and a₁² e₃. So the system says that s = b₁ / a₁ and Φ(ω, D) = Ψ(ω, D) = 0.

2. Property (S). A polynomial p has property (S) if its coefficients in ascending order are first positive (m ≥ 1 terms) and then not positive. Then p(t) / t^m decreases strictly for t > 0: each term decreases or is constant, and the constant term of p gives a strict decrease. So a positive zero of p separates the positive values (to the left) from the negative values (to the right).

3. Four coefficient lists. The polynomials Φ and Ψ in D, for fixed ω > 0, have coefficients that are polynomials in ω. The polynomials Φ and -Ψ in ω, on the ray D = c (2ω + 1) with c > 0, have coefficients that are polynomials in c. Each of these coefficients (a "row") has integer coefficients. In each list there is a block of rows, and each row of the block has exactly one change of sign. By the rule of Descartes such a row has exactly one positive zero.
  Φ in D: the block is row 6, change from - to +.
  Ψ in D: rows 5 to 11, from - to +, with the separators 1/8, 1/4, 1/3, 1/2, 1, 2.
  Φ on the ray: rows 2 to 10, from + to -, with the separators 3, 2, 7/4, 3/2, 7/5, 4/3, 5/4, 11/9.
  -Ψ on the ray: rows 0 to 15, from - to +, with the separators 5/7, 3/4, 4/5, 6/7, 1, 10/9, 6/5, 4/3, 7/5, 3/2, 5/3, 7/4, 9/5, 15/8, 2.
At each separator the two adjacent rows have the signs + and -. So the zeros of the rows of a block are strictly ordered: they increase down the blocks with the change from - to +, and they decrease down the block with the change from + to -. The rows before a block are positive, and the rows after it are negative. So a row that is not positive makes each later row negative. This gives property (S) in all four lists, with one exception: on a ray the first coefficient of -Ψ can be not positive. Then all coefficients of -Ψ are not positive and -Ψ < 0 on the whole ray.

4. Conclusion. Let (ω₁, D₁) be a common zero of Φ and Ψ. Take the ray with c = D₁ / (2ω₁ + 1). By (S) on this ray, Φ < 0 < Ψ for each ω > ω₁. Now let (ω, D₂) be a second common zero with ω > ω₁. For this ω, property (S) in D says that Φ and Ψ both are positive for D < D₂ and both are negative for D > D₂. So they never have opposite signs. This is a contradiction, and ω is unique. For this ω, property (S) of Φ in D gives D, and e₁ = 0 gives s = b₁ / a₁.

=== STATEMENTS
* state_short : the printed Lemma 8.3. Two triples (H, D, s) and (H', D', s') with H > 1, D > 0, Θ > 0 and E1 = E2 = E3 = 0 are equal. E1, E2, E3 are the polynomials e₁, e₂, e₃ of the paper, written out in H, D, s, and Θ is written out. The last `example` makes Lean compare the statement with that of the library theorem `PT4.HubN.one_state`: they are the same.
* phi_zero, psi_zero : the two identities of part 1, used at a zero of the system.
* phi_ray, psi_ray : Φ and -Ψ on the ray D = c (2ω + 1), as polynomials in ω with the listed coefficients.
* propS, propS.sep : part 2. fallsN5, fallsN6, fallsM5, fallsM6 : part 3, one theorem for each list. ray, agree : the two halves of part 4.
Differences between the proof above and Lean: (1) Lean gets the zero of the first row and of the last row of a block between two more points (1/100 and 100, or 1 and 2 for the block with one row). The text uses the rule of Descartes for these zeros. (2) The definitions of the polynomials and of the coefficient lists come from the library file with the first proof. No theorem on them comes from that file.
Reader verdicts:
- `Short.Hub.ray`: SAME, Section 8.4, proof of Lemma 8.3: Phi < 0 < Psi on the ray D = c(2 omega + 1) with c = D_1/(2 omega_1 + 1), for every omega > omega_1.
- `Short.Hub.agree`: WEAKER, Section 8.4, proof of Lemma 8.3: It excludes only the signs Phi < 0 < Psi. Missing: equal signs for every D > 0; `CountingPolytopes.HubZeros.identical_signs` gives this.
- `Short.Hub.Block.zeros`: WEAKER, Section 8.4, proof of Lemma 8.3: In a general list of rows with the change - to + the zeros increase strictly. Missing: the decreasing block with the change + to -, the place of the zeros between the separators, and the printed lists; `CountingPolytopes.HubZeros.printed_zeros` gives these.
A separate AI reader read the Lean statements and their definitions alone, without the printed text and the proofs, and then compared them with the printed text.
-/

namespace Short.Hub
open PT4.HubN

/-! ### Rows with one sign change -/

/-- a row with entries `≥ 0`, one of them `> 0`, is positive -/
theorem row_pos {l : List ℤ} (h : l.all (fun a => decide (0 ≤ a)) = true) (h1 : l.any (fun a => decide (0 < a)) = true) {t : ℝ} (ht : 0 < t) :
    0 < evZ l t := by
  have key : ∀ l : List ℤ, l.all (fun a => decide (0 ≤ a)) = true → 0 ≤ evZ l t := by
    intro l
    induction l with
    | nil => intro _; exact le_refl _
    | cons a l ih =>
      intro h
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      have h2 : (0 : ℝ) ≤ a := by exact_mod_cast h.1
      have := mul_nonneg ht.le (ih h.2)
      simp only [evZ]; linarith
  induction l with
  | nil => exact absurd h1 (by simp)
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at h1
    have h2 : (0 : ℝ) ≤ a := by exact_mod_cast h.1
    have h3 := key l h.2
    simp only [evZ]
    rcases h1 with h1 | h1
    · have h4 : (0 : ℝ) < a := by exact_mod_cast h1
      have := mul_nonneg ht.le h3
      linarith
    · have := mul_pos ht (ih h.2 h1)
      linarith

theorem row_neg (l : List ℤ) (t : ℝ) : evZ (l.map (fun a => -a)) t = -evZ l t := by
  induction l with
  | nil => simp [evZ]
  | cons a l ih => simp only [List.map_cons, evZ, ih]; push_cast; ring

/-! The identities of the elimination: `Φ`, `Ψ` on the rays `D = c (2 ω + 1)`, and `Φ`, `Ψ` as combinations of `e₁, e₂, e₃`. -/

set_option maxHeartbeats 1600000 in
theorem phi_ray (w c : ℝ) : F5 w (c * (2 * w + 1)) = evL (M5.map (fun r => evZ r c)) w := by
  simp only [F5, N5, M5, List.map_cons, List.map_nil, evL, evZ]; push_cast; ring

set_option maxHeartbeats 1600000 in
theorem psi_ray (w c : ℝ) : -F6 w (c * (2 * w + 1)) = evL (M6.map (fun r => evZ r c)) w := by
  simp only [F6, N6, M6, List.map_cons, List.map_nil, evL, evZ]; push_cast; ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- the first identity: `D² Φ = a₂ b₁ - a₁ b₂` -/
theorem phi_zero {H D s : ℝ} (hD : 0 < D) (e1 : E1 H D s = 0) (e2 : E2 H D s = 0) : F5 (H - 1) D = 0 := by
  have h : (D^2) * F5 (H - 1) D = (H^3*D^4 + H^3*D^2 + 2*H^2*D^5 + 2*H^2*D^3 + H*D^6 - 2*H*D^5 + H*D^4 - 2*H*D^3 - D^6 - 2*D^4) * E1 H D s * (-1) - (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4) * E2 H D s * (-1) := by
    simp only [F5, N5, List.map_cons, List.map_nil, evL, evZ, E1, E2]; push_cast; ring
  rw [e1, e2] at h
  have h1 : (D^2) * F5 (H - 1) D = 0 := by rw [h]; ring
  exact (mul_eq_zero.mp h1).resolve_left (by positivity)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- the second identity: `D³ Θ Ψ = c₂ b₁² - c₁ a₁ b₁ - c₀ a₁²` -/
theorem psi_zero {H D s : ℝ} (hD : 0 < D) (hJ : 0 < H * (H + D) ^ 2 - 2 * H * D - D ^ 2) (e1 : E1 H D s = 0) (e3 : E3 H D s = 0) : F6 (H - 1) D = 0 := by
  have h : (D ^ 3 * (H * (H + D) ^ 2 - 2 * H * D - D ^ 2)) * F6 (H - 1) D = (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4) ^ 2 * E3 H D s
      - E1 H D s * (c2 H D * ((H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4) * s + (H^5 + 4*H^4*D + 5*H^3*D^2 - 3*H^3*D + 2*H^2*D^3 - 7*H^2*D^2 - 3*H*D^3 + 2*H*D^2 + D^3)) - c1 H D * (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4)) := by
    simp only [F6, N6, List.map_cons, List.map_nil, evL, evZ, E1, E3, c0, c1, c2]; push_cast; ring
  rw [e1, e3] at h
  have h1 : (D ^ 3 * (H * (H + D) ^ 2 - 2 * H * D - D ^ 2)) * F6 (H - 1) D = 0 := by rw [h]; ring
  exact (mul_eq_zero.mp h1).resolve_left (by positivity)

theorem evL_sum (l : List ℝ) (t : ℝ) : evL l t = ∑ i ∈ Finset.range l.length, l.getD i 0 * t ^ i := by
  induction l with
  | nil => simp [evL]
  | cons a l ih =>
    rw [evL, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring

theorem evZ_sum (l : List ℤ) (t : ℝ) : evZ l t = ∑ i ∈ Finset.range l.length, ((l.getD i 0 : ℤ) : ℝ) * t ^ i := by
  induction l with
  | nil => simp [evZ]
  | cons a l ih =>
    rw [evZ, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring

theorem evZ_cont (l : List ℤ) : Continuous (evZ l) := by
  have : evZ l = fun t => ∑ i ∈ Finset.range l.length, ((l.getD i 0 : ℤ) : ℝ) * t ^ i := funext fun t => evZ_sum l t
  rw [this]; fun_prop

/-- the row has its change `- → +` at place `m`, ignoring zero entries -/
def Up (m : ℕ) (r : List ℤ) : Prop := (∃ i < r.length, i < m ∧ r.getD i 0 < 0) ∧ (∀ i < m, r.getD i 0 ≤ 0) ∧ ∀ i < r.length, m ≤ i → 0 ≤ r.getD i 0
instance (m : ℕ) (r : List ℤ) : Decidable (Up m r) := by unfold Up; infer_instance

/-- **Descartes' rule for a row**: one positive zero `z`, between two given points; the row is negative before `z` and positive after `z` -/
def Zero (r : List ℤ) (z : ℝ) : Prop := evZ r z = 0 ∧ (∀ t, 0 < t → t < z → evZ r t < 0) ∧ ∀ t, z < t → 0 < evZ r t

theorem Up.zero {m : ℕ} {r : List ℤ} (h : Up m r) {a b : ℝ} (ha : 0 < a) (hab : a < b) (h1 : evZ r a < 0) (h2 : 0 < evZ r b) : ∃ z, a < z ∧ z < b ∧ Zero r z := by
  obtain ⟨⟨i0, hi, him, hneg⟩, hlo, hhi⟩ := h
  have mono : ∀ {s t : ℝ}, 0 < s → s < t → evZ r s * t ^ m < evZ r t * s ^ m := by
    intro s t hs hst
    rw [evZ_sum, evZ_sum]
    exact oneChange r.length m (fun i => ((r.getD i 0 : ℤ) : ℝ)) ⟨i0, hi, him, by exact_mod_cast hneg⟩ (fun i hi => by exact_mod_cast hlo i hi)
      (fun i hm => by
        rcases lt_or_ge i r.length with h | h
        · exact_mod_cast hhi i h hm
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]) hs hst
  obtain ⟨z, ⟨z1, z2⟩, z3⟩ := intermediate_value_Icc hab.le (evZ_cont r).continuousOn (show (0 : ℝ) ∈ Set.Icc (evZ r a) (evZ r b) from ⟨h1.le, h2.le⟩)
  have z0 : 0 < z := ha.trans_le z1
  refine ⟨z, lt_of_le_of_ne z1 fun e => ?_, lt_of_le_of_ne z2 fun e => ?_, z3, fun t ht htz => ?_, fun t hzt => ?_⟩
  · rw [← e] at z3; exact h1.ne z3
  · rw [e] at z3; exact h2.ne' z3
  · have := mono ht htz
    rw [z3, zero_mul] at this
    exact (mul_neg_iff.1 this).resolve_left (fun h => absurd h.2 (not_lt.2 (by positivity))) |>.1
  · have := mono z0 hzt
    rw [z3, zero_mul] at this
    exact (mul_pos_iff_of_pos_right (by positivity)).1 this

/-! ### Ordered coefficient zeros -/

/-- the separators of a block: row after row the signs at two successive points are `-, +` -/
def Block (m : List ℤ → ℕ) : ℝ → List (List ℤ) → List ℝ → Prop
  | _, [], _ => True
  | a, r :: rs, b :: bs => 0 < a ∧ a < b ∧ Up (m r) r ∧ evZ r a < 0 ∧ 0 < evZ r b ∧ Block m b rs bs
  | _, _ :: _, [] => False

/-- the zeros of the rows of a block increase strictly -/
theorem Block.zeros {m : List ℤ → ℕ} : ∀ {rs : List (List ℤ)} {bs : List ℝ} {a : ℝ}, Block m a rs bs → ∃ zs : List ℝ, List.Forall₂ Zero rs zs ∧ (∀ z ∈ zs, a < z) ∧ zs.Pairwise (· < ·)
  | [], _, _, _ => ⟨[], .nil, by simp, .nil⟩
  | r :: rs, b :: bs, a, h => by
    obtain ⟨ha, hab, hu, h1, h2, hB⟩ := h
    obtain ⟨z, z1, z2, hz⟩ := hu.zero ha hab h1 h2
    obtain ⟨zs, f, lo, pw⟩ := Block.zeros hB
    exact ⟨z :: zs, .cons hz f, by rintro y (_ | ⟨_, hy⟩); exacts [z1, hab.trans (lo y hy)], .cons (fun y hy => z2.trans (lo y hy)) pw⟩

/-- hence, in an increasing block, a nonpositive row forces every later row to be negative -/
def Falls (l : List ℝ) : Prop := l.Pairwise fun x y => x ≤ 0 → y < 0

theorem fall_up {rs : List (List ℤ)} {zs : List ℝ} (f : List.Forall₂ Zero rs zs) (pw : zs.Pairwise (· < ·)) {c : ℝ} (hc : 0 < c) : Falls (rs.map fun r => evZ r c) := by
  induction f with
  | nil => exact .nil
  | @cons r z rs zs hz f ih =>
    cases pw with
    | cons h1 h2 =>
      refine .cons ?_ (ih h2)
      intro y hy hr
      obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hy
      have hcz : c ≤ z := by by_contra h; exact absurd hr (not_le.2 (hz.2.2 c (not_le.1 h)))
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr'
      have hi' : i < zs.length := f.length_eq ▸ hi
      exact (List.Forall₂.get f hi hi').2.1 c hc (hcz.trans_lt (h1 _ (List.getElem_mem hi')))

/-- in a decreasing block (the negatives `-r` have increasing zeros in the reversed order) likewise -/
theorem fall_down {rs : List (List ℤ)} {zs : List ℝ} (f : List.Forall₂ (fun r z => Zero (r.map fun a => -a) z) rs zs) (pw : zs.Pairwise (· > ·)) {c : ℝ} (hc : 0 < c) :
    Falls (rs.map fun r => evZ r c) := by
  induction f with
  | nil => exact .nil
  | @cons r z rs zs hz f ih =>
    cases pw with
    | cons h1 h2 =>
      refine .cons ?_ (ih h2)
      intro y hy hr
      obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hy
      have hcz : z ≤ c := by
        by_contra h
        have := hz.2.1 c hc (not_le.1 h)
        rw [row_neg] at this
        linarith
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr'
      have hi' : i < zs.length := f.length_eq ▸ hi
      have := (List.Forall₂.get f hi hi').2.2 c ((h1 _ (List.getElem_mem hi')).trans_le hcz)
      rw [row_neg] at this
      exact neg_pos.1 this

theorem falls_append {l l' : List ℝ} (h : Falls l) (h' : Falls l') (hh : ∀ y ∈ l', y < 0) : Falls (l ++ l') :=
  List.pairwise_append.2 ⟨h, h', fun _ _ y hy _ => hh y hy⟩
theorem falls_pos {l : List ℝ} (h : ∀ x ∈ l, 0 < x) : Falls l := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons (fun y _ ha => absurd ha (not_le.2 (h a List.mem_cons_self))) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
theorem falls_neg {l : List ℝ} (h : ∀ x ∈ l, x < 0) : Falls l := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons (fun y hy _ => h y (List.mem_cons_of_mem _ hy)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
theorem falls_pre {l l' : List ℝ} (h : ∀ x ∈ l, 0 < x) (h' : Falls l') : Falls (l ++ l') :=
  List.pairwise_append.2 ⟨falls_pos h, h', fun x hx _ _ hx' => absurd hx' (not_le.2 (h x hx))⟩

/-! ### Property (S) -/

/-- **Property (S)**: first `m ≥ 1` positive terms and then nonpositive ones; then `p(t) / t ^ m` decreases strictly -/
theorem propS {a : ℝ} {l : List ℝ} (h : Falls (a :: l)) (ha : 0 < a) : ∃ m : ℕ, ∀ {s t : ℝ}, 0 < s → s < t → evL (a :: l) t * s ^ m < evL (a :: l) s * t ^ m := by
  set L := a :: l with hL
  have hlen : 0 < L.length := by simp [hL]
  let m := L.findIdx fun x => decide (x ≤ 0)
  have m1 : ∀ i (hi : i < L.length), i < m → 0 < L[i] := fun i hi him => by
    have := List.not_of_lt_findIdx him
    simpa using this
  have m0 : 0 < m := by
    by_contra h0
    have h0 : m = 0 := by omega
    have : m < L.length := by omega
    have k := List.findIdx_getElem (w := this)
    simp only [decide_eq_true_eq] at k
    have e : L[m] = a := by simp [h0, hL]
    exact absurd ha (not_lt.2 (e ▸ k))
  have m2 : ∀ i (hi : i < L.length), m ≤ i → L[i] ≤ 0 := fun i hi him => by
    have hm : m < L.length := him.trans_lt hi
    have k : L[m] ≤ 0 := by have k := List.findIdx_getElem (w := hm); simpa using k
    rcases him.eq_or_lt with e | e
    · simpa [← e] using k
    · exact ((List.pairwise_iff_getElem.1 h) m i hm hi e k).le
  refine ⟨m, fun {s t} hs hst => ?_⟩
  have := oneChange L.length m (fun i => -(L.getD i 0)) ⟨0, hlen, m0, by simp [hL, ha]⟩
    (fun i hi => by
      rcases lt_or_ge i L.length with h' | h'
      · simp only [List.getD_eq_getElem _ _ h']; linarith [m1 i h' hi]
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h'])
    (fun i hi => by
      rcases lt_or_ge i L.length with h' | h'
      · simp only [List.getD_eq_getElem _ _ h']; linarith [m2 i h' hi]
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h']) hs hst
  simp only [neg_mul, Finset.sum_neg_distrib, ← evL_sum] at this
  linarith

/-- any positive zero separates the positive values from the negative ones -/
theorem propS.sep {a : ℝ} {l : List ℝ} (h : Falls (a :: l)) (ha : 0 < a) {z : ℝ} (hz : 0 < z) (e : evL (a :: l) z = 0) {t : ℝ} (ht : 0 < t) :
    (t < z → 0 < evL (a :: l) t) ∧ (z < t → evL (a :: l) t < 0) := by
  obtain ⟨m, hm⟩ := propS h ha
  constructor
  · intro h
    have := hm ht h
    rw [e, zero_mul] at this
    exact (mul_pos_iff_of_pos_right (by positivity)).1 this
  · intro h
    have := hm hz h
    rw [e, zero_mul] at this
    exact (mul_neg_iff.1 this).resolve_left (fun h => absurd h.2 (not_lt.2 (by positivity))) |>.1

/-! ### The four lists -/

theorem pos_row {r : List ℤ} (h : (r.all fun a => decide (0 ≤ a)) = true) (h1 : (r.any fun a => decide (0 < a)) = true) {t : ℝ} (ht : 0 < t) : 0 < evZ r t := row_pos h h1 ht
theorem neg_row {r : List ℤ} (h : ((r.map fun a => -a).all fun a => decide (0 ≤ a)) = true) (h1 : ((r.map fun a => -a).any fun a => decide (0 < a)) = true) {t : ℝ} (ht : 0 < t) : evZ r t < 0 := by
  have := row_pos h h1 ht
  rw [row_neg] at this; linarith

/-- the place of the sign change -/
def pl (r : List ℤ) : ℕ := r.findIdx fun a => decide (0 < a)

/-- `Φ` in `D`: row 6 -/
theorem fallsN5 {w : ℝ} (h0 : 0 < w) : Falls (N5.map fun r => evZ r w) := by
  have B : Block pl 1 [[0,0,-5,0,3]] [2] := ⟨by norm_num, by norm_num, by decide, by norm_num [evZ], by norm_num [evZ], trivial⟩
  obtain ⟨zs, f, _, pw⟩ := B.zeros
  have := falls_pre (l := ((N5.take 6).map fun r => evZ r w)) (by
    simp only [N5, List.take, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact pos_row (by decide) (by decide) h0)
    (falls_append (fall_up f pw h0) (l' := ((N5.drop 7).map fun r => evZ r w)) (falls_neg ?_) ?_)
  · exact this
  all_goals
    simp only [N5, List.drop, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) <;> exact neg_row (by decide) (by decide) h0

/-- `Ψ` in `D`: rows 5 to 11 -/
theorem fallsN6 {w : ℝ} (h0 : 0 < w) : Falls (N6.map fun r => evZ r w) := by
  have B : Block pl (1/100) ((N6.drop 5).take 7) [1/8, 1/4, 1/3, 1/2, 1, 2, 100] := by
    simp only [N6, List.take, List.drop, Block]
    refine ⟨?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, trivial⟩ <;> norm_num [evZ]
  obtain ⟨zs, f, _, pw⟩ := B.zeros
  have := falls_pre (l := ((N6.take 5).map fun r => evZ r w)) (by
    simp only [N6, List.take, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl) <;> exact pos_row (by decide) (by decide) h0)
    (falls_append (fall_up f pw h0) (l' := ((N6.drop 12).map fun r => evZ r w)) (falls_neg ?_) ?_)
  · exact this
  all_goals
    simp only [N6, List.drop, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) <;> exact neg_row (by decide) (by decide) h0

/-- `Φ` on a ray: rows 2 to 10, with decreasing zeros; the negatives in the reversed order are an increasing block -/
theorem fallsM5 {c : ℝ} (h0 : 0 < c) : Falls (M5.map fun r => evZ r c) := by
  have B : Block pl (1/100) ((M5.drop 2).reverse.map fun r => r.map fun a => -a) [11/9, 5/4, 4/3, 7/5, 3/2, 7/4, 2, 3, 100] := by
    simp only [M5, List.drop, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil, Block]
    refine ⟨?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_,
      ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, trivial⟩ <;> norm_num [evZ]
  obtain ⟨zs, f, _, pw⟩ := B.zeros
  have f' : List.Forall₂ (fun r z => Zero (r.map fun a => -a) z) (M5.drop 2) zs.reverse := by
    have := List.rel_reverse (List.forall₂_map_left_iff.1 f)
    rwa [List.reverse_reverse] at this
  exact falls_pre (l := ((M5.take 2).map fun r => evZ r c)) (by
    simp only [M5, List.take, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) <;> exact pos_row (by decide) (by decide) h0) (fall_down f' (List.pairwise_reverse.2 pw) h0)

/-- `-Ψ` on a ray: all rows 0 to 15 -/
theorem fallsM6 {c : ℝ} (h0 : 0 < c) : Falls (M6.map fun r => evZ r c) := by
  have B : Block pl (1/100) M6 [5/7, 3/4, 4/5, 6/7, 1, 10/9, 6/5, 4/3, 7/5, 3/2, 5/3, 7/4, 9/5, 15/8, 2, 100] := by
    simp only [M6, Block]
    refine ⟨?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_,
      ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_,
      ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, trivial⟩ <;> norm_num [evZ]
  obtain ⟨zs, f, _, pw⟩ := B.zeros
  exact fall_up f pw h0

/-! ### Opposing crossings -/

/-- along the ray through a common zero, `Φ < 0 < Ψ` beyond that zero -/
theorem ray {w1 D1 : ℝ} (hw1 : 0 < w1) (hD1 : 0 < D1) (a1 : F5 w1 D1 = 0) (b1 : F6 w1 D1 = 0) {w : ℝ} (hw : w1 < w) :
    F5 w (D1 / (2 * w1 + 1) * (2 * w + 1)) < 0 ∧ 0 < F6 w (D1 / (2 * w1 + 1) * (2 * w + 1)) := by
  have q1 : 0 < 2 * w1 + 1 := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = D1 / (2 * w1 + 1) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; exact div_pos hD1 q1
  have e1 : c * (2 * w1 + 1) = D1 := by rw [hc]; exact div_mul_cancel₀ _ q1.ne'
  have a := phi_ray w1 c
  have b := psi_ray w1 c
  rw [e1, a1] at a
  rw [e1, b1, neg_zero] at b
  rw [← hc]
  constructor
  · rw [phi_ray]
    exact (propS.sep (fallsM5 c0) (pos_row (by decide) (by decide) c0) hw1 a.symm (hw1.trans hw)).2 hw
  · have : -F6 w (c * (2 * w + 1)) < 0 := by
      rw [psi_ray]
      by_cases h : 0 < evZ (M6.headD []) c
      · exact (propS.sep (fallsM6 c0) h hw1 b.symm (hw1.trans hw)).2 hw
      · -- the first coefficient is nonpositive: `-Ψ < 0` throughout the ray, so there is no common zero on it
        exfalso
        have F := fallsM6 c0
        obtain ⟨F1, _⟩ := List.pairwise_cons.1 (show Falls (evZ (M6.headD []) c :: (M6.tail).map fun r => evZ r c) from F)
        have neg : ∀ l : List ℝ, (∀ y ∈ l, y < 0) → evL l w1 ≤ 0 := by
          intro l
          induction l with
          | nil => intro _; exact le_refl _
          | cons a l ih =>
            intro h
            have := mul_nonpos_of_nonneg_of_nonpos hw1.le (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
            have h2 := h a List.mem_cons_self
            show a + w1 * evL l w1 ≤ 0
            linarith
        have h2 : evL (((M6.tail).tail).map fun r => evZ r c) w1 ≤ 0 := neg _ fun y hy => F1 y (List.mem_cons_of_mem _ hy) (not_lt.1 h)
        have h3 : evZ ((M6.tail).headD []) c < 0 := F1 _ List.mem_cons_self (not_lt.1 h)
        have e : evL (M6.map fun r => evZ r c) w1 = evZ (M6.headD []) c + w1 * (evZ ((M6.tail).headD []) c + w1 * evL (((M6.tail).tail).map fun r => evZ r c) w1) := rfl
        rw [e] at b
        have h4 := mul_nonpos_of_nonneg_of_nonpos hw1.le h2
        have h5 := mul_neg_of_pos_of_neg hw1 (by linarith : evZ ((M6.tail).headD []) c + w1 * evL (((M6.tail).tail).map fun r => evZ r c) w1 < 0)
        linarith [not_lt.1 h]
    linarith

/-- at a fixed `ω` with a common zero in `D`, the signs of `Φ` and `Ψ` agree on `D > 0` -/
theorem agree {w D2 : ℝ} (hw : 0 < w) (hD2 : 0 < D2) (a2 : F5 w D2 = 0) (b2 : F6 w D2 = 0) {D : ℝ} (hD : 0 < D) : ¬ (F5 w D < 0 ∧ 0 < F6 w D) := by
  rintro ⟨h1, h2⟩
  have s5 := propS.sep (fallsN5 hw) (pos_row (by decide) (by decide) hw) hD2 a2 hD
  have s6 := propS.sep (fallsN6 hw) (pos_row (by decide) (by decide) hw) hD2 b2 hD
  rcases lt_trichotomy D D2 with h | h | h
  · exact lt_asymm h1 (s5.1 h)
  · rw [h, a2] at h1; exact lt_irrefl _ h1
  · exact lt_asymm h2 (s6.2 h)

/-- **Lemma 8.3: there is at most one triple.** -/
theorem state_short {H D s H' D' s' : ℝ} (h1 : 1 < H) (h2 : 0 < D) (h3 : 0 < H * (H + D) ^ 2 - 2 * H * D - D ^ 2)
    (h1' : 1 < H') (h2' : 0 < D') (h3' : 0 < H' * (H' + D') ^ 2 - 2 * H' * D' - D' ^ 2)
    (e1 : E1 H D s = 0) (e2 : E2 H D s = 0) (e3 : E3 H D s = 0) (e1' : E1 H' D' s' = 0) (e2' : E2 H' D' s' = 0) (e3' : E3 H' D' s' = 0) :
    H = H' ∧ D = D' ∧ s = s' := by
  have w0 : 0 < H - 1 := by linarith
  have w0' : 0 < H' - 1 := by linarith
  have a := phi_zero h2 e1 e2
  have b := psi_zero h2 h3 e1 e3
  have a' := phi_zero h2' e1' e2'
  have b' := psi_zero h2' h3' e1' e3'
  have hH : H = H' := by
    have key : ∀ {w1 D1 w2 D2 : ℝ}, 0 < w1 → 0 < D1 → 0 < D2 → w1 < w2 → F5 w1 D1 = 0 → F6 w1 D1 = 0 → F5 w2 D2 = 0 → F6 w2 D2 = 0 → False := by
      intro w1 D1 w2 D2 hw1 hD1 hD2 hw a1 b1 a2 b2
      exact agree (hw1.trans hw) hD2 a2 b2 (mul_pos (div_pos hD1 (by linarith)) (by linarith)) (ray hw1 hD1 a1 b1 hw)
    rcases lt_trichotomy (H - 1) (H' - 1) with h | h | h
    · exact (key w0 h2 h2' h a b a' b').elim
    · linarith
    · exact (key w0' h2' h2 h a' b' a b).elim
  subst hH
  have hD : D = D' := by
    have s5 := propS.sep (fallsN5 w0) (pos_row (by decide) (by decide) w0) h2 a h2'
    rcases lt_trichotomy D D' with h | h | h
    · exact absurd a' (s5.2 h).ne
    · exact h
    · exact absurd a' (s5.1 h).ne'
  subst hD
  refine ⟨rfl, rfl, ?_⟩
  have hA : (0 : ℝ) < D ^ 4 * ((H + D) ^ 2 + H + 1) := by positivity
  have h5 : (D ^ 4 * ((H + D) ^ 2 + H + 1)) * (s - s') = E1 H D s - E1 H D s' := by unfold E1; ring
  rw [e1, e1', sub_zero] at h5
  linarith [(mul_eq_zero.mp h5).resolve_left hA.ne']
end Short.Hub
example : type_of% @PT4.HubN.one_state := @Short.Hub.state_short
