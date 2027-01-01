/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.OneSolutionText

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 8.4 of "Projective uniqueness and the number of convex polytopes": the zeros of the rows of the four printed lists, and the equal signs of Φ and Ψ

SOURCE. Section 8.4, the proof of Lemma 8.3: the paragraph after the table of the separators, and the last paragraph.

=== HAND PROOF
1. The rule of Descartes for one change of sign (`descartes_up`, `descartes_down`). Let `f(t) = ∑ c_i t^i` (`i < n`) with `c_i ≤ 0` for `i < k`, `c_i ≥ 0` for `i ≥ k`, `c_a < 0` for some `a < k` and `c_b > 0` for some `b ≥ k`. Let `S = ∑ |c_i|`.
(a) `f` is negative at some `t` with `0 < t ≤ 1` (`neg_somewhere`). Take `t = -c_a / (S + 1)`. The terms with `i < k`, `i ≠ a` are `≤ 0`, and `|c_i t^i| ≤ |c_i| t^(a+1)` for `i ≥ k`. So `f(t) ≤ t^a (c_a + S t) = -t^(a+1) < 0`.
(b) `f` is positive at some `t ≥ 1` (`pos_somewhere`). Take `t = (S + 1) / c_b`. The terms with `i ≥ k`, `i ≠ b` are `≥ 0`, and `|c_i t^(i+1)| ≤ |c_i| t^b` for `i < k`. So `t f(t) ≥ t^b (c_b t - S) = t^b > 0`.
(c) By `Short.Hub.oneChange` the quotient `f(t) / t^k` increases strictly on `t > 0`. So `f` has exactly one positive zero `z`, it is negative on `(0, z)` and positive after `z`. For the change `+ → -` take `-f`.
2. Adjacent rows (`block_up`, `block_down`). Let the block have the change `- → +`, and let `q > 0` be the separator of the rows `i` and `i + 1`. The row `i` is positive at `q`, so its zero is less than `q`. The row `i + 1` is negative at `q`, so its zero is greater
than `q`. So `z_i < q < z_(i+1)`. For the change `+ → -` the two inequalities are reversed. Induction on the distance of two rows gives the strict order in the whole block.
3. The four lists (`printed_zeros`). The changes of sign and the signs at the separators are the printed table, `OneSolutionText.table`. Parts 1 and 2 give the claim.
4. Equal signs (`identical_signs`). Let `ω > 0` and `Φ(ω, D₂) = Ψ(ω, D₂) = 0` with `D₂ > 0`. The lists (A1) and (A2) have property (S) (`fallsN5`, `fallsN6`), and their first row is positive. So for `Φ(ω, ·)` and for `Ψ(ω, ·)` the positive zero `D₂` separates the positive
values from the negative ones (`propS.sep`). So both are positive for `0 < D < D₂`, both are 0 at `D₂`, and both are negative for `D > D₂`.

=== FIDELITY
(1) Printed text: "By Descartes' rule each such row has one positive zero. The zeros of two adjacent rows lie on different sides of their separator. So from row to row the zeros increase strictly in the -→+ blocks and decrease strictly in the +→- block."
Lean: `printed_zeros`. `N5, N6, M5, M6` are the printed lists (A1) to (A4) (`HubAppendix.list_A1` to `list_A4`); `L.getD i []` is the row `i`, and `evZ r t` is the value of the row `r` at `t`. `RowZeros L a b z` says that for each row `i` from `a` to `b` the number `z i` is
positive and is the only positive zero of this row. The rows and the separators are those of the printed table: (A1) row 6; (A2) rows 5 to 11, increasing; (A3) rows 2 to 10, decreasing; (A4) rows 0 to 15, increasing. The separators are strictly between the zeros of
adjacent rows. "One positive zero" is stated as: exactly one positive number is a zero. `descartes_up` and `descartes_down` are the rule for each row with one change of sign; zero entries are permitted at each place. The rule is proved here, it is not cited.
(2) Printed text: "But at any fixed ω admitting a common positive zero in D, property (S) in D gives Φ,Ψ identical signs everywhere on D>0." Also: "If ω is fixed and there is a common zero for this ω, then Φ and Ψ have the same sign for each D>0."
Lean: `identical_signs`, with `F5 ω D = Φ(ω, D)`, `F6 ω D = Ψ(ω, D)` and `ω > 0`, as in the lemma. The sign is `-1`, `0` or `1`, so the zeros of `Φ` and `Ψ` on `D > 0` are also the same. The two other clauses say where the signs are positive and negative.
Nothing in this file is a hypothesis beyond the printed ones, and no theorem is cited.
Reader verdicts:
- `CountingPolytopes.HubZeros.printed_zeros`: SAME, Section 8.4, the zeros of the rows: One positive zero in each row of the four printed blocks, all 29 printed separators strictly between the zeros of adjacent rows, and the increase and the decrease as printed.
- `CountingPolytopes.HubZeros.descartes_up`: STRONGER, Section 8.4, the zeros of the rows: The rule of Descartes for the change - to +, for every list of integers, with the sign on each side of the zero. The paper uses it only for the printed rows.
- `CountingPolytopes.HubZeros.descartes_down`: STRONGER, Section 8.4, the zeros of the rows: The rule of Descartes for the change + to -, for every list of integers, with the sign on each side of the zero. The paper uses it only for the printed rows.
- `CountingPolytopes.HubZeros.identical_signs`: STRONGER, Section 8.4, equal signs of Φ and Ψ: Equal signs for every D > 0 under the printed condition, a common positive zero at this omega. It also gives the sign before the zero and after it.
A separate AI reader read the Lean statements and their definitions alone, without the printed text and the proofs, and then compared them with the printed text.
-/

open PT4 PT4.HubN Short.Hub CountingPolytopes.OneSolutionText

namespace CountingPolytopes.HubZeros

/-! ## 1. The rule of Descartes for one change of sign -/

/-- if the first coefficients are `≤ 0` and one of them is `< 0`, then the polynomial is negative at some positive `t ≤ 1` -/
theorem neg_somewhere {n m i0 : ℕ} {c : ℕ → ℝ} (hi : i0 < n) (him : i0 < m) (h : c i0 < 0) (lo : ∀ i < m, c i ≤ 0) :
    ∃ t, 0 < t ∧ t ≤ 1 ∧ ∑ i ∈ Finset.range n, c i * t ^ i < 0 := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ Finset.range n, |c i| := ⟨_, rfl⟩
  have S1 : -c i0 ≤ S := hS ▸ (neg_le_abs _).trans (Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _) (Finset.mem_range.2 hi))
  have p : 0 < S + 1 := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = -c i0 / (S + 1) := ⟨_, rfl⟩
  have t0 : 0 < t := ht ▸ div_pos (by linarith) p
  have t1 : t ≤ 1 := by rw [ht, div_le_one p]; linarith
  have t2 : t * S + t = -c i0 := by
    have : t * (S + 1) = -c i0 := by rw [ht]; exact div_mul_cancel₀ _ p.ne'
    linarith
  refine ⟨t, t0, t1, ?_⟩
  have term : ∀ i ∈ Finset.range n, c i * t ^ i ≤ (if i = i0 then c i0 * t ^ i0 else 0) + |c i| * t ^ (i0 + 1) := by
    intro i _
    have q : 0 ≤ |c i| * t ^ (i0 + 1) := by positivity
    split_ifs with e
    · subst e; linarith
    · rcases lt_or_ge i m with k | k
      · have := mul_nonpos_of_nonpos_of_nonneg (lo i k) (pow_pos t0 i).le; linarith
      · have a := pow_le_pow_of_le_one t0.le t1 (show i0 + 1 ≤ i by omega)
        have := mul_le_mul (le_abs_self (c i)) a (pow_pos t0 i).le (abs_nonneg _)
        linarith
  refine (Finset.sum_le_sum term).trans_lt ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hi), ← hS]
  have e : c i0 * t ^ i0 + S * t ^ (i0 + 1) = t ^ i0 * (c i0 + t * S) := by ring
  rw [e]; exact mul_neg_of_pos_of_neg (pow_pos t0 _) (by linarith)

/-- if the last coefficients are `≥ 0` and one of them is `> 0`, then the polynomial is positive at some `t ≥ 1` -/
theorem pos_somewhere {n m j : ℕ} {c : ℕ → ℝ} (hj : j < n) (hm : m ≤ j) (h : 0 < c j) (hi : ∀ i, m ≤ i → 0 ≤ c i) :
    ∃ t, 1 ≤ t ∧ 0 < ∑ i ∈ Finset.range n, c i * t ^ i := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ Finset.range n, |c i| := ⟨_, rfl⟩
  have S1 : c j ≤ S := hS ▸ (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _) (Finset.mem_range.2 hj))
  obtain ⟨t, ht⟩ : ∃ t, t = (S + 1) / c j := ⟨_, rfl⟩
  have t1 : 1 ≤ t := by rw [ht, le_div_iff₀ h]; linarith
  have t0 : 0 < t := by linarith
  have t2 : c j * t = S + 1 := by rw [ht]; exact mul_div_cancel₀ _ h.ne'
  refine ⟨t, t1, ?_⟩
  have term : ∀ i ∈ Finset.range n, (if i = j then c j * t ^ j * t else 0) - |c i| * t ^ j ≤ c i * t ^ i * t := by
    intro i _
    have q : 0 ≤ |c i| * t ^ j := by positivity
    split_ifs with e
    · subst e; linarith
    · rcases lt_or_ge i m with k | k
      · have a := pow_le_pow_right₀ t1 (show i + 1 ≤ j by omega)
        have b := mul_le_mul_of_nonneg_left a (abs_nonneg (c i))
        have d := mul_le_mul_of_nonneg_right (neg_abs_le (c i)) (pow_pos t0 (i + 1)).le
        have e' : c i * t ^ i * t = c i * t ^ (i + 1) := by ring
        rw [e']; linarith
      · have := mul_nonneg (mul_nonneg (hi i k) (pow_pos t0 i).le) t0.le; linarith
  have key := Finset.sum_le_sum term
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hj), ← hS] at key
  have e : c j * t ^ j * t - S * t ^ j = t ^ j := by
    have : c j * t ^ j * t = (c j * t) * t ^ j := by ring
    rw [this, t2]; ring
  rw [e] at key
  exact pos_of_mul_pos_left ((pow_pos t0 j).trans_le key) t0.le

theorem getD_take {r : List ℤ} {k i : ℕ} (hi : i < r.length) (hk : i < k) : r.getD i 0 ∈ r.take k := by
  rw [List.getD_eq_getElem _ _ hi]
  have h : i < (r.take k).length := by rw [List.length_take]; omega
  have := List.getElem_mem h
  rwa [List.getElem_take] at this

theorem getD_drop {r : List ℤ} {k i : ℕ} (hi : i < r.length) (hk : k ≤ i) : r.getD i 0 ∈ r.drop k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [List.getD_eq_getElem _ _ hi]
  have h : j < (r.drop k).length := by rw [List.length_drop]; omega
  have := List.getElem_mem h
  rwa [List.getElem_drop] at this

/-- **The rule of Descartes for a row with the change `- → +`**: there is a positive number `z` at which the row is 0; the row is negative on `(0, z)` and positive after `z`. -/
theorem descartes_up {r : List ℤ} (h : MinusPlus r) : ∃ z, 0 < z ∧ Zero r z := by
  obtain ⟨⟨k, -, h1, h2⟩, ⟨a, ha, a0⟩, b, hb, b0⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  rw [← List.getD_eq_getElem _ 0 hi] at a0
  rw [← List.getD_eq_getElem _ 0 hj] at b0
  have lo : ∀ i < k, r.getD i 0 ≤ 0 := fun i hk => by
    rcases lt_or_ge i r.length with l | l
    · exact h1 _ (getD_take l hk)
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none l]
  have hi' : ∀ i, k ≤ i → 0 ≤ r.getD i 0 := fun i hk => by
    rcases lt_or_ge i r.length with l | l
    · exact h2 _ (getD_drop l hk)
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none l]
  have ik : i < k := by by_contra c; exact absurd a0 (not_lt.2 (hi' i (not_lt.1 c)))
  have jk : k ≤ j := by by_contra c; exact absurd b0 (not_lt.2 (lo j (not_le.1 c)))
  obtain ⟨s, s0, s1, s2⟩ := neg_somewhere (c := fun i => ((r.getD i 0 : ℤ) : ℝ)) hi ik (by exact_mod_cast a0) (fun i h => by exact_mod_cast lo i h)
  obtain ⟨t, t1, t2⟩ := pos_somewhere (c := fun i => ((r.getD i 0 : ℤ) : ℝ)) hj jk (by exact_mod_cast b0) (fun i h => by exact_mod_cast hi' i h)
  rw [← evZ_sum] at s2 t2
  have st : s < t := lt_of_le_of_ne (s1.trans t1) fun e => by rw [e] at s2; exact lt_asymm s2 t2
  have U : Up k r := ⟨⟨i, hi, ik, a0⟩, lo, fun i _ h => hi' i h⟩
  obtain ⟨z, z1, -, z2⟩ := U.zero s0 st s2 t2
  exact ⟨z, s0.trans z1, z2⟩

/-- **The rule of Descartes for a row with the change `+ → -`**: the row is positive on `(0, z)`, 0 at `z` and negative after `z`. -/
theorem descartes_down {r : List ℤ} (h : PlusMinus r) :
    ∃ z, 0 < z ∧ evZ r z = 0 ∧ (∀ t, 0 < t → t < z → 0 < evZ r t) ∧ ∀ t, z < t → evZ r t < 0 := by
  obtain ⟨⟨k, k0, h1, h2⟩, ⟨a, ha, a0⟩, b, hb, b0⟩ := h
  have h' : MinusPlus (r.map fun a => -a) := by
    refine ⟨⟨k, by simpa using k0, ?_, ?_⟩, ⟨-a, List.mem_map.2 ⟨a, ha, rfl⟩, by omega⟩, ⟨-b, List.mem_map.2 ⟨b, hb, rfl⟩, by omega⟩⟩
    · rw [← List.map_take]; intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := h1 y hy; omega
    · rw [← List.map_drop]; intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := h2 y hy; omega
  obtain ⟨z, z0, e, l, g⟩ := descartes_up h'
  refine ⟨z, z0, by rw [row_neg] at e; linarith, fun t t0 tz => ?_, fun t tz => ?_⟩
  · have := l t t0 tz; rw [row_neg] at this; linarith
  · have := g t tz; rw [row_neg] at this; linarith

/-! ## 2. The zeros of adjacent rows -/

/-- `z i` is the only positive zero of the row `i` of the list `L`, for each row from `a` to `b` -/
def RowZeros (L : List (List ℤ)) (a b : ℕ) (z : ℕ → ℝ) : Prop := ∀ i, a ≤ i → i ≤ b → 0 < z i ∧ ∀ t, 0 < t → (evZ (L.getD i []) t = 0 ↔ t = z i)

theorem chain_lt {z : ℕ → ℝ} {a b : ℕ} (h : ∀ i, a ≤ i → i < b → z i < z (i + 1)) : StrictMonoOn z (Set.Icc a b) := by
  rintro i ⟨ai, -⟩ j ⟨-, jb⟩ hij
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction k with
  | zero => exact h i ai (by omega)
  | succ k ih => exact (ih (by omega) (by omega)).trans (h (i + k + 1) (by omega) (by omega))

/-- **A block with the change `- → +`**: the zeros of two adjacent rows lie on different sides of their separator, and the zeros increase strictly. -/
theorem block_up {L : List (List ℤ)} {a b : ℕ} {S : List ℚ} (hab : a + S.length = b) (h : ∀ i, a ≤ i → i ≤ b → MinusPlus (L.getD i [])) (hS : Sep L a S) (S0 : ∀ j < S.length, 0 < S.getD j 0) :
    ∃ z, RowZeros L a b z ∧ (∀ j < S.length, z (a + j) < ((S.getD j 0 : ℚ) : ℝ) ∧ ((S.getD j 0 : ℚ) : ℝ) < z (a + j + 1)) ∧ StrictMonoOn z (Set.Icc a b) := by
  have ex : ∀ i, ∃ z, a ≤ i → i ≤ b → 0 < z ∧ Zero (L.getD i []) z := fun i => by
    by_cases c : a ≤ i ∧ i ≤ b
    · obtain ⟨z, hz⟩ := descartes_up (h i c.1 c.2); exact ⟨z, fun _ _ => hz⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ c⟩
  choose z hz using ex
  have sep : ∀ j < S.length, z (a + j) < ((S.getD j 0 : ℚ) : ℝ) ∧ ((S.getD j 0 : ℚ) : ℝ) < z (a + j + 1) := fun j hj => by
    obtain ⟨s1, s2⟩ := hS j hj
    have s0 : (0 : ℝ) < ((S.getD j 0 : ℚ) : ℝ) := by exact_mod_cast S0 j hj
    obtain ⟨-, e, l, -⟩ := hz (a + j) (by omega) (by omega)
    obtain ⟨-, e', -, g'⟩ := hz (a + j + 1) (by omega) (by omega)
    constructor
    · by_contra c
      rcases (not_lt.1 c).eq_or_lt with c | c
      · rw [c, e] at s1; exact lt_irrefl _ s1
      · exact lt_asymm s1 (l _ s0 c)
    · by_contra c
      rcases (not_lt.1 c).eq_or_lt with c | c
      · rw [← c, e'] at s2; exact lt_irrefl _ s2
      · exact lt_asymm s2 (g' _ c)
  refine ⟨z, fun i h1 h2 => ?_, sep, chain_lt fun i h1 h2 => ?_⟩
  · obtain ⟨z0, e, l, g⟩ := hz i h1 h2
    refine ⟨z0, fun t t0 => ⟨fun ht => ?_, fun ht => by rw [ht, e]⟩⟩
    rcases lt_trichotomy t (z i) with c | c | c
    · exact absurd ht (l t t0 c).ne
    · exact c
    · exact absurd ht (g t c).ne'
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    have := sep j (by omega)
    exact this.1.trans this.2

/-- **A block with the change `+ → -`**: the zeros of two adjacent rows lie on different sides of their separator, and the zeros decrease strictly. -/
theorem block_down {L : List (List ℤ)} {a b : ℕ} {S : List ℚ} (hab : a + S.length = b) (h : ∀ i, a ≤ i → i ≤ b → PlusMinus (L.getD i [])) (hS : Sep L a S) (S0 : ∀ j < S.length, 0 < S.getD j 0) :
    ∃ z, RowZeros L a b z ∧ (∀ j < S.length, z (a + j + 1) < ((S.getD j 0 : ℚ) : ℝ) ∧ ((S.getD j 0 : ℚ) : ℝ) < z (a + j)) ∧ StrictAntiOn z (Set.Icc a b) := by
  have ex : ∀ i, ∃ z, a ≤ i → i ≤ b → 0 < z ∧ evZ (L.getD i []) z = 0 ∧ (∀ t, 0 < t → t < z → 0 < evZ (L.getD i []) t) ∧ ∀ t, z < t → evZ (L.getD i []) t < 0 := fun i => by
    by_cases c : a ≤ i ∧ i ≤ b
    · obtain ⟨z, hz⟩ := descartes_down (h i c.1 c.2); exact ⟨z, fun _ _ => hz⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ c⟩
  choose z hz using ex
  have sep : ∀ j < S.length, z (a + j + 1) < ((S.getD j 0 : ℚ) : ℝ) ∧ ((S.getD j 0 : ℚ) : ℝ) < z (a + j) := fun j hj => by
    obtain ⟨s1, s2⟩ := hS j hj
    have s0 : (0 : ℝ) < ((S.getD j 0 : ℚ) : ℝ) := by exact_mod_cast S0 j hj
    obtain ⟨-, e, -, g⟩ := hz (a + j) (by omega) (by omega)
    obtain ⟨-, e', l', -⟩ := hz (a + j + 1) (by omega) (by omega)
    constructor
    · by_contra c
      rcases (not_lt.1 c).eq_or_lt with c | c
      · rw [c, e'] at s2; exact lt_irrefl _ s2
      · exact lt_asymm s2 (l' _ s0 c)
    · by_contra c
      rcases (not_lt.1 c).eq_or_lt with c | c
      · rw [← c, e] at s1; exact lt_irrefl _ s1
      · exact lt_asymm s1 (g _ c)
  refine ⟨z, fun i h1 h2 => ?_, sep, fun i hi j hj hij => ?_⟩
  · obtain ⟨z0, e, l, g⟩ := hz i h1 h2
    refine ⟨z0, fun t t0 => ⟨fun ht => ?_, fun ht => by rw [ht, e]⟩⟩
    rcases lt_trichotomy t (z i) with c | c | c
    · exact absurd ht (l t t0 c).ne'
    · exact c
    · exact absurd ht (g t c).ne
  · have := chain_lt (z := fun i => -z i) (a := a) (b := b) (fun i h1 h2 => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      have := sep j (by omega)
      exact neg_lt_neg (this.1.trans this.2)) hi hj hij
    exact neg_lt_neg_iff.1 this

/-- **The zeros of the rows of the four printed lists.** (A1): the row 6 has exactly one positive zero. (A2): each of the rows 5 to 11 has exactly one positive zero `z i`; the separators `1/8, …, 2` lie between the zeros of adjacent rows, and the zeros increase strictly.
(A3): the same for the rows 2 to 10 with the separators `3, …, 11/9`; the zeros decrease strictly. (A4): the same for the rows 0 to 15 with the separators `5/7, …, 2`; the zeros increase strictly. -/
theorem printed_zeros :
    (∃! t : ℝ, 0 < t ∧ evZ (N5.getD 6 []) t = 0) ∧
    (∃ z, RowZeros N6 5 11 z ∧ (∀ j < 6, z (5 + j) < (([1 / 8, 1 / 4, 1 / 3, 1 / 2, 1, 2].getD j 0 : ℚ) : ℝ) ∧ (([1 / 8, 1 / 4, 1 / 3, 1 / 2, 1, 2].getD j 0 : ℚ) : ℝ) < z (5 + j + 1)) ∧
      StrictMonoOn z (Set.Icc 5 11)) ∧
    (∃ z, RowZeros M5 2 10 z ∧ (∀ j < 8, z (2 + j + 1) < (([3, 2, 7 / 4, 3 / 2, 7 / 5, 4 / 3, 5 / 4, 11 / 9].getD j 0 : ℚ) : ℝ) ∧ (([3, 2, 7 / 4, 3 / 2, 7 / 5, 4 / 3, 5 / 4, 11 / 9].getD j 0 : ℚ) : ℝ) < z (2 + j)) ∧
      StrictAntiOn z (Set.Icc 2 10)) ∧
    ∃ z, RowZeros M6 0 15 z ∧
      (∀ j < 15, z (0 + j) < (([5 / 7, 3 / 4, 4 / 5, 6 / 7, 1, 10 / 9, 6 / 5, 4 / 3, 7 / 5, 3 / 2, 5 / 3, 7 / 4, 9 / 5, 15 / 8, 2].getD j 0 : ℚ) : ℝ) ∧
        (([5 / 7, 3 / 4, 4 / 5, 6 / 7, 1, 10 / 9, 6 / 5, 4 / 3, 7 / 5, 3 / 2, 5 / 3, 7 / 4, 9 / 5, 15 / 8, 2].getD j 0 : ℚ) : ℝ) < z (0 + j + 1)) ∧
      StrictMonoOn z (Set.Icc 0 15) := by
  obtain ⟨⟨-, -, a1, -⟩, ⟨-, -, a2, -, s2⟩, ⟨-, -, a3, s3⟩, -, a4, s4⟩ := table
  refine ⟨?_, block_up (b := 11) rfl (fun i h1 h2 => a2 i (by omega) h1) s2 (by decide +kernel), block_down (b := 10) rfl (fun i h1 h2 => a3 i (by omega) h1) s3 (by decide +kernel),
    block_up (b := 15) rfl (fun i _ h2 => a4 i (by omega)) s4 (by decide +kernel)⟩
  obtain ⟨z, z0, e, l, g⟩ := descartes_up a1
  refine ⟨z, ⟨z0, e⟩, fun t ⟨t0, ht⟩ => ?_⟩
  rcases lt_trichotomy t z with c | c | c
  · exact absurd ht (l t t0 c).ne
  · exact c
  · exact absurd ht (g t c).ne'

/-! ## 3. The equal signs -/

/-- **At a fixed `ω > 0` with a common positive zero `D₂` in `D`, the polynomials `Φ` and `Ψ` have the same sign at each `D > 0`**: both are positive for `D < D₂`, both are 0 at `D₂`, both are negative for `D > D₂`. -/
theorem identical_signs {w D2 : ℝ} (hw : 0 < w) (hD2 : 0 < D2) (a2 : F5 w D2 = 0) (b2 : F6 w D2 = 0) :
    (∀ D, 0 < D → SignType.sign (F5 w D) = SignType.sign (F6 w D)) ∧
    (∀ D, 0 < D → D < D2 → 0 < F5 w D ∧ 0 < F6 w D) ∧ ∀ D, D2 < D → F5 w D < 0 ∧ F6 w D < 0 := by
  have lo : ∀ D, 0 < D → D < D2 → 0 < F5 w D ∧ 0 < F6 w D := fun D hD h =>
    ⟨(propS.sep (fallsN5 hw) (pos_row (by decide) (by decide) hw) hD2 a2 hD).1 h, (propS.sep (fallsN6 hw) (pos_row (by decide) (by decide) hw) hD2 b2 hD).1 h⟩
  have hi : ∀ D, D2 < D → F5 w D < 0 ∧ F6 w D < 0 := fun D h =>
    ⟨(propS.sep (fallsN5 hw) (pos_row (by decide) (by decide) hw) hD2 a2 (hD2.trans h)).2 h, (propS.sep (fallsN6 hw) (pos_row (by decide) (by decide) hw) hD2 b2 (hD2.trans h)).2 h⟩
  refine ⟨fun D hD => ?_, lo, hi⟩
  rcases lt_trichotomy D D2 with h | h | h
  · rw [sign_pos (lo D hD h).1, sign_pos (lo D hD h).2]
  · rw [h, a2, b2]
  · rw [sign_neg (hi D h).1, sign_neg (hi D h).2]

end CountingPolytopes.HubZeros

#print axioms CountingPolytopes.HubZeros.descartes_up
#print axioms CountingPolytopes.HubZeros.descartes_down
#print axioms CountingPolytopes.HubZeros.printed_zeros
#print axioms CountingPolytopes.HubZeros.identical_signs
