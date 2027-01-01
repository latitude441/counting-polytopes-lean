/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.ShortProofs.UniqueState
public import Library.Hub.Forms

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Appendix A of "Projective uniqueness and the number of convex polytopes": the other fixed forms, the lists (A1) to (A4), and property (S)

=== HAND PROOF
Forms. The library vectors have the printed coordinates; the only changes are `D + D = 2D` and the order of factors.
Lists. The library lists are the printed lists. The identities of display (8.14) are identities of polynomials, checked by expansion.
Property (S). By the block theorems of `UniqueState` each list `l` of row values has this property: a row value `≤ 0` forces every later one to be `< 0`. If the first value is positive, let `m ≥ 1` be the number
of the values before the first one that is `≤ 0`: the first `m` values are positive and all later ones are nonpositive. If the first value of the list (A4) is `≤ 0`, then all later ones are negative, and so
the polynomial is negative for each `ω > 0`.

=== FIDELITY
(1) Printed text (Appendix A): "We write y_{i,α}, y_{i,0}, y_{i,1} and y'_{i,0}, y'_{i,1} for the coordinates α, p_0, p_1 and q_0, q_1 of y_i, and P_0, P_1, P'_0, P'_1 for the last four coordinates of P. Let
τ = y'_{11,0} - y_{11,α}, δ = (H+2D) y_{11,α} - (H+D) y_{11,0} - D y_{11,1}, μ = (H+D) y'_{8,0} + D y'_{8,1}, λ = (P_1 + P'_1) y'_{8,1}. Then Z = (1; -1, -(1+s); 1+s, H(1+s)+Ds), Z' = (D²+1; -(D²+1), -(D²+H); D²+H,
HD²+HT-D), f_5 = (y'_{11,1}; 0, 0; -y'_{11,1}, y'_{11,0} - y_{11,α}), f_6 = (y'_{11,0} - y'_{11,1}; 0, 0; y'_{11,1} - y_{11,α}, y_{11,α} - y'_{11,0}), f_7 = (H+2D; 0, 0; -(H+D), -D),
X = ((H+2D)τ+δ; -(H+D)τ, -Dτ; -δ, 0), O = ((H+2D)λ; -P_0 μ, -P_1 μ; P_0 μ - (H+D)λ, P_1 μ - Dλ), E_3 = (χ_J(Z_4) - χ_J(Z_3)) E_2 + E_2(Z_4) (χ_J(Z_3) α - χ_J), Q = P(y_5)(G_1 - α) - (G_1 - α)(y_5) P."
Lean: `printed_other_forms`. The library names are `fm2 = Z`, `fm3 = Z'`, `fm8 = f₅`, `fm9 = f₆`, `fm10 = f₇`, `fm14 = X`, `fm18 = O`, `fm17 = E₃`, `fm20 = Q`, `fm19 = P`, `fm16 = E₂`, `fm11 = G₁`, `fm4 = α`,
`pt7 = y₅`, `pt10 = y₈`, `pt13 = y₁₁`, `chi = χ_J`, `z3 = Z₃`, `z4 = Z₄`; the coordinates `0, …, 4` are `α, p₀, p₁, q₀, q₁`. That these vectors are the rows of a realization is `HubSteps.normal_form` (another module).
(2) Printed text (Appendix A): the lists (A1) "The polynomial Φ(ω,D)", (A2) "The polynomial Ψ(ω,D)", (A3) "The polynomial Φ(ω,c(2ω+1))", (A4) "The polynomial -Ψ(ω,c(2ω+1))". Lean: `list_A1` to `list_A4` (copied by a
script from the source of the paper), and `rays`. The function `evL l t` is `∑ l_i t^i`, and `evZ` is the same for integers.
(3) Printed text (proof of Lemma 8.3): "write e_i = a_i s - b_i for i = 1, 2. Then a_1 = D⁴(T²+H+1) > 0. Expansion of (8.13) gives, with Φ, Ψ of lists (A1) and (A2), a_2 b_1 - a_1 b_2 = D² Φ(ω,D),
c_2 b_1² - c_1 a_1 b_1 - c_0 a_1² = D³ Θ Ψ(ω,D)." Lean: `expansion`, with `ω = H - 1`, `T = H + D`.
(4) Printed text (proof of Lemma 8.3): "Say p(t) has property (S) if its coefficients in ascending order are first positive (m ≥ 1 terms) and then nonpositive." and "Hence a nonpositive row forces every
subsequent row to be negative. This gives (S) in all four lists except when the first coefficient of -Ψ on a ray is nonpositive, in which case -Ψ < 0 throughout that ray." Lean: `PropS`, `property_S`.
Reader verdicts:
- `CountingPolytopes.HubAppendix.printed_other_forms`: SAME, Appendix A, Z, Z', f_5 to f_7, X, O, E_3, Q: Z, Z', f_5, f_6, f_7, X, O, E_3, Q and chi_J as printed; tau, delta, mu, lambda as printed; the objects y_5, y_8, G_1, E_2, P that they use equal the printed data.
- `CountingPolytopes.HubAppendix.list_A1`: SAME, Appendix A, list (A1): 9 rows, equal entry by entry. It is true by definition; the meaning of the list is in `rays`.
- `CountingPolytopes.HubAppendix.list_A2`: SAME, Appendix A, list (A2): 14 rows, equal entry by entry. It is true by definition; the meaning of the list is in `rays`.
- `CountingPolytopes.HubAppendix.list_A3`: SAME, Appendix A, list (A3): 11 rows, equal entry by entry. It is true by definition; the meaning of the list is in `rays`.
- `CountingPolytopes.HubAppendix.list_A4`: SAME, Appendix A, list (A4): 16 rows, equal entry by entry. It is true by definition; the meaning of the list is in `rays`.
- `CountingPolytopes.HubAppendix.rays`: SAME, Appendix A, what the lists (A1) to (A4) are: What the rows of (A1) to (A4) are, with the substitution D = c(2 omega + 1) and the minus sign of (A4).
- `CountingPolytopes.HubAppendix.expansion`: SAME, Section 8.4, proof of Lemma 8.3, the two expansions: Both expansions, a_1 and the shape of e_3; e_1, e_2, c_0, c_1, c_2 equal the printed polynomials. "a_1 > 0" is not stated; `OneSolutionText.equivalent_system` states it.
- `CountingPolytopes.HubAppendix.property_S`: SAME, Section 8.4, proof of Lemma 8.3, property (S): Property (S) for the four lists for all omega > 0 and c > 0, with the printed exception (first coefficient of -Psi nonpositive, then -Psi < 0 on the ray). The table of separators is not in it.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/

open Module PT4 PT4.HubN Short.Hub

namespace CountingPolytopes.HubAppendix

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The nine forms of Appendix A that are given by formulas in other vectors. -/
theorem printed_other_forms (H D s T τ δ μ lam : ℝ) (hT : T = H + D) (hτ : τ = pt13 H D s 3 - pt13 H D s 0)
    (hδ : δ = (H + 2 * D) * pt13 H D s 0 - (H + D) * pt13 H D s 1 - D * pt13 H D s 2) (hμ : μ = (H + D) * pt10 H D s 3 + D * pt10 H D s 4)
    (hl : lam = (fm19 H D s 2 + fm19 H D s 4) * pt10 H D s 4) :
    fm2 H D s = ![1, -1, -(1 + s), 1 + s, H * (1 + s) + D * s] ∧
    fm3 H D s = ![D ^ 2 + 1, -(D ^ 2 + 1), -(D ^ 2 + H), D ^ 2 + H, H * D ^ 2 + H * T - D] ∧
    fm8 H D s = ![pt13 H D s 4, 0, 0, -pt13 H D s 4, pt13 H D s 3 - pt13 H D s 0] ∧
    fm9 H D s = ![pt13 H D s 3 - pt13 H D s 4, 0, 0, pt13 H D s 4 - pt13 H D s 0, pt13 H D s 0 - pt13 H D s 3] ∧
    fm10 H D = ![H + 2 * D, 0, 0, -(H + D), -D] ∧
    fm14 H D s = ![(H + 2 * D) * τ + δ, -(H + D) * τ, -D * τ, -δ, 0] ∧
    fm18 H D s = ![(H + 2 * D) * lam, -(fm19 H D s 1) * μ, -(fm19 H D s 2) * μ, fm19 H D s 1 * μ - (H + D) * lam, fm19 H D s 2 * μ - D * lam] ∧
    chi H D s = ![0, 1, H - D ^ 2 * s, -(1 + s), -H * (1 + s) - D * s] ∧
    (∀ i, fm17 H D s i = (chi H D s ⬝ᵥ PZ T D 4 - chi H D s ⬝ᵥ PZ T D 3) * fm16 H D s i + (fm16 H D s ⬝ᵥ PZ T D 4) * ((chi H D s ⬝ᵥ PZ T D 3) * fm4 i - chi H D s i)) ∧
    ∀ i, fm20 H D s i = (fm19 H D s ⬝ᵥ pt7 H D s) * (fm11 H D s i - fm4 i) - (fm11 H D s ⬝ᵥ pt7 H D s - fm4 ⬝ᵥ pt7 H D s) * fm19 H D s i := by
  subst hT hτ hδ hμ hl
  have v5 : ∀ {a b c d e a' b' c' d' e' : ℝ}, a = a' → b = b' → c = c' → d = d' → e = e' → (![a, b, c, d, e] : E5) = ![a', b', c', d', e'] := by
    rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl; rfl
  have hz : z3 H D = PZ (H + D) D 3 := by
    rw [z3]; simp only [PZ, sg]; exact v5 (by ring) (by ring) (by ring) (by ring) (by ring)
  refine ⟨rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_, fun i => ?_, fun i => ?_⟩
  · rw [fm3]
  · rw [fm10]; exact v5 (by ring) rfl rfl rfl rfl
  · rw [fm14, d14, t14]; exact v5 (by ring) (by ring) (by ring) (by ring) rfl
  · rw [fm18, m18, t18]; exact v5 (by ring) (by ring) (by ring) (by ring) (by ring)
  · rw [chi]; exact v5 rfl rfl rfl rfl (by ring)
  · rw [fm17, nn, z4, hz]; ring
  · have : cc H D s ⬝ᵥ pt7 H D s = fm11 H D s ⬝ᵥ pt7 H D s - fm4 ⬝ᵥ pt7 H D s := by
      rw [cc_dot, fm4]; simp [dotProduct, Fin.sum_univ_five]
    rw [fm20, this, cc]; ring

/-- The list (A1). -/
theorem list_A1 : N5 = [
    [1, 8, 28, 56, 70, 56, 28, 8, 1],
    [1, 12, 51, 110, 135, 96, 37, 6],
    [0, 12, 65, 148, 178, 118, 42, 8, 1],
    [0, 12, 69, 156, 181, 112, 37, 6],
    [0, 6, 34, 88, 102, 56, 13],
    [0, 2, 7, 24, 30, 12],
    [0, 0, -5, 0, 3],
    [0, 0, -3, -2],
    [0, 0, -1]] := rfl
/-- The list (A2). -/
theorem list_A2 : N6 = [
    [2, 23, 121, 385, 825, 1254, 1386, 1122, 660, 275, 77, 13, 1],
    [7, 90, 509, 1687, 3663, 5496, 5838, 4410, 2337, 838, 189, 23, 1],
    [21, 270, 1523, 4985, 10541, 15142, 15092, 10444, 4925, 1516, 281, 27, 1],
    [35, 519, 3096, 10230, 21156, 28948, 26793, 16762, 6940, 1821, 283, 24, 1],
    [31, 666, 4470, 15211, 30854, 39968, 33950, 18910, 6764, 1493, 191, 12],
    [-17, 475, 4530, 16609, 33238, 40399, 30942, 14956, 4448, 764, 62],
    [-100, -61, 2943, 13103, 26236, 29540, 19824, 7918, 1777, 181],
    [-167, -589, 811, 7201, 14877, 15207, 8510, 2539, 328],
    [-159, -714, -437, 2579, 5881, 5261, 2225, 379],
    [-97, -485, -594, 484, 1527, 1109, 272],
    [-38, -213, -320, -22, 226, 107],
    [-9, -61, -103, -35, 11],
    [-1, -11, -20, -7],
    [0, -1, -2]] := rfl
/-- The list (A3). -/
theorem list_A3 : M5 = [
    [1, 1],
    [8, 14, 12, 12, 6, 2],
    [28, 75, 113, 141, 82, 27, -5, -3, -1],
    [56, 212, 456, 714, 504, 174, -60, -44, -16],
    [70, 355, 1030, 2041, 1814, 710, -297, -280, -112],
    [56, 366, 1422, 3622, 4168, 1992, -764, -1008, -448],
    [28, 229, 1226, 4129, 6269, 3864, -1020, -2240, -1120],
    [8, 80, 648, 3020, 6120, 5024, -480, -3136, -1792],
    [1, 12, 201, 1376, 3736, 4128, 400, -2688, -1792],
    [0, 0, 36, 368, 1312, 1920, 576, -1280, -1024],
    [0, 0, 4, 48, 208, 384, 192, -256, -256]] := rfl
/-- The list (A4). -/
theorem list_A4 : M6 = [
    [-2, -7, -21, -35, -31, 17, 100, 167, 159, 97, 38, 9, 1],
    [-23, -104, -354, -729, -914, -305, 1261, 2927, 3258, 2231, 973, 259, 35, 1],
    [-121, -689, -2687, -6630, -10542, -8600, 3789, 21463, 29669, 23292, 11420, 3425, 548, 28],
    [-385, -2705, -12157, -35314, -67947, -79549, -28759, 77681, 155613, 145232, 81242, 27601, 5151, 364],
    [-825, -7037, -36573, -123840, -281630, -417168, -326292, 74625, 499751, 596769, 389974, 151459, 32728, 2912],
    [-1254, -12822, -77246, -303412, -805560, -1436995, -1567592, -613385, 892179, 1669741, 1328645, 598554, 149512, 16016],
    [-1386, -16830, -117824, -536193, -1652462, -3470772, -4733152, -3470892, 153391, 3109126, 3281852, 1755556, 508640, 64064],
    [-1122, -16086, -131380, -694144, -2480446, -6073056, -9921838, -9856931, -3922971, 3282864, 5864580, 3876840, 1314192, 192192],
    [-660, -11157, -107069, -660612, -2745484, -7814136, -15013401, -18466802, -12265536, -162624, 7325568, 6461664, 2601984, 439296],
    [-275, -5512, -62992, -458949, -2235333, -7414380, -16633929, -24443788, -21461616, -7273120, 5677216, 8053056, 3948032, 768768],
    [-77, -1865, -26045, -228585, -1322791, -5150230, -13484216, -23309800, -25157280, -13842368, 1253504, 7323008, 4550656, 1025024],
    [-13, -401, -7215, -79094, -556380, -2573644, -7892268, -15949392, -20521760, -14906112, -2799488, 4619776, 3907840, 1025024],
    [-1, -47, -1233, -18109, -160680, -898032, -3244432, -7648864, -11559168, -10338560, -3806720, 1806080, 2414592, 745472],
    [0, -2, -112, -2558, -30288, -208416, -891376, -2447168, -4304384, -4590336, -2367232, 295424, 1009664, 372736],
    [0, 0, -4, -204, -3440, -29408, -148480, -471936, -957696, -1194496, -779264, -52224, 253952, 114688],
    [0, 0, 0, -8, -192, -1984, -11584, -41984, -97024, -139264, -109568, -22528, 28672, 16384]] := rfl

/-- (A1) and (A2) are read with `D` outside and `ω` inside; (A3) and (A4) are the polynomials `Φ` and `-Ψ` on the ray `D = c (2ω + 1)`. -/
theorem rays (w D c : ℝ) : F5 w D = evL (N5.map fun r => evZ r w) D ∧ F6 w D = evL (N6.map fun r => evZ r w) D ∧
    F5 w (c * (2 * w + 1)) = evL (M5.map fun r => evZ r c) w ∧ -F6 w (c * (2 * w + 1)) = evL (M6.map fun r => evZ r c) w :=
  ⟨rfl, rfl, phi_ray w c, psi_ray w c⟩

/-- **The two expansions of the proof of Lemma 8.3.** -/
theorem expansion (H D T a1 b1 a2 b2 : ℝ) (hT : T = H + D) (h1 : ∀ s, E1 H D s = a1 * s - b1) (h2 : ∀ s, E2 H D s = a2 * s - b2) :
    a1 = D ^ 4 * (T ^ 2 + H + 1) ∧ a2 * b1 - a1 * b2 = D ^ 2 * F5 (H - 1) D ∧ (∀ s, E3 H D s = c2 H D * s ^ 2 - c1 H D * s - c0 H D) ∧
      c2 H D * b1 ^ 2 - c1 H D * a1 * b1 - c0 H D * a1 ^ 2 = D ^ 3 * (H * T ^ 2 - 2 * H * D - D ^ 2) * F6 (H - 1) D := by
  subst hT
  have e1 : b1 = -E1 H D 0 := by rw [h1]; ring
  have e2 : a1 = E1 H D 1 - E1 H D 0 := by rw [h1, h1]; ring
  have e3 : b2 = -E2 H D 0 := by rw [h2]; ring
  have e4 : a2 = E2 H D 1 - E2 H D 0 := by rw [h2, h2]; ring
  clear h1 h2
  subst e1 e2 e3 e4
  refine ⟨by unfold E1; ring, ?_, fun s => by rw [E3], ?_⟩
  · simp only [F5, N5, List.map_cons, List.map_nil, evL, evZ, E1, E2]; push_cast; ring
  · simp only [F6, N6, List.map_cons, List.map_nil, evL, evZ, E1, c0, c1, c2]; push_cast; ring

/-- **Property (S)**: the coefficients in ascending order are first positive (`m ≥ 1` terms) and then nonpositive. -/
def PropS (l : List ℝ) : Prop := ∃ m, 1 ≤ m ∧ m ≤ l.length ∧ (∀ i < m, 0 < l.getD i 0) ∧ ∀ i, m ≤ i → l.getD i 0 ≤ 0

theorem getD_nonpos {l : List ℝ} (h : ∀ y ∈ l, y < 0) (i : ℕ) : l.getD i 0 ≤ 0 := by
  rcases lt_or_ge i l.length with k | k
  · rw [List.getD_eq_getElem _ _ k]; exact (h _ (List.getElem_mem k)).le
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none k]

theorem falls_S : ∀ (l : List ℝ) {a : ℝ}, Falls (a :: l) → 0 < a → PropS (a :: l)
  | [], a, _, ha => ⟨1, le_refl _, by simp, fun i hi => by obtain rfl : i = 0 := by omega
                                                           simpa using ha, fun i hi => by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp⟩
  | b :: l, a, h, ha => by
    have h' : Falls (b :: l) := (List.pairwise_cons.1 h).2
    rcases le_or_gt b 0 with hb | hb
    · refine ⟨1, le_refl _, by simp, fun i hi => by obtain rfl : i = 0 := by omega
                                                    simpa using ha, fun i hi => ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [List.getD_cons_succ]
      cases j with
      | zero => simpa using hb
      | succ j => rw [List.getD_cons_succ]; exact getD_nonpos (fun y hy => (List.pairwise_cons.1 h').1 y hy hb) j
    · obtain ⟨m, m1, m0, m2, m3⟩ := falls_S l h' hb
      refine ⟨m + 1, by omega, by simpa using m0, fun i hi => ?_, fun i hi => ?_⟩
      · cases i with
        | zero => simpa using ha
        | succ i => rw [List.getD_cons_succ]; exact m2 i (by omega)
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [List.getD_cons_succ]; exact m3 j (by omega)

theorem evL_nonpos {l : List ℝ} (h : ∀ y ∈ l, y < 0) {t : ℝ} (ht : 0 < t) : evL l t ≤ 0 := by
  induction l with
  | nil => exact le_refl _
  | cons a l ih =>
    have h1 := mul_nonpos_of_nonneg_of_nonpos ht.le (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
    have h2 := h a List.mem_cons_self
    show a + t * evL l t ≤ 0
    linarith

theorem evL_neg {a b : ℝ} {l : List ℝ} (ha : a ≤ 0) (hb : b < 0) (h : ∀ y ∈ l, y < 0) {t : ℝ} (ht : 0 < t) : evL (a :: b :: l) t < 0 := by
  have h1 := mul_nonpos_of_nonneg_of_nonpos ht.le (evL_nonpos h ht)
  have h2 := mul_neg_of_pos_of_neg ht (by linarith : b + t * evL l t < 0)
  show a + t * (b + t * evL l t) < 0
  linarith

/-- **Property (S) for the four lists**, and the rule for the subsequent rows. -/
theorem property_S {w c : ℝ} (hw : 0 < w) (hc : 0 < c) :
    ((N5.map fun r => evZ r w).Pairwise (fun x y => x ≤ 0 → y < 0) ∧ (N6.map fun r => evZ r w).Pairwise (fun x y => x ≤ 0 → y < 0) ∧
      (M5.map fun r => evZ r c).Pairwise (fun x y => x ≤ 0 → y < 0) ∧ (M6.map fun r => evZ r c).Pairwise (fun x y => x ≤ 0 → y < 0)) ∧
    PropS (N5.map fun r => evZ r w) ∧ PropS (N6.map fun r => evZ r w) ∧ PropS (M5.map fun r => evZ r c) ∧
    (0 < evZ (M6.headD []) c → PropS (M6.map fun r => evZ r c)) ∧ (evZ (M6.headD []) c ≤ 0 → ∀ v, 0 < v → -F6 v (c * (2 * v + 1)) < 0) := by
  refine ⟨⟨fallsN5 hw, fallsN6 hw, fallsM5 hc, fallsM6 hc⟩, falls_S _ (fallsN5 hw) (pos_row (by decide) (by decide) hw), falls_S _ (fallsN6 hw) (pos_row (by decide) (by decide) hw),
    falls_S _ (fallsM5 hc) (pos_row (by decide) (by decide) hc), fun h => falls_S _ (fallsM6 hc) h, fun h v hv => ?_⟩
  rw [psi_ray]
  obtain ⟨F1, -⟩ := List.pairwise_cons.1 (show Falls (evZ (M6.headD []) c :: (M6.tail).map fun r => evZ r c) from fallsM6 hc)
  exact evL_neg (l := ((M6.tail).tail).map fun r => evZ r c) h (F1 _ List.mem_cons_self h) (fun y hy => F1 y (List.mem_cons_of_mem _ hy) h) hv

end CountingPolytopes.HubAppendix

#print axioms CountingPolytopes.HubAppendix.printed_other_forms
#print axioms CountingPolytopes.HubAppendix.list_A1
#print axioms CountingPolytopes.HubAppendix.list_A2
#print axioms CountingPolytopes.HubAppendix.list_A3
#print axioms CountingPolytopes.HubAppendix.list_A4
#print axioms CountingPolytopes.HubAppendix.rays
#print axioms CountingPolytopes.HubAppendix.expansion
#print axioms CountingPolytopes.HubAppendix.property_S
